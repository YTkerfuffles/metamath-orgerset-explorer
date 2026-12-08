/* Files and audit state live only in this worker's private WebAssembly memory. */
let runtime;
let htmlRenderer;
let nativeIndex;
let nativePositions;
let publicationFiles=null;
const publicationRoot='/published-db';
let compatibilityFallback=false;
let assetSerial=0;
const assetRequests=new Map();
function requestNativeAsset(path){return new Promise(resolve=>{const id=++assetSerial;assetRequests.set(id,resolve);postMessage({asset_request:{id,path}});});}
let chain = Promise.resolve();
let lastProgress = 0;
function progress(message,force=false) {
  const now = Date.now();
  if (force||now-lastProgress > 250) { postMessage({progress:message}); lastProgress=now; }
}
async function initialize(phone) {
  const originalFetch=self.fetch,nativeFetch=originalFetch.bind(self),downloads=new Map();
  const indexURL=new URL('./vendor/pyodide/',self.location.href);
  let runtimeParts={};
  if(phone){
    progress('Loading browser runtime | Checking download parts…',true);
    try{
      const bytes=await downloadPart(new URL('runtime-parts.json?v=phone-load-3',indexURL),nativeFetch);
      runtimeParts=JSON.parse(new TextDecoder().decode(bytes));
    }catch(error){console.warn('Runtime parts unavailable. Trying the standard runtime files.',error);}
  }
  const size=bytes=>bytes>=1048576?(bytes/1048576).toFixed(1)+' MiB':Math.ceil(bytes/1024)+' KiB';
  function downloadProgress(force=false){
    const entries=[...downloads.values()],active=entries.filter(item=>!item.done),complete=entries.filter(item=>item.done).length;
    const detail=active.map(item=>item.name+': '+size(item.received)+(item.total?' / '+size(item.total):' received (size unknown)')).join('; ');
    progress('Loading browser runtime | '+complete+' files downloaded'+(detail?' | '+detail:' | Initializing Python/WebAssembly…'),force);
  }
  async function trackedFetch(input,options){
    const url=typeof input==='string'?input:input.url||String(input),name=new URL(url,self.location.href).pathname.split('/').at(-1);
    const split=Object.hasOwn(runtimeParts,name)?runtimeParts[name]:null;
    const item={name,received:0,total:split?.size||0,done:false};downloads.set(url,item);downloadProgress(true);
    if(split){
      const data=new Uint8Array(split.size);
      for(const part of split.parts){
        const bytes=await downloadPart(new URL(part,indexURL),nativeFetch);
        data.set(bytes,item.received);
        item.received+=bytes.length;
        downloadProgress();
      }
      if(item.received!==item.total)throw new Error('Incomplete runtime download: '+name);
      item.done=true;downloadProgress(true);
      return new Response(data,{headers:{'Content-Type':split.content_type}});
    }
    if(phone){
      const bytes=await downloadPart(new URL(url,self.location.href),nativeFetch);
      item.total=item.received=bytes.byteLength;item.done=true;downloadProgress(true);
      return new Response(bytes,{headers:{'Content-Type':name.endsWith('.wasm')?'application/wasm':'application/octet-stream'}});
    }
    const response=await nativeFetch(input,options);
    if(!response.ok)throw new Error('Cannot download '+name+' (HTTP '+response.status+').');
    item.total=response.headers.get('Content-Encoding')?0:Number(response.headers.get('Content-Length'))||0;
    if(!response.body){item.done=true;downloadProgress(true);return response;}
    const reader=response.body.getReader();
    const body=new ReadableStream({async pull(controller){
      try{const {done,value}=await reader.read();
        if(done){item.done=true;downloadProgress(true);controller.close();}
        else{item.received+=value.byteLength;downloadProgress();controller.enqueue(value);}
      }catch(error){controller.error(error);}
    },cancel(reason){return reader.cancel(reason);}});
    return new Response(body,{status:response.status,statusText:response.statusText,headers:response.headers});
  }
  // Pyodide's own WASM, standard-library and metadata downloads use this hook.
  self.fetch=trackedFetch;
  try{
  progress('Loading browser runtime | Loading Python bootstrap script (pyodide.js)…',true);
  importScripts('./vendor/pyodide/pyodide.js');
  progress('Loading browser runtime | Starting Python/WebAssembly downloads…',true);
  const py = await loadPyodide({indexURL:indexURL.href});
  py.FS.mkdirTree('/app');
  const modules=['browser.py','definition_audit.py','certificates.py','derivations.py','explanation.py','definition_usage.py','verification.py','audit_page.py','browser_runtime.py','native_html.py','browser_lalr.py','essential_trace.py','audit_compatibility.py'];
  // Avoid exhausting a small local HTTP server's connection backlog.
  for (const name of modules) {
    progress('Loading browser runtime | Checker module '+(modules.indexOf(name)+1)+'/'+modules.length+': '+name,true);
    const changed=['audit_compatibility.py','browser.py','browser_runtime.py','native_html.py'].includes(name);
    let response=await nativeFetch((changed?'./low-memory-python/':'./python/')+name,{cache:'no-store'});
    if(!response.ok&&name==='audit_compatibility.py'){
      response=await nativeFetch('./vendor/audit_compatibility.py');compatibilityFallback=true;
    }
    if (!response.ok) throw new Error('Cannot load checker module '+name);
    py.FS.writeFile('/app/'+name,await response.text(),{encoding:'utf8'});
  }
  for (const [url,path] of [['./vendor/mmverify.py','/app/mmverify.py'],['./vendor/lark.whl','/app/lark.whl']]) {
    const response=await trackedFetch(url);
    if (!response.ok) throw new Error('Cannot load '+url);
    py.FS.writeFile(path,new Uint8Array(await response.arrayBuffer()));
  }
  progress('Loading browser runtime | Importing checker modules into Python…',true);
  py.runPython("import sys; sys.path[:0]=['/app','/app/lark.whl']; import browser_runtime");
  progress('Browser runtime ready.',true);
  return py;
  }finally{self.fetch=originalFetch;}
}

async function publicationStream(url,encoding,name){
  const response=await fetch(url,{cache:'no-store'});
  if(!response.ok||!response.body)throw new Error('Could not read '+name);
  return encoding==='gzip'?response.body.pipeThrough(new DecompressionStream('gzip')):response.body;
}
function sourcePath(name){
  if(/[\\:\0]/.test(name)||name.split('/').some(part=>!part||part==='.'||part==='..'))
    throw new Error('Invalid published source path: '+name);
  return publicationRoot+'/'+name;
}
function storeSource(py,path,bytes){
  py.FS.mkdirTree(path.slice(0,path.lastIndexOf('/')));
  py.FS.writeFile(path,bytes,{canOwn:true});
}
async function downloadPart(url,fetcher=fetch,onBytes){
  for(let attempt=0;;attempt++){
    const controller=new AbortController();
    let timeout;
    const waitForData=()=>{clearTimeout(timeout);timeout=setTimeout(()=>controller.abort(),25000);};
    waitForData();
    try{
      const response=await fetcher(url,{signal:controller.signal});
      if(!response.ok)throw new Error('Download failed (HTTP '+response.status+'): '+new URL(url,self.location.href).pathname.split('/').at(-1));
      if(!onBytes||!response.body)return new Uint8Array(await response.arrayBuffer());
      const total=response.headers.get('Content-Encoding')?0:Number(response.headers.get('Content-Length'))||0;
      let received=0;
      waitForData();
      onBytes(received,total,attempt);
      const body=response.body.pipeThrough(new TransformStream({transform(bytes,stream){
        waitForData();received+=bytes.byteLength;onBytes(received,total,attempt);stream.enqueue(bytes);
      }}));
      return new Uint8Array(await new Response(body).arrayBuffer());
    }catch(error){
      if(attempt===1)throw new Error('Could not download '+new URL(url,self.location.href).pathname.split('/').at(-1)+
        ' after retry. '+(error.message||error));
    }
    finally{clearTimeout(timeout);}
  }
}
async function importPublishedAudit(py,request){
  const url=new URL(request.publication.url,self.location.href);
  if(url.origin!==self.location.origin)throw new Error('Published audit must belong to this website.');
  progress('Downloading published audit…',true);
  const bytes=await downloadPart(url,(address,options)=>fetch(address,{...options,cache:'no-store'}),
    (received,total,attempt)=>{
      const size=value=>(value/1048576).toFixed(1)+' MiB';
      progress((attempt?'Retrying the published audit':'Downloading published audit')+' | '+size(received)+(total?' of '+size(total):''));
    });
  progress('Unpacking and checking the published audit…',true);
  const path='/tmp/published-audit.download';
  py.FS.writeFile(path,bytes,{canOwn:true});
  py.globals.set('_published_audit_request',JSON.stringify(request));
  try{
    // Keep the expanded report in the checker. Sending it through the main
    // thread would copy a database-sized byte array and a JavaScript string.
    return JSON.parse(py.runPython(`
def _open_published_audit(request):
    import gzip, hashlib, json
    from pathlib import Path
    publication = json.loads(request)['publication']
    data = Path('/tmp/published-audit.download').read_bytes()
    if publication.get('encoding') == 'gzip':
        data = gzip.decompress(data)
    if hashlib.sha256(data).hexdigest() != publication['sha256']:
        return json.dumps({'ok': False, 'error': 'Published audit changed after the database list was loaded.'})
    return browser_runtime.dispatch_json(request, data)
_open_published_audit(_published_audit_request)
`));
  }finally{
    py.globals.delete('_published_audit_request');
    py.FS.unlink(path);
  }
}
async function readSourceParts(py,file,encoding){
  const content=new Uint8Array(file.size);
  const gzip=encoding==='gzip';
  const input='/tmp/orgerset-source.part',output='/tmp/orgerset-source.unpacked';
  if(gzip)py.runPython('import zlib; from pathlib import Path; _source_decoder = zlib.decompressobj(31)');
  let offset=0;
  try{
    for(const [index,url] of file.parts.entries()){
      progress('Downloading '+file.name+' | Part '+(index+1)+' of '+file.parts.length+
        ' · '+Math.round(100*offset/Math.max(1,content.length))+'% ready',true);
      let bytes=await downloadPart(url);
      if(gzip){
        py.FS.writeFile(input,bytes,{canOwn:true});
        py.runPython("Path('/tmp/orgerset-source.unpacked').write_bytes(_source_decoder.decompress(Path('/tmp/orgerset-source.part').read_bytes()))");
        bytes=takeMemoryFile(py,output);
        py.FS.unlink(input);
      }
      if(offset+bytes.length>content.length)throw new Error('Published source is larger than expected.');
      content.set(bytes,offset);
      offset+=bytes.length;
    }
    if(offset!==content.length||gzip&&!py.runPython('_source_decoder.eof'))
      throw new Error('Published source ended early.');
    return content;
  }finally{
    if(gzip)py.globals.delete('_source_decoder');
    for(const path of [input,output])if(py.FS.analyzePath(path).exists)py.FS.unlink(path);
  }
}
async function stagePublication(py,publication,phone){
  progress('Opening database | Downloading '+publication.name+'…',true);
  if(phone&&publication.source_files?.length&&publication.source_files.every(file=>file.parts?.length)){
    const names=new Set(publication.source_files.map(file=>file.name));
    if(!names.has(publication.name)||names.size!==publication.source_files.length)
      throw new Error('Invalid published database.');
    const staged=[];
    try{
      for(const file of publication.source_files){
        const path=sourcePath(file.name);
        storeSource(py,path,await readSourceParts(py,file,publication.encoding));
        staged.push(path);
      }
      publicationFiles=names;
      return publication.name;
    }catch(error){
      for(const path of staged)py.FS.unlink(path);
      console.warn('Trying the original database download.',error);
      progress('Retrying '+publication.name+' with the original download…',true);
    }
  }
  const body=new Response(await publicationStream(publication.bundle,publication.encoding,publication.name));
  const {main,files}=await body.json();
  const names=Object.keys(files);
  if(main!==publication.name||!Object.hasOwn(files,main))throw new Error('Invalid published database.');
  const encoder=new TextEncoder();
  for(const name of names){
    const path=sourcePath(name);
    if(typeof files[name]!=='string')throw new Error('Invalid published source: '+name);
    const bytes=encoder.encode(files[name]);
    delete files[name];
    storeSource(py,path,bytes);
  }
  publicationFiles=new Set(names);
  return main;
}
function takeMemoryFile(py,path){
  // Both runtimes use MEMFS. Hand off the existing bytes without copying them.
  const {contents,usedBytes}=py.FS.lookupPath(path).node;
  py.FS.unlink(path);
  return contents.subarray(0,usedBytes);
}
async function loadMetamath(bytes,name,lowMemory){
  progress('Loading Metamath’s HTML generator…');
  if(!self.MetamathHTML)importScripts('./low-memory-metamath-html.js?v=native-bibliography-1');
  return MetamathHTML.create(bytes,name,{lowMemory});
}
async function readNativeInput(input,label){
  let part=0;
  const source=new ReadableStream({async pull(controller){
    if(part===input.parts.length){controller.close();return;}
    progress('Downloading '+label+' | Part '+(part+1)+' of '+input.parts.length,true);
    controller.enqueue(await downloadPart(input.parts[part++]));
  }});
  const reader=source.pipeThrough(new DecompressionStream('gzip')).getReader();
  const bytes=new Uint8Array(input.size);
  let received=0;
  try{
    for(;;){
      const {done,value}=await reader.read();
      if(done)break;
      if(received+value.length>bytes.length)throw new Error('Published '+label+' exceeds its expected size.');
      bytes.set(value,received);received+=value.length;
    }
  }finally{reader.releaseLock();}
  if(received!==bytes.length)throw new Error('Published '+label+' ended early.');
  return bytes;
}
async function handleNativeRequest(request){
  let result;
  if(request.action==='load_native'){
    const publication=request.publication;
    let bytes=request.bytes;
    let name=request.name;
    if(publication){
      name=publication.name;
      const input=publication.native_input;
      nativeIndex=JSON.parse(new TextDecoder().decode(await readNativeInput(input.index,'statement index')));
      bytes=await readNativeInput(input.source,name);
    }else nativeIndex=request.index;
    nativePositions=new Map(nativeIndex.map(([label],position)=>[label,position]));
    const started=loadMetamath(bytes,name,request.lowMemory===true);
    bytes=null;request.bytes=null;
    htmlRenderer=await started;
    result={native_page:'mmtheorems.html',assertion_labels:[...nativePositions.keys()],source_paths:publication?.source_files.map(file=>file.name)};
  }else if(request.action==='native_page'){
    if(!/^(?:mmtheorems\d*|mmdefinitions|mmascii)\.html$/.test(request.filename))
      throw new Error('Unknown Metamath index page');
    result={native_page:request.filename};
  }else if(request.action==='index'&&!request.query){
    result={native_page:'mmtheorems.html'};
  }else if(request.action==='statement'||request.action==='index'){
    const query=request.query?.trim();
    let position=nativePositions.get(request.label??query);
    let search;
    if(position===undefined&&request.action==='index'){
      const term=query.toLowerCase(),matches=[];
      for(const [i,[label,,description]] of nativeIndex.entries()){
        if(label.toLowerCase().includes(term)||description.includes(term))matches.push(i);
      }
      if(!matches.length)return {html:'<p>No statements match this search.</p>'};
      const offset=Math.max(0,Math.min(request.offset||0,matches.length-1));
      position=matches[offset];
      search={query,index:offset,count:matches.length,label:nativeIndex[position][0]};
    }
    if(position===undefined)throw new Error('Unknown assertion: '+request.label);
    const [label,kind]=nativeIndex[position];
    result={native_page:label+'.html',search,navigation:{label,kind,number:position+1,
      previous:nativeIndex[position-1]?.[0],next:nativeIndex[position+1]?.[0]}};
  }else throw new Error('Unknown native browser action');
  result.native_html=await htmlRenderer.page(result.native_page);
  result.fragment=request.fragment||'';
  result.html_renderer='Metamath C /ALT_HTML (WebAssembly)';
  return result;
}
onmessage = event => {
  if(event.data.asset_reply){const reply=event.data.asset_reply;const resolve=assetRequests.get(reply.id);assetRequests.delete(reply.id);if(resolve)resolve(reply.file);return;}
  const {id,request}=event.data;
  chain=chain.then(async()=>{
    try {
      if(request.action==='load_native'||nativeIndex){
        postMessage({id,ok:true,...await handleNativeRequest(request)});
        return;
      }
      runtime ||= initialize(request.phone===true);
      let py;
      try{py=await runtime;}
      catch(error){runtime=null;throw error;}
      if(request.action==='publication_source'){
        if(!publicationFiles?.has(request.name))throw new Error('Unknown published source.');
        const bytes=py.FS.readFile(publicationRoot+'/'+request.name);
        postMessage({id,ok:true,bytes},[bytes.buffer]);return;
      }
      if(request.action==='load')progress('Opening database | Reading source files and parsing statements…',true);
      if(request.action==='json'){
        progress('Preparing audit download | Serializing the completed report…',true);
        const exported=py.runPython('browser_runtime.dispatch({"action":"json"})');
        try{postMessage({id,ok:true,json:exported.get('json'),verified:exported.get('verified')});}
        finally{exported.destroy();}
        return;
      }
      if(request.action==='published_audit'){
        postMessage({id,...await importPublishedAudit(py,request)});
        return;
      }
      const saved=request.action==='import_audit';
      let control=request;
      if(request.action==='load'&&request.publication){
        const main=await stagePublication(py,request.publication,request.phone);
        control={action:'load',main,staged_root:publicationRoot,available_typesetting:request.available_typesetting,
          typesetting_sources:request.typesetting_sources};
      }
      if(saved){
        // Avoid JSON-escaping a full database-sized report inside another JSON.
        py.globals.set('_saved_report_json',request.json);control={...request};delete control.json;request.json=null;
      }
      py.globals.set('_request_json',JSON.stringify(control));
      // The constant program parses data; source files are never Python code.
      let result;
      try{result=JSON.parse(py.runPython(saved?'browser_runtime.dispatch_json(_request_json, _saved_report_json)':'browser_runtime.dispatch_json(_request_json)'));}
      finally{py.globals.delete('_request_json');if(saved)py.globals.delete('_saved_report_json');}
      if(!result.ok){postMessage({id,...result});return;}
      if(request.action==='load'){
        result.legacy_server=compatibilityFallback;
        if(request.publication)result.source_paths=[...publicationFiles];
        if(request.prepareNative){
          const index=JSON.parse(py.runPython('import json; json.dumps([(s.label, s.kind, s.description.casefold()) for s in browser_runtime._db.assertions])'));
          const bytes=takeMemoryFile(py,result.render_source_path);
          postMessage({id,ok:true,index,bytes,name:result.render_source_name,source_paths:result.source_paths,
            legacy_server:result.legacy_server},[bytes.buffer]);
          return;
        }
        if(request.auditOnly){
          py.FS.unlink(result.render_source_path);
          postMessage({id,ok:true});
          return;
        }
        htmlRenderer=await loadMetamath(takeMemoryFile(py,result.render_source_path),result.render_source_name,request.lowMemory===true);
        delete result.render_source_path;delete result.render_source_name;
        result.native_page='mmtheorems.html';
      }
      if(result.native_page){
        result.native_html=await htmlRenderer.page(result.native_page);
        result.fragment=request.fragment||'';
        result.html_renderer='Metamath C /ALT_HTML (WebAssembly)';
      }
      postMessage({id,...result});
    } catch (error) { postMessage({id,ok:false,error:String(error.message||error)}); }
  });
};
