'use strict';
const $=id=>document.getElementById(id);
function updateControlsToggle(){const open=$('explorer-controls').open;$('toggle-controls').textContent=open?'Hide controls':'Show controls';$('toggle-controls').setAttribute('aria-expanded',String(open));}
$('toggle-controls').addEventListener('click',()=>{$('explorer-controls').open=!$('explorer-controls').open;updateControlsToggle();});
$('explorer-controls').addEventListener('toggle',updateControlsToggle);
for(const mode of ['label','number']){
  $('jump-'+mode+'-toggle').addEventListener('click',()=>{
    const form=$('jump-'+mode+'-form');form.hidden=!form.hidden;
    $('jump-'+mode+'-toggle').setAttribute('aria-expanded',String(!form.hidden));
    if(!form.hidden)$('jump-'+mode).focus();
  });
  $('jump-'+mode+'-form').addEventListener('submit',async event=>{
    event.preventDefault();if(active)return;
    const message=$('jump-'+mode+'-message'),value=$('jump-'+mode).value.trim();
    message.textContent='';let label=value;
    if(!current?.assertionOrder){message.textContent='Open a database first.';return;}
    if(mode==='number'){
      const number=Number(value);
      if(!/^[1-9]\d*$/.test(value)||!Number.isSafeInteger(number)||number>current.assertionOrder.length){message.textContent='Enter a whole statement number from 1 to '+current.assertionOrder.length+'.';return;}
      label=current.assertionOrder[number-1];
    }else if(!current.assertionLabels.has(label)){message.textContent='No statement has the label “'+value+'”.';return;}
    const result=await run({action:'statement',label});
    if(!result)message.textContent=$('status').textContent;
  });
}
let worker=null,serial=0,epoch=0,active=false,current=null,hasReport=false;
const pending=new Map(),imports=new Map(),defaults=new Map(),fileTexts=new WeakMap();
let folderTypesetting=[];
let manifestProblem='';
let needsReload=false,publicFetch=null;
let workerMode=null,parkedChecker=null;
function phoneDownloads(){
  return navigator.userAgentData?.mobile===true||/Android|iPhone|iPad|iPod/i.test(navigator.userAgent)||
    matchMedia('(pointer: coarse) and (hover: none)').matches;
}
let premisesSnapshot=null,premisesVisible=false;
const premisesBack=document.createElement('button');premisesBack.id='back-to-premises';premisesBack.type='button';premisesBack.hidden=true;
$('toggle-controls').insertAdjacentElement('afterend',premisesBack);
premisesBack.addEventListener('click',()=>{
  if(active||!premisesSnapshot)return;
  const ticket=viewHistory.begin();
  MetamathView.reset();$('view').innerHTML=premisesSnapshot.html;
  $('trace-theorem').value=premisesSnapshot.label;
  premisesVisible=true;premisesBack.hidden=true;
  status('Essential premises for '+premisesSnapshot.label+'.');
  window.scrollTo(premisesSnapshot.x,premisesSnapshot.y);
  displayedResult={html:premisesSnapshot.html,essential_trace:{theorem:premisesSnapshot.label}};viewHistory.record(ticket);
});
function rememberPremises(result){
  if(result.essential_trace){
    premisesSnapshot={html:result.html,label:result.essential_trace.theorem,x:window.scrollX,y:window.scrollY};
    premisesBack.textContent='Back to essential premises for '+premisesSnapshot.label;
    premisesVisible=true;
  }else premisesVisible=false;
  premisesBack.hidden=!premisesSnapshot||premisesVisible;
}
let displayedResult=null;
const viewHistory=ExplorerHistory.create({
  capture:()=>{
    const proof=$('view').querySelector('iframe.metamath-native')?.contentDocument?.scrollingElement;
    return {result:displayedResult,premisesSnapshot,premisesVisible,trace:$('trace-theorem').value,
      search:$('search').value,message:$('status').textContent,x:window.scrollX,y:window.scrollY,
      proofX:proof?.scrollLeft||0,proofY:proof?.scrollTop||0};
  },
  restore:async(saved,valid)=>{
    MetamathView.reset();
    await displayResult(saved.result);
    if(!valid())return;
    displayedResult=saved.result;premisesSnapshot=saved.premisesSnapshot;premisesVisible=saved.premisesVisible;
    premisesBack.hidden=!premisesSnapshot||premisesVisible;
    if(premisesSnapshot)premisesBack.textContent='Back to essential premises for '+premisesSnapshot.label;
    $('trace-theorem').value=saved.trace;$('search').value=saved.search;status(saved.message);
    const restoreScroll=()=>{if(valid())window.scrollTo(saved.x,saved.y);};
    restoreScroll();
    const frame=$('view').querySelector('iframe');
    if(frame)frame.addEventListener('load',()=>frame.contentDocument.fonts.ready.then(()=>{
      if(!valid())return;
      frame.contentWindow.scrollTo(saved.proofX,saved.proofY);
      restoreScroll();
    }),{once:true});
  },
  unavailable:()=>{MetamathView.reset();$('view').replaceChildren();status('This page belongs to an earlier database session. Reopen the database to browse it.');}
});
async function displayResult(result){
  if(result.native_html!==undefined)await MetamathView.render($('view'),result,handleViewClick,(query,offset)=>run({action:'index',query,offset}),readNativeAsset,current?.loadRequest?.lowMemory===true);
  else{MetamathView.reset();$('view').innerHTML=result.html;}
}
const reloadButton=document.createElement('button');reloadButton.id='reload-database';reloadButton.type='button';reloadButton.textContent='Reload database';reloadButton.disabled=true;
$('database').insertAdjacentElement('afterend',reloadButton);
reloadButton.addEventListener('click',()=>{if($('database').value)selectDatabase($('database').value);});
const lowMemory=$('low-memory'),lowMemoryKey='metamath-low-memory';
lowMemory.checked=phoneDownloads();
try{const saved=localStorage.getItem(lowMemoryKey);if(saved!==null)lowMemory.checked=saved==='true';}catch{}
lowMemory.addEventListener('change',()=>{
  try{localStorage.setItem(lowMemoryKey,String(lowMemory.checked));}catch{}
});
let auditTiming=null;
const preparedNotice=document.createElement('p');preparedNotice.id='prepared-audit-status';preparedNotice.hidden=true;
$('status').insertAdjacentElement('beforebegin',preparedNotice);
let downloadURL=null;
const downloadLink=document.createElement('a');downloadLink.id='audit-download-link';downloadLink.hidden=true;downloadLink.textContent='Download the prepared audit JSON';
$('status').insertAdjacentElement('afterend',downloadLink);
const auditProgress=document.createElement('p');auditProgress.id='audit-progress';auditProgress.hidden=true;
$('status').insertAdjacentElement('afterend',auditProgress);
function duration(milliseconds){const seconds=Math.floor(milliseconds/1000),minutes=Math.floor(seconds/60);return minutes?minutes+'m '+seconds%60+'s':seconds+'s';}
function showAuditTime(){
  if(!auditTiming)return;const now=performance.now(),timing=auditTiming;
  auditProgress.textContent=timing.label+' elapsed: '+duration(now-timing.started)+' · Stage elapsed: '+duration(now-timing.stageStarted)+' · Last progress update: '+duration(now-timing.updated)+' ago';
}
function beginAudit(label='Audit'){
  if(auditTiming)clearInterval(auditTiming.timer);
  const now=performance.now();auditTiming={started:now,stageStarted:now,updated:now,stage:null,label};
  auditProgress.hidden=false;showAuditTime();auditTiming.timer=setInterval(showAuditTime,1000);
}
function auditUpdate(message){
  if(!auditTiming)return;const now=performance.now(),stage=message.match(/^Stage \d\/4[^|]*/)?.[0];
  if(stage&&stage!==auditTiming.stage){auditTiming.stage=stage;auditTiming.stageStarted=now;}
  auditTiming.updated=now;showAuditTime();
}
function finishAudit(result){
  if(!auditTiming)return;clearInterval(auditTiming.timer);
  auditProgress.textContent=result+' · '+auditTiming.label+' elapsed: '+duration(performance.now()-auditTiming.started);auditTiming=null;
}
function fileText(file){if(!fileTexts.has(file))fileTexts.set(file,file.arrayBuffer().then(bytes=>new TextDecoder('utf-8',{fatal:true,ignoreBOM:true}).decode(bytes)));return fileTexts.get(file);}
async function publicationBytes(response,publication){
  if(publication.encoding!=='gzip')return response.arrayBuffer();
  if(typeof DecompressionStream==='undefined')throw new Error('Please use a current browser that supports compressed database downloads.');
  return new Response(response.body.pipeThrough(new DecompressionStream('gzip'))).arrayBuffer();
}
async function refreshDefaults(){
  const embedded=$('published-databases')?.textContent;
  let data;
  if(embedded)data=JSON.parse(embedded);
  else{
    const response=await fetch('databases.json',{cache:'no-store'});
    if(!response.ok)throw new Error('The website-folder list is unavailable.');
    data=await response.json();
  }
  const items=Array.isArray(data)?data:data.databases;
  manifestProblem=Array.isArray(data)?(location.pathname.includes('/private/')?'This server is running an older database-list endpoint without prepared-audit entries. Restart the server using the updated project.':'This published database list predates prepared-audit detection. The site must be re-exported with its saved reports.'):'';
  folderTypesetting=data.typesetting||[];
  const selected=$('database').value;defaults.clear();$('defaults').replaceChildren();
  for(const item of items){const id='default:'+item.name;defaults.set(id,item);addOption('defaults',id,item.name);}
  $('database').value=selected;
  $('database').disabled=false;
}
async function importedTypesetting(){
  const sources=Object.create(null),seen=new Set();
  for(const entry of imports.values())for(const [name,file] of entry.entries){
    if(!name.toLowerCase().endsWith('.mm')||seen.has(file))continue;seen.add(file);
    const source=await fileText(file);sources[String(seen.size)+':'+name]=(source.match(/\$\([\s\S]*?\$\)/g)||[]).filter(comment=>/\$t\b/.test(comment)).join('\n');
  }
  return sources;
}
function status(message,error=false){$('status').textContent=message;$('status').classList.toggle('error',error);}
function setBusy(value){premisesBack.disabled=value;for(const mode of ['label','number']){const disabled=value||!current?.assertionOrder;$('jump-'+mode+'-toggle').disabled=disabled;$('jump-'+mode).disabled=disabled;$('jump-'+mode+'-form').querySelector('button').disabled=disabled;}$('trace-premises').disabled=$('premise-counts').disabled=value||!hasReport;$('trace-theorem').disabled=value||!current;active=value;reloadButton.disabled=!$('database').value;$('cancel').disabled=!value;$('audit').disabled=value||!current;$('contents').disabled=!current||(value&&!current.statementsPage);$('search').disabled=value||!current;$('download').disabled=value||!hasReport;$('import-report').disabled=value||!current;}
function releaseWorker(){worker?.terminate();worker=null;workerMode=null;}
function discardWorker(){viewHistory.reset();displayedResult=null;premisesSnapshot=null;premisesVisible=false;premisesBack.hidden=true;finishAudit('Stopped');if(publicFetch)publicFetch.abort();publicFetch=null;releaseWorker();parkedChecker?.terminate();parkedChecker=null;needsReload=Boolean(current);if(current)current.preparedReady=false;preparedNotice.hidden=true;$('audit').textContent='Definition audit and binding';MetamathView.reset();for(const item of pending.values())item.reject(new Error('Stopped.'));pending.clear();epoch++;hasReport=false;}
function getWorker(mode){
  if(worker)return worker;
  worker=new Worker('browser-worker.js?v=phone-proof-render-1');
  workerMode=mode;
  const instance=worker;
  worker.onmessage=event=>{
    if(worker!==instance)return;
    let data=event.data;
    if(typeof data==='string')data=JSON.parse(data);
    if(data.asset_request){const owner=worker;readNativeAsset(data.asset_request.path).then(file=>owner?.postMessage({asset_reply:{id:data.asset_request.id,file}})).catch(()=>owner?.postMessage({asset_reply:{id:data.asset_request.id,file:null}}));return;}
    if(data.progress){status(data.progress);auditUpdate(data.progress);return;}
    const item=pending.get(data.id);if(!item)return;
    pending.delete(data.id);data.ok?item.resolve(data):item.reject(new Error(data.error));
  };
  worker.onerror=event=>{if(worker!==instance)return;const message=event.message||'The browser worker stopped unexpectedly.';discardWorker();$('view').replaceChildren();setBusy(false);status(message+' You can retry with the selected database.',true);};
  return worker;
}
function askWorker(request,mode='combined',transfer=[]){
  return new Promise((resolve,reject)=>{
    const id=++serial;
    pending.set(id,{resolve,reject});
    try{getWorker(mode).postMessage({id,request},transfer);}
    catch(error){pending.delete(id);reject(error);}
  });
}
async function startNative(request){
  const generation=epoch;
  if(workerMode==='checker'&&hasReport&&!current.preparedReady){
    parkedChecker=worker;worker=null;workerMode=null;
  }else{
    releaseWorker();
    if(current.preparedReady){hasReport=false;current.preparedReady=false;}
  }
  const prepared=await askWorker({...request,prepareNative:true},'prepare');
  if(generation!==epoch)throw new Error('Stopped.');
  releaseWorker();
  const result=await askWorker({action:'load_native',name:prepared.name,bytes:prepared.bytes,index:prepared.index,lowMemory:request.lowMemory},
    'native',[prepared.bytes.buffer]);
  return {...result,source_paths:prepared.source_paths,legacy_server:prepared.legacy_server};
}
async function activateChecker(){
  if(workerMode==='checker')return;
  releaseWorker();
  if(parkedChecker){
    worker=parkedChecker;workerMode='checker';parkedChecker=null;
    return;
  }
  try{await askWorker({...current.loadRequest,auditOnly:true},'checker');}
  catch(error){if(workerMode==='checker')releaseWorker();throw error;}
}
async function ask(request){
  if(!current?.separateNative)return askWorker(request);
  if(request.action==='load')return startNative(request);
  const generation=epoch;
  if(['index','statement','native_page'].includes(request.action)){
    if(workerMode!=='native')await startNative(current.loadRequest);
    if(generation!==epoch)throw new Error('Stopped.');
    return askWorker(request,'native');
  }
  await activateChecker();
  if(generation!==epoch)throw new Error('Stopped.');
  return askWorker(request,'checker');
}
async function run(request,ticket=viewHistory.begin()){
  if(premisesVisible&&premisesSnapshot){premisesSnapshot.x=window.scrollX;premisesSnapshot.y=window.scrollY;}
  const generation=epoch;setBusy(true);
  if(request.action==='audit')beginAudit();
  if(request.action==='load')beginAudit('Browser loading');
  if(request.action==='import_audit')beginAudit('Audit import');
  if(request.action==='published_audit')beginAudit('Published audit');
  if(request.action==='premise_counts')status('Counting theorem premises…');
  try{
    if(needsReload&&request.action!=='load'){
      if(!current?.loadRequest)throw new Error('Choose a database first.');
      status('Reopening the selected database after Stop…');
      await ask(current.loadRequest);if(generation!==epoch)return;needsReload=false;
    }
    const result=await ask(request);if(generation!==epoch)return;
    if(request.action==='load'){
      needsReload=false;
      current.sourcePaths=result.source_paths;
      if(result.native_html!==undefined||result.html!==undefined)current.statementsPage=result;
    }
    if(result.assertion_labels){current.assertionOrder=result.assertion_labels;current.assertionLabels=new Set(result.assertion_labels);}
    if(result.legacy_server){preparedNotice.hidden=false;preparedNotice.textContent='The browser loaded through a compatibility fallback because this server is still running older routes. Restart the server to enable prepared-audit detection for the updated code.';}
    const rendered=result.native_html!==undefined||result.html!==undefined&&!request.preload;
    if(rendered&&viewHistory.valid(ticket)){
      if(result.native_page)status('Displaying '+result.native_page+'…');
      await displayResult(result);
    }
    if(generation!==epoch)return;
    if(rendered&&viewHistory.valid(ticket)){
      if(result.navigation)$('trace-theorem').value=result.navigation.kind==='$p'?result.navigation.label:'';
      displayedResult=result;rememberPremises(result);
    }
    if(request.action==='audit'){hasReport=result.verified===true;finishAudit('Audit complete');}
    if(request.action==='load')finishAudit('Browser ready');
    if(request.action==='import_audit'){hasReport=true;finishAudit('Saved audit imported');}
    if(request.action==='published_audit'){
      hasReport=true;current.preparedReady=true;finishAudit('Published audit loaded');
      preparedNotice.hidden=false;preparedNotice.textContent='Prepared audit ready. Database contents and checker versions match. No audit computation was needed.';
      $('audit').textContent='View prepared definition audit';
    }
    if(!viewHistory.valid(ticket))return result;
    status(request.action==='audit'?'Audit complete for '+current.main+'.':request.action==='import_audit'?'Saved audit imported for '+current.main+'.':request.action==='published_audit'?'Published audit loaded for '+current.main+'.':request.action==='premise_counts'?'Theorem premise counts for '+current.main+'.':'Browsing '+current.main+'.');
    if(rendered)viewHistory.record(ticket);
    return result;
  }catch(error){if(generation===epoch){finishAudit('Audit failed');if(viewHistory.valid(ticket))status(error.message,true);}}
  finally{if(generation===epoch)setBusy(false);}
}
function addOption(group,value,label){const option=document.createElement('option');option.value=value;option.textContent=label;$(group).append(option);}
async function readNativeAsset(path,relativeTo=null){
  if(!current||typeof path!=='string'||/^[a-z][a-z0-9+.-]*:/i.test(path))return null;
  path=path.replace(/^\/work\//,'');
  if(path.startsWith('/')||path.includes('\\'))return null;
  const base=(relativeTo||current.main).split('/').slice(0,-1),parts=[...base];
  for(const part of path.split('/')){if(!part||part==='.')continue;if(part==='..'){if(!parts.length)return null;parts.pop();}else parts.push(part);}
  const name=parts.join('/');let file=current.assetEntries?.get(name);
  if(!file)for(const entry of imports.values()){file=entry.entries.get(name);if(file)break;}
  if(file)return {bytes:await file.arrayBuffer(),type:file.type||'',name,private:true};
  if(MetamathView.support.has(path)){
    const response=await fetch('./native-assets/'+path);
    if(response.ok)return {bytes:await response.arrayBuffer(),type:response.headers.get('Content-Type')||'',name:path,private:false};
  }
  return null;
}
async function readImported(entry){
  const files=Object.create(null);const base=entry.main.split('/').slice(0,-1);
  function included(name){
    if(name.startsWith('/')||name.includes('\\')||name.includes(':'))throw new Error('Use relative / paths for includes: '+name);
    const parts=[...base];for(const part of name.split('/')){
      if(!part||part==='.')continue;
      if(part==='..'){if(parts.length<=base.length)throw new Error('Include leaves the database folder: '+name);parts.pop();}
      else parts.push(part);
    }return parts.join('/');
  }
  async function visit(name){
    if(Object.hasOwn(files,name))return;
    const file=entry.entries.get(name);if(!file)throw new Error('Missing include: '+name+'. Choose the main file and its includes, or choose their folder.');
    const source=await fileText(file);files[name]=source;
    const bare=source.replace(/\$\([\s\S]*?\$\)/g,'');
    for(const match of bare.matchAll(/(?:^|\s)\$\[\s+(\S+)\s+\$\](?=\s|$)/g))await visit(included(match[1]));
  }
  await visit(entry.main);return {main:entry.main,files};
}
async function selectDatabase(value){
  discardWorker();$('view').replaceChildren();current=null;for(const mode of ['label','number'])$('jump-'+mode+'-message').textContent='';setBusy(true);const generation=epoch;
  const useLowMemory=lowMemory.checked;
  preparedNotice.hidden=true;$('audit').textContent='Definition audit and binding';
  try{
    if(!value){status('Choose a database or your own files.');setBusy(false);return;}
    await refreshDefaults().catch(error=>{manifestProblem='Prepared-audit lookup failed: '+error.message;});
    if(generation!==epoch)return;
    if(imports.has(value)){
      const entry=imports.get(value);status('Reading '+entry.main+' and its includes…');
      const data=await readImported(entry);if(generation!==epoch)return;current={...data,assetEntries:entry.entries};
    }
    else{
      const item=defaults.get(value);if(!item)throw new Error('Unknown database.');
      current={main:item.name,publication:item,publicAudit:item.audit||null};
    }
    current.separateNative=Boolean(current.publication&&phoneDownloads());
    preparedNotice.hidden=false;
    preparedNotice.textContent=current.publicAudit?
      current.separateNative?'A prepared audit is available. Open Definition audit and binding to view it.':
        'Prepared audit found: '+current.publicAudit.file+'. It will be checked automatically after the database opens.':
      imports.has(value)?'Private database: generate an audit or import a matching saved report.':
        manifestProblem||'No matching prepared audit is available for this database.';
    status('Reading '+current.main+' in this browser…');
    const typesettingSources=await importedTypesetting();if(generation!==epoch)return;
    current.loadRequest={action:'load',main:current.main,files:current.files,publication:current.publication,phone:phoneDownloads(),lowMemory:useLowMemory,
      available_typesetting:folderTypesetting,typesetting_sources:typesettingSources};
    const loaded=await run(current.loadRequest);
    if(loaded&&generation===epoch&&current.publicAudit&&!current.separateNative)await openAudit(null,true);
  }catch(error){if(generation===epoch){status(error.message,true);setBusy(false);}}
}
async function chooseFiles(event){
  const list=Array.from(event.target.files||[]);if(!list.length)return;
  const entries=new Map();const folder=event.target.id==='folder';
  try{
    for(const file of list){
      const relative=folder?file.webkitRelativePath.split('/').slice(1).join('/'):file.name;
      if(entries.has(relative))throw new Error('Duplicate file name: '+relative+'. Use Choose folder to retain subfolders.');
      entries.set(relative,file);
    }
    const all=[...entries.keys()].filter(name=>name.toLowerCase().endsWith('.mm')).sort();
    const roots=all.filter(name=>!name.includes('/'));const names=roots.length?roots:all.filter(name=>!name.split('/').slice(0,-1).some(part=>part.startsWith('.')));
    if(!names.length)throw new Error('Select the main .mm file and any includes.');
    for(const main of names){const id='private:'+ ++serial;imports.set(id,{main,entries});addOption('imports',id,main);}
    const first=[...imports.keys()].at(-names.length);$('database').value=first;await selectDatabase(first);
  }catch(error){status(error.message,true);}finally{event.target.value='';}
}
$('files').addEventListener('change',chooseFiles);$('folder').addEventListener('change',chooseFiles);
$('database').addEventListener('change',()=>selectDatabase($('database').value));
$('clear').addEventListener('click',()=>{discardWorker();imports.clear();$('imports').replaceChildren();$('database').value='';current=null;$('view').replaceChildren();setBusy(false);status('Your files have been cleared. Website-folder choices are unchanged.');});
$('cancel').addEventListener('click',()=>{
  discardWorker();if(current)current.preparedReady=false;
  if(current&&!current.loadRequest)current.loadRequest={action:'load',main:current.main,files:current.files,
    publication:current.publication,phone:phoneDownloads(),lowMemory:lowMemory.checked,available_typesetting:folderTypesetting};
  $('view').replaceChildren();preparedNotice.hidden=true;$('audit').textContent='Definition audit and binding';
  setBusy(false);status(current?'Stopped. The database remains selected. Browse, restart the audit, or import a saved report.':'Stopped. Choose a database to continue.');
});
async function showStatements(){
  const database=current;
  if(!database)return;
  if(!database.statementsPage){if(!active)await run({action:'index'});return;}
  if(premisesVisible&&premisesSnapshot){premisesSnapshot.x=window.scrollX;premisesSnapshot.y=window.scrollY;}
  const ticket=viewHistory.begin(),generation=epoch;
  try{
    await displayResult(database.statementsPage);
    if(generation!==epoch||!viewHistory.valid(ticket))return;
    displayedResult=database.statementsPage;
    rememberPremises(displayedResult);
    if(!active)status('Browsing '+database.main+'.');
    viewHistory.record(ticket);
  }catch(error){if(generation===epoch&&viewHistory.valid(ticket))status(error.message,true);}
}
$('contents').addEventListener('click',showStatements);
async function openAudit(definition=null,preload=false){
  if(!hasReport&&current?.publicAudit){
    const publication=current.publicAudit,generation=epoch,ticket=viewHistory.begin();setBusy(true);status('Loading published audit for '+current.main+'…');
    const controller=new AbortController();publicFetch=controller;
    try{
      if(current.separateNative){
        await activateChecker();
        if(generation!==epoch)return;
        status('Loading published audit for '+current.main+'…');
      }
      const url=new URL(publication.url,location.href);
      if(url.origin!==location.origin)throw new Error('Published audit must belong to this website.');
      const response=await fetch(url,{cache:'no-store',signal:controller.signal});if(!response.ok)throw new Error('Published audit download failed.');
      const bytes=await publicationBytes(response,publication);if(generation!==epoch)return;
      const digest=await PublicationHash.sha256(bytes);
      if(generation!==epoch)return;
      if(digest!==publication.sha256)throw new Error('Published audit changed after the database list was loaded.');
      const result=await run({action:'published_audit',json:new TextDecoder('utf-8',{fatal:true}).decode(bytes),publication,preload},ticket);
      if(!result)throw new Error($('status').textContent);
      if(definition&&viewHistory.valid(ticket))await run({action:'audit',definition});
      return result;
    }catch(error){if(generation===epoch){current.publicAudit=null;preparedNotice.textContent='The prepared audit could not be loaded. No new audit has been generated.';status(error.message+' Click Definition audit and binding again to compute a fresh audit.',true);}}
    finally{if(publicFetch===controller)publicFetch=null;if(generation===epoch)setBusy(false);}
    return;
  }
  return run({action:'audit',definition:definition||undefined});
}
$('audit').addEventListener('click',()=>openAudit());
$('trace-premises').addEventListener('click',()=>run({action:'essential_trace',label:$('trace-theorem').value.trim()}));
$('premise-counts').addEventListener('click',()=>run({action:'premise_counts'}));
$('search').addEventListener('keydown',event=>{if(event.key==='Enter')run({action:'index',query:event.target.value});});
$('download').addEventListener('click',async()=>{
  const generation=epoch,main=current?.main;
  try{
    status('Preparing audit download…');beginAudit('Preparing download');
    const result=await run({action:'json'});if(!result||generation!==epoch)return;
    setBusy(true);status('Preparing audit JSON…');
    if(!result.verified)throw new Error('Only a completed audit with verification passed can be downloaded.');
    const {blob,signed}=await AuditResume.prepareDownload(result.json);if(generation!==epoch)return;
    if(downloadURL)URL.revokeObjectURL(downloadURL);
    downloadURL=URL.createObjectURL(blob);downloadLink.href=downloadURL;downloadLink.download=main+'.definition-audit.json';downloadLink.hidden=false;downloadLink.click();
    const format=signed?'Signed audit JSON':'Audit JSON';
    const reuse=signed?'':' This file can be published beside its matching database. Direct browser import requires a signed save.';
    finishAudit('Download ready');status(format+' ready ('+(blob.size/1048576).toFixed(1)+' MiB).'+reuse+' If the download did not start, click “Download the prepared audit JSON” below.');
  }catch(error){if(generation===epoch){finishAudit('Save failed');status(error.message,true);}}
  finally{if(generation===epoch)setBusy(false);}
});
$('import-report').addEventListener('click',()=>$('audit-json').click());
$('audit-json').addEventListener('change',async event=>{
  const file=event.target.files?.[0];event.target.value='';if(!file||!current)return;
  const generation=epoch;setBusy(true);status('Checking saved audit signature…');
  try{
    const publications=[current.publicAudit,...Array.from(defaults.values(),item=>item.audit)].filter(Boolean);
    if(publications.length){
      const bytes=await file.arrayBuffer();
      const digest=await PublicationHash.sha256(bytes);
      if(generation!==epoch)return;
      const publication=publications.find(item=>digest===item.sha256);
      if(publication){await run({action:'published_audit',json:new TextDecoder('utf-8',{fatal:true}).decode(bytes),publication});return;}
    }
    const reportJSON=await AuditResume.open(file);if(generation!==epoch)return;
    await run({action:'import_audit',json:reportJSON});
  }catch(error){if(generation===epoch)status(error.message,true);}
  finally{if(generation===epoch)setBusy(false);}
});
$('view').addEventListener('submit',event=>{event.preventDefault();const definition=new FormData(event.target).get('definition');if(definition)openAudit(String(definition));});
async function handleViewClick(event){
  const eventTarget=event.target.closest?event.target:event.target.parentElement;
  const button=eventTarget?.closest('button[data-offset]');if(button){if(!active)run({action:'index',query:$('search').value,offset:Number(button.dataset.offset)});return;}
  const a=eventTarget?.closest('a');if(!a)return;const href=a.dataset.nativeHref||a.getAttribute('href');if(!href)return;
  event.preventDefault();
  if(active&&!href.startsWith('#'))return;
  if(a.hasAttribute('data-statement')){run({action:'statement',label:a.getAttribute('data-statement')});return;}
  if(href.startsWith('#')){
    const doc=a.ownerDocument;let fragment=href.slice(1);try{fragment=decodeURIComponent(fragment);}catch{}
    const target=doc.getElementById(fragment)||doc.getElementsByName(fragment)[0];
    if(target){for(let node=target;node;node=node.parentElement)if(node.tagName==='DETAILS')node.open=true;target.scrollIntoView();}
    return;
  }
  const url=new URL(href,location.href);const name=decodeURIComponent(url.pathname.split('/').at(-1));
  if(url.origin!==location.origin&&['https:','http:'].includes(url.protocol)){window.open(url.href,'_blank','noopener,noreferrer');return;}
  if(name==='definition-audit.json'){$('download').click();return;}
  if(name==='definition-audit.html'){openAudit(url.searchParams.get('definition')).then(()=>document.getElementById('certificate')?.scrollIntoView());return;}
  const fragment=decodeURIComponent(url.hash.slice(1));
  if(/^mmtheorems\d*\.html$/.test(name)||['mmdefinitions.html','mmascii.html'].includes(name)){run({action:'native_page',filename:name,fragment});return;}
  if(name.endsWith('.html')&&current?.assertionLabels?.has(name.slice(0,-5))){run({action:'statement',label:name.slice(0,-5),fragment});return;}
  const generation=epoch;
  const sourceNames=current?.sourcePaths||Object.keys(current?.files||{});
  const source=sourceNames.find(path=>path===href||path===name||path===current.main&&name===path.split('/').at(-1));
  if(source){
    try{
      const content=current.publication?(await ask({action:'publication_source',name:source})).bytes:current.files[source];
      if(generation!==epoch)return;
      const blob=URL.createObjectURL(new Blob([content],{type:'text/plain;charset=utf-8'}));
      window.open(blob,'_blank','noopener');setTimeout(()=>URL.revokeObjectURL(blob),60000);
    }catch(error){if(generation===epoch)status(error.message,true);}
    return;
  }
  const basePath=a.ownerDocument.defaultView?.frameElement?.dataset.assetBase||null;
  let file;try{file=await readNativeAsset(href.split(/[?#]/)[0],basePath);}catch(error){status(error.message,true);return;}
  if(generation!==epoch)return;
  if(file){
    if(/\.html?$/i.test(file.name)||file.type.startsWith('text/html')){
      if(file.private)await MetamathView.render($('view'),{native_html:new TextDecoder().decode(file.bytes),fragment,asset_base:file.name},handleViewClick,(query,offset)=>run({action:'index',query,offset}),readNativeAsset);
      else window.open(new URL(file.name+url.hash,'https://us.metamath.org/mpeuni/').href,'_blank','noopener,noreferrer');
    }else{const blob=URL.createObjectURL(new Blob([file.bytes],{type:file.type||'application/octet-stream'}));window.open(blob,'_blank','noopener,noreferrer');setTimeout(()=>URL.revokeObjectURL(blob),60000);}
    return;
  }
  const asset=MetamathView.asset(href);
  if(asset){window.open(asset,'_blank','noopener,noreferrer');return;}
  const target=url.origin===location.origin?new URL(name+url.hash,'https://us.metamath.org/mpeuni/'):url;
  if(['https:','http:'].includes(target.protocol))window.open(target.href,'_blank','noopener,noreferrer');
}
$('view').addEventListener('click',handleViewClick);
(async()=>{
  try{await refreshDefaults();
    status(manifestProblem||'Choose a website-folder database or your own files.',Boolean(manifestProblem));
    const query=new URLSearchParams(location.search),database=query.get('db');
    if(database){
      const choice='default:'+database;
      if(!defaults.has(choice))throw new Error('The linked database is not available: '+database);
      $('database').value=choice;
      await selectDatabase(choice);
      if(current&&current.main===database&&!$('status').classList.contains('error')&&query.get('view')==='audit'){
        await openAudit(query.get('definition'));
        if(query.has('definition'))document.getElementById('certificate')?.scrollIntoView();
      }
    }
  }catch(error){$('database').disabled=false;status(error.message,true);}
})();
