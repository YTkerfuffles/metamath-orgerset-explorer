/* Metamath's upstream C HTML generator, compiled to WebAssembly. */
class MetamathHTML {
  static async create(source,name,{allLists=false}={}) {
    progress('Preparing explorer | Starting Metamath WebAssembly…',true);
    if(!self.createMetamath)importScripts('./vendor/metamath/metamath-browser.js?v=proof-stack-1');
    const renderer=new MetamathHTML();renderer.bytes=[];renderer.recentLines=[];
    renderer.allLists=allLists;
    renderer.module=await createMetamath({
      locateFile:name=>new URL('./vendor/metamath/'+name+'?v=proof-stack-1',self.location.href).href,
      noExitRuntime:true,
      // Scan direct proof references only for the requested statement.
      buildProofUsageIndex:false,
      mmReadLine:()=>null,
      mmMaterialize:path=>renderer.materialize(path),
      preRun:[module=>{
        let line='';
        const sink=byte=>{
          if(byte!==null&&renderer.bytes.length<2000000)renderer.bytes.push(byte);
          if(byte===10){
            if(line.trim()){
              renderer.recentLines.push(line.trim());
              if(renderer.recentLines.length>12)renderer.recentLines.shift();
              if(renderer.activity)progress(renderer.activity+' | '+line.trim().slice(-180));
            }
            line='';
          }
          else if(byte!==null&&byte>=32&&line.length<500)line+=String.fromCharCode(byte);
        };
        module.FS.init(null,sink,sink);
      }],
      onAbort:reason=>renderer.stop('Metamath: '+reason)
    });
    renderer.module.FS.mkdir('/work');renderer.module.FS.chdir('/work');
    if(!name||/[\r\n"\/\\]/.test(name))throw new Error('Unsupported Metamath input filename.');
    // Mobile Metamath can exit while waiting on its first bibliography read.
    // Put the available files in MEMFS before running any native command.
    progress('Preparing Metamath bibliography files…',true);
    await Promise.all(['mmset.html','mmhil.html','mmbiblio.html'].map(path=>renderer.materialize(path)));
    progress('Preparing explorer | Loading '+name+' ('+(source.byteLength/1048576).toFixed(1)+' MiB) into Metamath…',true);
    const path='/work/'+name;
    renderer.module.FS.writeFile(path,source,{canOwn:true});
    source=null;
    // A native command returns with the database still loaded. There is no
    // suspended interactive terminal to keep alive between page requests.
    renderer.module.ccall('mmBrowserInitialize',null,[],[]);
    await renderer.command('set scroll continuous');
    await renderer.command('read "'+name+'"','Metamath is reading the database');
    // READ keeps its own parsed source. The virtual input file can be released.
    renderer.module.FS.unlink(path);
    return renderer;
  }
  async materialize(path) {
    const file=await requestNativeAsset(path);
    if(!file)return;
    const full=path.startsWith('/')?path:'/work/'+path;
    const FS=this.module.FS;
    FS.mkdirTree(full.slice(0,full.lastIndexOf('/')));
    FS.writeFile(full,new Uint8Array(file.bytes));
  }
  stop(message) {
    if(this.failure)return;
    const detail=this.recentLines.join('\n');
    this.failure=new Error(message+(detail?'\n'+detail:''));
  }
  async command(text,activity='Metamath is generating the page') {
    if(this.failure)throw this.failure;
    this.activity=activity;
    progress(this.activity+'…',true);
    this.bytes=[];
    try{
      await this.module.ccall('mmBrowserCommand',null,['string'],[text],{async:true});
    }catch(error){
      if(Number.isInteger(error?.status))this.stop('Metamath exited: '+error.status);
      if(/call stack|stack overflow/i.test(String(error?.message||error))){
        const frames=String(error?.stack||'').split('\n').slice(0,6).join('\n');
        this.failure=new Error('Stack error during Metamath command '+text+'\n'+frames+'\n'+this.recentLines.join('\n'));
      }
      throw this.failure||error;
    }
    if(this.failure)throw this.failure;
    const log=new TextDecoder().decode(new Uint8Array(this.bytes));
    if(/\?Error\b/.test(log))throw new Error(log.slice(-6000));
    return log;
  }
  async page(filename) {
    const FS=this.module.FS,path='/work/'+filename;
    const theoremList=/^mmtheorems(\d*)\.html$/.exec(filename);
    if(!FS.analyzePath(path).exists){
      progress('Generating Metamath HTML…');
      if(theoremList) {
        const page=Number(theoremList[1]);
        if(page>2147483647)throw new Error('Invalid theorem list page.');
        // Mobile browsers can reload while hundreds of pages accumulate in MEMFS.
        if(!this.allLists)this.module.theoremListPage=page;
        const activity=page?'Metamath is building theorem list page '+page:'Metamath is building the table of contents';
        try{await this.command('write theorem_list /alt_html /no_versioning',activity);}
        finally{delete this.module.theoremListPage;}
      } else if(['mmdefinitions.html','mmascii.html'].includes(filename))
        await this.command('show statement *! /alt_html /no_versioning');
      else {
        if(!/^[A-Za-z0-9_.-]+\.html$/.test(filename))throw new Error('Invalid statement page.');
        await this.command('show statement '+filename.slice(0,-5)+' /alt_html /no_versioning');
      }
    }
    if(!FS.analyzePath(path).exists)throw new Error('Metamath did not create '+filename+'.');
    let html;
    try{html=FS.readFile(path,{encoding:'utf8'});}
    catch(error){throw new Error('Reading generated '+filename+' failed. '+(error.message||error));}
    if(!/<\/html>\s*$/i.test(html))throw new Error('Metamath returned an incomplete HTML page.');
    // History already owns the output. Keeping every proof in the virtual
    // filesystem duplicates it for the lifetime of the database.
    if(!this.allLists){
      FS.unlink(path);
      if(FS.analyzePath('/work/mmtheoremsall.html').exists)FS.unlink('/work/mmtheoremsall.html');
    }
    return html;
  }
}
self.MetamathHTML=MetamathHTML;
