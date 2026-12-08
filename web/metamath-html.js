/* Metamath's upstream C HTML generator, compiled to WebAssembly. */
class MetamathHTML {
  static async create(source,name) {
    progress('Preparing explorer | Starting Metamath WebAssembly…',true);
    if(!self.createMetamath)importScripts('./vendor/metamath/metamath-browser.js?v=statement-rendering-1');
    const renderer=new MetamathHTML();renderer.bytes=[];renderer.recentLines=[];
    let ready;
    const prompt=new Promise(resolve=>ready=resolve);
    renderer.module=await createMetamath({
      locateFile:name=>new URL('./vendor/metamath/'+name+'?v=statement-rendering-1',self.location.href).href,
      mmReadLine:()=>new Promise(resolve=>{
        renderer.reader=resolve;
        if(renderer.complete){const done=renderer.complete;renderer.complete=null;done();}
        ready();
      }),
      mmMaterialize:async path=>{
        if(renderer.module?.FS.analyzePath(path).exists)return;
        const file=await requestNativeAsset(path);
        if(file){
          const full=path.startsWith('/')?path:'/work/'+path;
          renderer.module.FS.mkdirTree(full.slice(0,full.lastIndexOf('/')));
          renderer.module.FS.writeFile(full,new Uint8Array(file.bytes));
        }
      },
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
      onAbort:reason=>renderer.stop('Metamath: '+reason),
      onExit:code=>renderer.stop('Metamath exited: '+code)
    });
    renderer.module.FS.mkdir('/work');renderer.module.FS.chdir('/work');
    if(!name||/[\r\n"\/\\]/.test(name))throw new Error('Unsupported Metamath input filename.');
    progress('Preparing explorer | Loading '+name+' ('+(source.byteLength/1048576).toFixed(1)+' MiB) into Metamath…',true);
    const path='/work/'+name;
    renderer.module.FS.writeFile(path,source,{canOwn:true});
    source=null;
    try{
      await Promise.race([prompt,new Promise((_,reject)=>{
        renderer.fail=reject;
        if(renderer.failure)reject(renderer.failure);
        else renderer.module.callMain([]);
      })]);
    }finally{renderer.fail=null;}
    await renderer.command('set scroll continuous');
    await renderer.command('read "'+name+'"');
    // READ keeps its own parsed source. The virtual input file can be released.
    renderer.module.FS.unlink(path);
    return renderer;
  }
  stop(message) {
    if(this.failure)return;
    const detail=this.recentLines.join('\n');
    this.failure=new Error(message+(detail?'\n'+detail:''));
    this.reader=null;
    this.complete=null;
    this.fail?.(this.failure);
  }
  async command(text) {
    if(this.failure)throw this.failure;
    this.activity=text.startsWith('read ')?'Metamath is reading the database':text.startsWith('write theorem_list')?'Metamath is building the table of contents':'Metamath is generating the page';
    progress(this.activity+'…',true);
    this.bytes=[];
    try{
      await new Promise((resolve,reject)=>{
        this.complete=resolve;this.fail=reject;
        const input=this.reader;this.reader=null;input(text);
      });
    }finally{this.fail=null;this.complete=null;}
    const log=new TextDecoder().decode(new Uint8Array(this.bytes));
    if(/\?Error\b/.test(log))throw new Error(log.slice(-6000));
    return log;
  }
  async page(filename) {
    const FS=this.module.FS,path='/work/'+filename;
    if(!FS.analyzePath(path).exists){
      progress('Generating Metamath HTML…');
      if(/^mmtheorems\d*\.html$/.test(filename))
        await this.command('write theorem_list /alt_html /no_versioning');
      else if(['mmdefinitions.html','mmascii.html'].includes(filename))
        await this.command('show statement *! /alt_html /no_versioning');
      else {
        if(!/^[A-Za-z0-9_.-]+\.html$/.test(filename))throw new Error('Invalid statement page.');
        await this.command('show statement '+filename.slice(0,-5)+' /alt_html /no_versioning');
      }
    }
    if(!FS.analyzePath(path).exists)throw new Error('Metamath did not create '+filename+'.');
    const html=FS.readFile(path,{encoding:'utf8'});
    if(!/<\/html>\s*$/i.test(html))throw new Error('Metamath returned an incomplete HTML page.');
    return html;
  }
}
self.MetamathHTML=MetamathHTML;
