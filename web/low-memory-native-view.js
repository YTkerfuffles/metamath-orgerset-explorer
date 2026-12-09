/* Show the real generated document without giving imported HTML script access. */
(() => {
  const assets=new Set(['mm.gif','_sandbox.gif','atomic.gif','favicon.ico','mmset.css','mmsetalt.css','xits-math.woff']);
  const base=new URL('./native-assets/',location.href).href;
  let disconnect=()=>{};
  function asset(value) {
    try {const name=new URL(value,location.href).pathname.split('/').at(-1);return assets.has(name)?base+name:null;}
    catch{return null;}
  }
  let session={active:true,urls:new Set(),cache:new Map()},serial=0;
  function reset(){disconnect();serial++;session.active=false;for(const url of session.urls)URL.revokeObjectURL(url);session={active:true,urls:new Set(),cache:new Map()};}
  async function resource(value,readFile,relativeTo,stylesheet,context){
    if(!context.active)return null;
    const key=String(relativeTo)+'\0'+value+'\0'+stylesheet;
    if(context.cache.has(key))return context.cache.get(key);
    const promise=(async()=>{
      let file=await readFile(value,relativeTo);
      if(!file){const known=asset(value);if(known)file=await readFile(known.split('/').at(-1));}
      if(!file||!context.active)return null;
      let content=file.bytes,type=file.type;
      if(stylesheet){content=await css(new TextDecoder().decode(content),readFile,file.name,context);type='text/css';}
      if(!type){const ext=file.name.split('.').at(-1).toLowerCase();type=({woff:'font/woff',woff2:'font/woff2',ttf:'font/ttf',otf:'font/otf',svg:'image/svg+xml',gif:'image/gif',png:'image/png',jpg:'image/jpeg',jpeg:'image/jpeg'})[ext]||'application/octet-stream';}
      if(!context.active)return null;
      const url=URL.createObjectURL(new Blob([content],{type}));context.urls.add(url);return url;
    })();
    context.cache.set(key,promise);return promise;
  }
  async function css(value,readFile,relativeTo,context){
    value=value.replace(/@import\s+(?:url\([^)]*\)|["'][^"']*["'])[^;]*;/gi,'');
    const pattern=/url\(\s*(["']?)(.*?)\1\s*\)/gi;let out='',end=0;
    for(const match of value.matchAll(pattern)){
      out+=value.slice(end,match.index);const url=await resource(match[2],readFile,relativeTo,false,context);
      out+=url?'url("'+url+'")':'none';end=match.index+match[0].length;
    }
    return out+value.slice(end);
  }
  async function documentHTML(raw,readFile,context,basePath,navigation){
    const template=document.createElement('template');template.innerHTML=raw;
    if(navigation)for(const link of template.content.querySelectorAll('a')){
      if(/^(?:<\s*(?:Previous|Wrap)|(?:Next|Wrap)\s*>)$/.test(link.textContent.trim()))link.remove();
    }
    template.content.querySelectorAll('script,base,iframe,object,embed,form,input,button,meta').forEach(node=>node.remove());
    for(const node of template.content.querySelectorAll('*')){
      for(const attribute of [...node.attributes]){
        const name=attribute.name.toLowerCase();
        if(name.startsWith('on')||['srcset','action','formaction','data','poster','background','ping','data-native-href'].includes(name))node.removeAttribute(attribute.name);
      }
      if(node.hasAttribute('style'))node.setAttribute('style',await css(node.getAttribute('style'),readFile,basePath,context));
      if(node.tagName==='STYLE')node.textContent=await css(node.textContent,readFile,basePath,context);
      if(node.tagName==='LINK'){
        const url=node.rel==='stylesheet'?await resource(node.getAttribute('href')||'',readFile,basePath,true,context):null;
        if(url)node.href=url;else node.remove();
      }else if(node.tagName==='IMG'){
        const url=await resource(node.getAttribute('src')||'',readFile,basePath,false,context);
        if(url)node.src=url;else node.removeAttribute('src');
      }else node.removeAttribute('src');
      if(node.tagName==='A'){
        const href=node.getAttribute('href');
        if(href&&!href.startsWith('#')){
          node.dataset.nativeHref=href;
          node.href='#';
        }
      }else if(node.tagName!=='LINK'){node.removeAttribute('href');node.removeAttribute('xlink:href');}
    }
    const policy="default-src 'none'; script-src 'none'; style-src 'unsafe-inline' blob:; img-src blob: data:; font-src blob:; base-uri 'none'; form-action 'none'";
    return '<!doctype html><html><head><meta charset="utf-8"><meta name="metamath-native-view"><meta http-equiv="Content-Security-Policy" content="'+policy+'"></head><body bgcolor="#FFFFFF">'+template.innerHTML+'</body></html>';
  }
  async function render(container,result,onClick,onSearch,readFile,lowMemory=false) {
    const generation=++serial,context=session;
    const boundedProof=lowMemory&&Boolean(result.navigation);
    if(boundedProof){disconnect();container.replaceChildren();}
    const html=await documentHTML(result.native_html,readFile,context,result.asset_base||null,result.navigation);
    if(generation!==serial||!context.active)return;
    disconnect();container.replaceChildren();
    if(result.navigation){
      const nav=document.createElement('nav'),item=result.navigation;
      nav.setAttribute('aria-label','Statement navigation');
      for(const [title,label] of [['Previous',item.previous],['Next',item.next]]){
        if(!label)continue;
        const link=document.createElement('a');link.href=label+'.html';link.textContent=title;
        nav.append(link,document.createTextNode(' '));
      }
      const current=document.createElement('span');current.textContent=item.label+' · '+item.number;
      nav.append(current);container.append(nav);
    }
    if(result.search){
      const search=result.search,bar=document.createElement('p');
      bar.append(document.createTextNode('Match '+(search.index+1)+' of '+search.count+': '+search.label+' '));
      for(const [title,offset] of [['Previous match',search.index-1],['Next match',search.index+1]]){
        const button=document.createElement('button');button.textContent=title;button.disabled=offset<0||offset>=search.count;
        button.addEventListener('click',()=>onSearch(search.query,offset));bar.append(button);
      }
      container.append(bar);
    }
    const frame=document.createElement('iframe');frame.className='metamath-native';frame.title='Metamath generated HTML';
    if(result.asset_base)frame.dataset.assetBase=result.asset_base;
    // WebKit suppresses the host's click handlers in a script-disabled frame.
    // Child content still has no script access: documentHTML strips scripts
    // and event attributes, and its CSP denies all child script execution.
    frame.setAttribute('sandbox','allow-same-origin allow-scripts');frame.referrerPolicy='no-referrer';
    frame.style.visibility='hidden';
    let connected=false,observer,documentURL;
    const releaseDocument=()=>{
      if(!documentURL)return;
      URL.revokeObjectURL(documentURL);context.urls.delete(documentURL);documentURL=null;
    };
    disconnect=()=>{observer?.disconnect();releaseDocument();};
    function connect(){
      if(connected||generation!==serial||!context.active)return;
      const doc=frame.contentDocument;
      if(!doc?.body||!doc.querySelector('meta[name="metamath-native-view"]'))return;
      connected=true;
      doc.addEventListener('click',onClick,true);
      const resize=()=>{
        const height=Math.max(600,(boundedProof?doc.body.scrollHeight:doc.documentElement.scrollHeight)+20);
        // Huge used-by lists can create very tall frames. Keep a bounded viewport
        // in low-memory mode while the native document remains fully scrollable.
        const limit=boundedProof?Math.max(1400,window.innerHeight*3):Infinity;
        frame.style.height=Math.min(height,limit)+'px';
      };
      observer=new ResizeObserver(resize);observer.observe(doc.body);releaseDocument();
      resize();frame.style.visibility='';doc.fonts.ready.then(resize);
      if(result.fragment){const target=doc.getElementById(result.fragment)||doc.getElementsByName(result.fragment)[0];target?.scrollIntoView();}
    }
    frame.addEventListener('load',connect);
    if(boundedProof&&html.length>768*1024){
      // Large proof documents can be loaded without passing the whole page to srcdoc.
      documentURL=URL.createObjectURL(new Blob([html],{type:'text/html;charset=utf-8'}));
      context.urls.add(documentURL);frame.src=documentURL;
    }else frame.srcdoc=html;
    container.append(frame);
    const checkDocument=()=>{
      connect();
      if(!connected&&generation===serial&&context.active)requestAnimationFrame(checkDocument);
    };
    requestAnimationFrame(checkDocument);
  }
  window.MetamathView={render,asset,reset,support:new Set([...assets,'mmbiblio.html','mmhil.html','mmset.html'])};
})();
