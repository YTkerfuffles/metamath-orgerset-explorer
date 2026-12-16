/* Show the real generated document without giving imported HTML script access. */
// Split *before* making DOM nodes. A single native proof can otherwise create
// over 100,000 elements twice. Every range consists of intact native rows or
// intact links and their statement numbers, without rebuilding the formulas.
function nativeSections(raw) {
  const sections=[];
  const limit=256*1024;
  if(raw.length<2*limit)return sections;
  function split(title,start,end,pattern) {
    if(start<0||end-start<2*limit)return;
    const ranges=[];
    pattern.lastIndex=start;
    let match,count=0;
    while((match=pattern.exec(raw))&&match.index<end){
      const number=Number(match[1])||count+1;
      const current=ranges.at(-1);
      if(!current||match.index-current.start>=limit){
        if(current)current.end=match.index;
        ranges.push({start:match.index,end,first:number,last:number});
      }else current.last=number;
      count++;
    }
    if(ranges.length>1)sections.push({title,start:ranges[0].start,end,ranges});
  }
  for(const [summary,title,pattern] of [
    ['Proof of theorem','Steps',/<TR ALIGN=LEFT><TD>(\d+)<\/TD>/g],
    ['List of syntax, axioms and definitions','Definitions',/<TR BGCOLOR=/g],
  ]){
    const start=raw.indexOf('SUMMARY="'+summary+'"');
    split(title,start,raw.indexOf('</TABLE>',start),pattern);
  }
  const usage=raw.lastIndexOf('is used by:</B>');
  split('References',usage,raw.indexOf('</FONT></TD></TR>',usage),/<A\s+HREF=/g);
  return sections.sort((a,b)=>a.start-b.start);
}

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
        if(name.startsWith('on')||['srcset','action','formaction','data','poster','background','ping','data-native-href','target','download'].includes(name))node.removeAttribute(attribute.name);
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
    return template.content;
  }
  async function render(container,result,onClick,onSearch,readFile,jump=null) {
    const generation=++serial,context=session;
    let raw=result.native_html;
    if(typeof raw!=='string')raw=await raw.text();
    const sections=result.native_page?nativeSections(raw):[];
    const selection=result.sectionSelection||={};
    const fragment=jump??result.fragment;
    for(const {title,start,end,ranges} of [...sections].reverse()){
      if(title==='Steps'&&fragment&&(jump||!(title in selection))){
        const target=ranges.findIndex(r=>r.first<=Number(fragment)&&Number(fragment)<=r.last);
        if(target!==-1)selection[title]=target;
      }
      const range=ranges[selection[title]??=0];
      raw=raw.slice(0,start)+raw.slice(range.start,range.end)+raw.slice(end);
    }
    if(typeof result.native_html==='string'&&result.native_html.length>512*1024){
      // Keep large documents in browser-managed Blob storage for Back/Forward.
      result.native_html=new Blob([result.native_html],{type:'text/html;charset=utf-8'});
    }
    const content=await documentHTML(raw,readFile,context,result.asset_base||null,result.navigation);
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
    const showRange=(title,index,anchor='')=>{
      selection[title]=index;
      render(container,result,onClick,onSearch,readFile,anchor);
    };
    for(const {title,ranges} of sections){
      const bar=document.createElement('nav'),select=document.createElement('select');
      select.setAttribute('aria-label',title+' to display');
      const selected=selection[title];
      for(const {first,last} of ranges){
        const option=document.createElement('option');
        option.textContent=title+' '+first+'–'+last+' of '+ranges.at(-1).last;
        select.append(option);
      }
      select.selectedIndex=selected;
      select.addEventListener('change',()=>showRange(title,select.selectedIndex));
      bar.append(select);
      for(const [text,index] of [['Previous',selected-1],['Next',selected+1]]){
        const button=document.createElement('button');button.textContent=text+' '+title.toLowerCase();
        button.disabled=index<0||index>=ranges.length;
        button.addEventListener('click',()=>showRange(title,index));
        bar.append(button);
      }
      container.append(bar);
    }
    const frame=document.createElement('iframe');frame.className='metamath-native';frame.title='Metamath generated HTML';
    if(result.asset_base)frame.dataset.assetBase=result.asset_base;
    // WebKit blocks even the parent's click handler in script-disabled frames.
    // Keep private imports sandboxed. Only our own published pages get the
    // WebKit workaround, still under a fixed script-src 'none' policy.
    const webkit=/AppleWebKit/.test(navigator.userAgent)&&!/Chrome\//.test(navigator.userAgent);
    const relay=webkit&&!result.published_native;
    frame.setAttribute('sandbox',webkit&&!relay?'allow-same-origin allow-scripts':'allow-same-origin');
    frame.referrerPolicy='no-referrer';
    frame.addEventListener('load',()=>{
      const doc=frame.contentDocument;
      if(!doc?.querySelector('meta[name="metamath-native-view"]')||generation!==serial||!context.active)return;
      const click=event=>{
        const link=event.target.closest?.('a');
        const href=link?.dataset.nativeHref||link?.getAttribute('href');
        if(href&&/^#\d+$/.test(href)){
          const step=Number(href.slice(1)),proof=sections.find(s=>s.title==='Steps');
          const index=proof?.ranges.findIndex(r=>r.first<=step&&step<=r.last);
          if(index>=0&&index!==selection.Steps){
            event.preventDefault();showRange('Steps',index,href.slice(1));return;
          }
        }
        onClick(event);
      };
      let timer;
      if(relay){
        // A private document stays script-disabled. Let WebKit follow an
        // opaque fragment in this frame. Poll from the parent because this
        // sandbox also blocks hashchange handlers registered in the child.
        const links=[...content.querySelectorAll('a[href]')];
        links.forEach((link,i)=>{
          link.dataset.nativeHref||=link.getAttribute('href');
          link.href='about:srcdoc#open-'+i;
        });
        timer=setInterval(()=>{
          const match=/^#open-(\d+)$/.exec(doc.location?.hash);
          if(!match||!context.active||generation!==serial)return;
          const target=links[Number(match[1])];
          doc.location.replace('about:srcdoc#');
          if(target)click({target,preventDefault(){}});
        },120);
      }else doc.addEventListener('click',click,true);
      // Adopt the sanitized nodes instead of serializing and parsing a second
      // copy. The CSP is already installed before any content is attached.
      doc.body.append(content);
      const resize=()=>{
        const height=Math.max(600,doc.body.offsetHeight+24);
        const limit=window.innerWidth<800?Math.max(1200,window.innerHeight*2):Infinity;
        frame.style.height=Math.min(height,limit)+'px';
      };
      const observer=new ResizeObserver(resize);observer.observe(doc.body);
      disconnect=()=>{observer.disconnect();clearInterval(timer);};
      resize();doc.fonts.ready.then(resize);
      if(fragment){const target=doc.getElementById(fragment)||doc.getElementsByName(fragment)[0];target?.scrollIntoView();}
      else if(jump!==null)container.scrollIntoView();
    });
    const policy="default-src 'none'; script-src 'none'; style-src 'unsafe-inline' blob:; img-src blob: data:; font-src blob:; base-uri 'none'; form-action 'none'";
    frame.srcdoc='<!doctype html><html><head><meta charset="utf-8"><meta name="metamath-native-view"><meta http-equiv="Content-Security-Policy" content="'+policy+'"></head><body bgcolor="#FFFFFF"></body></html>';
    container.append(frame);
  }
  window.MetamathView={render,asset,reset,support:new Set([...assets,'mmbiblio.html','mmhil.html','mmset.html'])};
})();
