'use strict';

(() => {
  const checkbox=document.getElementById('low-memory');
  const apply=document.getElementById('apply-memory-mode');
  const database=document.getElementById('database');
  const storageKey='metamath-low-memory';
  const url=new URL(location.href);
  let preference=url.searchParams.get('low-memory');
  if(preference==='1'||preference==='0')preference=preference==='1'?'true':'false';
  else try{preference=localStorage.getItem(storageKey);}catch{}
  const lowMemory=preference===null
    ?navigator.userAgentData?.mobile===true||/Android|iPhone|iPad|iPod/i.test(navigator.userAgent)||
      matchMedia('(pointer: coarse) and (hover: none)').matches
    :preference==='true';
  checkbox.checked=lowMemory;
  database.disabled=lowMemory;
  checkbox.addEventListener('change',()=>{apply.disabled=checkbox.checked===lowMemory;});
  apply.addEventListener('click',()=>{
    try{localStorage.setItem(storageKey,String(checkbox.checked));}catch{}
    url.searchParams.set('low-memory',checkbox.checked?'1':'0');
    const selected=database.value;
    if(selected.startsWith('default:'))url.searchParams.set('db',selected.slice(8));
    else url.searchParams.delete('db');
    location.assign(url.href);
  });

  function loadScript(path){
    return new Promise((resolve,reject)=>{
      const script=document.createElement('script');script.src=path;
      script.onload=resolve;script.onerror=()=>reject(new Error('Could not load '+path+'.'));
      document.head.append(script);
    });
  }
  const prefix=lowMemory?'low-memory-':'';
  const version=lowMemory?'native-bibliography-1':'dec-07-1';
  loadScript(prefix+'native-view.js?v='+version).then(()=>loadScript(prefix+'browser-local.js?v='+version))
    .catch(error=>{
      const status=document.getElementById('status');status.textContent=error.message;status.classList.add('error');
    });
})();
