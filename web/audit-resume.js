/* Reuse only reports saved by this browser profile at this website origin. */
'use strict';
window.AuditResume=(()=>{
  const format='metamath-browser-saved-audit-v1';
  function storageError(){return new Error('Reusable audit saves need browser storage and HTTPS (or localhost). Allow storage for this site and try again.');}
  async function signingKey(create){
    if(!self.crypto?.subtle||!self.indexedDB)throw storageError();
    const db=await new Promise((resolve,reject)=>{
      const request=indexedDB.open('metamath-audit-resume',1);
      request.onupgradeneeded=()=>request.result.createObjectStore('keys');
      request.onsuccess=()=>resolve(request.result);request.onerror=()=>reject(storageError());
      request.onblocked=()=>reject(storageError());
    });
    try{
      const existing=await new Promise((resolve,reject)=>{
        const request=db.transaction('keys').objectStore('keys').get('report-signing-key');
        request.onsuccess=()=>resolve(request.result);request.onerror=()=>reject(storageError());
      });
      if(existing)return existing;
      if(!create)throw new Error('This browser has no matching audit-save key. Open the same website in the browser profile that saved this file, or generate and save a new audit here.');
      const candidate={id:crypto.randomUUID(),key:await crypto.subtle.generateKey({name:'HMAC',hash:'SHA-256'},false,['sign','verify'])};
      // Recheck inside one write transaction so concurrent tabs share one key.
      return await new Promise((resolve,reject)=>{
        const transaction=db.transaction('keys','readwrite'),store=transaction.objectStore('keys');let chosen;
        const request=store.get('report-signing-key');
        request.onsuccess=()=>{chosen=request.result||candidate;if(!request.result)store.put(candidate,'report-signing-key');};
        transaction.oncomplete=()=>resolve(chosen);transaction.onerror=()=>reject(storageError());transaction.onabort=()=>reject(storageError());
      });
    }finally{db.close();}
  }
  async function seal(reportJSON){
    const saved=await signingKey(true);
    const signature=new Uint8Array(await crypto.subtle.sign('HMAC',saved.key,new TextEncoder().encode(reportJSON)));
    const authentication={key_id:saved.id,mac:btoa(String.fromCharCode(...signature))};
    return new Blob(['{"format":',JSON.stringify(format),',"report_json":',JSON.stringify(reportJSON),',"authentication":',JSON.stringify(authentication),'}\n'],{type:'application/json'});
  }
  async function prepareDownload(reportJSON){
    try{
      return {blob:await seal(reportJSON),signed:true};
    }catch{
      return {blob:new Blob([reportJSON],{type:'application/json'}),signed:false};
    }
  }
  async function open(file){
    let envelope;
    try{envelope=JSON.parse(await file.text());}catch{throw new Error('Choose a valid saved audit JSON file.');}
    if(envelope?.format!==format||typeof envelope.report_json!=='string'||typeof envelope.authentication?.mac!=='string')
      throw new Error('This plain report is not among this site’s matching saved reports. Put the JSON beside its .mm file in the website folder, restart the site and open that database’s audit. Signed browser saves can be imported directly in the browser profile that saved them.');
    const saved=await signingKey(false);
    if(saved.id!==envelope.authentication.key_id)
      throw new Error('This audit was saved by a different browser profile or website address. Return to the browser and site that saved it, or run a new audit here.');
    let signature;
    try{signature=Uint8Array.from(atob(envelope.authentication.mac),character=>character.charCodeAt(0));}catch{throw new Error('The saved audit signature is invalid.');}
    if(signature.length!==32||!await crypto.subtle.verify('HMAC',saved.key,signature,new TextEncoder().encode(envelope.report_json)))
      throw new Error('The saved audit has been altered or its signature is invalid. Import the original saved file or run a new audit.');
    return envelope.report_json;
  }
  return {seal,open,prepareDownload};
})();
