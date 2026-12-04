// Run with node checks/test_publication_hash.cjs.
const assert=require('node:assert/strict');
const fs=require('node:fs');
const vm=require('node:vm');
const {createHash,webcrypto}=require('node:crypto');
const source=fs.readFileSync(require('node:path').join(__dirname,'../web/publication-hash.js'),'utf8');
async function check(crypto){
  const context=vm.createContext({crypto,setTimeout});vm.runInContext(source,context);
  for(const length of [0,1,3,55,56,63,64,65,119,120,127,128,129,1024,1048641]){
    const bytes=Uint8Array.from({length},(_,i)=>(i*193+i%17)&255);
    const expected=createHash('sha256').update(bytes).digest('hex');
    assert.equal(await context.PublicationHash.sha256(bytes.buffer),expected,`length ${length}`);
  }
  const bytes=new TextEncoder().encode('abc');
  assert.equal(await context.PublicationHash.sha256(bytes.buffer),'ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad');
}
async function checkPreparedLoading(){
  const bytes=new TextEncoder().encode('{"fixture":"published audit"}');
  const publication={url:'audit.json',sha256:createHash('sha256').update(bytes).digest('hex')};
  const requests=[],messages=[];
  const context=vm.createContext({setTimeout,URL,AbortController,TextDecoder,
    location:{href:'http://metamath.example/',origin:'http://metamath.example'},
    current:{main:'fixture.mm',publicAudit:publication},epoch:1,hasReport:false,publicFetch:null,
    preparedNotice:{},viewHistory:{begin:()=>1},setBusy:()=>{},status:message=>messages.push(message),
    fetch:async()=>({ok:true,arrayBuffer:async()=>bytes.buffer}),
    publicationBytes:async response=>response.arrayBuffer(),
    run:async request=>{assert.equal(request.action,'published_audit','must not regenerate audit');requests.push(request);return {verified:true};}});
  vm.runInContext(source,context);
  const frontend=fs.readFileSync(require('node:path').join(__dirname,'../web/browser-local.js'),'utf8');
  vm.runInContext(frontend.slice(frontend.indexOf('async function openAudit('),frontend.indexOf("$('audit').addEventListener")),context);
  await context.openAudit(null,true);
  assert.equal(requests.length,1);assert.equal(requests[0].json,new TextDecoder().decode(bytes));
  publication.sha256='0'.repeat(64);
  await context.openAudit(null,true);
  assert.equal(requests.length,1,'changed bytes must not reach report import');
  assert.match(messages.at(-1),/Published audit changed/);
}
(async()=>{
  await check(undefined); // HTTP browser without Web Crypto.
  await check({}); // crypto exists, but subtle is unavailable.
  await check(webcrypto); // HTTPS browser.
  await checkPreparedLoading();
  console.log('SHA-256 matches Node crypto with and without Web Crypto, including padding and chunk boundaries.');
})().catch(error=>{console.error(error);process.exitCode=1;});
