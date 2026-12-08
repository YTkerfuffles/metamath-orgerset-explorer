// Run with node checks/test_publication_hash.cjs.
const assert=require('node:assert/strict');
const fs=require('node:fs');
const vm=require('node:vm');
const {createHash,webcrypto}=require('node:crypto');
const {spawnSync}=require('node:child_process');
const {gzipSync}=require('node:zlib');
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
  const publication={url:'audit.json.gz',encoding:'gzip',sha256:createHash('sha256').update(bytes).digest('hex')};
  const requests=[];
  const context=vm.createContext({
    current:{main:'fixture.mm',publicAudit:publication},epoch:1,hasReport:false,
    viewHistory:{begin:()=>1},
    run:async request=>{assert.equal(request.action,'published_audit','must not regenerate audit');requests.push(request);return {verified:true};}});
  const frontend=fs.readFileSync(require('node:path').join(__dirname,'../web/low-memory-browser-local.js'),'utf8');
  vm.runInContext(frontend.slice(frontend.indexOf('async function openAudit('),frontend.indexOf("$('audit').addEventListener")),context);
  await context.openAudit(null,true);
  assert.equal(requests.length,1);
  assert.equal(requests[0].publication.sha256,publication.sha256);
  assert.equal(Object.hasOwn(requests[0],'json'),false);

  const compressed=gzipSync(bytes),messages=[],globals=new Map();
  let downloaded,attempts=0;
  const worker=fs.readFileSync(require('node:path').join(__dirname,'../web/low-memory-browser-worker.js'),'utf8');
  const copy=vm.createContext({setTimeout,clearTimeout,URL,AbortController,TransformStream,Response,Uint8Array,
    self:{location:new URL('https://metamath.example/browser-worker.js')},
    fetch:async()=>{
      if(++attempts===1)throw new Error('Temporary disconnect');
      return new Response(compressed,{headers:{'Content-Length':compressed.length}});
    },
    progress: message=>messages.push(message),
  });
  vm.runInContext(worker.slice(worker.indexOf('async function downloadPart('),worker.indexOf('async function readSourceParts(')),copy);
  const py={
    FS:{writeFile:(_path,data)=>{downloaded=data;},unlink:()=>{downloaded=null;}},
    globals,
    runPython:script=>{
      const result=spawnSync(process.env.PYTHON||'python',['-c',String.raw`
import base64, json, sys
from types import SimpleNamespace
from unittest.mock import patch
fixture = json.load(sys.stdin)
request = fixture['request']
lines = fixture['script'].strip().splitlines()
namespace = {'_published_audit_request': request, 'browser_runtime': SimpleNamespace(
    dispatch_json=lambda request, data: json.dumps({'ok': True, 'report': data.decode('utf-8')}))}
with patch('pathlib.Path.read_bytes', return_value=base64.b64decode(fixture['compressed'])):
    exec('\n'.join(lines[:-1]), namespace)
    print(eval(lines[-1], namespace))
`],{encoding:'utf8',input:JSON.stringify({script,request:globals.get('_published_audit_request'),compressed:Buffer.from(downloaded).toString('base64')})});
      assert.equal(result.status,0,result.stderr);
      return result.stdout;
    },
  };
  const loaded=await copy.importPublishedAudit(py,requests[0]);
  assert.equal(loaded.report,new TextDecoder().decode(bytes));
  assert.equal(attempts,2);
  assert.ok(messages.some(message=>message.startsWith('Retrying')));
  assert.equal(downloaded,null);
  requests[0].publication.sha256='0'.repeat(64);
  const rejected=await copy.importPublishedAudit(py,requests[0]);
  assert.equal(rejected.ok,false);
  assert.match(rejected.error,/Published audit changed/);
  assert.equal(Object.hasOwn(rejected,'report'),false);
}
(async()=>{
  await check(undefined); // HTTP browser without Web Crypto.
  await check({}); // crypto exists, but subtle is unavailable.
  await check(webcrypto); // HTTPS browser.
  await checkPreparedLoading();
  console.log('SHA-256 matches Node crypto with and without Web Crypto, including padding and chunk boundaries.');
})().catch(error=>{console.error(error);process.exitCode=1;});
