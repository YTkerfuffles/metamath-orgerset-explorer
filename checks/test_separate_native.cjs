const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const test = require('node:test');
const vm = require('node:vm');

test('phone browsing releases the checker before running Metamath and opens audits separately', async () => {
  const src = fs.readFileSync(path.join(__dirname, '../web/low-memory-browser-local.js'), 'utf8');
  const actions = [];
  const bytes = new Uint8Array([1, 2, 3]);
  const request = {action:'load', phone:true, lowMemory:true};
  const context = vm.createContext({
    current:{loadRequest:request,separateNative:true},
    epoch:0,workerMode:null,worker:null,parkedChecker:null,hasReport:false,
    releaseWorker(){
      if(context.workerMode)actions.push('release '+context.workerMode);
      context.worker=null;
      context.workerMode=null;
    },
    async askWorker(message,mode,transfer){
      if(context.workerMode)assert.equal(context.workerMode,mode);
      actions.push(mode+' '+message.action);
      context.workerMode=mode;
      context.worker={};
      if(mode==='prepare'){
        assert.equal(message.prepareNative,true);
        return {bytes,name:'orgerset.mm',index:[['id','$p','identity']],source_paths:['orgerset.mm']};
      }
      if(message.action==='load_native'){
        assert.equal(transfer[0],bytes.buffer);
        assert.equal(message.bytes,bytes);
        assert.equal(message.lowMemory,true);
        return {native_html:'<h1>Table of Contents</h1>',assertion_labels:['id']};
      }
      if(message.action==='load') assert.equal(message.auditOnly,true);
      return {ok:true};
    },
  });
  vm.runInContext(src.slice(src.indexOf('async function startNative'),src.indexOf('async function run(')),context);
  const opened = await context.ask(request);
  assert.match(opened.native_html,/Table of Contents/);
  await context.ask({action:'statement',label:'id'});
  await context.ask({action:'published_audit'});
  assert.deepEqual(actions,[
    'prepare load','release prepare','native load_native','native statement',
    'release native','checker load','checker published_audit',
  ]);
});

test('prepared native inputs open directly in the native worker', async () => {
  const src = fs.readFileSync(path.join(__dirname, '../web/low-memory-browser-local.js'), 'utf8');
  const publication = {name:'orgerset.mm',native_input:{source:{},index:{}}};
  const calls = [];
  const context = vm.createContext({
    current:{separateNative:true},epoch:0,workerMode:null,hasReport:false,
    DecompressionStream: function () {},releaseWorker() {},
    async askWorker(message,mode){
      calls.push([message.action,mode]);
      assert.equal(message.publication,publication);
      return {native_html:'<h1>Contents</h1>'};
    },
  });
  vm.runInContext(src.slice(src.indexOf('async function startNative'),src.indexOf('async function run(')),context);
  assert.match((await context.ask({action:'load',publication})).native_html,/Contents/);
  assert.deepEqual(calls,[['load_native','native']]);
});
