const assert = require('node:assert/strict');
const {createHash} = require('node:crypto');
const fs = require('node:fs');
const path = require('node:path');
const test = require('node:test');
const vm = require('node:vm');
const {gzipSync} = require('node:zlib');

const script = file => fs.readFileSync(path.resolve(__dirname, '../web', file), 'utf8');

function mobileWorker(truncateFirst=false) {
  const paths = new Map(), downloads = [], scripts = [], replies = [];
  function packed(body) {
    const bytes = gzipSync(body);
    const name = 'databases/'+createHash('sha256').update(bytes).digest('hex')+'.bin';
    paths.set(name, bytes);
    return name;
  }
  const context = vm.createContext({
    self:{}, postMessage(message){if (message.id) replies.push(message);}, TextDecoder, Response, DecompressionStream,
    AbortController, setTimeout, clearTimeout,
    async fetch(name) {
      downloads.push(name);
      if (!paths.has(name)) return new Response(null,{status:404});
      if (truncateFirst && downloads.length===1) return new Response('truncated');
      return new Response(paths.get(name));
    },
    importScripts(...files) {
      scripts.push(...files);
      for (const file of files) vm.runInContext(script(file.split('?')[0]), context);
    }
  });
  vm.runInContext(script('mobile-worker.js'), context);
  async function send(request) {
    context.self.onmessage({data:{id:1,request}});
    await vm.runInContext('chain', context);
    return replies.shift();
  }
  return {context, paths, downloads, scripts, packed, send};
}

test('published native lists need only the labels and requested page, with integrity checks and retry', async () => {
  const {context, paths, downloads, packed} = mobileWorker(true);
  const names = packed(JSON.stringify([['ax','$a'],['theorem','$p']]));
  const text = packed('["an axiom","theorem about an axiom"]');
  const contents = packed('<html>Contents</html>');
  const list = packed('<html>Page 1</html>');
  const publication = {name:'example.mm',native_input:{
    labels:names,descriptions:text,pages:{'mmtheorems.html':contents,'mmtheorems1.html':list}
  }};
  const result = await context.plan({action:'load',publication});
  assert.deepEqual([...result.assertion_labels],['ax','theorem']);
  assert.equal(await context.nativePage(result.native_page),'<html>Contents</html>');
  assert.deepEqual(downloads,[names,names,contents]);
  assert.equal(await context.nativePage('mmtheorems1.html'),'<html>Page 1</html>');
  const theorem = await context.plan({action:'index',query:'theorem'});
  assert.equal(theorem.navigation.previous,'ax');
  assert.equal(theorem.navigation.number,2);
  assert.equal(theorem.navigation.kind,'$p');
  assert.equal(theorem.navigation.next,undefined);
  assert.ok(!downloads.includes(text));
  const match = await context.plan({action:'index',query:'AXIOM',offset:1});
  assert.equal(match.search.count,2);
  assert.equal(match.navigation.label,'theorem');
  assert.equal((await context.plan({action:'index',query:'missing'})).html,'<p>No statements match this search.</p>');
  assert.equal(downloads.filter(n=>n===text).length,1);
  paths.set(list,Buffer.from('mismatched copy'));
  await assert.rejects(context.nativePage('mmtheorems1.html'),/changed/);
});

test('published statements use source order across variable block boundaries without loading Wasm', async () => {
  const {packed, send, downloads, scripts} = mobileWorker();
  const names = ['z','ax','pascalbrlem36','before','after'];
  const labels = packed(JSON.stringify(names.map(label=>[label,'$p'])));
  const pages = names.map(label=>'<html>\n'+label+' ∈ A</html>\n');
  const blocks = [packed(pages.slice(0,2).join('\0')),packed(pages[2]),packed(pages.slice(3).join('\0'))];
  const bundle = 'version1';
  const statements = packed(JSON.stringify({bundle,labels,groups:[[2,blocks[0]],[3,blocks[1]],[5,blocks[2]]]}));
  const contents = packed('Contents'), symbols = packed('Symbols');
  const publication = {bundle,native_input:{
    labels,statements,pages:{'mmtheorems.html':contents,'mmascii.html':symbols}
  }};
  assert.equal((await send({action:'load',publication})).native_html,'Contents');
  assert.equal((await send({action:'native_page',filename:'mmascii.html'})).native_html,'Symbols');
  assert.deepEqual(downloads,[labels,contents,symbols]);
  for (const i of [2,1,0,4,3]) {
    const result = await send(i===2 ? {action:'index',query:names[i]} : {action:'statement',label:names[i]});
    assert.equal(result.navigation.number,i+1);
    assert.equal(result.native_html,pages[i]);
    assert.equal(result.published_native,true);
  }
  assert.deepEqual(downloads,[labels,contents,symbols,statements,blocks[1],blocks[0],blocks[2]]);
  assert.ok(!scripts.some(name=>name.includes('metamath-html')));
});

test('stale, malformed and missing published statements fail without a native fallback', async () => {
  const {packed, send, paths, downloads, scripts} = mobileWorker();
  const labels = packed('[["z","$a"],["a","$p"]]');
  const contents = packed('Contents'), block = packed('first\0second');
  const index = {bundle:'version1',labels,groups:[[2,block]]};
  async function open(changes={}) {
    const statements = packed(JSON.stringify({...index,...changes}));
    const publication = {bundle:index.bundle,native_input:{labels,statements,pages:{'mmtheorems.html':contents}}};
    assert.equal((await send({action:'load',publication})).ok,true);
    return send({action:'statement',label:'a'});
  }
  assert.equal((await open()).native_html,'second');
  assert.match((await open({bundle:'version2'})).error,/another database/);
  assert.match((await open({labels:'older'})).error,/another database/);
  assert.match((await open({groups:[[1,block]]})).error,/index/);
  assert.match((await open({groups:[[2,block],[2,block]]})).error,/index/);
  assert.match((await open({groups:[[2,packed('short')]]})).error,/block/);
  assert.match((await open({groups:[[2,packed('first\0second\0')]]})).error,/block/);
  const bytes = paths.get(block);
  paths.delete(block);
  assert.match((await open()).error,/HTTP 404/);
  assert.deepEqual(downloads.slice(-2),[block,block]);
  assert.ok(!scripts.some(name=>name.includes('metamath-html')));
  paths.set(block,bytes);
  assert.equal((await send({action:'statement',label:'a'})).native_html,'second');
});

test('exports without a statement index can still render from the packaged source', async () => {
  const {context, packed, send} = mobileWorker();
  context.MetamathHTML = context.self.MetamathHTML = {
    async create(bytes) {
      assert.equal(new TextDecoder().decode(bytes),'database');
      return {page:name=>'Rendered '+name};
    }
  };
  const publication = {native_input:{labels:packed('[["example","$p"]]'),
    source:{size:8,parts:[packed('data'),packed('base')]}}};
  assert.equal((await send({action:'load',publication})).native_html,'Rendered mmtheorems.html');
  assert.equal((await send({action:'statement',label:'example'})).native_html,'Rendered example.html');
});

test('only the first Orgerset load shows automatic progress, including after a private import', async () => {
  const source = script('browser-local.js'), id = 'default:orgerset.mm';
  const item = {name:'orgerset.mm',native_input:{statements:'index'},audit:{views:'views'}};
  const controls = {open:false}, auditProgress = {hidden:true};
  const status = {hidden:true,classList:{toggle(_,flag){this.error=flag;},contains(){return this.error;}}};
  const nodes = {status,'explorer-controls':controls};
  const visible = () => [!status.hidden,!auditProgress.hidden];
  const samples = [];
  const context = vm.createContext({
    defaults:new Map([[id,item]]),imports:new Map([['private:1',{}]]),lastDatabase:'private:1',
    DecompressionStream,epoch:0,preparedNotice:{},current:null,auditProgress,
    $:name=>nodes[name]||{replaceChildren(){}},discardWorker(){context.epoch++;},setBusy(){},async refreshDefaults(){},
    async run(request){
      auditProgress.textContent='Browser loading';
      context.status('Loading');
      samples.push([request.publication, ...visible()]);
      return {};
    },
    async openAudit(){samples.push(['audit', ...visible()]);}
  });
  vm.runInContext(source.slice(source.indexOf('let auditTiming'),source.indexOf('const preparedNotice'))+
    source.slice(source.indexOf('function updateStatusVisibility'),source.indexOf('function setBusy'))+
    source.slice(source.indexOf('async function selectDatabase'),source.indexOf('async function chooseFiles')),context);
  await context.selectDatabase(id);
  assert.deepEqual(visible(),[false,false]);
  controls.open=true;
  await context.selectDatabase(id);
  controls.open=false;
  assert.deepEqual(samples,[[item,true,true],['audit',true,true],[item,false,false],['audit',false,false]]);
  context.status('Opening proof');
  assert.deepEqual(visible(),[false,false]);
  controls.open=true;context.updateStatusVisibility();
  assert.deepEqual(visible(),[true,false]);
  controls.open=false;context.updateStatusVisibility();
  assert.deepEqual(visible(),[false,false]);
  context.status('Download failed',true);
  assert.deepEqual(visible(),[true,false]);
  context.status('Recovered');
  assert.deepEqual(visible(),[false,false]);
});

test('startup opens Orgerset with controls folded, honors links and exposes the local picker', async () => {
  const html = script('index.html'), source = script('browser-local.js');
  assert.match(html,/<details id="explorer-controls">/);
  assert.match(html,/<button id="toggle-controls"[^>]*aria-expanded="false"[^>]*>Show controls/);
  for (const mode of ['label','number']) {
    const toggle = html.indexOf('id="jump-'+mode+'-toggle"');
    assert.ok(toggle>=0 && toggle<html.indexOf('id="explorer-controls"'));
  }
  async function launch(search, names=['orgerset.mm','example.mm']) {
    const nodes = {'explorer-controls':{open:false},database:{},status:{classList:{contains:()=>false}}};
    const selected = [];
    const context = {
      epoch:0,current:null,URLSearchParams,location:{search},manifestProblem:'',
      defaults:new Map(names.map(name=>['default:'+name,{}])),
      $:id=>nodes[id],async refreshDefaults(){},async selectDatabase(id){selected.push(id);},
      status(message,error){if (error) assert.fail(message);}
    };
    await vm.runInNewContext(source.slice(source.lastIndexOf('(async()=>{')),context);
    return [nodes['explorer-controls'].open, ...selected];
  }
  assert.deepEqual(await launch(''),[false,'default:orgerset.mm']);
  assert.deepEqual(await launch('?db=example.mm'),[false,'default:example.mm']);
  assert.deepEqual(await launch('',['example.mm']),[true]);
});

test('large native tables split on whole steps and links without losing any of the original markup', () => {
  const context = vm.createContext({window:{},location:{href:'http://localhost'},URL});
  vm.runInContext(script('native-view.js'),context);
  const formula = 'x'.repeat(4096);
  const rows = Array.from({length:170},(_,i)=>
    '<TR ALIGN=LEFT><TD>'+(i+1)+'</TD><TD>'+formula+'</TD></TR>\n').join('');
  const links = Array.from({length:12000},(_,i)=>
    '<A HREF="r'+i+'.html">r'+i+'</A>&nbsp;<SPAN>'+i+'</SPAN> ').join('');
  const page = '<TABLE SUMMARY="Proof of theorem">'+rows+'</TABLE>'+
    '<TR><TD><FONT><B>This theorem is used by:</B>'+links+'</FONT></TD></TR>';
  const sections = context.nativeSections(page);
  assert.equal(sections.length,2);
  for (const [section, markup, count] of [[sections[0],rows,170],[sections[1],links,12000]]) {
    assert.ok(section.ranges.length>1);
    assert.equal(section.ranges[0].first,1);
    assert.equal(section.ranges.at(-1).last,count);
    assert.equal(section.ranges.map(r=>page.slice(r.start,r.end)).join(''),markup);
    section.ranges.forEach((range,i) => {
      if (i) assert.equal(section.ranges[i-1].last+1,range.first);
      assert.ok(page.startsWith(section.title==='Steps'?'<TR':'<A',range.start));
    });
  }
});
