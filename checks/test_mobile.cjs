const assert = require('node:assert/strict');
const {createHash} = require('node:crypto');
const fs = require('node:fs');
const path = require('node:path');
const test = require('node:test');
const vm = require('node:vm');
const {gzipSync} = require('node:zlib');

const script = file => fs.readFileSync(path.resolve(__dirname, '../web', file), 'utf8');

test('published native lists need only the labels and requested page, with integrity checks and retry', async () => {
  const paths = new Map(), downloads = [];
  function packed(body) {
    const bytes = gzipSync(body);
    const name = 'databases/'+createHash('sha256').update(bytes).digest('hex')+'.bin';
    paths.set(name, bytes);
    return name;
  }
  const names = packed(JSON.stringify([['ax','$a'],['theorem','$p']]));
  const text = packed('["an axiom","theorem about an axiom"]');
  const contents = packed('<html>Contents</html>');
  const list = packed('<html>Page 1</html>');
  const publication = {name:'example.mm',native_input:{
    labels:names,descriptions:text,pages:{'mmtheorems.html':contents,'mmtheorems1.html':list}
  }};
  const context = vm.createContext({
    self:{}, postMessage(){}, TextDecoder, Response, DecompressionStream,
    AbortController, setTimeout, clearTimeout,
    async fetch(name) {
      downloads.push(name);
      assert.ok(paths.has(name), name);
      if (downloads.length===1) return new Response('truncated');
      return new Response(paths.get(name));
    },
    importScripts(...files) {
      for (const file of files) vm.runInContext(script(file.split('?')[0]), context);
    }
  });
  vm.runInContext(script('mobile-worker.js'), context);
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
