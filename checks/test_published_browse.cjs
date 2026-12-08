const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const test = require('node:test');
const vm = require('node:vm');
const {gzipSync} = require('node:zlib');

test('published browsing opens contents and fetches only the requested proof or list', async () => {
  const index = [['ax-mp', '$a', 'Modus ponens'], ['id', '$p', 'Identity law'],
    ['id-alt', '$p', 'Alternate identity law']];
  const files = {
    'index.json': JSON.stringify(index),
    'mmtheorems.html': '<h1>Contents</h1>',
    'mmtheorems1.html': '<h1>Theorem list</h1>',
    '2.html': '<h1>Proof of id</h1>',
    '3.html': '<h1>Proof of id-alt</h1>',
  };
  const requests = [];
  const signal = new AbortController().signal;
  const context = vm.createContext({
    Response, DecompressionStream,
    fetch: async (url, options) => {
      assert.equal(options.signal, signal);
      const filename = url.match(/^browse\/revision\/(.+)\.gz$/)?.[1];
      assert.ok(Object.hasOwn(files, filename), url);
      requests.push(filename);
      return new Response(gzipSync(files[filename]));
    },
  });
  const script = fs.readFileSync(path.join(__dirname, '../web/published-browse.js'), 'utf8');
  const browser = vm.runInContext(script + '\nPublishedBrowse', context);
  const session = await browser.load('browse/revision/', signal);
  assert.equal(session.initial.native_html, files['mmtheorems.html']);
  assert.deepEqual(Array.from(session.initial.assertion_labels), index.map(([label]) => label));
  assert.deepEqual(requests, ['index.json', 'mmtheorems.html']);
  const proof = await session.page({action: 'statement', label: 'id', fragment: 'proof'}, signal);
  assert.equal(proof.native_html, files['2.html']);
  assert.equal(proof.navigation.previous, 'ax-mp');
  assert.equal(proof.navigation.next, 'id-alt');
  assert.equal(proof.navigation.number, 2);
  assert.equal(proof.fragment, 'proof');
  const match = await session.page({action: 'index', query: 'IDENTITY', offset: 1}, signal);
  assert.equal(match.search.count, 2);
  assert.equal(match.navigation.label, 'id-alt');
  assert.equal(match.navigation.next, undefined);
  assert.match((await session.page({action: 'index', query: 'missing'}, signal)).html, /No statements match/);
  await session.page({action: 'native_page', filename: 'mmtheorems1.html'}, signal);
  await session.page({action: 'index'}, signal);
  assert.deepEqual(requests, ['index.json', 'mmtheorems.html', '2.html', '3.html', 'mmtheorems1.html']);
});
