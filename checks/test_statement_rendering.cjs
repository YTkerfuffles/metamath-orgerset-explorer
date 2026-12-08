const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const test = require('node:test');
const vm = require('node:vm');

const web = path.join(__dirname, '../web');
const vendor = path.join(web, 'vendor/metamath-low-memory');
const createMetamath = require(path.join(vendor, 'metamath-browser.js'));
const self = {createMetamath, location: {href: 'https://example.test/browser-worker.js'}};
vm.runInNewContext(fs.readFileSync(path.join(web, 'low-memory-metamath-html.js'), 'utf8'), {
  self, URL, TextDecoder, Uint8Array,
  progress() {},
  requestNativeAsset: async () => null,
  createMetamath: options => createMetamath({
    ...options, locateFile: name => path.join(vendor, name),
  }),
});

test('native proof pages list direct uses in source order with and without the startup index', async () => {
  const source = Buffer.from(`$c wff |- x $.
wx $a wff x $.
ax-used $a |- x $.
ax-unused $a |- x $.
ax-used.extra $a |- x $.
th-one $p |- x $= ( ax-used ax-unused ) A $.
th-two $p |- x $= ax-used $.
th-three $p |- x $= th-one $.
th-extra $p |- x $= ( ax-used.extra ) A $.
$( $t
althtmldef "wff" as "wff ";
althtmldef "|-" as "|- ";
althtmldef "x" as "x ";
$)
`);
  for (const lowMemory of [false, true]) {
    const renderer = await self.MetamathHTML.create(source, 'references.mm', {lowMemory});
    assert.equal(renderer.recentLines.some(line => line.includes('Indexing direct proof references')), !lowMemory);
    assert.equal(renderer.module.FS.analyzePath('/work/references.mm').exists, false);
    const usage = async label => {
      const html = await renderer.page(label + '.html');
      const row = html.match(/is used by:<\/B>(.*?)<\/TR>/s);
      assert.ok(row, label + ' used-by row');
      return [...row[1].matchAll(/<A HREF="([^"]+)\.html">/g)].map(match => match[1]);
    };
    assert.deepEqual(await usage('ax-used'), ['th-one', 'th-two']);
    assert.deepEqual(await usage('ax-unused'), []);
    assert.deepEqual(await usage('ax-used.extra'), ['th-extra']);
    assert.deepEqual(await usage('th-one'), ['th-three']);
    assert.deepEqual(await usage('th-three'), []);
  }
});

test('on-demand theorem lists keep the native numbering and only the current numbered page', async () => {
  const rules = Array.from({length: 201}, (_, index) => `$( Assertion ${index + 1}. $)\nax-${index + 1} $a |- x $.`).join('\n');
  const source = Buffer.from(`$c wff |- x $.
${rules}
$( $t
althtmldef "wff" as "wff ";
althtmldef "|-" as "|- ";
althtmldef "x" as "x ";
$)
`);
  const batch = await self.MetamathHTML.create(source, 'list.mm');
  await batch.command('write theorem_list /alt_html /no_versioning');
  const explorer = await self.MetamathHTML.create(source, 'list.mm', {lowMemory: true});
  const files = () => explorer.module.FS.readdir('/work').filter(name => name.startsWith('mmtheorems')).sort();

  assert.equal(await explorer.page('mmtheorems3.html'), await batch.page('mmtheorems3.html'));
  assert.deepEqual(files(), ['mmtheorems3.html']);
  assert.equal(await explorer.page('mmtheorems.html'), await batch.page('mmtheorems.html'));
  assert.deepEqual(files(), ['mmtheorems.html', 'mmtheorems3.html']);
  assert.equal(await explorer.page('mmtheorems1.html'), await batch.page('mmtheorems1.html'));
  assert.deepEqual(files(), ['mmtheorems.html', 'mmtheorems1.html']);
  await assert.rejects(explorer.page('mmtheorems4.html'), /Theorem list page 4 is out of range/);
  assert.equal(await explorer.page('mmtheorems2.html'), await batch.page('mmtheorems2.html'));
  assert.deepEqual(files(), ['mmtheorems.html', 'mmtheorems2.html']);
});

test('direct READ loads missing includes without entering the interactive terminal', async () => {
  const isolated = {createMetamath, location: self.location};
  const opened = [];
  const messages = [];
  let terminalReads = 0;
  vm.runInNewContext(fs.readFileSync(path.join(web, 'low-memory-metamath-html.js'), 'utf8'), {
    self: isolated, URL, TextDecoder, Uint8Array,
    progress: message => messages.push(message),
    requestNativeAsset: async name => {
      opened.push(name);
      return name === 'included.mm' ? {bytes: Buffer.from('$c x $.\n')} : null;
    },
    createMetamath: options => createMetamath({
      ...options, locateFile: name => path.join(vendor, name),
      mmReadLine: () => { terminalReads++; return null; },
    }),
  });
  await isolated.MetamathHTML.create(Buffer.from('$[ included.mm $]\nax $a x $.\n'), 'references.mm');
  assert.deepEqual(opened, ['included.mm']);
  assert.ok(messages.some(message => message.includes('Reading source file "references.mm"')));
  assert.equal(terminalReads, 0);
});

test('low-memory proof commands use a staged bibliography without a terminal prompt', async () => {
  const isolated = {createMetamath, location: self.location};
  let proofStarted = false;
  let terminalReads = 0;
  vm.runInNewContext(fs.readFileSync(path.join(web, 'low-memory-metamath-html.js'), 'utf8'), {
    self: isolated, URL, TextDecoder, Uint8Array,
    progress() {},
    requestNativeAsset: async name => {
      assert.equal(proofStarted, false, 'Metamath should already have its bibliography');
      return name === 'mmset.html' ? {bytes: Buffer.from('<A NAME="Citation"></A>\n')} : null;
    },
    createMetamath: options => createMetamath({
      ...options, locateFile: name => path.join(vendor, name),
      mmReadLine: () => { terminalReads++; return null; },
    }),
  });
  const source = Buffer.from(`$c |- x $.
ax $a |- x $.
$( Example [Citation]. $)
th $p |- x $= ax $.
$( $t
htmlbibliography "mmset.html";
althtmldef "|-" as "|- ";
althtmldef "x" as "x ";
$)
`);
  const renderer = await isolated.MetamathHTML.create(source, 'citation.mm', {lowMemory: true});
  assert.equal(renderer.module.FS.analyzePath('/work/mmset.html').exists, true);
  proofStarted = true;
  const html = await renderer.page('th.html');
  assert.match(html, /HREF="mmset\.html#Citation"/i);
  assert.ok(renderer.recentLines.some(line => line.includes('Reading HTML bibliographic tags')));
  assert.equal(terminalReads, 0);
});

test('an exit from a direct native command still rejects the pending load', async () => {
  const isolated = {createMetamath, location: self.location};
  vm.runInNewContext(fs.readFileSync(path.join(web, 'low-memory-metamath-html.js'), 'utf8'), {
    self: isolated, URL, TextDecoder, Uint8Array,
    progress() {},
    requestNativeAsset: async () => null,
    createMetamath: async options => {
      const module = await createMetamath({...options, locateFile: name => path.join(vendor, name)});
      const ccall = module.ccall;
      module.ccall = (name, type, args, values, settings) => {
        if (name === 'mmBrowserCommand' && values[0].startsWith('read ')) throw {status: 0};
        return ccall(name, type, args, values, settings);
      };
      return module;
    },
  });
  await assert.rejects(
    isolated.MetamathHTML.create(Buffer.from('$c x $.\n'), 'references.mm'),
    /Metamath exited: 0/,
  );
});
