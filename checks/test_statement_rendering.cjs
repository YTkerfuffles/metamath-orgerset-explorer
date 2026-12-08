const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const test = require('node:test');
const vm = require('node:vm');

const web = path.join(__dirname, '../web');
const vendor = path.join(web, 'vendor/metamath');
const createMetamath = require(path.join(vendor, 'metamath-browser.js'));
const self = {createMetamath, location: {href: 'https://example.test/browser-worker.js'}};
vm.runInNewContext(fs.readFileSync(path.join(web, 'metamath-html.js'), 'utf8'), {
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
th-one $p |- x $= ( ax-used ax-unused ) A $.
th-two $p |- x $= ax-used $.
th-three $p |- x $= th-one $.
$( $t
althtmldef "wff" as "wff ";
althtmldef "|-" as "|- ";
althtmldef "x" as "x ";
$)
`);
  for (const buildProofUsageIndex of [true, false]) {
    const renderer = await self.MetamathHTML.create(source, 'references.mm', {buildProofUsageIndex});
    assert.equal(renderer.recentLines.some(line => line.includes('Indexing direct proof references')), buildProofUsageIndex);
    assert.equal(renderer.module.FS.analyzePath('/work/references.mm').exists, false);
    const usage = async label => {
      const html = await renderer.page(label + '.html');
      const row = html.match(/is used by:<\/B>(.*?)<\/TR>/s);
      assert.ok(row, label + ' used-by row');
      return [...row[1].matchAll(/<A HREF="([^"]+)\.html">/g)].map(match => match[1]);
    };
    assert.deepEqual(await usage('ax-used'), ['th-one', 'th-two']);
    assert.deepEqual(await usage('ax-unused'), []);
    assert.deepEqual(await usage('th-one'), ['th-three']);
    assert.deepEqual(await usage('th-three'), []);
  }
});

test('startup reads staged sources before the first prompt and still loads missing includes', async () => {
  const isolated = {createMetamath, location: self.location};
  const opened = [];
  const messages = [];
  vm.runInNewContext(fs.readFileSync(path.join(web, 'metamath-html.js'), 'utf8'), {
    self: isolated, URL, TextDecoder, Uint8Array,
    progress: message => messages.push(message),
    requestNativeAsset: async name => {
      opened.push(name);
      return name === 'included.mm' ? {bytes: Buffer.from('$c x $.\n')} : null;
    },
    createMetamath: options => createMetamath({
      ...options, locateFile: name => path.join(vendor, name),
      mmReadLine: () => {
        assert.ok(messages.some(message => message.includes('Reading source file "references.mm"')));
        return options.mmReadLine();
      },
    }),
  });
  await isolated.MetamathHTML.create(Buffer.from('$[ included.mm $]\nax $a x $.\n'), 'references.mm');
  assert.deepEqual(opened, ['included.mm']);
});

test('a clean Metamath exit without reaching a prompt rejects the pending load', async () => {
  const isolated = {createMetamath, location: self.location};
  vm.runInNewContext(fs.readFileSync(path.join(web, 'metamath-html.js'), 'utf8'), {
    self: isolated, URL, TextDecoder, Uint8Array,
    progress() {},
    requestNativeAsset: async () => null,
    createMetamath: options => createMetamath({
      ...options, locateFile: name => path.join(vendor, name),
      mmReadLine: async () => null,
    }),
  });
  await assert.rejects(
    isolated.MetamathHTML.create(Buffer.from('$c x $.\n'), 'references.mm'),
    /Metamath exited: 0/,
  );
});
