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

test('statement pages list actual direct proof uses in source order', async () => {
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
  const renderer = await self.MetamathHTML.create(source, 'references.mm');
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
});
