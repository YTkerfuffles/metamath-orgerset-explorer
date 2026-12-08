// Run the browser's Metamath renderer at publication time.
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const {gzipSync} = require('node:zlib');

const web = path.join(__dirname, '../web');
const vendor = path.join(web, 'vendor/metamath');
const createMetamath = require(path.join(vendor, 'metamath-browser.js'));
const self = {createMetamath};
vm.runInNewContext(fs.readFileSync(path.join(web, 'metamath-html.js'), 'utf8'), {
  self, Uint8Array, TextDecoder,
  createMetamath: options => createMetamath({
    ...options, locateFile: name => path.join(vendor, name),
  }),
  progress: (message, stage) => {if (stage) console.log(message);},
  requestNativeAsset: async name => {
    const file = path.join(web, 'native-assets', path.basename(name));
    if (fs.existsSync(file)) return {bytes: fs.readFileSync(file)};
    return null;
  },
});

async function main() {
  const [source, index, output] = process.argv.slice(2);
  const assertions = JSON.parse(fs.readFileSync(index, 'utf8'));
  const numbers = new Map(assertions.map(([label], i) => [label + '.html', i + 1]));
  const renderer = await self.MetamathHTML.create(fs.readFileSync(source), 'render-source.mm');
  const FS = renderer.module.FS;
  const close = FS.close;
  const written = new Set();
  FS.close = function (stream) {
    const name = stream.path.split('/').at(-1);
    const number = numbers.get(name);
    const filename = number === undefined ? name : number + '.html';
    const publish = FS.isFile(stream.node.mode) && (stream.flags & 3) !== 0 &&
      (number !== undefined || /^(?:mmtheorems\d*|mmdefinitions|mmascii)\.html$/.test(name));
    close.call(this, stream);
    if (!publish) return;
    const html = FS.readFile(stream.path);
    if (!/<\/html>\s*$/i.test(Buffer.from(html.subarray(-120)).toString('ascii'))) {
      throw new Error('Metamath returned an incomplete page: ' + name);
    }
    fs.writeFileSync(path.join(output, filename + '.gz'), gzipSync(html, {level: 6}));
    written.add(filename);
    if (written.size % 5000 === 0) console.log('Exported ' + written.size + ' Metamath pages so far.');
    // The generator closes each page after finishing it. Release the virtual
    // file so the complete library never accumulates in WebAssembly memory.
    FS.unlink(stream.path);
  };
  await renderer.command('write theorem_list /alt_html /no_versioning');
  await renderer.command('show statement * /alt_html /no_versioning');
  for (const filename of ['mmtheorems.html', 'mmdefinitions.html', 'mmascii.html',
    ...Array.from(numbers.values(), number => number + '.html')]) {
    if (!written.has(filename)) throw new Error('Metamath did not generate ' + filename);
  }
  console.log('Exported ' + written.size + ' Metamath pages.');
}

main().catch(error => {console.error(error);process.exitCode = 1;});
