'use strict';
// Run the site's own native renderer against the prepared rendering copy.
// Only the lists are generated here. Proofs still use the browser on demand.
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const web = path.resolve(__dirname, '../web');
const vendor = path.join(web, 'vendor/metamath');
const createMetamath = require(path.join(vendor, 'metamath-browser.js'));
const self = {createMetamath};
vm.runInNewContext(fs.readFileSync(path.join(web, 'metamath-html.js'), 'utf8'), {
  self, TextDecoder, Uint8Array,
  createMetamath: options => createMetamath({
    ...options, locateFile: name => path.join(vendor, name),
  }),
  requestNativeAsset: async name => {
    const asset = path.join(web, 'native-assets', path.basename(name));
    return fs.existsSync(asset) ? {bytes: fs.readFileSync(asset)} : null;
  },
  progress(message, force) { if (force) console.log(message); },
});
async function publish(source, name, output) {
  const mm = await self.MetamathHTML.create(fs.readFileSync(source), name, {allLists: true});
  await mm.page('mmtheorems.html');
  const fsMM = mm.module.FS;
  for (const filename of fsMM.readdir('/work')) {
    if (!/^mmtheorems\d*\.html$/.test(filename)) continue;
    const html = fsMM.readFile('/work/' + filename, {encoding:'utf8'});
    if (!/<\/html>\s*$/i.test(html)) throw new Error('Incomplete list: ' + filename);
    fs.writeFileSync(path.join(output, filename), html);
  }
}
publish(...process.argv.slice(2)).catch(error => { console.error(error); process.exitCode = 1; });
