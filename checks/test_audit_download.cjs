const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const {webcrypto} = require('node:crypto');

const read = name => fs.readFileSync(path.join(__dirname, '..', 'web', name), 'utf8');
const browser = read('browser-local.js');
const downloadHandler = browser.slice(browser.indexOf("$('download').addEventListener"),
  browser.indexOf("$('import-report').addEventListener"));
const report = JSON.stringify({certificate_verified: true, sources: {'test.mm': 'sample'}});

async function checkDownload(crypto, indexedDB, verified) {
  const files = [];
  const messages = [];
  let click, clicks = 0;
  const downloadLink = {hidden: true, click: () => clicks++};
  const context = vm.createContext({
    window: {}, self: {crypto, indexedDB}, crypto, indexedDB, Blob,
    $: () => ({addEventListener: (_event, handler) => { click = handler; }}),
    epoch: 1, current: {main: 'test.mm'}, downloadLink, downloadURL: null,
    status: message => messages.push(message),
    beginAudit() {}, finishAudit() {}, setBusy() {},
    ensureReport: async () => true,
    run: async () => ({verified, json: report}),
    URL: {createObjectURL: blob => { files.push(blob); return 'blob:report'; }},
  });
  vm.runInContext(read('audit-resume.js'), context);
  context.AuditResume = context.window.AuditResume;
  vm.runInContext(downloadHandler, context);
  await click();
  if (!verified) {
    assert.equal(files.length, 0);
    assert.match(messages.at(-1), /verification passed/);
    return;
  }
  assert.equal(files.length, 1);
  assert.equal(await files[0].text(), report);
  assert.equal(downloadLink.download, 'test.mm.definition-audit.json');
  assert.equal(downloadLink.hidden, false);
  assert.equal(clicks, 1);
  assert.match(messages.at(-1), /can be published/);
  await assert.rejects(context.AuditResume.open(files[0]), /plain report/);
}

(async () => {
  await checkDownload({}, undefined, true);
  await checkDownload(webcrypto, {open() { throw new Error('storage blocked'); }}, true);
  await checkDownload({}, undefined, false);
  console.log('HTTP and blocked storage download the verified report. Unsigned imports stay gated.');
})().catch(error => { console.error(error); process.exitCode = 1; });
