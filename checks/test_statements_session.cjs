const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const test = require('node:test');
const vm = require('node:vm');

const source = fs.readFileSync(path.join(__dirname, '../web/browser-local.js'), 'utf8');
const section = (start, end) => source.slice(source.indexOf(start), source.indexOf(end));

test('Statements reuses the generated list during and after an audit', async () => {
  const index = {native_html: '<h1>Statements in first.mm</h1>'};
  const actions = [];
  const rendered = [];
  const progress = [];
  const elements = new Map();
  let finish;
  let finishFetch;
  let ticket = 0;
  const context = vm.createContext({
    current: {main: 'first.mm'}, epoch: 0, active: false, needsReload: false,
    premisesVisible: false, premisesSnapshot: null, hasReport: false, publicFetch: null,
    preparedNotice: {}, premisesBack: {}, reloadButton: {},
    window: {scrollX: 0, scrollY: 0},
    URL, AbortController, TextDecoder,
    location: new URL('https://example.com/'),
    fetch: () => new Promise(resolve => { finishFetch = resolve; }),
    publicationBytes: async () => new TextEncoder().encode('{}'),
    PublicationHash: {sha256: async () => 'test-published-audit'},
    $: id => {
      if (!elements.has(id)) elements.set(id, {querySelector: () => ({})});
      return elements.get(id);
    },
    ask: request => {
      actions.push(request.action);
      if (request.action === 'audit') return new Promise(resolve => { finish = resolve; });
      if (request.action === 'published_audit') return Promise.resolve({html: '<h1>Published audit</h1>'});
      if (request.action === 'premise_counts') return Promise.resolve({html: '<h1>Theorem premise counts</h1>'});
      assert.equal(request.action, 'load');
      return Promise.resolve(request.page);
    },
    beginAudit: () => {}, finishAudit: message => progress.push(message),
    rememberPremises: () => {}, status: () => {},
    displayResult: async result => rendered.push(result),
    viewHistory: {begin: () => ++ticket, valid: value => value === ticket, record: () => {}},
  });
  vm.runInContext(section('function setBusy', 'function discardWorker') +
    section('async function run', 'function addOption') +
    section('async function showStatements', "$('contents').addEventListener") +
    section('async function openAudit', "$('audit').addEventListener"), context);

  await context.run({action: 'load', page: index});
  assert.equal(elements.get('premise-counts').disabled, true);
  const audit = context.run({action: 'audit'});
  assert.equal(elements.get('contents').disabled, false);
  await context.showStatements();
  finish({html: '<h1>Audit</h1>', verified: true});
  await audit;
  assert.equal(context.hasReport, true);
  assert.equal(elements.get('premise-counts').disabled, false);
  assert.ok(progress.includes('Audit complete'));
  assert.deepEqual(rendered, [index, index]);
  assert.deepEqual(actions, ['load', 'audit']);

  // Stop discards the worker, while the selected database stays in the tab.
  context.needsReload = true;
  await context.showStatements();
  assert.equal(rendered.at(-1), index);
  assert.deepEqual(actions, ['load', 'audit']);

  context.current = {main: 'second.mm'};
  const secondIndex = {native_html: '<h1>Statements in second.mm</h1>'};
  await context.run({action: 'load', page: secondIndex});
  await context.showStatements();
  assert.deepEqual(rendered.slice(-2), [secondIndex, secondIndex]);
  assert.deepEqual(actions, ['load', 'audit', 'load']);

  context.hasReport = false;
  context.current.publicAudit = {url: '/second-audit.json', sha256: 'test-published-audit'};
  const publishedAudit = context.openAudit();
  await context.showStatements();
  finishFetch({ok: true});
  await publishedAudit;
  assert.equal(context.current.preparedReady, true);
  assert.equal(rendered.at(-1), secondIndex);
  assert.deepEqual(actions, ['load', 'audit', 'load', 'published_audit']);
  assert.equal(elements.get('premise-counts').disabled, false);
  await context.run({action: 'premise_counts'});
  assert.equal(actions.at(-1), 'premise_counts');
  assert.equal(rendered.at(-1).html, '<h1>Theorem premise counts</h1>');
});
