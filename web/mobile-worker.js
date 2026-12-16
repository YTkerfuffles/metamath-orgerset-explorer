'use strict';
// Published browsing can start from one native list and the assertion labels.
// The Python checker, full report and original sources are not needed to browse.
importScripts('./publication-hash.js?v=1','./published-views.js?v=1');
let prepared;
let publication, labels, positions, descriptions, renderer;
let lastProgress = 0;
function progress(message, force=false) {
  if (force || Date.now()-lastProgress > 250) {
    postMessage({progress:message});
    lastProgress = Date.now();
  }
}

async function unpack(path) {
  const digest = /^databases\/([a-f0-9]{64})\.bin$/.exec(path)?.[1];
  if (!digest) throw new Error('Invalid native browser input.');
  for (let attempt=0; ; attempt++) {
    const controller = new AbortController();
    const timer = setTimeout(() => controller.abort(), 45000);
    try {
      const response = await fetch(path, {signal:controller.signal, cache:attempt ? 'reload' : 'default'});
      if (!response.ok) throw new Error('Download failed (HTTP '+response.status+').');
      const bytes = await response.arrayBuffer();
      if (await PublicationHash.sha256(bytes) !== digest) throw new Error('Published browser data changed.');
      return await new Response(new Response(bytes).body.pipeThrough(new DecompressionStream('gzip'))).arrayBuffer();
    } catch (error) {
      if (attempt) throw error;
      progress('Retrying the download…', true);
    } finally { clearTimeout(timer); }
  }
}

async function readText(path) {
  return new TextDecoder('utf-8', {fatal:true}).decode(await unpack(path));
}

async function requestNativeAsset(path) {
  const name = path.split('/').at(-1);
  if (!['mmset.html','mmhil.html','mmbiblio.html'].includes(name)) return null;
  const response = await fetch('./native-assets/'+name);
  if (!response.ok) throw new Error('Could not load bibliography '+name+'.');
  return {bytes:await response.arrayBuffer()};
}

async function nativePage(filename) {
  const {source, pages} = publication.native_input;
  if (pages?.[filename]) {
    progress('Opening '+filename+'…', true);
    return readText(pages[filename]);
  }
  if (!renderer) {
    if (!self.MetamathHTML) importScripts('./metamath-html.js?v=native-command-1');
    // Download into a single allocation, in bounded batches. Only failed
    // chunks need retrying, and no copy crosses the main thread.
    let bytes = new Uint8Array(source.size), offset = 0;
    for (let i=0; i<source.parts.length; i+=3) {
      progress('Loading '+publication.name+' for native proofs · '+Math.round(100*offset/source.size)+'%', true);
      const batch = await Promise.all(source.parts.slice(i, i+3).map(unpack));
      for (const part of batch) {
        bytes.set(new Uint8Array(part), offset);
        offset += part.byteLength;
      }
    }
    if (offset !== source.size) throw new Error('Incomplete rendering source.');
    const loading = MetamathHTML.create(bytes, publication.name);
    bytes = null;
    renderer = await loading;
  }
  return renderer.page(filename);
}

async function plan(request) {
  if (request.action === 'load') {
    publication = request.publication;
    prepared = null;
    descriptions = renderer = null;
    progress('Opening statement labels…', true);
    labels = JSON.parse(await readText(publication.native_input.labels));
    positions = new Map();
    labels.forEach(([label], index) => positions.set(label, index));
    return {native_page:'mmtheorems.html', assertion_labels:[...positions.keys()]};
  }
  if (['published_audit','audit','essential_trace','premise_counts'].includes(request.action)) {
    prepared ??= PublishedViews(publication, positions, readText);
    return prepared(request);
  }
  if (request.action === 'native_page') {
    if (!/^(?:mmtheorems\d*|mmdefinitions|mmascii)\.html$/.test(request.filename))
      throw new Error('Unknown Metamath index page');
    return {native_page:request.filename};
  }
  let position, search;
  if (request.action === 'statement') {
    position = positions.get(request.label);
    if (position === undefined) throw new Error('Unknown assertion: '+request.label);
  } else if (request.action === 'index') {
    const query = request.query?.trim();
    if (!query) return {native_page:'mmtheorems.html'};
    position = positions.get(query);
    if (position === undefined) {
      if (!descriptions) {
        progress('Opening the statement search index…', true);
        descriptions = JSON.parse(await readText(publication.native_input.descriptions));
      }
      const term = query.toLowerCase(), matches = [];
      labels.forEach(([label], i) => {
        if (label.toLowerCase().includes(term) || descriptions[i].includes(term)) matches.push(i);
      });
      if (!matches.length) return {html:'<p>No statements match this search.</p>'};
      const offset = Math.max(0, Math.min(request.offset||0, matches.length-1));
      position = matches[offset];
      search = {query, index:offset, count:matches.length, label:labels[position][0]};
    }
  } else throw new Error('Unknown native browser action.');
  const [label, kind] = labels[position];
  return {native_page:label+'.html', search, navigation:{label, kind, number:position+1,
    previous:labels[position-1]?.[0], next:labels[position+1]?.[0]}};
}

let chain = Promise.resolve();
self.onmessage = ({data:{id,request}}) => {
  chain = chain.then(async () => {
    try {
      const result = await plan(request);
      if (result.native_page) {
        result.native_html = await nativePage(result.native_page);
        result.fragment = request.fragment || '';
        result.html_renderer = 'Metamath C /ALT_HTML (WebAssembly)';
        result.published_native = true;
      }
      postMessage({id, ok:true, ...result});
    } catch (error) { postMessage({id, ok:false, error:String(error.message||error)}); }
  });
};
