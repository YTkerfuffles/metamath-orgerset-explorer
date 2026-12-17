'use strict';
// The main manifest authenticates a small index. Each entry in turn names
// a gzip block by the SHA-256 of the exact compressed bytes.
globalThis.PublishedViews = function(publication, positions, readText) {
  const audit = publication.audit;
  let index, summary, axioms, helpers;
  const escape = text => text.replaceAll('&','&amp;').replaceAll('<','&lt;')
    .replaceAll('>','&gt;').replaceAll('"','&quot;').replaceAll("'",'&#x27;');

  async function open() {
    if (index) return;
    const data = JSON.parse(await readText(audit.views));
    if (data.report !== audit.sha256 || data.bundle !== publication.bundle ||
        data.labels !== publication.native_input.labels ||
        JSON.stringify(data.checker) !== JSON.stringify(audit.compatibility))
      throw new Error('The prepared views belong to another database or checker. Reload the database.');
    index = data;
  }

  async function certificate(label) {
    if (label && !Object.hasOwn(index.certificates, label))
      throw new Error('Definition not found: '+label);
    summary ??= await readText(index.summary);
    if (!label) return summary;
    const detail = await readText(index.certificates[label]);
    return summary.replace('name="definition" value=""', ()=>'name="definition" value="'+escape(label)+'"')
      .replace('</form>', ()=>'</form>'+detail);
  }

  function linkedDetails(title, labels) {
    if (!labels.length) return '';
    return '<details><summary>'+title+' ('+labels.length+')</summary>'+
      labels.map(escape).map(h=>'<a data-statement="'+h+'" href="'+h+'.html">'+h+'</a>').join(', ')+'</details>';
  }

  async function premises(label) {
    const position = positions.get(label);
    const number = Math.floor(position/index.group_size);
    const error = 'Choose a proved logical theorem label.';
    if (!index.groups[number]) throw new Error(error);
    const group = JSON.parse(await readText(index.groups[number]));
    if (group.number !== number || !Object.hasOwn(group.rows, label)) throw new Error(error);
    axioms ??= JSON.parse(await readText(index.axioms));
    const row = group.rows[label], masks = row.slice(0,4).concat(row.slice(5)).map(value=>atob(value));
    const has = (which,i) => masks[which].charCodeAt(i>>3) & (1<<(i&7));
    let html = '<h1>Essential premises for '+escape(label)+'</h1>'+
      '<p>Syntax declarations are omitted. The list includes audit exceptions and the logical premises of the conservativity proofs.</p>';
    if (group.omitted) {
      const omitted = atob(group.omitted[label]);
      const links = [];
      axioms.forEach((s,i)=>{
        if ((omitted.charCodeAt(i>>3) & (1<<(i&7))) || (has(4,i) && !has(2,i) && !has(3,i))) {
          links.push('<a href="definition-audit.html?definition='+encodeURIComponent(s.label)+
            '#certificate">'+escape(s.label)+'</a>');
        }
      });
      if (links.length) html += '<details class="replacement-certificates"><summary>Certificates for eliminated definitions ('+
        links.length+')</summary><p>Open a certificate to see the proof used for that replacement. '+
        'The supporting theorem links below show the original database statements.</p>'+links.join(', ')+'</details>';
    }
    if (row[6]) {
      helpers ??= JSON.parse(await readText(index.helpers));
      const rules = helpers.filter((_,i)=>has(5,i)).sort((a,b)=>positions.get(a)-positions.get(b));
      html += linkedDetails('Supporting theorems used in conservativity proofs',rules);
    }
    const eliminated = [];
    html += '<table><thead><tr><th>Number</th><th>Premise</th><th>Statement</th><th>Reason</th></tr></thead><tbody>';
    axioms.forEach((s,i)=>{
      if (!has(2,i) && !has(3,i)) {
        if (has(4,i)) eliminated.push(s.label);
        return;
      }
      const reasons = [];
      if (has(0,i)) reasons.push(s.definition ? 'Uncertified audit exception used in the proof' : 'Axiom used in the proof');
      if (has(4,i)) reasons.push('Used in a conservativity proof');
      if (has(1,i)) reasons.push('Definition needed by the statement or its definitions');
      else if (has(3,i)&&!has(4,i)) reasons.push('Definition needed by a retained premise');
      const name = escape(s.label);
      html += '<tr><td>'+s.number+'</td><td><a href="'+name+'.html" data-statement="'+name+'">'+name+'</a></td><td>';
      for (const h of s.essential_hypotheses) html += '<div>Hypothesis: <code>'+escape(h)+'</code></div>';
      if (s.disjoint.length) html += '<div>Distinct variables: <code>'+escape(s.disjoint.map(p=>p.join(' ')).join(', '))+'</code></div>';
      html += '<code>'+escape(s.expression)+'</code></td><td>'+reasons.join('; ')+'</td></tr>';
    });
    html += '</tbody></table><p>'+row[4]+' auxiliary definitions omitted from the original proof.</p>';
    html += linkedDetails('Auxiliary definitions eliminated from conservativity proofs',eliminated);
    return {html, essential_trace:{theorem:label}};
  }

  return async request => {
    await open();
    switch (request.action) {
      case 'audit_proof': {
        const i=request.proof;
        if(!Number.isSafeInteger(i) || i<0 || !index.proofs?.[i])
          throw new Error('This theorem proof is unavailable. Reload the database.');
        const html=await readText(index.proofs[i]);
        if(!html.includes('data-proof-label="'+escape(request.label)+'"'))
          throw new Error('The proof does not match the theorem. Reload the database.');
        return {html};
      }
      case 'published_audit':
      case 'audit':
        return request.preload ? {verified:true} : {verified:true, html:await certificate(request.definition)};
      case 'essential_trace': return premises(request.label);
      case 'premise_counts': return {html:await readText(index.counts)};
      default: throw new Error('Unknown prepared audit request.');
    }
  };
};
