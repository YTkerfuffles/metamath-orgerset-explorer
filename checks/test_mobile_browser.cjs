// Optional end-to-end test. Install Playwright and its WebKit or Chromium browser.
// node checks/test_mobile_browser.cjs http://127.0.0.1:8766/ webkit
// node checks/test_mobile_browser.cjs http://127.0.0.1:8766/ chromium
// CHROME_PATH can point at a local Chrome executable.
// Append --private to exercise the separate Pyodide path for visitor files.
const test=require('node:test');
const assert=require('node:assert/strict');
const engine=process.argv[3]||'webkit';

test('published trace separates eliminated definitions, supporting theorems and retained premises',async()=>{
  const context={atob};
  require('node:vm').runInNewContext(require('node:fs').readFileSync(
    require('node:path').join(__dirname,'../web/published-views.js'),'utf8'),context);
  const bits=value=>Buffer.from([value]).toString('base64');
  const data={
    index:{labels:'labels',group_size:256,groups:{0:'group'},axioms:'axioms',helpers:'helpers'},
    helpers:['support'],
    axioms:['ax','df-needed','df-hidden','df-keep','df-other'].map((label,i)=>({
      label,number:i+1,definition:i!==0,essential_hypotheses:[],disjoint:[],expression:'|- ph'
    })),
    group:{number:0,omitted:{example:bits(4),plain:""},rows:{
      // All five occur in the certificate. Two are retained, one protected.
      example:[bits(1),bits(2),bits(9),bits(2),1,bits(31),bits(1)],
      plain:[bits(1),'',bits(1),'',0,bits(1),'']
    }}
  };
  const views=context.PublishedViews({audit:{views:'index'},native_input:{labels:'labels'}},
    new Map([['example',0],['plain',1],['support',2]]),async key=>JSON.stringify(data[key]));
  const trace=async label=>(await views({action:'essential_trace',label})).html;
  const html=await trace('example');
  const links=part=>[...part.matchAll(/data-statement="([^"]+)"/g)].map(m=>m[1]);
  assert.deepEqual(links(html.match(/<tbody>(.*?)<\/tbody>/s)[1]),['ax','df-needed','df-keep']);
  const groups=[...html.matchAll(/<details><summary>(.*?)<\/summary>(.*?)<\/details>/gs)];
  assert.deepEqual(groups.map(m=>[m[1],links(m[2])]),[
    ['Supporting theorems used in conservativity proofs (1)',['support']],
    ['Auxiliary definitions eliminated from conservativity proofs (2)',['df-hidden','df-other']]
  ]);
  assert.deepEqual([...html.matchAll(/href="definition-audit\.html\?definition=([^"#]+)#certificate"/g)]
    .map(m=>m[1]),['df-hidden','df-other']);
  assert.match(html,/1 auxiliary definitions omitted from the original proof\./);
  assert.doesNotMatch(await trace('plain'),/<details>/);
});

async function checkCountSorting(page){
  await page.locator('#premise-counts').tap();
  const table=page.locator('#premise-counts-table');
  const uses=table.locator('button[data-count-sort="uses"]');
  const source=table.locator('button[data-count-sort="source"]');
  const hide=page.getByRole('checkbox',{name:'Hide syntax declarations'});
  const syntax=table.locator('tbody tr[data-uses="-1"]').first();
  const rows=()=>table.evaluate(t=>Array.from(t.tBodies[0].rows,r=>{
    const [order,label,count,ranked,all,essential]=r.cells;
    return {source:Number(r.dataset.source),uses:Number(r.dataset.uses),
      order:order.textContent,label:label.textContent,count:count.textContent,
      ranked:ranked.textContent,descending:ranked.dataset.descending,ascending:ranked.dataset.ascending,
      all:all.textContent,essential:essential.textContent};
  }));
  await uses.waitFor();
  const original=await rows();
  assert.ok(original.length>1);
  assert.ok(original.every(({source,uses},i)=>Number.isInteger(source)&&Number.isInteger(uses)&&uses>=-1&&
    (!i||source>original[i-1].source)));
  const declarations=original.filter(row=>row.uses<0);
  for(const row of original){
    assert.equal(row.ranked,row.uses<0?'—':row.descending,row.label);
  }
  // Only the ranking column follows the direction of the uses sort. Both
  // rankings must end at the source-order total for logical theorems.
  function byUses(direction){
    const sign=direction==='descending'?-1:1;
    const ranked=original.filter(row=>row.uses>=0)
      .sort((a,b)=>sign*(a.uses-b.uses)||a.source-b.source)
      .map(row=>({...row,ranked:row[direction]}));
    let previous=0;
    for(const row of ranked){
      assert.match(row.ranked,/^(?:0|[1-9]\d{0,2}(?:,\d{3})*)$/,row.label);
      const value=Number(row.ranked.replaceAll(',',''));
      assert.ok(value>=previous,direction+' cumulative count decreased at '+row.label);
      previous=value;
    }
    assert.equal(ranked.at(-1).ranked,original.at(-1).essential);
    return ranked.concat(declarations);
  }
  const descending=byUses('descending'),ascending=byUses('ascending');
  assert.ok(ascending.some(row=>row.ascending!==row.descending));
  await uses.tap();
  assert.equal(await uses.locator('..').getAttribute('aria-sort'),'descending');
  assert.deepEqual(await rows(),descending);
  assert.ok(await syntax.isVisible());
  await hide.tap();
  assert.ok(await syntax.isHidden());
  await table.locator('tbody a[data-statement]').first().tap();
  await page.locator('#view nav[aria-label="Statement navigation"]').waitFor();
  await page.waitForFunction(()=>document.querySelector('#cancel').disabled);
  await page.goBack();
  await uses.waitFor();
  assert.equal(await uses.locator('..').getAttribute('aria-sort'),'descending');
  assert.deepEqual(await rows(),descending);
  assert.ok(await hide.isChecked());
  assert.ok(await syntax.isHidden());
  await hide.tap();
  assert.ok(await syntax.isVisible());
  await uses.tap();
  assert.equal(await uses.locator('..').getAttribute('aria-sort'),'ascending');
  assert.deepEqual(await rows(),ascending);
  await uses.tap();
  assert.deepEqual(await rows(),descending);
  await uses.tap();
  assert.deepEqual(await rows(),ascending);
  await source.tap();
  assert.equal(await source.locator('..').getAttribute('aria-sort'),'ascending');
  assert.equal(await uses.locator('..').getAttribute('aria-sort'),'none');
  assert.deepEqual(await rows(),original);
}

test('browse published Orgerset and audit in mobile '+engine,
  {skip:!process.argv[2]&&'Supply the base URL of the exported site.'},async()=>{
 const target=new URL(process.argv[2]);
 assert.ok(['webkit','chromium'].includes(engine),'Choose webkit or chromium.');
 const type=require('playwright')[engine];
 const started=Date.now(), log=(...tokens)=>console.log(Math.round((Date.now()-started)/100)/10+'s',...tokens);
 const browser=await type.launch({headless:true,executablePath:engine==='chromium'?process.env.CHROME_PATH:undefined});
 const page=await browser.newPage({isMobile:true,hasTouch:true,viewport:{width:390,height:844},deviceScaleFactor:2});
 try{
  let navigations=0,errors=[],requests=[];
  page.setDefaultTimeout(180000);
  page.on('request',request=>{if(request.isNavigationRequest()&&request.frame()===page.mainFrame())navigations++});
  page.context().on('request',r=>requests.push(r.url()));
  page.on('response',r=>{if(r.status()>=400&&!r.url().includes('favicon.ico'))errors.push([r.url(),r.status()]);});
  page.on('pageerror',error=>errors.push(error.message));
  page.on('console',msg=>{if(msg.type()==='error')log('browser console:',msg.text().slice(0,200))});
  // A phone must never need to instantiate the proof parser to browse.
  const blocked=/\.(?:wasm|whl|mm|json\.gz)(?:\?|$)|\/metamath-(?:html|browser)\.js/;
  await page.context().route(blocked,route=>route.abort());
  await page.addInitScript(()=>{
    window.loadNotices=[];
    new MutationObserver(()=>{
      const status=document.getElementById('status'), timer=document.getElementById('audit-progress');
      if(status && !status.hidden && !status.classList.contains('error') &&
          !document.getElementById('explorer-controls')?.open)window.loadNotices.push(status.textContent);
      if(timer && !timer.hidden)window.loadNotices.push(timer.textContent);
    }).observe(document,{subtree:true,childList:true,attributes:true,attributeFilter:['hidden']});
  });
  await page.goto(target.href);
  const native=page.frameLocator('#view iframe');
  const settled=async()=>{
   await page.waitForFunction(()=>document.querySelector('#cancel').disabled);
   assert.equal(await page.locator('#status').evaluate(n=>n.classList.contains('error')),false);
  };
  await page.waitForFunction(()=>!document.querySelector('#trace-premises').disabled||document.querySelector('#status.error'));
  await settled();
  await native.locator('a[data-native-href^="mmtheorems1.html"]').first().waitFor();
  assert.deepEqual(requests.filter(x=>/\.wasm|\.mm$|\.json\.gz|\.whl$/.test(new URL(x).pathname)),[]);
  assert.equal(await page.locator('#database').inputValue(),'default:orgerset.mm');
  assert.equal(await page.locator('#toggle-controls').getAttribute('aria-expanded'),'false');
  assert.equal(await page.locator('#toggle-controls').textContent(),'Show controls');
  assert.ok(await page.locator('#jump-label-toggle').isVisible()&&await page.locator('#jump-number-toggle').isVisible());
  assert.ok(await page.locator('#status').isHidden());
  assert.ok(await page.evaluate(()=>window.loadNotices.length>0),'No initial loading progress');
  await page.evaluate(()=>{window.loadNotices=[]});
  await page.locator('#toggle-controls').tap();
  await page.locator('#reload-database').tap();
  await page.waitForFunction(()=>!document.querySelector('#trace-premises').disabled);
  await settled();
  await page.locator('#toggle-controls').tap();
  assert.deepEqual(await page.evaluate(()=>window.loadNotices),[]);
  log('Initial progress only, including after Reload database');
  log('Contents, prepared audit and no large runtime requested',await page.locator('#status').textContent());
  await native.locator('a[data-native-href^="mmtheorems1.html"]').first().tap();
  await native.locator('a[data-native-href="syl.html"]').first().waitFor();
  log('Native theorem list 1');
  await native.locator('a[data-native-href="syl.html"]').first().tap();
  await page.locator('#view nav[aria-label="Statement navigation"]').getByText('syl · 18').waitFor();
  await native.locator('a[data-native-href="mmset.html#WhiteheadRussell"]').first().waitFor({state:'attached'});
  await settled();
  log('syl proof, native bibliography link');
  await page.getByRole('button',{name:'Next references'}).tap();
  await page.waitForFunction(()=>document.querySelector('#view select')?.selectedIndex===1);
  log('Next references');
  await page.locator('#jump-label-toggle').tap();
  await page.locator('#jump-label').fill('pascalbrlem36');
  await page.locator('#jump-label-form button').tap();
  await page.locator('#view select[aria-label="Steps to display"]').waitFor();
  const select=page.locator('#view select');
  const last=await select.locator('option').last().textContent();
  const [,first,final]=last.match(/^Steps (\d+)–\d+ of (\d+)$/);
  await select.selectOption({label:last});
  await native.locator('a[name="'+final+'"]').waitFor({state:'attached'});
  const earlier=await page.locator('#view iframe').evaluate((frame,lower)=>
    Array.from(frame.contentDocument.querySelectorAll('a[href^="#"]'),a=>a.getAttribute('href').slice(1))
      .find(s=>Number(s)>0&&Number(s)<Number(lower)),first);
  assert.ok(earlier,'Expected a reference into an earlier range');
  await native.locator('a[href="#'+earlier+'"]').first().tap();
  await native.locator('a[name="'+earlier+'"]').waitFor({state:'attached'});
  log('pascalbrlem36 final step, native cross-section link');
  assert.deepEqual(requests.filter(url=>blocked.test(url)),[]);
  assert.ok(await page.locator('#status').isHidden());
  assert.deepEqual(await page.evaluate(()=>window.loadNotices),[]);
  await page.locator('#toggle-controls').tap();
  await page.locator('#audit').tap();
  await page.locator('#view input[name="definition"]').waitFor();
  await settled();
  log('Audit',await page.locator('#view p.ok').first().textContent());
  await page.locator('#view input[name="definition"]').fill('df-eu');
  await page.locator('#view form button').tap();
  await page.locator('#certificate').waitFor();
  assert.match(await page.locator('#certificate').textContent(),/df-eu/);
  await page.locator('#view input[name="definition"]').fill('df-xp');
  await page.locator('#view form button').tap();
  await page.locator('#certificate').filter({hasText:'df-xp'}).waitFor();
  await settled();
  const actual=await page.locator('.certificate-premises a').allTextContents();
  for(const name of ['df-fal','df-tru','df-if','df-rab','df-ss','df-dif','df-nul'])
    assert.ok(!actual.includes(name),name+' leaked into df-xp');
  for(const name of ['df-opab','df-op','ax-mp'])assert.ok(actual.includes(name));
  const lines=page.locator('.certificate-proof .proof-line');
  const checkLayout=async()=>{
    assert.ok(await page.locator('#view').evaluate(v=>v.scrollWidth<=v.clientWidth));
    assert.doesNotMatch(await page.locator('.audit-reader').textContent(),/restricted proof|restricted_lemmas|audit_local_/i);
  };
  assert.equal(await lines.count(),9);
  assert.deepEqual(await lines.last().locator('.proof-hyp a').allTextContents(),['4','8']);
  await checkLayout();
  for(const name of ['cbvopab1v','cbvopab2v']){
    const ref=page.locator('a[data-audit-proof]').filter({hasText:name}).first();
    await ref.tap();
    await page.getByRole('heading',{name:'Proof of '+name,exact:true}).waitFor();
    await checkLayout();
    assert.equal(await lines.count(),10);
    assert.equal(await lines.last().locator('.proof-expression .math').first().textContent(),
                 await page.locator('.proof-goal .math').textContent());
    if(name==='cbvopab1v'){
      await page.locator('a[data-label="opeq1"]').first().tap();
      await page.getByRole('heading',{name:'Proof of opeq1',exact:true}).waitFor();
      const steps=page.getByLabel('Proof steps to display');
      await steps.selectOption({index:await steps.locator('option').count()-1});
      await lines.first().locator('.proof-hyp a').first().tap();
      await page.locator('.return-step').tap();
      assert.equal(await lines.last().locator('.proof-expression .math').first().textContent(),
                   await page.locator('.proof-goal .math').textContent());
      await page.locator('[data-proof-back]').first().tap();
      await page.getByRole('heading',{name:'Proof of '+name,exact:true}).waitFor();
    }
    await page.locator('[data-proof-back]').first().tap();
    await page.locator('#certificate').filter({hasText:'df-xp'}).waitFor();
  }
  log('Both ordered-pair renamings, nested proof navigation and df-xp premises');
  assert.equal(await page.locator('#bindings, #shared-rules, #rules').count(),0);
  assert.doesNotMatch(await page.locator('#view').textContent(),/binding checks|closing step|rhs token/i);
  await page.locator('#every-definition > summary').tap();
  await page.locator('#every-definition table a[href*="definition="]').first().waitFor();
  await page.locator('#every-definition > summary').tap();
  log('Proof and definition list');
  const premises=async label=>{
    await page.fill('#trace-theorem',label);
    await page.locator('#trace-premises').tap();
    // The previous certificate also contains links to ax-1. Wait for
    // the requested trace before reading or following a premise link.
    await page.getByRole('heading',{name:'Essential premises for '+label,exact:true}).waitFor();
    await settled();
  };
  const premiseLinks=page.locator('#view tbody a[data-statement]');
  await premises('cbvopab1v');
  const retained=await premiseLinks.allTextContents();
  assert.ok(retained.includes('df-opab') && !retained.includes('df-fal'));
  await page.locator('.replacement-certificates > summary').tap();
  await page.locator('.replacement-certificates').getByRole('link',{name:'df-if',exact:true}).tap();
  await page.locator('#certificate').filter({hasText:'df-if'}).waitFor();
  await settled();
  log('Renaming helper premises and certificate of an eliminated equation');
  await premises('syl');
  const axiom=page.locator('#view tbody a[data-statement="ax-1"]').first();
  await axiom.waitFor();
  log('Premises',await premiseLinks.allTextContents());
  await axiom.tap();
  await page.locator('#view nav[aria-label="Statement navigation"]').getByText('ax-1 · 6').waitFor();
  await page.locator('#back-to-premises').tap();
  await axiom.waitFor();
  log('Premise link and return');
  await checkCountSorting(page);
  log('Premise counts, sorting, link and Back');
  await page.locator('#contents').tap();
  await native.locator('a[data-native-href^="mmtheorems1.html"]').first().waitFor();
  await settled();
  log('Contents restored');
  assert.deepEqual(requests.filter(url=>blocked.test(url)),[]);
  assert.equal(navigations,1);
  await page.reload();
  await page.waitForFunction(()=>!document.querySelector('#trace-premises').disabled);
  await settled();
  assert.deepEqual(await page.evaluate(()=>window.loadNotices),[]);
  log('No repeat loading progress on page refresh');
  await page.context().unroute(blocked);
  if(process.argv.includes('--private')){
    const source='$c wff |- x $.\nwx $a wff x $.\nax-used $a |- x $.\n$( Private test result. $)\nth-one $p |- x $= ax-used $.\n';
    await page.setInputFiles('#files',{name:'test.mm',mimeType:'text/plain',buffer:Buffer.from(source)});
    await page.waitForFunction(()=>document.querySelector('#status').textContent.includes('Browsing test.mm.'));
    await page.locator('#jump-label-toggle').tap();
    await page.locator('#jump-label').fill('th-one');
    await page.locator('#jump-label-form button').tap();
    await page.locator('#view nav').first().getByText('th-one · 3').waitFor();
    assert.equal(await page.locator('#view iframe').getAttribute('sandbox'),'allow-same-origin');
    await native.locator('a[data-native-href="ax-used.html"]').first().tap();
    await page.locator('#view nav').first().getByText('ax-used · 2').waitFor();
    await page.goBack();
    await page.locator('#view nav').first().getByText('th-one · 3').waitFor();
    log('Private statement, proof link and Back');
  }
  log(navigations,'navigation requests',errors);
  assert.deepEqual(errors,[]);
  assert.equal(navigations,2);
 }catch(error){
  log('Status',await page.locator('#status').textContent(),(await page.locator('#view').textContent()).slice(0,200));
  throw error;
 }finally{await browser.close()}
});
