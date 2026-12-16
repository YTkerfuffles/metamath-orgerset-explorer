'use strict';
const $=id=>document.getElementById(id);
function updateControlsToggle(){
  const open=$('explorer-controls').open;
  $('toggle-controls').textContent=open?'Hide controls':'Show controls';
  $('toggle-controls').setAttribute('aria-expanded',String(open));
  updateStatusVisibility();
}
$('toggle-controls').addEventListener('click',()=>{$('explorer-controls').open=!$('explorer-controls').open;updateControlsToggle();});
$('explorer-controls').addEventListener('toggle',updateControlsToggle);
for(const mode of ['label','number']){
  $('jump-'+mode+'-toggle').addEventListener('click',()=>{
    const form=$('jump-'+mode+'-form');form.hidden=!form.hidden;
    $('jump-'+mode+'-toggle').setAttribute('aria-expanded',String(!form.hidden));
    if(!form.hidden)$('jump-'+mode).focus();
  });
  $('jump-'+mode+'-form').addEventListener('submit',async event=>{
    event.preventDefault();if(active)return;
    const message=$('jump-'+mode+'-message'),value=$('jump-'+mode).value.trim();
    message.textContent='';let label=value;
    if(!current?.assertionOrder){message.textContent='Open a database first.';return;}
    if(mode==='number'){
      const number=Number(value);
      if(!/^[1-9]\d*$/.test(value)||!Number.isSafeInteger(number)||number>current.assertionOrder.length){message.textContent='Enter a whole statement number from 1 to '+current.assertionOrder.length+'.';return;}
      label=current.assertionOrder[number-1];
    }else if(!current.assertionLabels.has(label)){message.textContent='No statement has the label “'+value+'”.';return;}
    const result=await run({action:'statement',label});
    if(!result)message.textContent=$('status').textContent;
  });
}
let worker=null,serial=0,epoch=0,active=false,current=null,hasReport=false;
const pending=new Map(),imports=new Map(),defaults=new Map(),fileTexts=new WeakMap();
let folderTypesetting=[];
let manifestProblem='',lastDatabase='';
let needsReload=false,publicFetch=null;
let premisesSnapshot=null,premisesVisible=false;
const premisesBack=document.createElement('button');premisesBack.id='back-to-premises';premisesBack.type='button';premisesBack.hidden=true;
$('toggle-controls').insertAdjacentElement('afterend',premisesBack);
premisesBack.addEventListener('click',()=>{
  if(active||!premisesSnapshot)return;
  const ticket=viewHistory.begin();
  MetamathView.reset();$('view').innerHTML=premisesSnapshot.html;
  $('trace-theorem').value=premisesSnapshot.label;
  premisesVisible=true;premisesBack.hidden=true;
  status('Essential premises for '+premisesSnapshot.label+'.');
  window.scrollTo(premisesSnapshot.x,premisesSnapshot.y);
  displayedResult={html:premisesSnapshot.html,essential_trace:{theorem:premisesSnapshot.label}};viewHistory.record(ticket);
});
function rememberPremises(result){
  if(result.essential_trace){
    premisesSnapshot={html:result.html,label:result.essential_trace.theorem,x:window.scrollX,y:window.scrollY};
    premisesBack.textContent='Back to essential premises for '+premisesSnapshot.label;
    premisesVisible=true;
  }else premisesVisible=false;
  premisesBack.hidden=!premisesSnapshot||premisesVisible;
}
let displayedResult=null;
const viewHistory=ExplorerHistory.create({
  capture:()=>({result:displayedResult,premisesSnapshot,premisesVisible,trace:$('trace-theorem').value,
    search:$('search').value,message:$('status').textContent,x:window.scrollX,y:window.scrollY}),
  restore:async(saved,valid)=>{
    MetamathView.reset();
    await displayResult(saved.result);
    if(!valid())return;
    displayedResult=saved.result;premisesSnapshot=saved.premisesSnapshot;premisesVisible=saved.premisesVisible;
    premisesBack.hidden=!premisesSnapshot||premisesVisible;
    if(premisesSnapshot)premisesBack.textContent='Back to essential premises for '+premisesSnapshot.label;
    $('trace-theorem').value=saved.trace;$('search').value=saved.search;status(saved.message);
    const restoreScroll=()=>{if(valid())window.scrollTo(saved.x,saved.y);};
    restoreScroll();
    const frame=$('view').querySelector('iframe');
    if(frame)frame.addEventListener('load',()=>frame.contentDocument.fonts.ready.then(restoreScroll),{once:true});
  },
  unavailable:()=>{MetamathView.reset();$('view').replaceChildren();status('This view is no longer in memory. Use Statements or search to reopen it.');}
});
async function displayResult(result){
  if(result.native_html!==undefined)await MetamathView.render($('view'),result,handleViewClick,(query,offset)=>run({action:'index',query,offset}),readNativeAsset);
  else{
    MetamathView.reset();
    const view=$('view');
    view.innerHTML=result.html;
    if(view.querySelector('input[name="definition"]'))deferAuditTables(view,result);
    const table=$('premise-counts-table');
    if(table)enableCountSorting(table,result);
  }
}
// With tens of thousands of links after the input, focusing the certificate
// form can freeze a touch browser for over a minute. Keep the large sections
// outside the live document until opened. Anchor links still open them.
function deferAuditTables(view,result){
  const binding=view.querySelector(':scope > #bindings');
  if(!binding||view.getElementsByTagName('tr').length<500)return;
  const sections=Array.from(view.querySelectorAll(':scope > h2'));
  const first=sections.indexOf(binding)-1;
  if(first<0||sections[first].textContent!=='Every definition')return;
  for(const heading of sections.slice(first)){
    const group=document.createElement('details'),title=document.createElement('summary');
    const body=document.createElement('div');
    group.id=heading.id||'every-definition';
    group.className='audit-section';
    title.textContent=heading.textContent;
    group.append(title);
    heading.replaceWith(group);
    while(group.nextSibling && group.nextSibling.nodeName!=='H2'){
      // Source hashes and independent axioms have their own disclosures.
      if(group.id==='rules'&&group.nextSibling.matches?.('details')&&
          !group.nextSibling.querySelector('summary a'))break;
      body.append(group.nextSibling);
    }
    const sync=()=>{
      (result.auditSections??={})[group.id]=group.open;
      if(group.open)group.append(body);
      else body.remove();
    };
    if(result.auditSections?.[group.id]){group.open=true;sync();}
    group.addEventListener('toggle',sync);
  }
}
function enableCountSorting(table,result){
  const body=table.tBodies[0];
  const buttons=table.tHead.querySelectorAll('button[data-count-sort]');
  const filter=document.createElement('label'),hide=document.createElement('input');
  filter.className='counts-filter';
  hide.type='checkbox';hide.setAttribute('aria-controls',table.id);
  hide.checked=Boolean(result.hideSyntax);
  const filterRows=()=>{
    result.hideSyntax=hide.checked;
    table.classList.toggle('hide-syntax',hide.checked);
  };
  hide.addEventListener('change',filterRows);filterRows();
  filter.append(hide,'Hide syntax declarations');
  (table.closest('.counts-scroll')||table).before(filter);
  const ranking=table.querySelector('[data-uses-order]');
  let displayedOrder='descending';
  function sort({column,direction}){
    // The original cumulative columns stay in source order. Only the new
    // count depends on the direction of the uses ranking.
    const order=column==='uses'?direction:'descending';
    if(ranking && order!==displayedOrder){
      ranking.textContent=order==='descending'?'(most used first)':'(least used first)';
      for(const cell of body.querySelectorAll('td[data-descending]'))cell.textContent=cell.dataset[order];
      displayedOrder=order;
    }
    const rows=Array.from(body.rows,row=>({row,source:Number(row.dataset.source),uses:Number(row.dataset.uses)}));
    const sign=direction==='descending'?-1:1;
    rows.sort((a,b)=>{
      // A syntax declaration has no use count, even when sorting upwards.
      if(column==='uses'&&(a.uses<0)!==(b.uses<0))return a.uses<0?1:-1;
      return sign*(a[column]-b[column])||a.source-b.source;
    });
    const sorted=document.createDocumentFragment();
    for(const {row} of rows)sorted.append(row);
    body.replaceChildren(sorted);
    for(const button of buttons){
      button.closest('th').setAttribute('aria-sort',button.dataset.countSort===column?direction:'none');
    }
    result.countSort={column,direction};
  }
  // View history retains the result, so Back can restore the order without
  // retaining another copy of the table or recomputing any counts.
  if(result.countSort)sort(result.countSort);
  for(const button of buttons)button.addEventListener('click',()=>{
    const column=button.dataset.countSort;
    const previous=button.closest('th').getAttribute('aria-sort');
    const descending=previous==='ascending'||(previous==='none'&&column==='uses');
    sort({column,direction:descending?'descending':'ascending'});
  });
}
const reloadButton=document.createElement('button');reloadButton.id='reload-database';reloadButton.type='button';reloadButton.textContent='Reload database';reloadButton.disabled=true;
$('database').insertAdjacentElement('afterend',reloadButton);
reloadButton.addEventListener('click',()=>{if($('database').value)selectDatabase($('database').value);});
let auditTiming=null,orgersetLoad=null,showFirstLoad=false,seenOrgerset=false;
// Keep the first-load notice once per tab. Storage can be blocked on private browsers.
const progressKey='explorer.orgerset.opened';
try{seenOrgerset=sessionStorage.getItem(progressKey)==='1';}catch{}
const preparedNotice=document.createElement('p');preparedNotice.id='prepared-audit-status';preparedNotice.hidden=true;
let downloadURL=null;
const downloadLink=document.createElement('a');downloadLink.id='audit-download-link';downloadLink.hidden=true;downloadLink.textContent='Download the prepared audit JSON';
const auditProgress=$('audit-progress');
$('explorer-controls').querySelector('.explorer-controls-content').append(preparedNotice,downloadLink);
function duration(milliseconds){const seconds=Math.floor(milliseconds/1000),minutes=Math.floor(seconds/60);return minutes?minutes+'m '+seconds%60+'s':seconds+'s';}
function showAuditTime(){
  if(!auditTiming)return;const now=performance.now(),timing=auditTiming;
  auditProgress.textContent=timing.label+' elapsed: '+duration(now-timing.started)+' · Stage elapsed: '+duration(now-timing.stageStarted)+' · Last progress update: '+duration(now-timing.updated)+' ago';
}
function beginAudit(label='Audit'){
  if(auditTiming)clearInterval(auditTiming.timer);
  const now=performance.now();auditTiming={started:now,stageStarted:now,updated:now,stage:null,label};
  showAuditTime();updateStatusVisibility();auditTiming.timer=setInterval(showAuditTime,1000);
}
function auditUpdate(message){
  if(!auditTiming)return;const now=performance.now(),stage=message.match(/^Stage \d\/4[^|]*/)?.[0];
  if(stage&&stage!==auditTiming.stage){auditTiming.stage=stage;auditTiming.stageStarted=now;}
  auditTiming.updated=now;showAuditTime();
}
function finishAudit(result){
  if(!auditTiming)return;clearInterval(auditTiming.timer);
  auditProgress.textContent=result+' · '+auditTiming.label+' elapsed: '+duration(performance.now()-auditTiming.started);auditTiming=null;
}
function fileText(file){if(!fileTexts.has(file))fileTexts.set(file,file.arrayBuffer().then(bytes=>new TextDecoder('utf-8',{fatal:true,ignoreBOM:true}).decode(bytes)));return fileTexts.get(file);}
async function publicationBytes(response,publication){
  if(publication.encoding!=='gzip')return response.arrayBuffer();
  if(typeof DecompressionStream==='undefined')throw new Error('Please use a current browser that supports compressed database downloads.');
  return new Response(response.body.pipeThrough(new DecompressionStream('gzip'))).arrayBuffer();
}
async function refreshDefaults(){
  const response=await fetch('databases.json',{cache:'no-store'});
  if(!response.ok)throw new Error('The website-folder list is unavailable.');
  const data=await response.json(),items=Array.isArray(data)?data:data.databases;
  manifestProblem=Array.isArray(data)?(location.pathname.includes('/private/')?'This server is running an older database-list endpoint without prepared-audit entries. Restart the server using the updated project.':'This published database list predates prepared-audit detection. The site must be re-exported with its saved reports.'):'';
  folderTypesetting=data.typesetting||[];
  const selected=$('database').value;defaults.clear();$('defaults').replaceChildren();
  for(const item of items){const id='default:'+item.name;defaults.set(id,item);addOption('defaults',id,item.name);}
  $('database').value=selected;
}
async function importedTypesetting(){
  const sources=Object.create(null),seen=new Set();
  for(const entry of imports.values())for(const [name,file] of entry.entries){
    if(!name.toLowerCase().endsWith('.mm')||seen.has(file))continue;seen.add(file);
    const source=await fileText(file);sources[String(seen.size)+':'+name]=(source.match(/\$\([\s\S]*?\$\)/g)||[]).filter(comment=>/\$t\b/.test(comment)).join('\n');
  }
  return sources;
}
function updateStatusVisibility(){
  // Each selection has its own epoch. A reload or cancellation ends the
  // first-load display even if an earlier download is still winding down.
  const show=orgersetLoad===epoch ? showFirstLoad : $('explorer-controls').open;
  $('status').hidden=!show && !$('status').classList.contains('error');
  auditProgress.hidden=!show || !auditProgress.textContent;
}
function status(message,error=false){
  $('status').textContent=message;
  $('status').classList.toggle('error',error);
  updateStatusVisibility();
}
function setBusy(value){premisesBack.disabled=value;for(const mode of ['label','number']){const disabled=value||!current?.assertionOrder;$('jump-'+mode+'-toggle').disabled=disabled;$('jump-'+mode).disabled=disabled;$('jump-'+mode+'-form').querySelector('button').disabled=disabled;}$('trace-premises').disabled=$('premise-counts').disabled=value||!hasReport;$('trace-theorem').disabled=value||!current;active=value;reloadButton.disabled=!$('database').value;$('cancel').disabled=!value;$('audit').disabled=value||!current;$('contents').disabled=!current||(value&&!current.statementsPage);$('search').disabled=value||!current;$('download').disabled=value||!hasReport;$('import-report').disabled=value||!current;}
function discardWorker(){
  if(downloadURL)URL.revokeObjectURL(downloadURL);
  downloadURL=null;downloadLink.hidden=true;downloadLink.removeAttribute('href');
  viewHistory.reset();displayedResult=null;premisesSnapshot=null;premisesVisible=false;premisesBack.hidden=true;finishAudit('Stopped');if(publicFetch)publicFetch.abort();publicFetch=null;if(worker)worker.terminate();worker=null;needsReload=Boolean(current);if(current)current.preparedReady=false;preparedNotice.hidden=true;$('audit').textContent='Definition audit and binding';MetamathView.reset();for(const item of pending.values())item.reject(new Error('Stopped.'));pending.clear();epoch++;hasReport=false;}
function getWorker(){
  if(worker)return worker;
  worker=new Worker(current?.publication?'mobile-worker.js?v=published-proofs-1':'browser-worker.js?v=native-command-1');
  const instance=worker;
  worker.onmessage=event=>{
    if(worker!==instance)return;
    let data=event.data;
    if(typeof data==='string')data=JSON.parse(data);
    if(data.asset_request){const owner=worker;readNativeAsset(data.asset_request.path).then(file=>owner?.postMessage({asset_reply:{id:data.asset_request.id,file}})).catch(()=>owner?.postMessage({asset_reply:{id:data.asset_request.id,file:null}}));return;}
    if(data.progress){status(data.progress);auditUpdate(data.progress);return;}
    const item=pending.get(data.id);if(!item)return;
    pending.delete(data.id);data.ok?item.resolve(data):item.reject(new Error(data.error));
  };
  worker.onerror=event=>{if(worker!==instance)return;const message=event.message||'The browser worker stopped unexpectedly.';discardWorker();$('view').replaceChildren();setBusy(false);status(message+' You can retry with the selected database.',true);};
  return worker;
}
function ask(request){
  const id=++serial;
  return new Promise((resolve,reject)=>{
    const target=getWorker();pending.set(id,{resolve,reject});
    try{target.postMessage({id,request});}catch(error){pending.delete(id);reject(error);}
  });
}
async function run(request,ticket=viewHistory.begin()){
  if(premisesVisible&&premisesSnapshot){premisesSnapshot.x=window.scrollX;premisesSnapshot.y=window.scrollY;}
  const generation=epoch;setBusy(true);
  if(request.action==='audit'){beginAudit();if(current?.publication)status('Opening prepared certificate…');}
  if(request.action==='load')beginAudit('Browser loading');
  if(request.action==='import_audit')beginAudit('Audit import');
  if(request.action==='published_audit'){beginAudit('Published audit');status('Checking published audit for '+current.main+'…');}
  if(request.action==='premise_counts')status('Counting theorem premises…');
  try{
    if(needsReload&&request.action!=='load'){
      if(!current?.loadRequest)throw new Error('Choose a database first.');
      status('Reopening the selected database after Stop…');
      await ask(current.loadRequest);if(generation!==epoch)return;needsReload=false;
    }
    const result=await ask(request);if(generation!==epoch)return;
    if(request.action==='load'){
      needsReload=false;
      if(result.native_html!==undefined||result.html!==undefined)current.statementsPage=result;
    }
    if(result.assertion_labels){current.assertionOrder=result.assertion_labels;current.assertionLabels=new Set(result.assertion_labels);}
    if(result.legacy_server){preparedNotice.hidden=false;preparedNotice.textContent='The browser loaded through a compatibility fallback because this server is still running older routes. Restart the server to enable prepared-audit detection for the updated code.';}
    const rendered=(result.native_html!==undefined||result.html!==undefined)&&!request.preload;
    if(rendered&&viewHistory.valid(ticket))await displayResult(result);
    if(generation!==epoch)return;
    if(rendered&&viewHistory.valid(ticket)){
      if(result.navigation)$('trace-theorem').value=result.navigation.kind==='$p'?result.navigation.label:'';
      displayedResult=result;rememberPremises(result);
    }
    if(request.action==='audit'){hasReport=result.verified===true;finishAudit(hasReport?'Audit complete':'Verification incomplete');}
    if(request.action==='load')finishAudit('Browser ready');
    if(request.action==='import_audit'){hasReport=true;finishAudit('Saved audit imported');}
    if(request.action==='published_audit'){
      hasReport=true;current.preparedReady=true;finishAudit('Published audit loaded');
      preparedNotice.hidden=false;preparedNotice.textContent='Prepared audit ready. Database contents and checker versions match. No audit computation was needed.';
      $('audit').textContent='View prepared definition audit';
    }
    if(!viewHistory.valid(ticket))return result;
    status(request.action==='audit'?(hasReport?'Audit complete for ':'Verification incomplete for ')+current.main+'.':request.action==='import_audit'?'Saved audit imported for '+current.main+'.':request.action==='published_audit'?'Published audit loaded for '+current.main+'.':request.action==='premise_counts'?'Theorem premise counts for '+current.main+'.':'Browsing '+current.main+'.');
    if(rendered)viewHistory.record(ticket);
    return result;
  }catch(error){if(generation===epoch){finishAudit('Audit failed');if(viewHistory.valid(ticket))status(error.message,true);}}
  finally{if(generation===epoch)setBusy(false);}
}
function addOption(group,value,label){const option=document.createElement('option');option.value=value;option.textContent=label;$(group).append(option);}
async function readNativeAsset(path,relativeTo=null){
  if(!current||typeof path!=='string'||/^[a-z][a-z0-9+.-]*:/i.test(path))return null;
  path=path.replace(/^\/work\//,'');
  if(path.startsWith('/')||path.includes('\\'))return null;
  const base=(relativeTo||current.main).split('/').slice(0,-1),parts=[...base];
  for(const part of path.split('/')){if(!part||part==='.')continue;if(part==='..'){if(!parts.length)return null;parts.pop();}else parts.push(part);}
  const name=parts.join('/');let file=current.assetEntries?.get(name);
  if(!file&&!current.publication)for(const entry of imports.values()){file=entry.entries.get(name);if(file)break;}
  if(file)return {bytes:await file.arrayBuffer(),type:file.type||'',name,private:true};
  if(MetamathView.support.has(path)){
    const response=await fetch('./native-assets/'+path);
    if(response.ok)return {bytes:await response.arrayBuffer(),type:response.headers.get('Content-Type')||'',name:path,private:false};
  }
  return null;
}
async function readImported(entry){
  const files=Object.create(null);const base=entry.main.split('/').slice(0,-1);
  function included(name){
    if(name.startsWith('/')||name.includes('\\')||name.includes(':'))throw new Error('Use relative / paths for includes: '+name);
    const parts=[...base];for(const part of name.split('/')){
      if(!part||part==='.')continue;
      if(part==='..'){if(parts.length<=base.length)throw new Error('Include leaves the database folder: '+name);parts.pop();}
      else parts.push(part);
    }return parts.join('/');
  }
  async function visit(name){
    if(Object.hasOwn(files,name))return;
    const file=entry.entries.get(name);if(!file)throw new Error('Missing include: '+name+'. Choose the main file and its includes, or choose their folder.');
    const source=await fileText(file);files[name]=source;
    const bare=source.replace(/\$\([\s\S]*?\$\)/g,'');
    for(const match of bare.matchAll(/(?:^|\s)\$\[\s+(\S+)\s+\$\](?=\s|$)/g))await visit(included(match[1]));
  }
  await visit(entry.main);return {main:entry.main,files};
}
async function selectDatabase(value,full=false){
  discardWorker();$('view').replaceChildren();current=null;for(const mode of ['label','number'])$('jump-'+mode+'-message').textContent='';setBusy(true);const generation=epoch;
  preparedNotice.hidden=true;$('audit').textContent='Definition audit and binding';
  if(value==='default:orgerset.mm'){
    orgersetLoad=generation;
    showFirstLoad=!seenOrgerset;
    seenOrgerset=true;
    try{sessionStorage.setItem(progressKey,'1');}catch{}
    status('Opening orgerset.mm…');
  }
  try{
    if(!value){status('Choose a database or your own files.');setBusy(false);return;}
    if(!defaults.get(value)?.native_input||value===lastDatabase)await refreshDefaults().catch(error=>{manifestProblem='Prepared-audit lookup failed: '+error.message;});
    if(generation!==epoch)return;
    lastDatabase=value;
    if(imports.has(value)){
      const entry=imports.get(value);status('Reading '+entry.main+' and its includes…');
      const data=await readImported(entry);if(generation!==epoch)return;current={...data,assetEntries:entry.entries};
    }
    else{
      const item=defaults.get(value);if(!item)throw new Error('Unknown database.');
      // Published statements are already typeset. Selecting this database again
      // after a private import must still open the prepared pages.
      const indexed=item.native_input && Object.hasOwn(item.native_input,'statements');
      if(!full && item.native_input && item.audit?.views && (indexed || (!imports.size && typeof DecompressionStream!=='undefined'))){
        if(typeof DecompressionStream==='undefined')throw new Error('Please use a current browser that supports compressed database downloads.');
        current={main:item.name,publicAudit:item.audit,publication:item};
      }else{
        status('Reading '+item.name+' from the website folder…');
        const controller=new AbortController();publicFetch=controller;
        try{
          const response=await fetch(item.bundle,{cache:'no-store',signal:controller.signal});
          if(!response.ok)throw new Error('Could not read '+item.name);
          const bytes=await publicationBytes(response,item);
          if(generation!==epoch)return;
          const data=JSON.parse(new TextDecoder('utf-8',{fatal:true}).decode(bytes));
          current={main:data.main,files:data.files,publicAudit:item.audit||null};
        }finally{if(publicFetch===controller)publicFetch=null;}
      }
    }
    preparedNotice.hidden=false;
    preparedNotice.textContent=current.publicAudit?'Prepared audit found: '+current.publicAudit.file+'. It will be checked automatically after the database opens.':imports.has(value)?'Private database: generate an audit or import a matching saved report.':manifestProblem||'No matching prepared audit is available for this database.';
    status('Reading '+current.main+' in this browser…');
    const typesettingSources=current.publication?null:await importedTypesetting();if(generation!==epoch)return;
    current.loadRequest=current.publication?{action:'load',publication:current.publication}:{action:'load',main:current.main,files:current.files,available_typesetting:folderTypesetting,typesetting_sources:typesettingSources};
    const loaded=await run(current.loadRequest);
    if(loaded&&generation===epoch&&current.publicAudit&&!full)await openAudit(null,true);
  }catch(error){if(generation===epoch){status(error.message,true);setBusy(false);}}
  finally{
    if(orgersetLoad===generation){
      orgersetLoad=null;
      auditProgress.textContent='';
      updateStatusVisibility();
    }
  }
}
async function chooseFiles(event){
  const list=Array.from(event.target.files||[]);if(!list.length)return;
  const entries=new Map();const folder=event.target.id==='folder';
  try{
    for(const file of list){
      const relative=folder?file.webkitRelativePath.split('/').slice(1).join('/'):file.name;
      if(entries.has(relative))throw new Error('Duplicate file name: '+relative+'. Use Choose folder to retain subfolders.');
      entries.set(relative,file);
    }
    const all=[...entries.keys()].filter(name=>name.toLowerCase().endsWith('.mm')).sort();
    const roots=all.filter(name=>!name.includes('/'));const names=roots.length?roots:all.filter(name=>!name.split('/').slice(0,-1).some(part=>part.startsWith('.')));
    if(!names.length)throw new Error('Select the main .mm file and any includes.');
    for(const main of names){const id='private:'+ ++serial;imports.set(id,{main,entries});addOption('imports',id,main);}
    const first=[...imports.keys()].at(-names.length);$('database').value=first;await selectDatabase(first);
  }catch(error){status(error.message,true);}finally{event.target.value='';}
}
$('files').addEventListener('change',chooseFiles);$('folder').addEventListener('change',chooseFiles);
$('database').addEventListener('change',()=>selectDatabase($('database').value));
$('clear').addEventListener('click',()=>{discardWorker();imports.clear();$('imports').replaceChildren();$('database').value='';current=null;$('view').replaceChildren();setBusy(false);status('Your files have been cleared. Website-folder choices are unchanged.');});
$('cancel').addEventListener('click',()=>{
  discardWorker();if(current)current.preparedReady=false;
  if(current&&!current.loadRequest)current.loadRequest={action:'load',main:current.main,files:current.files,available_typesetting:folderTypesetting};
  $('view').replaceChildren();preparedNotice.hidden=true;$('audit').textContent='Definition audit and binding';
  setBusy(false);status(current?'Stopped. The database remains selected. Browse, restart the audit, or import a saved report.':'Stopped. Choose a database to continue.');
});
async function showStatements(){
  const database=current;
  if(!database)return;
  if(!database.statementsPage){if(!active)await run({action:'index'});return;}
  if(premisesVisible&&premisesSnapshot){premisesSnapshot.x=window.scrollX;premisesSnapshot.y=window.scrollY;}
  const ticket=viewHistory.begin(),generation=epoch;
  try{
    await displayResult(database.statementsPage);
    if(generation!==epoch||!viewHistory.valid(ticket))return;
    displayedResult=database.statementsPage;
    rememberPremises(displayedResult);
    if(!active)status('Browsing '+database.main+'.');
    viewHistory.record(ticket);
  }catch(error){if(generation===epoch&&viewHistory.valid(ticket))status(error.message,true);}
}
$('contents').addEventListener('click',showStatements);
async function openAudit(definition=null,preload=false){
  if(!hasReport&&current?.publication){
    const result=await run({action:'published_audit',preload,definition});
    if(!result && current?.publication)preparedNotice.textContent='Could not open this published view. Retry or reload the database.';
    return result;
  }
  if(!hasReport&&current?.publicAudit){
    const publication=current.publicAudit,generation=epoch,ticket=viewHistory.begin();setBusy(true);status('Loading published audit for '+current.main+'…');
    const controller=new AbortController();publicFetch=controller;
    try{
      const url=new URL(publication.url,location.href);
      if(url.origin!==location.origin)throw new Error('Published audit must belong to this website.');
      const response=await fetch(url,{cache:'no-store',signal:controller.signal});if(!response.ok)throw new Error('Published audit download failed.');
      const bytes=await publicationBytes(response,publication);if(generation!==epoch)return;
      const digest=await PublicationHash.sha256(bytes);
      if(generation!==epoch)return;
      if(digest!==publication.sha256)throw new Error('Published audit changed after the database list was loaded.');
      const result=await run({action:'published_audit',json:new TextDecoder('utf-8',{fatal:true}).decode(bytes),publication,preload},ticket);
      if(!result)throw new Error($('status').textContent);
      if(definition&&viewHistory.valid(ticket))await run({action:'audit',definition});
      return result;
    }catch(error){if(generation===epoch){current.publicAudit=null;preparedNotice.textContent='The prepared audit could not be loaded. No new audit has been generated.';status(error.message+' Click Definition audit and binding again to compute a fresh audit.',true);}}
    finally{if(publicFetch===controller)publicFetch=null;if(generation===epoch)setBusy(false);}
    return;
  }
  return run({action:'audit',definition:definition||undefined});
}
$('audit').addEventListener('click',()=>openAudit());
$('trace-premises').addEventListener('click',()=>run({action:'essential_trace',label:$('trace-theorem').value.trim()}));
$('premise-counts').addEventListener('click',()=>run({action:'premise_counts'}));
$('search').addEventListener('keydown',event=>{if(!active&&event.key==='Enter')run({action:'index',query:event.target.value});});
$('download').addEventListener('click',async()=>{
  const generation=epoch,main=current?.main;
  try{
    status('Preparing audit download…');beginAudit('Preparing download');
    if(current?.publication){
      setBusy(true);
      const publication=current.publicAudit;
      const controller=new AbortController();publicFetch=controller;
      try{
        const response=await fetch(publication.url,{signal:controller.signal});
        if(!response.ok)throw new Error('Published audit download failed.');
        const data=await response.arrayBuffer();
        if(await PublicationHash.sha256(data)!==publication.download_sha256)
          throw new Error('Published audit checksum mismatch. Reload the database.');
        const stream=publication.encoding==='gzip' ?
          new Response(data).body.pipeThrough(new DecompressionStream('gzip')) : data;
        const blob=await new Response(stream,{headers:{'Content-Type':'application/json'}}).blob();
        if(generation!==epoch)return;
        if(downloadURL)URL.revokeObjectURL(downloadURL);
        downloadURL=URL.createObjectURL(blob);downloadLink.href=downloadURL;
        downloadLink.download=main+'.definition-audit.json';downloadLink.hidden=false;downloadLink.click();
        finishAudit('Download ready');status('Published audit JSON ready. If the download did not start, use the link below.');
        return;
      }finally{if(publicFetch===controller)publicFetch=null;}
    }
    const result=await run({action:'json'});if(!result||generation!==epoch)return;
    setBusy(true);status('Preparing audit JSON…');
    if(!result.verified)throw new Error('Only a completed audit with verification passed can be downloaded.');
    const {blob,signed}=await AuditResume.prepareDownload(result.json);if(generation!==epoch)return;
    if(downloadURL)URL.revokeObjectURL(downloadURL);
    downloadURL=URL.createObjectURL(blob);downloadLink.href=downloadURL;downloadLink.download=main+'.definition-audit.json';downloadLink.hidden=false;downloadLink.click();
    const format=signed?'Signed audit JSON':'Audit JSON';
    const reuse=signed?'':' This file can be published beside its matching database. Direct browser import requires a signed save.';
    finishAudit('Download ready');status(format+' ready ('+(blob.size/1048576).toFixed(1)+' MiB).'+reuse+' If the download did not start, click “Download the prepared audit JSON” below.');
  }catch(error){if(generation===epoch){finishAudit('Save failed');status(error.message,true);}}
  finally{if(generation===epoch)setBusy(false);}
});
$('import-report').addEventListener('click',()=>$('audit-json').click());
$('audit-json').addEventListener('change',async event=>{
  const file=event.target.files?.[0];event.target.value='';if(!file||!current)return;
  const generation=epoch;setBusy(true);status('Checking saved audit signature…');
  try{
    const publications=[current.publicAudit,...Array.from(defaults.values(),item=>item.audit)].filter(Boolean);
    if(publications.length){
      const bytes=await file.arrayBuffer();
      const digest=await PublicationHash.sha256(bytes);
      if(generation!==epoch)return;
      const publication=publications.find(item=>digest===item.sha256);
      if(publication){
        if(current.publication){
          if(publication.sha256!==current.publicAudit.sha256)throw new Error('This report does not match the selected database.');
          await run({action:'published_audit'});
        }else await run({action:'published_audit',json:new TextDecoder('utf-8',{fatal:true}).decode(bytes),publication});
        return;
      }
    }
    const reportJSON=await AuditResume.open(file);if(generation!==epoch)return;
    // A private signed save must still pass the Python source/version
    // checks. Switch to the full local worker only for that explicit import.
    if(current.publication){
      const selection=$('database').value;
      await selectDatabase(selection,true);
      if(epoch!==generation+1||!current?.assertionLabels)return;
    }
    await run({action:'import_audit',json:reportJSON});
  }catch(error){if(generation===epoch)status(error.message,true);}
  finally{if(generation===epoch)setBusy(false);}
});
$('view').addEventListener('submit',event=>{event.preventDefault();const definition=new FormData(event.target).get('definition');if(definition&&!active)openAudit(String(definition).trim()).then(result=>{if(result)document.getElementById('certificate')?.scrollIntoView();});});
async function handleViewClick(event){
  const button=event.target.closest('button[data-offset]');if(button){if(!active)run({action:'index',query:$('search').value,offset:Number(button.dataset.offset)});return;}
  const a=event.target.closest('a');if(!a)return;const href=a.dataset.nativeHref||a.getAttribute('href');if(!href)return;
  event.preventDefault();
  if(active&&!href.startsWith('#'))return;
  if(a.hasAttribute('data-statement')){run({action:'statement',label:a.getAttribute('data-statement')});return;}
  if(href.startsWith('#')){
    const doc=a.ownerDocument;let fragment=href.slice(1);try{fragment=decodeURIComponent(fragment);}catch{}
    const target=doc.getElementById(fragment)||doc.getElementsByName(fragment)[0];
    if(target){for(let node=target;node;node=node.parentElement)if(node.tagName==='DETAILS')node.open=true;target.scrollIntoView();}
    return;
  }
  const url=new URL(href,location.href);const name=decodeURIComponent(url.pathname.split('/').at(-1));
  if(url.origin!==location.origin&&['https:','http:'].includes(url.protocol)){window.open(url.href,'_blank','noopener,noreferrer');return;}
  if(name==='definition-audit.json'){$('download').click();return;}
  if(name==='definition-audit.html'){openAudit(url.searchParams.get('definition')).then(()=>document.getElementById('certificate')?.scrollIntoView());return;}
  const fragment=decodeURIComponent(url.hash.slice(1));
  if(/^mmtheorems\d*\.html$/.test(name)||['mmdefinitions.html','mmascii.html'].includes(name)){run({action:'native_page',filename:name,fragment});return;}
  if(name.endsWith('.html')&&current?.assertionLabels?.has(name.slice(0,-5))){run({action:'statement',label:name.slice(0,-5),fragment});return;}
  const originals=current?.publication?.native_input.original;
  if(originals&&Object.hasOwn(originals,name)){
    window.open(originals[name],'_blank','noopener,noreferrer');return;
  }
  const source=Object.entries(current?.files||{}).find(([path])=>path===href||path===name||path===current.main&&name===path.split('/').at(-1));
  if(source){const blob=URL.createObjectURL(new Blob([source[1]],{type:'text/plain;charset=utf-8'}));window.open(blob,'_blank','noopener');setTimeout(()=>URL.revokeObjectURL(blob),60000);return;}
  const generation=epoch,basePath=a.ownerDocument.defaultView?.frameElement?.dataset.assetBase||null;
  let file;try{file=await readNativeAsset(href.split(/[?#]/)[0],basePath);}catch(error){status(error.message,true);return;}
  if(generation!==epoch)return;
  if(file){
    if(/\.html?$/i.test(file.name)||file.type.startsWith('text/html')){
      if(file.private)await MetamathView.render($('view'),{native_html:new TextDecoder().decode(file.bytes),fragment,asset_base:file.name},handleViewClick,(query,offset)=>run({action:'index',query,offset}),readNativeAsset);
      else window.open(new URL(file.name+url.hash,'https://us.metamath.org/mpeuni/').href,'_blank','noopener,noreferrer');
    }else{const blob=URL.createObjectURL(new Blob([file.bytes],{type:file.type||'application/octet-stream'}));window.open(blob,'_blank','noopener,noreferrer');setTimeout(()=>URL.revokeObjectURL(blob),60000);}
    return;
  }
  const asset=MetamathView.asset(href);
  if(asset){window.open(asset,'_blank','noopener,noreferrer');return;}
  const target=url.origin===location.origin?new URL(name+url.hash,'https://us.metamath.org/mpeuni/'):url;
  if(['https:','http:'].includes(target.protocol))window.open(target.href,'_blank','noopener,noreferrer');
}
$('view').addEventListener('click',handleViewClick);
(async()=>{
  const generation=epoch;
  try{
    await refreshDefaults();
    if(generation!==epoch)return; // A visitor already selected their own files.
    const query=new URLSearchParams(location.search);
    const database=query.get('db') || (defaults.has('default:orgerset.mm')?'orgerset.mm':null);
    if(!database){
      $('explorer-controls').open=true;
      status(manifestProblem||'Choose a website-folder database or your own files.',Boolean(manifestProblem));
      return;
    }
    const choice='default:'+database;
    if(!defaults.has(choice))throw new Error('The linked database is not available: '+database);
    $('database').value=choice;
    await selectDatabase(choice);
    if(current&&current.main===database&&!$('status').classList.contains('error')&&query.get('view')==='audit'){
      await openAudit(query.get('definition'));
      if(query.has('definition'))document.getElementById('certificate')?.scrollIntoView();
    }
  }catch(error){$('explorer-controls').open=true;status(error.message,true);}
})();
