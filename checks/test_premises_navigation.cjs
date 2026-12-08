const assert=require('node:assert/strict');
const fs=require('node:fs');
const vm=require('node:vm');
const path=require('node:path');
const source=fs.readFileSync(path.join(__dirname,'../web/browser-local.js'),'utf8');
new vm.Script(source, {filename:'browser-local.js'});
const nodes={view:{},'trace-theorem':{},'toggle-controls':{insertAdjacentElement(){}}};
let button,restoredScroll,resets=0;
const context=vm.createContext({
  $:id=>nodes[id],active:false,
  ExplorerHistory:{create:()=>({begin:()=>1,record:()=>{}})},
  window:{scrollX:0,scrollY:480,scrollTo:(x,y)=>{restoredScroll=[x,y];}},
  document:{createElement:()=>button={addEventListener:(name,callback)=>{button.click=callback;}}},
  MetamathView:{reset:()=>resets++},status:()=>{},
});
vm.runInContext(source.slice(source.indexOf('let needsReload='),source.indexOf('const reloadButton=')),context);
const result={html:'<h1>Essential premises for original</h1><a data-statement="ax">ax</a>',essential_trace:{theorem:'original'}};
context.rememberPremises(result);
assert.equal(button.hidden,true);
context.rememberPremises({native_html:'premise'});
assert.equal(button.hidden,false);
assert.equal(button.textContent,'Back to essential premises for original');
// Following more statement links must retain the originating trace.
context.rememberPremises({native_html:'another statement'});
nodes['trace-theorem'].value='another-theorem';
context.active=true;button.click();assert.equal(resets,0);
context.active=false;button.click();
assert.equal(nodes.view.innerHTML,result.html);
assert.equal(nodes['trace-theorem'].value,'original');
assert.deepEqual(restoredScroll,[0,480]);
assert.equal(button.hidden,true);
assert.equal(resets,1);
// A later trace replaces the destination with its own theorem and list.
context.rememberPremises({html:'second list',essential_trace:{theorem:'second'}});
context.rememberPremises({native_html:'second premise'});
button.click();assert.equal(nodes.view.innerHTML,'second list');
assert.equal(nodes['trace-theorem'].value,'second');
console.log('Premises navigation restores the original results, theorem, and scroll after multiple links; busy actions are blocked.');
