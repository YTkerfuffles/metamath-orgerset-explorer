const assert=require('node:assert/strict');
const fs=require('node:fs');
const vm=require('node:vm');
const source=fs.readFileSync(require('node:path').join(__dirname,'../web/view-history.js'),'utf8');
let pop,screen={page:'contents',y:0},missing=0,index=0;
const stack=[{external:'initial site entry'}];
const history={
  get state(){return stack[index];},
  replaceState(state){stack[index]=state;},
  pushState(state){stack.splice(++index);stack.push(state);}
};
const context=vm.createContext({history,window:{addEventListener:(name,callback)=>{assert.equal(name,'popstate');pop=callback;}}});
vm.runInContext(source,context);
const navigation=context.ExplorerHistory.create({
  capture:()=>({...screen}),
  restore:async(saved,valid)=>{if(valid())screen={...saved};},
  unavailable:()=>missing++
});
function visit(page){const ticket=navigation.begin();screen={page,y:0};navigation.record(ticket);}
async function move(delta){index+=delta;assert.ok(index>=0&&index<stack.length);await pop({state:stack[index]});}
(async()=>{
  visit('contents');visit('theorem A');screen.y=450;
  visit('theorem B');visit('essential premises for B');screen.y=900;
  visit('axiom');
  assert.equal(stack.length,5,'initial page replaces the existing site entry');
  assert.equal(JSON.stringify(history.state).includes('axiom'),false,'history state contains IDs only');
  await move(-1);assert.deepEqual(screen,{page:'essential premises for B',y:900});
  await move(-1);assert.equal(screen.page,'theorem B');
  await move(-1);assert.deepEqual(screen,{page:'theorem A',y:450});
  await move(1);assert.equal(screen.page,'theorem B');
  visit('theorem C');assert.equal(index,3);assert.equal(stack.length,4,'new navigation discards the forward branch');
  const pending=navigation.begin();await move(-1);
  assert.equal(navigation.valid(pending),false,'Back invalidates pending page renders');
  navigation.record(pending);assert.equal(stack.length,4,'late responses do not create history entries');
  await move(1);assert.equal(screen.page,'theorem C');
  navigation.reset();visit('new database contents');
  await move(-1);assert.equal(missing,1,'old database views cannot be restored into a different database');
  console.log('Browser history restores theorem/premise views and scroll, supports Forward and branching, and rejects stale renders and database sessions.');
})().catch(error=>{console.error(error);process.exitCode=1;});
