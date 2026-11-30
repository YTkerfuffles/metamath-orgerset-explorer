'use strict';
// Browser history holds only tab-local IDs, never database contents or HTML.
globalThis.ExplorerHistory={create({capture,restore,unavailable}){
  let session,entries,current=null,next=0,version=0;
  function reset(){session=Date.now()+':'+Math.random();entries=new Map();current=null;version++;}
  function save(){if(current!==null&&entries.has(current))entries.set(current,capture());}
  function begin(){save();return ++version;}
  function valid(ticket){return ticket===version;}
  function record(ticket){
    if(!valid(ticket))return;
    const first=current===null;current=++next;entries.set(current,capture());
    const state={...history.state,metamathView:{session,id:current}};
    history[first?'replaceState':'pushState'](state,'');
  }
  window.addEventListener('popstate',async event=>{
    save();const ticket=++version,entry=event.state?.metamathView;
    if(entry?.session!==session||!entries.has(entry.id)){current=null;unavailable();return;}
    current=entry.id;
    await restore(entries.get(current),()=>valid(ticket));
  });
  history.scrollRestoration='manual';reset();
  return {begin,valid,record,reset};
}};
