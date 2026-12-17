'use strict';
// Keep large proof tables and the reference lists out of the live document
// until needed. This also keeps the audit search field responsive on phones.
globalThis.AuditReader = (() => {
  const indexes = '<!--audit-index-->';
  const begin = '<!--proof-start-->', end = '<!--proof-end-->';
  const stepNumber = id => Number(/^step-(\d+)$/.exec(id)?.[1]);
  const readers = new WeakMap();

  function render(view, result) {
    const [content,...sections] = result.html.split(indexes);
    const state = result.reader ??= {page:0, open:{}, jumps:[]};
    const start = content.indexOf(begin), stop = content.indexOf(end);
    const pages = start < 0 ? [] : content.slice(start+begin.length,stop).split('<!--proof-page-->');
    view.innerHTML = !pages.length ? content : content.slice(0,start)+pages[state.page]+content.slice(stop+end.length);

    // Leave the definition index out of the DOM until the reader opens it.
    for (const section of sections) {
      const heading = /^<h2 id="([a-z-]+)">([^<]+)<\/h2>/.exec(section);
      if (!heading) throw new Error('The audit index is incomplete. Please reload the database.');
      const group = document.createElement('details'), summary = document.createElement('summary');
      group.id = heading[1];
      group.className = 'audit-section';
      summary.textContent = heading[2];
      group.append(summary);
      const fill = () => {
        if (group.open && !group.lastElementChild.matches('div')) {
          const body = document.createElement('div');
          body.innerHTML = section.slice(heading[0].length);
          group.append(body);
        }
      };
      group.open = !!state.open[group.id];
      group.addEventListener('toggle', () => {state.open[group.id]=group.open; fill();});
      fill();
      view.append(group);
    }
    const reader = view.querySelector('.audit-reader');
    for (const button of view.querySelectorAll('[data-proof-back]')) {
      if (result.parentLabel) button.textContent = '← Back to '+result.parentLabel;
      button.addEventListener('click',()=>history.back());
    }
    const table = reader?.querySelector('.certificate-proof');
    const keepDisclosures = () => {
      if (!reader) return;
      let i = 0;
      for (const details of reader.querySelectorAll(':scope > details, .step-info')) {
        const key = details.closest('.proof-line')?.id || 'info-'+i++;
        if (details.dataset.remembered) continue;
        details.dataset.remembered = 'yes';
        if (state.open[key]) details.open = true;
        details.addEventListener('toggle',()=>{state.open[key]=details.open;});
      }
    };
    keepDisclosures();
    const jumps = state.jumps;
    let showPage;
    if (table) {
      const pager = document.createElement('div');
      pager.className='proof-pager';
      table.before(pager);
      if (pages.length>1) {
        const select = document.createElement('select');
        select.setAttribute('aria-label','Proof steps to display');
        const starts = pages.map(part=>Number(/id="step-(\d+)"/.exec(part)[1]));
        const total = starts.at(-1)+pages.at(-1).split('class="proof-line"').length-2;
        for (const [i,n] of starts.entries()) {
          select.add(new Option('Steps '+n+'–'+((starts[i+1]||total+1)-1)+' of '+total,String(i)));
        }
        select.selectedIndex=state.page;
        pager.append(select);
        const change = index => {
          if (index===state.page) return;
          state.page=index;
          select.selectedIndex=index;
          table.tBodies[0].innerHTML=pages[index];
          keepDisclosures();
          sync();
        };
        showPage = n => {
          const next = starts.findIndex(first=>first>n);
          change((next<0 ? pages.length : next)-1);
        };
        const sync = () => {
          for (const button of reader.querySelectorAll('[data-shift]')) {
            const next=state.page+Number(button.dataset.shift);
            button.disabled=next<0 || next>=pages.length;
          }
        };
        const move = index => {
          change(index);
          pager.scrollIntoView({block:'start'});
        };
        select.addEventListener('change',()=>move(select.selectedIndex));
        const footer = document.createElement('div');
        footer.className='proof-pager';
        table.after(footer);
        for(const bar of [pager,footer]) {
          for (const diff of [-1,1]) {
            const button=document.createElement('button');
            button.type='button';
            button.dataset.shift=diff;
            button.textContent=diff<0?'Previous':'Next';
            button.addEventListener('click',()=>move(state.page+diff));
            bar.append(button);
          }
        }
        sync();
      }
      const back = document.createElement('button');
      back.type='button';
      back.className='return-step';
      back.addEventListener('click',()=>jump(jumps.pop()));
      const refresh = () => {
        if (!jumps.length) {back.remove();return;}
        back.textContent='↩ Return';
        const cell=table.querySelector('.step-target .proof-expression');
        if (cell) cell.append(back);
      };
      function jump(n) {
        if (!n) return;
        if (showPage) showPage(n);
        table.querySelector('.step-target')?.classList.remove('step-target');
        const target=table.querySelector('#step-'+n);
        target?.classList.add('step-target');
        state.highlight=n;
        refresh();
        target?.scrollIntoView({block:'center'});
      }
      if (state.highlight) {
        table.querySelector('#step-'+state.highlight)?.classList.add('step-target');
        refresh();
      }
      readers.set(view,(id,source)=>{
        const n=stepNumber(id);
        if (!n) return false;
        const from=stepNumber(source.closest('.proof-line')?.id);
        if (from) jumps.push(from);
        else jumps.length=0;
        jump(n);
        return true;
      });
    } else readers.delete(view);
  }
  function follow(view,id,link) {
    return view.querySelector('.audit-reader') && readers.get(view)?.(id,link);
  }
  return {render,follow};
})();
