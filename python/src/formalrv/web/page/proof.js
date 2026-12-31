// A proof of Lean: the program with its assertions or the derivation, in the notation of Hoare or of Dirac,
// with every step linked to the circuit, to the program text and to an explanation.
import {diagramHTML,wireDiagram} from '/diagram/view.js';

const escape=value=>String(value??'').replace(/[&<>"]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
const SHAPES='.dg-op,.dg-block';
const KEYWORDS=/\b(program|params|for|when|measure|if|else|ctrl)\b/g;

export function main(root,{proofs,holds,view='outline',style='hoare'}){
 const page=document.createElement('main');page.className='pf';root.append(page);
 const state={at:0,trail:[],view,style,chosen:null,pinned:null};

 const number=n=>n?`<span class="pf-number">${escape(n)}</span>`:'';
 const reasonHTML=reason=>{
  if(!reason)return '';
  const facts=reason.facts.map(n=>`<button type="button" class="pf-ref" data-step="${escape(n)}">${escape(n)}</button>`).join(' ');
  if(reason.kind==='lean')return `<span class="pf-by">Lean${reason.theorems.length?`: ${escape(reason.theorems.join(', '))}`:''}</span>`;
  const name=reason.opens!=null
   ?`<button type="button" class="pf-lemma" data-open="${reason.opens}">${escape(reason.text)} ›</button>`
   :`<span class="${reason.kind==='rule'?'pf-rule':'pf-by'}">${escape(reason.text)}</span>`;
  return `${name} ${facts}`;
 };
 const outlineHTML=proof=>{
  const row=line=>`<div class="pf-line is-${line.kind}"${line.number?` data-step="${escape(line.number)}" tabindex="0"`:''}${line.source?` data-from="${line.source[0]}" data-to="${line.source[1]}"`:''}>
<span class="pf-gutter">${number(line.number)}</span><span class="pf-body" style="--depth:${line.depth}">${line.kind==='program'&&state.style==='dirac'?'<span class="pf-arrow">↓</span>':''}${line[state.style]}</span><span class="pf-reason">${reasonHTML(line.reason)}</span></div>`;
  const steps=proof.lines.findIndex(line=>line.kind==='fact');
  const main=steps<0?proof.lines:proof.lines.slice(0,steps),facts=steps<0?[]:proof.lines.slice(steps);
  return `<div class="pf-lines">${main.map(row).join('')}</div>${facts.length?`<h3 class="pf-heading">Facts that the steps need</h3><div class="pf-lines">${facts.map(row).join('')}</div>`:''}`;
 };
 const nodeHTML=(one,cut)=>{
  const label=one.opens!=null?`<button type="button" class="pf-lemma" data-open="${one.opens}">${escape(one.rule)} ›</button>`:`<span class="${one.kind==='rule'?'pf-rule':'pf-by'}">${escape(one.rule)}</span>`;
  const premises=one.premises.map(p=>cut&&p.premises.length?conclusionHTML(p):nodeHTML(p)).join('');
  return `<div class="pf-node"${one.number?` data-step="${escape(one.number)}" tabindex="0"`:''}><div class="pf-premises">${premises}</div><div class="pf-bar"></div><div class="pf-label">${label}</div>${conclusionHTML(one)}</div>`;
 };
 const conclusionHTML=one=>`<div class="pf-conclusion">${number(one.number)}${one[state.style]}${one.side?` <span class="pf-side">${one.side}</span>`:''}</div>`;
 // A derivation wider than the page becomes several: first those of the premises, then the last step.
 const layTree=(box,one)=>{
  const figure=document.createElement('div');figure.className='pf-tree';figure.innerHTML=nodeHTML(one);box.append(figure);
  if(figure.scrollWidth<=box.clientWidth||!one.premises.length)return;
  figure.remove();
  for(const premise of one.premises)if(premise.premises.length)layTree(box,premise);
  figure.innerHTML=nodeHTML(one,true);figure.classList.add('is-cut');box.append(figure);
 };
 const treeHTML=proof=>{
  const names=proof.names.map(one=>`<div class="pf-where-row"><span>${one.name}</span><span>${one[state.style]}</span></div>`).join('');
  return `<div class="pf-trees"></div>${names?`<h3 class="pf-heading">where</h3><div class="pf-where">${names}</div>`:''}`;
 };
 const programHTML=text=>text.split('\n').map((line,i)=>line.trim()?`<span class="pf-code" data-line="${i+1}">${escape(line).replace(KEYWORDS,'<b>$1</b>')}</span>`:'').join('');
 const noteHTML=(proof,line)=>{
  if(!line?.note)return `<p class="pf-hint">Point at a step of the proof, at a gate, or at a line of the program. The step, the gate and the line light up together, and the explanation appears here. The arrow keys go from step to step.</p>`;
  const {note}=line;
  const schema=note.schema?`<div class="pf-schema"><div class="pf-schema-premises">${note.schema.premises.map(p=>`<span>${p}</span>`).join('')||'&nbsp;'}</div><div class="pf-schema-bar"></div><div>${note.schema.conclusion}</div></div>`:'';
  const facts=(line.reason.facts??[]).map(n=>proof.lines.find(other=>other.number===n)).filter(Boolean);
  return `<h3>${number(line.number)} ${escape(note.title)}</h3>
${note.words?`<p>${escape(note.words)}</p>`:''}${schema}
${facts.length?`<h4>Here</h4>${facts.map(f=>`<div class="pf-fact">${number(f.number)}${f[state.style]}</div>`).join('')}`:''}
${note.comment?`<div class="pf-comment"><span class="pf-ai">AI comment, not checked by Lean</span><p>${escape(note.comment)}</p></div>`:''}
${note.theorems.length?`<h4>${line.reason.kind==='lean'||line.reason.kind==='cases'?'Lean uses':'The theorem'}</h4>${note.theorems.map(t=>`<details class="pf-theorem"${note.theorems.length===1?' open':''}><summary>${escape(t.name)}</summary>${t.doc?`<p>${escape(t.doc)}</p>`:''}${t.given?`<div>${t.given}</div>`:''}<div>${t.statement}</div></details>`).join('')}`:''}
${note.lean?`<details class="pf-lean"><summary>In Lean</summary><pre>${escape(note.lean)}</pre></details>`:''}`;
 };

 let steps=[];
 const paint=()=>{
  const proof=proofs[state.at];
  steps=proof.lines.filter(line=>line.number);
  const trail=[...state.trail,state.at].map((at,i,all)=>i===all.length-1?`<b>${escape(proofs[at].name)}</b>`:`<button type="button" data-back="${i}">${escape(proofs[at].name)}</button> › `).join('');
  const option=(name,value,text)=>`<button type="button" data-${name}="${value}" aria-pressed="${state[name]===value}">${text}</button>`;
  page.innerHTML=`<header class="pf-head"><div class="pf-title"><span class="pf-kind">${state.trail.length?'Lemma':'Theorem'}</span> ${trail}<span class="pf-holds">${escape(holds)}</span></div>
${proof.doc?`<p class="pf-doc">${escape(proof.doc)}</p>`:''}<div class="pf-statement">${proof.given?`<span class="pf-given">${proof.given}</span>`:''}<span>${proof.statement[state.style]}</span></div></header>
<section class="pf-program"><div class="pf-drawing">${diagramHTML(proof.program,'prog',{label:proof.name})}</div><div class="pf-text">${programHTML(proof.program)}</div></section>
<div class="pf-tools"><span class="segment">${option('view','outline','Step by step')}${option('view','derivation','Derivation')}</span><span class="segment">${option('style','hoare','Hoare logic')}${option('style','dirac','Dirac notation')}</span>
<span class="pf-walk"><button type="button" data-walk="-1" aria-label="Previous step">‹</button><output></output><button type="button" data-walk="1" aria-label="Next step">›</button></span></div>
<section class="pf-main"><div class="pf-proof">${state.view==='outline'?outlineHTML(proof):treeHTML(proof)}
${proof.notation.length?`<details class="pf-notation"><summary>Notation, from the definitions in Lean</summary><div class="pf-where">${proof.notation.map(([sign,what])=>`<div class="pf-where-row"><span>${sign}</span><span>${what}</span></div>`).join('')}</div></details>`:''}</div>
<aside class="pf-note" aria-live="polite"></aside></section>`;
  if(state.view==='derivation')layTree(page.querySelector('.pf-trees'),proof.tree);
  page.style.setProperty('--program',`${page.querySelector('.pf-program').offsetHeight}px`);
  wireDiagram(page.querySelector('.pf-drawing'),{text:proof.program,layer:'prog'});
  choose(state.pinned&&steps.some(line=>line.number===state.pinned)?state.pinned:null);
 };

 // Light a step everywhere: its line, its place in the derivation, its gates and its program lines.
 const choose=(n,{scroll=false}={})=>{
  state.chosen=n;
  const proof=proofs[state.at],line=steps.find(one=>one.number===n)??null;
  let source=line?.source??null;
  if(line&&!source){const owner=steps.find(one=>one.reason?.facts.includes(n));source=owner?.source??null;}
  for(const el of page.querySelectorAll('[data-step]:not(.pf-ref)'))el.classList.toggle('is-chosen',el.dataset.step===n);
  let shown=false;
  const within=(from,to)=>source&&from<=source[1]&&to>=source[0];
  for(const el of page.querySelectorAll('.pf-code'))el.classList.toggle('is-chosen',Boolean(within(+el.dataset.line,+el.dataset.line)));
  for(const el of page.querySelectorAll(`.pf-drawing :is(${SHAPES})`)){
   const from=+el.dataset.line,block=el.classList.contains('dg-block'),to=block?from:+(el.dataset.end??from);
   const lit=Boolean(within(from,to));el.classList.toggle('is-lit',lit);
   if(lit&&!shown){shown=true;el.scrollIntoView({block:'nearest',inline:'nearest'});}
  }
  page.querySelector('.pf-note').innerHTML=noteHTML(proof,line);
  const at=steps.findIndex(one=>one.number===n);
  page.querySelector('.pf-walk output').textContent=at<0?`${steps.length} steps`:`${at+1} of ${steps.length}`;
  if(scroll)page.querySelector('.pf-proof .is-chosen')?.scrollIntoView({block:'nearest'});
 };
 // The narrowest step whose program lines hold this one.
 const stepAt=line=>steps.filter(one=>one.source&&one.source[0]<=line&&line<=one.source[1]).sort((a,b)=>(a.source[1]-a.source[0])-(b.source[1]-b.source[0]))[0]?.number??null;
 const under=target=>{
  const step=target.closest('.pf-proof [data-step]')??target.closest('.pf-note [data-step]');if(step)return step.dataset.step;
  const code=target.closest('.pf-code');if(code)return stepAt(+code.dataset.line);
  const shape=target.closest(SHAPES);if(shape&&shape.closest('.pf-drawing'))return stepAt(+shape.dataset.line);
  return null;
 };
 const walk=by=>{const at=steps.findIndex(one=>one.number===state.chosen);const next=steps[Math.min(steps.length-1,Math.max(0,at+by))];if(next){state.pinned=next.number;choose(next.number,{scroll:true});}};

 page.addEventListener('pointerover',event=>{const n=under(event.target);if(n&&n!==state.chosen)choose(n);});
 page.addEventListener('focusin',event=>{const n=under(event.target);if(n)choose(n);});
 page.addEventListener('click',event=>{
  const button=event.target.closest('button');
  if(button?.dataset.open!=null){state.trail.push(state.at);state.at=+button.dataset.open;state.pinned=null;paint();return;}
  if(button?.dataset.back!=null){const i=+button.dataset.back;state.at=state.trail[i];state.trail=state.trail.slice(0,i);state.pinned=null;paint();return;}
  if(button?.dataset.view){state.view=button.dataset.view;paint();return;}
  if(button?.dataset.style){state.style=button.dataset.style;paint();return;}
  if(button?.dataset.walk){walk(+button.dataset.walk);return;}
  const n=under(event.target);if(n){state.pinned=n;choose(n);}
 });
 page.addEventListener('keydown',event=>{
  const by={ArrowRight:1,ArrowDown:1,ArrowLeft:-1,ArrowUp:-1}[event.key];
  if(by){event.preventDefault();walk(by);}
 });
 paint();
 if(!page.hasAttribute('tabindex'))page.tabIndex=-1;
 // In a notebook cell, no taller than the proof needs.
 const frame=window.frameElement;
 if(frame)requestAnimationFrame(()=>{frame.style.height=`${Math.min(1100,Math.max(420,page.scrollHeight+4))}px`;});
}
