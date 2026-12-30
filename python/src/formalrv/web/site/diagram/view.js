// The drawing as a part of a page: a toolbar, the drawing, a readout of the
// statement under the pointer, and links both ways between a shape and its
// source line. Browser only; the drawing itself comes from ./index.js.
import {layerNames,renderDiagram} from './index.js';

const escape=value=>String(value??'').replace(/[&<>"]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
const stored=key=>{try{return localStorage.getItem(key);}catch{return null;}};
const keep=(key,value)=>{try{localStorage.setItem(key,value);}catch{}};

// ── Drawing, cached ──────────────────────────────────────────────────────
// At most this many statements are drawn without being asked for.
export const DRAW_LIMIT=2500;
const cache=new Map(),forced=new Map();
// `notes`: {key, annotate, title} for a lane of notes above the wires; the key names them in the cache.
function draw(text,layer,notes=null){
 const key=`${layer}\0${text}`,force=forced.get(key)??null,id=`${key}\0${force?[...force].join(','):''}\0${notes?.key??''}`;
 if(cache.has(id)){const hit=cache.get(id);cache.delete(id);cache.set(id,hit);return hit;}
 let result;
 try{result=renderDiagram(text,layer,{limit:DRAW_LIMIT,force,annotate:notes?.annotate??null,laneTitle:notes?.title});}
 catch(error){result={html:`<p class="dg-empty">This program could not be drawn (${escape(error.message)}). The text view shows it in full.</p>`,units:0,codes:0,statements:0,unknown:0,deferred:0,issues:[],failed:true};}
 cache.set(id,result);if(cache.size>8)cache.delete(cache.keys().next().value);
 return result;
}

// ── Zoom ─────────────────────────────────────────────────────────────────
const ZOOMS=[.6,.75,.9,1,1.25,1.5,2];
let zoom=Number(stored('formalrv.diagram.zoom'))||1;
function applyZoom(root){
 for(const svg of root.querySelectorAll('svg.dg')){
  if(!svg.dataset.w){svg.dataset.w=svg.getAttribute('width');svg.dataset.h=svg.getAttribute('height');}
  svg.setAttribute('width',String(Math.round(svg.dataset.w*zoom)));svg.setAttribute('height',String(Math.round(svg.dataset.h*zoom)));
 }
 const out=root.querySelector('[data-zoom-value]');if(out)out.textContent=`${Math.round(zoom*100)}%`;
 for(const button of root.querySelectorAll('[data-zoom]'))button.disabled=button.dataset.zoom==='-'?zoom<=ZOOMS[0]:zoom>=ZOOMS.at(-1);
}

/** The markup of a drawing with its toolbar and readout. Call `wireDiagram` on its parent afterwards. */
export function diagramHTML(text,layer,{label='Program',notes=null}={}){
 const result=draw(text,layer,notes);
 const count=(n,word)=>`${n.toLocaleString('en-US')} ${word}${n===1?'':'s'}`;
 const summary=[layerNames[layer],result.units>1?count(result.units,'unit'):'',result.codes?count(result.codes,'code'):'',count(result.statements,'statement'),result.unknown?`${result.unknown} not recognised`:''].filter(Boolean).join(' · ');
 return `<div class="diagram-view" data-layer="${layer}" tabindex="0" role="region" aria-label="Diagram of ${escape(label)}">
<div class="diagram-tools"><span class="diagram-summary">${escape(summary)}</span><a class="diagram-help" href="/learn/diagrams/#${layer}" target="_blank" rel="noopener">How to read it</a><span class="diagram-zoom" role="group" aria-label="Zoom"><button type="button" data-zoom="-" aria-label="Zoom out">−</button><output data-zoom-value>100%</output><button type="button" data-zoom="+" aria-label="Zoom in">+</button></span></div>
<div class="diagram-body">${result.html}</div>
<p class="diagram-readout" aria-live="polite"><span class="readout-hint">Point at a shape to read its statement.</span></p></div>`;
}

// ── Linking ──────────────────────────────────────────────────────────────
const marks=root=>root.querySelectorAll('.dg-op,.dg-block,.dg-chip,.dg-heading[data-line]');
// A frame answers to its header line; a statement to every line it spans.
const holds=(el,line)=>{const from=Number(el.dataset.line),to=el.classList.contains('dg-block')||el.classList.contains('dg-heading')?from:Number(el.dataset.end??from);return line>=from&&line<=to;};
/** Light the shapes drawn for a source line; returns the first one. */
export function lightLine(root,line){
 let first=null;
 for(const el of marks(root)){const on=line!=null&&holds(el,line);el.classList.toggle('is-lit',on);if(on&&!first)first=el;}
 return first;
}
const describe=el=>{
 const tip=el.querySelector(':scope>title')?.textContent??el.getAttribute('title')??'';
 const match=/^(\d+):\s*([\s\S]*)$/.exec(tip);
 return match?{line:Number(match[1]),text:match[2]}:{line:Number(el.dataset.line),text:tip||el.textContent.trim()};
};
function reveal(el){
 const box=el.closest('.dg-scroll');
 if(box&&el.getBoundingClientRect){const a=el.getBoundingClientRect(),b=box.getBoundingClientRect();if(a.left<b.left+20||a.right>b.right-20)box.scrollLeft+=a.left-b.left-b.width/3;}
 el.closest('.dg-unit')?.scrollIntoView({block:'nearest'});
}

/**
 * Make the drawing inside `root` live.
 * `codeRoot`: an element whose `[data-line]` children are the source lines (optional).
 * `onPick(line)`: a shape was clicked. `redraw()`: the drawing must be rebuilt (a unit was asked for).
 */
export function wireDiagram(root,{text,layer,codeRoot=null,onPick=null,redraw=null,markLine=null}={}){
 const view=root.querySelector('.diagram-view');if(!view)return {light:()=>{}};
 const readout=view.querySelector('.diagram-readout');
 applyZoom(view);
 let pinned=null;
 const codeLines=line=>codeRoot?[...codeRoot.querySelectorAll(`[data-line="${line}"]`)]:[];
 const show=el=>{
  for(const row of codeRoot?.querySelectorAll('.is-linked')??[])row.classList.remove('is-linked');
  if(!el){readout.innerHTML=pinned?readout.dataset.pinned:'<span class="readout-hint">Point at a shape to read its statement.</span>';if(pinned)for(const row of codeLines(pinned))row.classList.add('is-linked');lightLine(view,pinned);return;}
  const {line,text:statement}=describe(el);
  readout.innerHTML=`<span class="readout-line">line ${line}</span><code>${escape(statement)}</code>`;
  lightLine(view,line);
  for(const row of codeLines(line))row.classList.add('is-linked');
 };
 const pin=(line,{scrollCode=true,scrollShape=false}={})=>{
  pinned=line;const first=lightLine(view,line);
  if(first){const {text:statement}=describe(first);readout.dataset.pinned=`<span class="readout-line">line ${line}</span><code>${escape(statement)}</code>`;readout.innerHTML=readout.dataset.pinned;if(scrollShape)reveal(first);}
  for(const row of codeRoot?.querySelectorAll('.is-linked')??[])row.classList.remove('is-linked');
  const rows=codeLines(line);for(const row of rows)row.classList.add('is-linked');
  if(scrollCode&&rows[0])rows[0].scrollIntoView({block:'nearest'});
  return first;
 };
 view.addEventListener('pointerover',event=>{const el=event.target.closest('.dg-op,.dg-block,.dg-chip,.dg-heading[data-line]');if(el&&view.contains(el))show(el);});
 view.addEventListener('pointerleave',()=>show(null));
 view.addEventListener('focusin',event=>{const el=event.target.closest?.('.dg-op,.dg-block');if(el)show(el);});
 view.addEventListener('click',event=>{
  const zoomButton=event.target.closest('[data-zoom]');
  if(zoomButton){const at=ZOOMS.findIndex(z=>z>=zoom-1e-6),next=ZOOMS[Math.min(ZOOMS.length-1,Math.max(0,(at<0?3:at)+(zoomButton.dataset.zoom==='+'?1:-1)))];zoom=next;keep('formalrv.diagram.zoom',String(zoom));applyZoom(view);return;}
  const more=event.target.closest('[data-draw-unit]');
  if(more&&text!=null){const key=`${layer}\0${text}`;if(!forced.has(key))forced.set(key,new Set());forced.get(key).add(Number(more.dataset.drawUnit));redraw?.();return;}
  const el=event.target.closest('.dg-op,.dg-block,.dg-chip,.dg-heading[data-line]');
  if(!el||!view.contains(el))return;
  const {line}=describe(el);pin(line);onPick?.(line);
 });
 if(codeRoot){
  codeRoot.addEventListener('pointerover',event=>{const row=event.target.closest('[data-line]');if(row&&codeRoot.contains(row))lightLine(view,Number(row.dataset.line));});
  codeRoot.addEventListener('pointerleave',()=>lightLine(view,pinned));
  codeRoot.addEventListener('click',event=>{const row=event.target.closest('[data-line]');if(row&&codeRoot.contains(row))pin(Number(row.dataset.line),{scrollCode:false,scrollShape:true});});
 }
 if(markLine!=null)pin(markLine,{scrollCode:false,scrollShape:true});
 // For a caller that follows something else (an editor's cursor).
 return {light:line=>{if(line===pinned)return;pin(line,{scrollCode:false,scrollShape:true});}};
}
