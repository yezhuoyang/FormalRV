// The pieces the Compiler Explorer and the exercises share: the program editor,
// the step-through view of a compile trace, the diagnostics list, the verdict
// panel and the machine form. Everything here renders a trace; nothing compiles.
import {Compartment,defaultKeymap,drawSelection,EditorState,EditorView,HighlightStyle,highlightActiveLine,highlightActiveLineGutter,history,historyKeymap,indentUnit,indentWithTab,keymap,lineNumbers,lintGutter,setDiagnostics,StreamLanguage,syntaxHighlighting,tags} from '/assets/vendor/codemirror.js';
import {classify,highlight} from '/highlight.js';
import {diagramHTML,wireDiagram} from '/diagram/view.js';
import {declaredBounds,diffLines,diffSummary,errorCodes,formatCount,formatNs,layerInfo,machineOf,previousText,scheduleOf,stageInfo,stepsOf} from './trace-model.js';

export const escape=value=>String(value??'').replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
// `code` in running text.
export const inline=text=>escape(text).replace(/`([^`]+)`/g,'<code>$1</code>');

// ── Editor ───────────────────────────────────────────────────────────────
const tokenNames={keyword:'keyword',operation:'atom',register:'typeName',success:'atom'};
const language=StreamLanguage.define({name:'formalrv',token(stream){
 if(stream.eatSpace())return null;
 if(stream.match(/^(?:#|--|\/\/).*/))return 'comment';
 if(stream.match(/^"(?:\\.|[^"\\])*"/))return 'string';
 const word=stream.match(/^[A-Za-z_][A-Za-z_0-9]*/);
 if(word)return tokenNames[classify(word[0])]??null;
 if(stream.match(/^\d+(?:\.\d+)?/))return 'number';
 stream.next();return null;
}});
const colours=HighlightStyle.define([
 {tag:tags.keyword,color:'#1d4e89',fontWeight:'600'},
 {tag:tags.atom,color:'#006d77',fontWeight:'600'},
 {tag:tags.typeName,color:'#6750a4'},
 {tag:tags.number,color:'#a55a20'},
 {tag:tags.string,color:'#1f7a4d'},
 {tag:tags.comment,color:'#778294',fontStyle:'italic'},
]);
const theme=EditorView.theme({
 '&':{fontSize:'.8125rem',backgroundColor:'#fff',height:'100%'},
 '.cm-content':{fontFamily:'ui-monospace,SFMono-Regular,Menlo,Consolas,monospace',lineHeight:'1.75',padding:'10px 0'},
 '.cm-gutters':{backgroundColor:'#f9fbfe',color:'#8a96a8',border:'0',borderRight:'1px solid #e5eaf1'},
 '.cm-lineNumbers .cm-gutterElement':{padding:'0 10px 0 12px',minWidth:'34px'},
 '.cm-activeLine':{backgroundColor:'#f3f7ff'},
 '.cm-activeLineGutter':{backgroundColor:'#e9f0fd',color:'#1d2939'},
 '&.cm-focused':{outline:'none'},
 '.cm-scroller':{overflow:'auto'},
 '.cm-lintRange-error':{backgroundImage:'none',borderBottom:'2px solid #c2410c'},
});
/**
 * Mount an editor. Returns {getText, setText, setReadOnly, mark, reveal, insert, focus}.
 * `onRun` fires on Ctrl/Cmd+Enter.
 */
export function createEditor(parent,{text='',onChange=()=>{},onRun=()=>{},onCursor=null,readOnly=false,label='Program'}={}){
 const lock=new Compartment();
 let silent=false;
 const view=new EditorView({parent,state:EditorState.create({doc:text,extensions:[
  lineNumbers(),highlightActiveLine(),highlightActiveLineGutter(),drawSelection(),history(),lintGutter(),
  indentUnit.of('  '),EditorState.tabSize.of(2),language,syntaxHighlighting(colours),theme,
  keymap.of([{key:'Mod-Enter',run:()=>{onRun();return true;}},indentWithTab,...defaultKeymap,...historyKeymap]),
  EditorView.contentAttributes.of({'aria-label':label,spellcheck:'false',autocapitalize:'off',autocorrect:'off'}),
  EditorView.updateListener.of(update=>{if(update.docChanged&&!silent)onChange(update.state.doc.toString());if(onCursor&&update.selectionSet&&!update.docChanged&&update.view.hasFocus)onCursor(update.state.doc.lineAt(update.state.selection.main.head).number);}),
  lock.of([EditorState.readOnly.of(readOnly),EditorView.editable.of(!readOnly)]),
 ]})});
 return {
  view,
  getText:()=>view.state.doc.toString(),
  setText(next){silent=true;view.dispatch({changes:{from:0,to:view.state.doc.length,insert:next}});view.dispatch(setDiagnostics(view.state,[]));silent=false;},
  setReadOnly(value){view.dispatch({effects:lock.reconfigure([EditorState.readOnly.of(value),EditorView.editable.of(!value)])});},
  // Underline the lines that diagnostics name.
  mark(items){
   const doc=view.state.doc;
   view.dispatch(setDiagnostics(view.state,items.filter(d=>d.line>=1&&d.line<=doc.lines).map(d=>{const line=doc.line(d.line);const from=line.from+(line.text.length-line.text.trimStart().length);return {from,to:Math.max(from+1,line.to),severity:d.severity==='info'?'info':'error',message:d.message};})));
  },
  reveal(lineNumber,{focus=true}={}){const doc=view.state.doc;if(lineNumber<1||lineNumber>doc.lines)return;const line=doc.line(lineNumber);view.dispatch({selection:{anchor:line.from},effects:EditorView.scrollIntoView(line.from,{y:'center'})});if(focus)view.focus();},
  insert(snippet){view.dispatch(view.state.replaceSelection(snippet));view.focus();},
  focus:()=>view.focus(),
 };
}
// The source language uses a few symbols a keyboard lacks.
export const symbols={prog:['≤','≥','≠','↦','⊕','∀','∧','⟩','·'],qppm:['⊕','∧'],qec:['¬','⊕','∧'],sysprog:['µ','⊕','∧']};
export function renderSymbols(container,layer,editor){
 container.innerHTML=`<span class="symbol-label">Insert</span>`+(symbols[layer]??[]).map(s=>`<button type="button" class="symbol-key" data-symbol="${s}" aria-label="Insert ${s}">${s}</button>`).join('');
 container.onclick=event=>{const key=event.target.closest('[data-symbol]');if(key)editor.insert(key.dataset.symbol);};
}

// ── Program text, with an optional diff ──────────────────────────────────
function codeRows(text,{before=null,markLine=null}={}){
 if(before==null)return {html:text.split('\n').map((line,i)=>`<div class="code-line${markLine===i+1?' is-marked':''}" data-line="${i+1}"><span class="ln">${i+1}</span><span class="sign"></span><span class="lc">${highlight(line)||' '}</span></div>`).join(''),summary:null};
 const rows=diffLines(before,text);
 return {summary:diffSummary(rows),html:rows.map(r=>`<div class="code-line ${r.type==='add'?'is-added':r.type==='del'?'is-removed':''}${r.b!=null&&markLine===r.b?' is-marked':''}"${r.b!=null?` data-line="${r.b}"`:''}><span class="ln">${r.b??''}</span><span class="sign">${r.type==='add'?'+':r.type==='del'?'−':''}</span><span class="lc">${highlight(r.text)||' '}</span></div>`).join('')};
}

// ── Step-through view ────────────────────────────────────────────────────
const statusWord={ok:'done',failed:'refused',skipped:'not run',unknown:'not reached'};
function timelineHTML(steps,currentKey){
 const groups=[];let group=null;
 for(const step of steps){
  if(step.kind==='source'){groups.push({title:'Input',steps:[step]});continue;}
  if(!group||group.stage!==step.stage){group={stage:step.stage,title:stageInfo[step.stage].title,steps:[]};groups.push(group);}
  group.steps.push(step);
 }
 return groups.map(g=>`<div class="tl-group"><span class="tl-title">${escape(g.title)}</span><div class="tl-steps">${g.steps.map(step=>{
  const printed=step.text!=null||step.kind==='verdict';
  const label=step.kind==='source'?layerInfo[step.layer].ext:step.kind==='output'?layerInfo[step.layer].ext:step.kind==='verdict'?'VM':step.passId;
  return `<button type="button" class="tl-step tl-${step.kind}${printed?'':' is-quiet'}${step.status==='failed'?' is-failed':''}" data-step="${escape(step.key)}" aria-current="${step.key===currentKey?'step':'false'}" title="${escape(step.title)}${printed?'':' — not printed by the compiler'}">${escape(label)}</button>`;
 }).join('')}</div></div>`).join('');
}
function verdictStepHTML(trace){
 const r=trace.result,vm=trace.stages.find(s=>s.id==='vm'),v=vm?.verdict;
 if(!v)return `<div class="step-note"><p>The resource VM did not run.</p></div>`;
 const head=r.ok?`<p class="verdict-line is-good"><strong>RESOURCE_VALIDATED</strong> — the schedule fits the machine and its own bounds.</p>`:`<p class="verdict-line is-bad"><strong>${escape(r.code??r.status)}</strong> — ${escape(v.message??'refused')}</p>${errorCodes[r.code]?`<p>${escape(errorCodes[r.code])}</p>`:''}`;
 return `<div class="step-note">${head}${v.scope?`<p class="step-scope"><strong>What this check covers.</strong> ${escape(v.scope)}</p>`:''}</div>`;
}
// ── Text, diagram, or both ───────────────────────────────────────────────
// One choice for every program view on the site, kept between visits.
const VIEWS=[['text','Text'],['diagram','Diagram'],['both','Both']];
const storedView=()=>{try{const v=localStorage.getItem('formalrv.view');return VIEWS.some(([id])=>id===v)?v:'both';}catch{return 'both';}};
let viewMode=storedView();
const viewSwitch=()=>`<span class="view-switch" role="group" aria-label="Show the program as">${VIEWS.map(([id,name])=>`<button type="button" data-view="${id}" aria-pressed="${id===viewMode}">${name}</button>`).join('')}</span>`;
/**
 * A program as text, as a drawing, or as both, with shapes and lines linked.
 * `rows` is the prepared text (see codeRows). `textElsewhere`: the text is already on screen
 * (in an editor), so "both" shows the drawing alone and `onPick(line)` points at that text.
 */
function programBody(text,layer,rows,{label,textElsewhere=false}){
 const drawing=viewMode!=='text',listing=viewMode==='text'||(viewMode==='both'&&!textElsewhere);
 return `<div class="step-body is-${drawing&&listing?'both':drawing?'diagram':'text'}">${drawing?diagramHTML(text,layer,{label}):''}${listing?`<div class="code-view" tabindex="0" role="region" aria-label="${escape(label)}">${rows.html}</div>`:''}</div>`;
}
// Scroll positions survive a redraw of the same step.
const scrollState=root=>[...root.querySelectorAll('.code-view,.diagram-body,.dg-scroll')].map(el=>[el.scrollLeft,el.scrollTop]);
const restoreScroll=(root,saved)=>{[...root.querySelectorAll('.code-view,.diagram-body,.dg-scroll')].forEach((el,i)=>{if(saved[i]){el.scrollLeft=saved[i][0];el.scrollTop=saved[i][1];}});};
function wireBody(root,{text,layer,markLine,onPick,repaint,identity}){
 const saved=root.dataset.identity===identity?JSON.parse(root.dataset.scroll||'[]'):[];
 root.dataset.identity=identity;
 const link=wireDiagram(root,{text,layer,codeRoot:root.querySelector('.code-view'),onPick,redraw:repaint,markLine});
 restoreScroll(root,saved);root.dataset.scroll=JSON.stringify(scrollState(root));
 if(!root.dataset.scrollWired){root.dataset.scrollWired='1';root.addEventListener('scroll',()=>{root.dataset.scroll=JSON.stringify(scrollState(root));},{capture:true,passive:true});}
 return link;
}
function pickView(root,event,repaint){
 const button=event.target.closest('[data-view]');if(!button)return false;
 viewMode=button.dataset.view;try{localStorage.setItem('formalrv.view',viewMode);}catch{}
 repaint();root.querySelector(`[data-view="${viewMode}"]`)?.focus();return true;
}

/**
 * Draw the stepper into `root`. `state` is {key, diff}; `onSelect(key)` and `onDiff(bool)` report changes.
 * `draft` ({text, layer}) replaces the Input step with what is in the editor now; `textElsewhere` says the
 * Input's text is already on screen; `onPick(line, step)` reports a clicked shape.
 * Returns the steps, so a caller can move with next/previous, and `light(line)` to point at a shape.
 */
export function renderStepper(root,trace,state,options){
 const {onSelect,onDiff,markLine=null,draft=null,textElsewhere=false,onPick=null}=options;
 const steps=stepsOf(trace);
 let index=steps.findIndex(s=>s.key===state.key);if(index<0)index=0;
 const edited=steps[index].kind==='source'&&draft!=null;
 const step=edited?{...steps[index],text:draft.text,layer:draft.layer}:steps[index];
 const printed=steps.map((s,i)=>s.text!=null||s.kind==='verdict'?i:-1).filter(i=>i>=0);
 const at=printed.indexOf(index),prevIndex=printed.filter(i=>i<index).at(-1),nextIndex=printed.find(i=>i>index);
 const prior=step.text!=null&&step.kind!=='source'?previousText(steps,index):null;
 // A diff is meaningful inside one stage; across stages the language changes.
 const comparable=prior&&prior.stage===step.stage;
 const showDiff=state.diff&&comparable;
 let body='',note='';
 if(step.kind==='verdict')body=verdictStepHTML(trace);
 else if(step.text==null){
  const next=steps.slice(index+1).find(s=>s.text!=null);
  body=`<div class="step-note"><p>${step.status==='skipped'?'This stage did not run.':step.status==='unknown'?'The compiler stopped in this stage; it does not report which pass refused the program.':'The compiler runs this pass but cannot print its result yet.'}</p>${next&&step.status==='ok'?`<p><button type="button" class="text-button" data-step="${escape(next.key)}">Go to the next printed result: ${escape(next.title)}</button></p>`:''}</div>`;
 }else{
  const rows=codeRows(step.text,{before:showDiff?prior.text:null,markLine});
  if(showDiff)note=rows.summary.changed?`<span class="diff-count"><b class="plus">+${rows.summary.added}</b> <b class="minus">−${rows.summary.removed}</b> lines against ${escape(prior.title)}</span>`:`<span class="diff-count">No change from ${escape(prior.title)}</span>`;
  else if(prior&&!comparable)note=`<span class="diff-count">New language: ${escape(layerInfo[step.layer].name)}</span>`;
  else if(edited)note='<span class="diff-count is-edited">As in the editor now · not compiled</span>';
  body=programBody(step.text,step.layer,rows,{label:step.title,textElsewhere:textElsewhere&&step.kind==='source'});
 }
 const lines=step.text!=null?step.text.split('\n').length:null;
 root.innerHTML=`<div class="timeline" role="group" aria-label="Compile steps">${timelineHTML(steps,step.key)}</div>
<div class="step-bar"><div class="step-nav"><button type="button" class="icon-button" data-move="prev" aria-label="Previous step" ${prevIndex==null?'disabled':''}>‹</button><span class="step-count">${at>=0?`Step ${at+1} of ${printed.length}`:'Not printed'}</span><button type="button" class="icon-button" data-move="next" aria-label="Next step" ${nextIndex==null?'disabled':''}>›</button></div>
<div class="step-title"><h3>${escape(step.title)}${step.stage&&step.kind!=='verdict'?` <span class="step-stage">${escape(stageInfo[step.stage].tool)}</span>`:''}</h3><p>${inline(step.purpose)}</p></div>
<label class="diff-toggle"><input type="checkbox" data-diff ${state.diff?'checked':''} ${comparable?'':'disabled'}> Show changes</label></div>
<div class="step-meta">${lines!=null?`<span>${formatCount(lines)} lines</span>`:''}${note}<span class="step-status is-${step.status}">${statusWord[step.status]??step.status}</span>${step.text!=null?viewSwitch():''}</div>
${body}`;
 const repaint=()=>renderStepper(root,trace,state,options);
 root.onclick=event=>{
  if(pickView(root,event,repaint))return;
  const move=event.target.closest('[data-move]');
  if(move){const target=move.dataset.move==='prev'?prevIndex:nextIndex;if(target!=null)onSelect(steps[target].key);return;}
  const pick=event.target.closest('[data-step]');if(pick)onSelect(pick.dataset.step);
 };
 root.onchange=event=>{if(event.target.matches('[data-diff]'))onDiff(event.target.checked);};
 const link=step.text!=null?wireBody(root,{text:step.text,layer:step.layer,markLine,repaint,identity:`${step.key}\0${viewMode}`,onPick:line=>onPick?.(line,step)}):{light:()=>{}};
 const marked=root.querySelector('.is-marked');if(marked)marked.scrollIntoView({block:'center'});
 return {steps,index,light:link.light,prevKey:prevIndex!=null?steps[prevIndex].key:null,nextKey:nextIndex!=null?steps[nextIndex].key:null};
}
/** A program that has no compile yet: the same text / diagram view, without steps. */
export function renderProgram(root,text,layer,{title='Your program',note='Not compiled yet',textElsewhere=false,onPick=null}={}){
 const lines=text.split('\n').length;
 root.innerHTML=`<div class="step-bar"><div class="step-title"><h3>${escape(title)}</h3><p>${escape(layerInfo[layer].name)} · drawn from the text in the editor.</p></div></div>
<div class="step-meta"><span>${formatCount(lines)} lines</span><span class="diff-count is-edited">${escape(note)}</span>${viewSwitch()}</div>
${programBody(text,layer,codeRows(text),{label:title,textElsewhere})}`;
 const repaint=()=>renderProgram(root,text,layer,{title,note,textElsewhere,onPick});
 root.onclick=event=>{pickView(root,event,repaint);};root.onchange=null;
 return wireBody(root,{text,layer,markLine:null,repaint,identity:`draft\0${viewMode}`,onPick});
}
// The step whose text is the given layer's file (for "go to line N of the .qec file").
export const stepKeyForLayer=(trace,layer)=>layer===trace.source.layer?'source':stepsOf(trace).find(s=>s.kind==='output'&&s.layer===layer)?.key??'source';

// ── Diagnostics ──────────────────────────────────────────────────────────
export function renderDiagnostics(root,trace,{onJump}){
 const items=trace.diagnostics;
 if(!items.length){root.innerHTML='';root.hidden=true;return;}
 root.hidden=false;
 root.innerHTML=`<h3>${items.some(d=>d.severity==='error')?'The compiler stopped':'Note'}</h3><ul>${items.map((d,i)=>{
  const tool=stageInfo[d.stage]?.tool??d.stage;
  const where=d.line&&d.layer?`<button type="button" class="text-button" data-jump="${i}">${escape(layerInfo[d.layer].ext)} line ${d.line}</button>`:'';
  return `<li class="diag is-${d.severity}"><span class="diag-tool">${escape(tool)}</span><span class="diag-text">${d.code?`<code>${escape(d.code)}</code> `:''}${escape(d.message)}${d.code&&errorCodes[d.code]?`<small>${escape(errorCodes[d.code])}</small>`:''}</span>${where}</li>`;
 }).join('')}</ul>`;
 root.onclick=event=>{const jump=event.target.closest('[data-jump]');if(jump)onJump(items[Number(jump.dataset.jump)]);};
}

// ── Verdict panel ────────────────────────────────────────────────────────
const serviceNames={max_parallel_gates:'Gates at once',factories:'Factories in use',decoders:'Decoders in use',classical_data_bandwidth:'Classical data (bits/µs)',qubit_routing_bandwidth:'Routing (qubits/µs)',ancilla_bandwidth:'Ancilla preparation (qubits/µs)'};
function capacityRows(trace){
 const v=trace.stages.find(s=>s.id==='vm')?.verdict;if(!v?.machine||!trace.result.ok)return [];
 const rows=[{name:'Physical qubits',used:trace.result.peakQubits,capacity:v.machine.qubits}];
 for(const [key,name] of Object.entries(serviceNames))rows.push({name,used:trace.result.services?.[key]??0,capacity:v.machine[key]});
 return rows.filter(r=>r.capacity!=null);
}
function scheduleHTML(trace){
 const text=trace.layers.sysprog;if(!text)return '';
 const s=scheduleOf(text);if(!s||!s.events.length||s.end<=0)return '';
 const shown=s.events.slice().sort((a,b)=>a.start-b.start||a.line-b.line).slice(0,48);
 const more=s.events.length-shown.length;
 const caveat=[s.loops?`${s.loops} loop${s.loops>1?'s':''}`:'',s.calls?`${s.calls} gadget call${s.calls>1?'s':''}`:'',s.symbolic?`${s.symbolic} statement${s.symbolic>1?'s':''} inside them`:''].filter(Boolean).join(', ');
 return `<section class="result-block schedule" aria-labelledby="schedule-title"><h3 id="schedule-title">Schedule of the main program</h3><p class="block-note">Drawn from the start times printed in the listing and the durations of its machine line. ${s.complete?'':`Not drawn: ${escape(caveat)}. `}The VM verdict above is the checked result; this picture is an aid.</p>
<ol class="gantt">${shown.map(e=>{const left=100*e.start/s.end,width=Math.max(100*e.duration/s.end,0);return `<li><span class="gantt-op" title="${escape(e.text)}">${escape(e.text)}</span><span class="gantt-track"><span class="gantt-bar${e.duration?'':' is-instant'}" style="left:${left.toFixed(3)}%;width:${width.toFixed(3)}%"></span></span><span class="gantt-time">${formatCount(e.start)}${e.duration?`–${formatCount(e.start+e.duration)}`:''} ns</span></li>`;}).join('')}</ol>
<div class="gantt-axis" aria-hidden="true"><span></span><span class="axis-scale"><i>0</i><i>${formatNs(s.end)}</i></span><span></span></div>${more>0?`<p class="block-note">${more} more statements are not drawn.</p>`:''}</section>`;
}
export function renderResult(root,trace){
 const r=trace.result,v=trace.stages.find(s=>s.id==='vm')?.verdict;
 const failed=r.failedStage?stageInfo[r.failedStage]:null;
 const first=trace.diagnostics.find(d=>d.severity==='error');
 const state=r.ok?'good':r.status==='NEEDS_MACHINE'?'wait':'bad';
 const headline=r.ok?'Validated':r.status==='NEEDS_MACHINE'?'Needs a machine':failed?`Refused by ${failed.tool}`:'Not run';
 const sub=r.ok?'The resource VM accepted the schedule.':r.status==='NEEDS_MACHINE'?'Choose a machine to schedule the program and check its resources.':first?.message??'';
 const declared=trace.layers.sysprog?declaredBounds(trace.layers.sysprog):null;
 const measured=r.peakQubits!=null||r.runtimeNs!=null;
 const tiles=`<div class="tiles${measured?'':' is-alone'}"><div class="tile tile-status is-${state}"><span class="tile-label">Result</span><strong>${escape(headline)}</strong><span class="tile-sub">${r.code?`<code>${escape(r.code)}</code> `:''}${escape(sub)}</span></div>${measured?`
<div class="tile"><span class="tile-label">Peak physical qubits</span><strong>${formatCount(r.peakQubits)}</strong><span class="tile-sub">${declared?.qubits!=null&&r.ok?`declared bound ${formatCount(declared.qubits)}`:'upper bound from the VM'}</span></div>
<div class="tile"><span class="tile-label">Running time</span><strong title="${r.runtimeNs!=null?formatCount(r.runtimeNs)+' ns':''}">${formatNs(r.runtimeNs)}</strong><span class="tile-sub">${r.runtimeNs!=null?`${formatCount(r.runtimeNs)} ns${declared?.runtimeNs!=null?` · declared ${formatCount(declared.runtimeNs)} ns`:''}`:'upper bound from the VM'}</span></div>
<div class="tile"><span class="tile-label">Operations executed</span><strong>${formatCount(v?.dynamic_instruction_count)}</strong><span class="tile-sub">${v?.dynamic_call_count?`${formatCount(v.dynamic_call_count)} gadget calls`:'counting loops and calls'}</span></div>`:''}</div>`;
 const caps=capacityRows(trace);
 const capacity=caps.length?`<section class="result-block" aria-labelledby="capacity-title"><h3 id="capacity-title">Use of the machine</h3><table class="capacity"><thead><tr><th scope="col">Capacity</th><th scope="col" class="numeric">Peak use</th><th scope="col" class="numeric">Machine</th><th scope="col"><span class="sr-only">Share</span></th></tr></thead><tbody>${caps.map(c=>{const share=c.capacity>0?Math.min(1,c.used/c.capacity):0;return `<tr><th scope="row">${escape(c.name)}</th><td class="numeric">${formatCount(c.used)}</td><td class="numeric">${formatCount(c.capacity)}</td><td><span class="meter" role="img" aria-label="${Math.round(share*100)}% of capacity"><span style="width:${(share*100).toFixed(1)}%"></span></span></td></tr>`;}).join('')}</tbody></table></section>`:'';
 const ops=r.opcodes?Object.entries(r.opcodes).filter(([,n])=>n):[];
 const findings=r.findings?Object.entries(r.findings).filter(([,f])=>f.count):[];
 const opsBlock=ops.length?`<section class="result-block" aria-labelledby="ops-title"><h3 id="ops-title">What ran</h3><dl class="ops">${ops.map(([name,n])=>`<div><dt>${escape(name)}</dt><dd>${formatCount(n)}</dd></div>`).join('')}</dl>${findings.length?`<p class="finding"><strong>Protocol report.</strong> ${findings.map(([name,f])=>`${formatCount(f.count)} × ${escape(name.replaceAll('_',' '))}${f.line?` (first at line ${f.line})`:''}`).join('; ')}. The VM reports these and does not refuse them.</p>`:''}</section>`:'';
 const commands=trace.stages.filter(s=>s.command).map(s=>s.command).join('\n');
 const logs=trace.stages.filter(s=>s.log).map(s=>`── ${s.tool}\n${s.log}`).join('\n\n');
 root.innerHTML=`${tiles}<div class="result-grid">${capacity}${opsBlock}</div>${scheduleHTML(trace)}
<details class="result-details"><summary>Commands and compiler output</summary><p class="block-note">Run from the root of a FormalRV clone${trace.compiler?.revision?` at <code>${escape(trace.compiler.revision.slice(0,12))}</code>`:''}; <code>u.*</code> are the files shown on this page.</p><pre class="plain-code">${escape(commands||'No command ran.')}</pre>${logs?`<pre class="plain-code">${escape(logs)}</pre>`:''}</details>`;
}

// ── Machine form ─────────────────────────────────────────────────────────
// A machine is one `machine { key: value unit, … }` line and a factory contract.
// The form edits the numbers of the machine line and leaves the rest as it is.
const machineLabels={qubits:'Physical qubits',decoders:'Decoders',factories:'Magic-state factories',max_parallel_gates:'Gates at once',classical_data_bandwidth:'Classical data (bits/µs)',qubit_routing_bandwidth:'Routing (qubits/µs)',ancilla_bandwidth:'Ancilla preparation (qubits/µs)',gate1q_ns:'One-qubit gate (ns)',gate2q_ns:'Two-qubit gate (ns)',measure_ns:'Measurement (ns)',reset_ns:'Ancilla preparation (ns)',route_latency_ns:'Route (ns)',decoder_latency_ns:'Decode (ns)',magic_state_latency_ns:'Magic state (ns)',pauli_frame_update_ns:'Frame update (ns)'};
export function renderMachineForm(root,text,{onChange,disabled=false}){
 const machine=machineOf(text);
 if(!machine){root.innerHTML='<p class="block-note">No machine. A .sysprog file declares its own.</p>';return;}
 root.innerHTML=`<div class="machine-fields">${Object.entries(machine).map(([key,value])=>`<label><span>${escape(machineLabels[key]??key)}</span><input type="number" min="0" step="1" inputmode="numeric" name="${escape(key)}" value="${value}" ${disabled?'disabled':''}></label>`).join('')}</div>`;
 root.onchange=event=>{
  const input=event.target.closest('input[name]');if(!input)return;
  const value=Math.max(0,Math.floor(Number(input.value)||0));input.value=value;
  text=text.replace(/^machine\s*\{.*$/m,line=>line.replace(new RegExp(`\\b${input.name}:\\s*\\d+`),`${input.name}: ${value}`));
  onChange(text);
 };
}
