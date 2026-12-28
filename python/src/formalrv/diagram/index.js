// Program text in, drawing out: one circuit per program or gadget, the code
// definitions as check tables, and the declarations as a strip of chips.
// Pure string building, so the same module draws in Node (the Learn pages)
// and in a browser (the Explorer).
import {LAYERS,detectLayer,parseProgram,walk} from './syntax.js';
import {drawUnit} from './circuit.js';

export {LAYERS,detectLayer};
const escape=value=>String(value??'').replace(/[&<>"]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
export const layerNames={prog:'QParam',qppm:'QParamPPM',qec:'QParamQEC',sysprog:'QParamSys'};

// A stabilizer code as its check table: one column per physical qubit, one row
// per stabilizer or logical operator, a coloured cell where the operator acts.
function codeTable(code){
 const cell=15,left=62,top=18,rows=code.rows;
 if(!rows.length||code.n>96)return '';
 const width=left+code.n*cell+8,height=top+rows.length*cell+6;
 let out='';
 for(let q=0;q<code.n;q++)out+=`<text x="${left+q*cell+cell/2}" y="12" class="dg-tiny">${q}</text>`;
 let stab=0;
 rows.forEach((row,r)=>{
  const y=top+r*cell,name=row.kind==='stab'?`S${stab++}`:`${row.kind}[${row.index??0}]`;
  let cells=`<text x="${left-6}" y="${y+11}" class="dg-label${row.kind==='stab'?'':' dg-label-logical'}" text-anchor="end">${row.negative?'−':''}${name}</text><rect x="${left}" y="${y+cell/2-.5}" width="${code.n*cell}" height="1" class="dg-rule"/>`;
  for(const f of row.factors)if(f.at<code.n)cells+=`<rect x="${left+f.at*cell+1}" y="${y+1}" width="${cell-2}" height="${cell-2}" rx="2" class="dg-cell dg-p${f.p.toLowerCase()}"/><text x="${left+f.at*cell+cell/2}" y="${y+11}" class="dg-tiny dg-ink">${f.p}</text>`;
  out+=`<g class="dg-op${row.kind==='stab'?'':' dg-logicalrow'}" data-line="${row.line}" data-end="${row.line}" tabindex="-1"><title>${row.line}: ${row.kind} ${row.factors.map(f=>`${f.p}[${f.at}]`).join('')}</title>${cells}</g>`;
 });
 return `<svg class="dg dg-codetable" viewBox="0 0 ${width} ${height}" width="${width}" height="${height}" role="img" aria-label="Check table of ${escape(code.name)}">${out}</svg>`;
}

// `limit` caps the statements drawn at once: units past it are listed with a button
// (`data-draw-unit`), and drawn when the caller passes their index in `force`.
// `annotate(item, unit)` may return a note to print above a statement: {label, title, amount, parts}.
export function renderDiagram(text,layer,{limit=Infinity,force=null,annotate=null,laneTitle}={}){
 const file=parseProgram(text,layer);
 // The programs come first; code tables and declarations are reference material below them.
 const issues=[],parts=[],reference=[],context=[];let statements=0,unknown=0;
 const chips=file.context.filter(c=>!['machine','resource','define'].includes(c.kind)).map(c=>`<span class="dg-chip" data-line="${c.line}" data-end="${c.end??c.line}" title="${escape(c.detail)}">${escape(c.label)}</span>`);
 if(chips.length)context.push(`<div class="dg-context">${chips.join('')}</div>`);
 for(const code of file.codes){
  const table=codeTable(code);
  // A code's check table is reference material: folded away when the file also has a program to draw.
  reference.push(`<details class="dg-unit dg-code" data-line="${code.line}" data-end="${code.end}"${file.units.length?'':' open'}><summary class="dg-heading"><span class="dg-kind">code</span><code>${escape(code.name)} [[${code.n},${code.k},${code.d}]]</code><span class="dg-lines">${code.rows.filter(r=>r.kind==='stab').length} checks · ${code.rows.filter(r=>r.kind!=='stab').length} logical operators</span></summary>${table?`<div class="dg-scroll">${table}</div>`:'<p class="dg-empty">Too large to draw as a table.</p>'}</details>`);
  // Schedule lines of a code (`phase …`, `gate …`) are kept beside its table.
  if(code.other.length)reference.push(`<p class="dg-requires">${code.other.map(o=>`<span class="dg-chip" data-line="${o.line}" data-end="${o.line}" title="${escape(o.text)}">${escape(o.text.length>90?`${o.text.slice(0,88)}…`:o.text)}</span>`).join('')}</p>`);
 }
 const covered=new Set();let drawn=0,deferred=0;
 for(const [at,unit] of file.units.entries()){
  let count=0;
  for(const item of walk(unit.body)){count++;if(item.unknown){unknown++;issues.push({line:item.line,text:`drawn as a plain box: ${item.text}`});}}
  statements+=count;
  const wait=drawn+count>limit&&!force?.has(at);
  if(!wait)drawn+=count;else deferred++;
  const drawing=wait?{svg:'',lines:[],issues:[]}:drawUnit(unit,file,{annotate,laneTitle});
  drawing.lines.forEach(l=>covered.add(l));issues.push(...drawing.issues);
  const signature=unit.title.replace(/^(program|gadget)\s*/,'')||'main';
  const title=unit.kind==='fragment'?'':`<h4 class="dg-heading" data-line="${unit.line}"><span class="dg-kind">${unit.kind}</span><code title="${escape(signature)}">${escape(signature.length>150?`${signature.slice(0,148)}…`:signature)}</code><span class="dg-lines">lines ${unit.line}–${unit.end}</span></h4>`
   +(unit.requires.length?`<p class="dg-requires">${unit.requires.map(r=>`<span class="dg-chip dg-require" data-line="${r.line}" data-end="${r.end}" title="${escape(r.text)}"><b>requires</b> ${escape(r.text.length>120?`${r.text.slice(0,118)}…`:r.text)}</span>`).join('')}</p>`:'');
  for(const r of unit.requires)covered.add(r.line);
  if(unit.kind!=='fragment')covered.add(unit.line);
  parts.push(`<section class="dg-unit" data-line="${unit.line}" data-end="${unit.end}">${title}${wait?`<p class="dg-deferred"><button type="button" data-draw-unit="${at}">Draw this ${unit.kind==='fragment'?'program':unit.kind}</button> ${count.toLocaleString('en-US')} statements</p>`:unit.body.length?`<div class="dg-scroll">${drawing.svg}</div>`:'<p class="dg-empty">Empty body.</p>'}</section>`);
 }
 if(!file.units.length&&!file.codes.length)parts.push('<p class="dg-empty">No program or gadget to draw.</p>');
 parts.push(...reference,...context);
 if(issues.length)parts.unshift(`<details class="dg-issues"><summary>${issues.length} ${issues.length===1?'note':'notes'} on this drawing</summary><ul>${issues.map(i=>`<li data-line="${i.line}">line ${i.line}: ${escape(i.text)}</li>`).join('')}</ul></details>`);
 return {html:`<div class="dg-doc" data-layer="${layer}">${parts.join('')}</div>`,units:file.units.length,codes:file.codes.length,statements,unknown,deferred,issues,covered:[...covered],file};
}

/**
 * The same drawings one by one, for a page that lays them out itself (a zoomable map):
 * [{kind, title, line, end, statements, svg, width, height, gutter, places, ruler}] for each program or gadget of the text.
 * `places` are the landmarks of a drawing, in its own units: {kind: call|frame|note|tick, line, x, y, w, h, label}.
 * `ruler` is its time along x: {written: true, marks: [{x, label, ns}]} for a schedule's own start times, or
 * {written: false, marks: [{x, t, more}], total, more} worked out from the notes (seconds; `more`: a lower bound).
 */
export function drawUnits(text,layer,{annotate=null,laneTitle}={}){
 const file=parseProgram(text,layer);
 return file.units.map(unit=>{
  let statements=0;for(const item of walk(unit.body))statements++;
  const drawing=unit.body.length?drawUnit(unit,file,{annotate,laneTitle}):{svg:'',width:0,height:0,gutter:0,places:[],ruler:null,when:[]};
  return {kind:unit.kind,title:unit.title,line:unit.line,end:unit.end,statements,svg:drawing.svg,width:drawing.width,height:drawing.height,gutter:drawing.gutter,places:drawing.places,ruler:drawing.ruler,when:drawing.when};
 });
}
