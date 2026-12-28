// One unit (a program or a gadget) as a circuit drawing.
//
// Rows are address expressions: `q[0]`, `anc[a + 1]`, `ancilla[1, 7)`. Two rows
// are one row only when their addresses are provably equal (see expr.js). An
// address that uses a loop variable exists only inside that loop's frame.
// Operations are packed left to right in source order; an operation occupies
// every row between the highest and the lowest row it touches.
import {compareIndex} from './expr.js';
import {one} from './syntax.js';

const escape=value=>String(value??'').replace(/[&<>"]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
// Text widths are estimated: the drawing must come out the same in Node and in a browser.
const mono=(text,size=11)=>Math.ceil(String(text).length*size*0.602);
const sans=(text,size=12)=>Math.ceil([...String(text)].reduce((w,ch)=>w+(/[A-Z⊕≤≥≠π]/.test(ch)?0.68:/[ijlt.,:;|'()[\] ]/.test(ch)?0.32:/[mw]/.test(ch)?0.86:0.55),0)*size);
const ROW_H={q:30,L:34,c:24,n:24};
const BOX=22,GAP=12,PAD=9,TITLE=16,CAP=13;
const RECORD=new Set(['c','m','syndrome']);
const ORDER={prog:['q','c'],qppm:['q','data','anc','ancilla','c','m'],qec:['LogicData','LogicalAncilla','ancilla','c','syndrome','m'],sysprog:['LogicData','LogicalAncilla','data','ancilla','c','syndrome','m']};
const clean=list=>(list??[]).filter(Boolean);

// The addresses a statement names.
function refsOf(item,unit,file){
 if(item.t==='block')return clean([...(item.ctlQ??[]),...(item.ctl??[])]);
 switch(item.kind){
  case 'gate':case 'alloc':case 'release':return clean(item.targets);
  case 'prep':return clean([...item.targets,...(item.extra??[])]);
  case 'cx':return clean([...item.controls,item.target]);
  case 'ppm':return clean([...item.factors.flatMap(f=>[f.ref,f.sel]),...(item.extra??[]),...(item.out??[]),...(item.ctl??[])]);
  case 'box':return clean([...(item.refs??[]),...(item.out??[]),...(item.ctl??[])]);
  case 'rec':return clean([...item.ins,...item.out,...(item.extra??[])]);
  case 'merge':return clean([...item.factors.map(f=>f.ref),...item.bridge,...item.checks,...item.out]);
  case 'split':return clean([...item.factors.map(f=>f.ref),...(item.out??[])]);
  case 'extract':return clean([item.target,...item.using,...item.out]);
  case 'call':return item.buses??=callBuses(item,unit,file);
 }
 return [];
}
// A call is drawn on the whole registers its gadget declares; the gadget has its own drawing.
function callBuses(item,unit,file){
 const callee=file.units.find(u=>u.kind==='gadget'&&u.name===item.name);
 const declared=(callee?.extents.length?callee.extents.filter(e=>e.size!=='0'):unit.extents).map(e=>e.reg).filter(reg=>!RECORD.has(reg));
 const regs=declared.length?declared:file.layer==='prog'||file.layer==='qppm'?['q']:[];
 return regs.map(reg=>{const size=unit.extents.find(e=>e.reg===reg)?.size;return {reg,cls:file.layer==='qec'&&reg!=='ancilla'?'L':'q',bus:true,key:`${reg}[*]`,label:size?`${reg}[0, ${size})`:`${reg}[…]`,vars:new Set()};});
}

// The addresses a statement's own glyph sits on; a statement with none is drawn on a note row.
function anchors(item){
 switch(item.kind){
  case 'ppm':return clean([...item.factors.map(f=>f.ref),...(item.extra??[])]);
  case 'box':return clean(item.refs);
  case 'merge':case 'split':return clean(item.factors.map(f=>f.ref));
  case 'extract':return item.merged?[item.merged]:clean([item.target]);
  case 'call':return item.buses??[];
  case 'rec':return clean([...item.ins,...item.out]);
  case 'skip':return [];
  case 'cx':return clean([...item.controls,item.target]);
 }
 return clean(item.targets);
}

// ── Rows ─────────────────────────────────────────────────────────────────
function buildRows(unit,file){
 const uses=[],blocks=[];let needsNote=false;
 const innermost=(stack,vars)=>{for(let i=stack.length-1;i>=0;i--)if(stack[i].binds.some(name=>vars.has(name)))return stack[i];return null;};
 const visit=(items,stack)=>{
  for(const item of items){
   const inner=item.t==='block'&&item.binds?[...stack,item]:stack;
   if(item.t==='block'){item.scoped=new Map();blocks.push(item);}
   const refs=refsOf(item,unit,file);
   if(item.t==='op'&&!anchors(item).length)needsNote=true;
   for(const ref of refs){ref.scope=innermost(inner,ref.vars);ref.members=null;uses.push(ref);}
   if(item.t==='block'){if(!item.body.length)needsNote=true;visit(item.body,inner);}
  }
 };
 visit(unit.body,[]);
 // A short numeric band is drawn wire by wire when one of its members is addressed on its own.
 // (Membership is decided by the same rule as equality: same symbolic part, offset inside the band.)
 const singles=new Map();
 const family=(reg,idx)=>`${reg}\0${idx.symbolic}`;
 const note=ref=>{if(!ref.band&&!ref.bus){const key=family(ref.reg,ref.idx);if(!singles.has(key))singles.set(key,new Set());singles.get(key).add(ref.idx.offset);}};
 uses.forEach(note);
 for(let changed=true;changed;){
  changed=false;
  for(const ref of uses){
   if(!ref.band||ref.members||ref.width==null||ref.width<2||ref.width>9)continue;
   const known=singles.get(family(ref.reg,ref.lo)),lo=ref.lo.offset;
   if(ref.cls!=='L'&&!(known&&[...known].some(v=>v>=lo&&v<lo+ref.width)))continue;
   ref.members=Array.from({length:ref.width},(_,i)=>{const member=one(ref.reg,ref.lo.symbolic?`${ref.lo.symbolic} + ${lo+i}`:String(lo+i),ref.cls);member.idx={...ref.lo,offset:lo+i,value:ref.lo.value==null?null:lo+i,key:member.idx.key,label:member.idx.label};return member;});
   ref.members.forEach(note);changed=true;
  }
 }
 for(const ref of uses)for(const member of ref.members??[])member.scope=ref.scope;
 const leaves=uses.flatMap(ref=>ref.members??[ref]);
 const globals=new Map();
 for(const ref of leaves){if(ref.scope)ref.scope.scoped.set(ref.key,ref);else if(!globals.has(ref.key))globals.set(ref.key,ref);}
 const position=ref=>ref.band?ref.lo:ref.idx;
 const byAddress=(a,b)=>a.bus!==b.bus?(a.bus?-1:1):a.bus?0:compareIndex(position(a),position(b))||(a.band?1:0)-(b.band?1:0)||(a.width??0)-(b.width??0);
 // Loop-local rows share lanes below their register's own rows; sibling loops reuse a lane.
 const lanes=new Map();
 const assign=(items,used)=>{
  for(const item of items)if(item.t==='block'){
   let next=used;item.lanes=new Map();
   if(item.scoped.size){
    next=new Map(used);
    for(const ref of [...item.scoped.values()].sort((a,b)=>a.reg<b.reg?-1:a.reg>b.reg?1:byAddress(a,b))){
     const lane=next.get(ref.reg)??0;next.set(ref.reg,lane+1);item.lanes.set(ref.key,lane);
     const known=lanes.get(ref.reg);if(!known||known.count<lane+1)lanes.set(ref.reg,{count:lane+1,cls:ref.cls});
    }
   }
   assign(item.body,next);
  }
 };
 assign(unit.body,new Map());
 const regs=[...new Set([...(ORDER[file.layer]??[]),...unit.families,...[...globals.values()].map(r=>r.reg),...lanes.keys()])];
 const classOf=reg=>[...globals.values()].find(r=>r.reg===reg)?.cls??lanes.get(reg)?.cls;
 const ordered=[...regs.filter(reg=>classOf(reg)&&classOf(reg)!=='c'),...regs.filter(reg=>classOf(reg)==='c')];
 const rows=[],index=new Map();
 if(needsNote){rows.push({cls:'n',reg:'',label:'',key:'·'});}
 for(const reg of ordered){
  for(const ref of [...globals.values()].filter(r=>r.reg===reg).sort(byAddress)){index.set(ref.key,rows.length);rows.push({cls:ref.cls,reg,label:ref.label,key:ref.key,bundle:Boolean(ref.band||ref.bus),bus:Boolean(ref.bus),width:ref.width??null,range:ref.bus?null:ref.band?(ref.lo.value!=null&&ref.end.value!=null?[ref.lo.value,ref.end.value]:null):ref.idx.value!=null?[ref.idx.value,ref.idx.value+1]:null});}
  for(let lane=0;lane<(lanes.get(reg)?.count??0);lane++){index.set(`${reg}#${lane}`,rows.length);rows.push({cls:lanes.get(reg).cls,reg,label:'',key:`${reg}#${lane}`,lane:true});}
 }
 const rowOf=ref=>ref.scope?index.get(`${ref.reg}#${ref.scope.lanes.get(ref.key)}`):index.get(ref.key);
 return {rows,note:needsNote?0:null,rowsOf:ref=>ref?(ref.members??[ref]).map(rowOf).filter(r=>r!=null):[],blocks};
}

// ── Sizes ────────────────────────────────────────────────────────────────
const SUB='₀₁₂₃₄₅₆₇₈₉';
const slotText=slot=>!slot||slot.value===0?'':slot.value!=null?String(slot.value).replace(/\d/g,d=>SUB[d]):`[${slot.label}]`;
const factorText=f=>f.p+slotText(f.slot)+(f.sel?`^${f.sel.label}`:'');
const span=rows=>rows.length?[Math.min(...rows),Math.max(...rows)]:null;
function measure(item,L){
 if(item.t==='block')return measureBlock(item,L);
 const R=L.rowsOf,all=list=>clean(list).flatMap(R),noteRow=rows=>rows.length?rows:[L.note??0];
 const geo={rows:[],glyph:[],w:24,up:0};
 switch(item.kind){
  case 'gate':geo.glyph=noteRow(all(item.targets));geo.w=Math.max(24,sans(item.label)+12);geo.cap=item.sub;break;
  case 'cx':geo.controls=all(item.controls);geo.target=all([item.target]);geo.glyph=noteRow([...geo.controls,...geo.target]);geo.w=item.mark.length>1&&item.mark!=='plus'&&item.mark!=='swap'?Math.max(24,sans(item.mark)+12):24;geo.cap=item.sub;break;
  case 'ppm':{
   geo.cells=item.factors.filter(f=>f.ref).flatMap(f=>R(f.ref).map(row=>({row,p:f.p,text:factorText(f)})));
   geo.glyph=noteRow([...geo.cells.map(c=>c.row),...all(item.extra)]);geo.extra=all(item.extra);
   geo.cell=Math.max(24,...geo.cells.map(c=>sans(c.text)+10));geo.w=geo.cell+(item.mode==='measure'?9:0);
   geo.cap=[item.tag,item.sub].filter(Boolean).join(' · ');geo.reads=all([...(item.ctl??[]),...item.factors.map(f=>f.sel)]);geo.writes=all(item.out);break;
  }
  case 'prep':geo.glyph=noteRow(all(item.targets));geo.extra=all(item.extra);geo.ket=/^\|/.test(item.label);geo.w=(geo.ket?mono(item.label,11.5):sans(item.label))+(item.style==='magic'?26:16);geo.cap=item.sub;break;
  case 'alloc':geo.glyph=noteRow(all(item.targets));geo.w=22;geo.cap=item.sub;break;
  case 'release':geo.glyph=noteRow(all(item.targets));geo.w=16;break;
  case 'box':geo.glyph=noteRow(all(item.refs));geo.w=item.style==='route'?18:Math.max(30,sans(item.label,11.5)+16);geo.cap=item.style==='route'?'route':item.sub;geo.reads=all(item.ctl);geo.writes=all(item.out);break;
  case 'call':{
   geo.glyph=noteRow(all(item.buses));
   const args=`(${item.args.join(', ')})`;
   const short=args.length>38?args.slice(0,36)+'…)':args;
   geo.lines=[`${item.uncompute?'uncompute ':''}${item.controlled?'ctrl ':''}${item.name}`,short];
   if(item.placement)geo.lines.push(`@ ${item.placement}`);
   // On one row the call is one line; across rows the arguments go below the name.
   geo.single=new Set(geo.glyph).size===1;
   geo.w=geo.single?sans(geo.lines[0],12)+geo.lines.slice(1).reduce((w,line)=>w+mono(line,10)+5,0)+18:Math.max(sans(geo.lines[0],12)+20,...geo.lines.slice(1).map(line=>mono(line,10)+16));break;
  }
  case 'rec':{
   const ins=all(item.ins),outs=all(item.out);
   geo.glyph=[ins[0]??outs[0]??L.note];
   geo.text=item.shape==='hex'?`D${/^(\S+) rounds/.exec(item.sub??'')?.[1]?`×${/^(\S+) rounds/.exec(item.sub)[1]}`:''}`:item.label;
   geo.w=sans(geo.text)+(item.shape==='hex'?20:14);geo.cap=item.shape==='hex'?'':item.sub;
   geo.reads=ins.filter(r=>r!==geo.glyph[0]);geo.writes=outs.filter(r=>r!==geo.glyph[0]);geo.home=ins.length?'read':outs.length?'write':'';geo.extra=all(item.extra);break;
  }
  case 'merge':{
   geo.cells=item.factors.filter(f=>f.ref).flatMap(f=>R(f.ref).map(row=>({row,p:f.p,text:factorText(f)})));
   geo.glyph=noteRow(geo.cells.map(c=>c.row));geo.bridge=all(item.bridge);geo.checks=all(item.checks);geo.writes=all(item.out);
   const full=[item.name,item.type].filter(Boolean).join(' : ')||'merged';
   geo.name=(item.surgery?'surgery ':'')+(full.length>30?`${(item.name||full).slice(0,28)}…`:full);
   geo.w=22+26+8+mono(geo.name,10)+10;
   L.open.set(item.name,{rows:geo.glyph,item});break;
  }
  case 'split':{
   const own=item.factors.filter(f=>f.ref).flatMap(f=>R(f.ref)),open=L.open.get(item.name)??[...L.open.values()].at(-1);
   geo.glyph=noteRow(own.length?own:open?.rows??[]);geo.w=24;geo.closes=open?.item??null;geo.writes=all(item.out);
   if(open)L.open.delete(open.item.name);else geo.unmatched=true;break;
  }
  case 'extract':{
   const open=item.merged?L.open.get(item.merged):null;
   geo.glyph=noteRow(open?open.rows:all([item.target]));geo.extra=all(item.using);geo.writes=all(item.out);
   geo.text=`extract ×${item.rounds}`;geo.w=sans(geo.text,11.5)+16;geo.onBar=Boolean(open);break;
  }
  case 'skip':geo.glyph=[L.note??0];geo.w=sans('skip',11)+8;break;
 }
 geo.reads??=[];geo.writes??=[];geo.extra??=[];
 if(geo.cap){geo.w=Math.max(geo.w,sans(geo.cap,10)+4);geo.up=CAP;}
 geo.rows=[...new Set([...geo.glyph,...geo.extra,...geo.reads,...geo.writes,...(geo.bridge??[]),...(geo.checks??[])])].filter(r=>r!=null);
 [geo.top,geo.bottom]=span(geo.glyph);
 return geo;
}
function measureBlock(item,L){
 const inner=layoutSequence(item.body,L);
 const scoped=[...item.lanes.keys()].map(key=>L.rowsOf(item.scoped.get(key))[0]);
 const controls=clean([...(item.ctlQ??[]),...(item.ctl??[])]);
 const frame=[...new Set([...inner.rows,...scoped])];
 const controlRows=controls.flatMap(L.rowsOf);
 const label=[item.label,controls.map(ref=>`${ref.negated?'¬':''}${ref.label}`).join(', '),item.note&&`· ${item.note}`].filter(Boolean).join(' ');
 const gutter=scoped.length?Math.max(...[...item.scoped.values()].map(ref=>mono(shortLabel(ref.label),10.5)))+12:0;
 const body=frame.length?frame:controlRows.length?[]:[L.note??0];
 const [top,bottom]=span(body.length?body:controlRows);
 const startsAt=row=>inner.placed.filter(p=>p.geo.top===row).reduce((m,p)=>Math.max(m,p.geo.up),0);
 const endsAt=row=>inner.placed.filter(p=>p.geo.bottom===row).reduce((m,p)=>Math.max(m,p.geo.down??0),0);
 return {block:true,inner,gutter,label,rows:[...new Set([...body,...controlRows])],top,bottom,controlRows,controls,scoped,
  w:Math.max(inner.w+2*PAD+gutter,sans(label,10.5)+2*PAD+4,34),up:TITLE+startsAt(top),down:5+endsAt(bottom)};
}
function layoutSequence(items,L){
 const frontier=new Float64Array(L.rows.length),placed=[],ticks=[];
 let right=0,lastTime=null,groupStart=0,tickEnd=0,low=Infinity,high=-1;
 for(const item of items){
  const geo=measure(item,L),[a,b]=span(geo.rows);
  let x=0;for(let r=a;r<=b;r++)x=Math.max(x,frontier[r]);
  if(L.timed){
   // Operations printed with the same timestamp share a column group; a new timestamp starts to the right.
   const time=item.t==='op'&&item.time!=null?`${item.time}${item.unit&&item.unit!=='ns'?' '+item.unit:''}`:null;
   if(time==null||time!==lastTime){x=Math.max(x,right,tickEnd);groupStart=x;if(time!=null){const label=time.length>26?`${time.slice(0,24)}…`:time;ticks.push({x,label,full:time});tickEnd=x+mono(label,9.5)+10;}}
   else x=Math.max(x,groupStart);
   lastTime=time;
  }else if(item.t==='block'&&item.kind==='else'&&placed.at(-1)?.item.kind==='if')x=Math.max(x,placed.at(-1).x+placed.at(-1).geo.w+3);
  for(let r=a;r<=b;r++)frontier[r]=x+geo.w+GAP;
  right=Math.max(right,x+geo.w+GAP);low=Math.min(low,a);high=Math.max(high,b);
  placed.push({item,geo,x});
 }
 const rows=new Set();for(const p of placed)for(const r of p.geo.rows)rows.add(r);
 return {w:Math.max(0,right-GAP),placed,rows:[...rows],ticks};
}

// ── Drawing ──────────────────────────────────────────────────────────────
const PAULI={X:'dg-px',Y:'dg-py',Z:'dg-pz'};
const n=value=>Math.round(value*10)/10;
// A wire named by a long index formula would push the drawing far to the right: its label keeps
// its head and its tail, and the whole name is in the tooltip.
const LABEL_MAX=30;
const shortLabel=value=>{const label=String(value??'');return label.length>LABEL_MAX?`${label.slice(0,LABEL_MAX-11)}…${label.slice(-10)}`:label;};
const wireLabel=(x,y,value,cls)=>{const shown=shortLabel(value);return shown===String(value??'')?text(x,y,value,cls,'end'):`<text x="${n(x)}" y="${n(y)}" class="${cls}" text-anchor="end"><title>${escape(value)}</title>${escape(shown)}</text>`;};
const text=(x,y,value,cls,anchor='middle')=>`<text x="${n(x)}" y="${n(y)}" class="${cls}"${anchor==='middle'?'':` text-anchor="${anchor}"`}>${escape(value)}</text>`;
const rect=(x,y,w,h,cls,rx=2)=>`<rect x="${n(x)}" y="${n(y)}" width="${n(w)}" height="${n(h)}" rx="${rx}" class="${cls}"/>`;
const line=(x1,y1,x2,y2,cls)=>`<path d="M${n(x1)} ${n(y1)}L${n(x2)} ${n(y2)}" class="${cls}"/>`;
const double=d=>`<path d="${d}" class="dg-rec"/><path d="${d}" class="dg-rec-in"/>`;

// A lane of notes above the wires: one chip over each statement the caller has something to say
// about (the Gap page writes what the statement costs). Chips that would touch go one line lower;
// one that finds no room on the last line is left out.
const LANE_ROWS=4,LANE_ROW=19,LANE_BAR=30;
function layoutLane(top,annotate,unit){
 const notes=[];
 const gather=(sequence,origin)=>{for(const {item,geo,x} of sequence.placed){
  const ax=origin+x;
  if(geo.block){gather(geo.inner,ax+PAD+geo.gutter);continue;}
  const note=annotate(item,unit);
  // A chip stays right of the lane's title, also over a statement at the very start of the wires.
  if(note){const w=Math.max(sans(note.label,9.5)+8,LANE_BAR);notes.push({...note,item,cx:Math.max(ax+geo.w/2,w/2+2),w});}
 }};
 gather(top,0);
 notes.sort((a,b)=>a.cx-b.cx);
 const ends=[];
 for(const note of notes){
  let row=0;while(row<LANE_ROWS&&ends[row]!=null&&ends[row]+3>note.cx-note.w/2)row++;
  note.row=row<LANE_ROWS?row:null;
  if(note.row!=null)ends[row]=note.cx+note.w/2;
 }
 const most=Math.max(0,...notes.map(note=>note.amount??0));
 return {notes,rows:Math.max(0,...notes.map(note=>(note.row??0)+1)),most};
}

// When each statement can start, if a noted statement takes its amount and every statement waits for the wires
// and records it touches. A loop body is walked once and of two branches the later end is kept, so a point that
// follows a loop, a call without a note, or a note marked `open` has more before it than is counted (`more`).
// A row that stands for a whole register, or for a range of it, shares its time with the rows it covers; a range
// written with a parameter is taken as the one wire it is drawn as. So this is the drawing read by the
// earliest-start rule, not a bound.
// Returns the milestones along the drawing, [{x, t, more}] with t never decreasing, and the times of each statement.
function timeline(top,rows,noteRow,noteOf,origin){
 const marks=[],times=new Map();
 // What a statement on a bundle also waits for and holds: the rows of the same register it covers.
 const covered=rows.map((row,r)=>!row.bundle?null:rows.map((other,o)=>o).filter(o=>o!==r&&rows[o].reg===row.reg&&!rows[o].lane&&(row.bus||rows[o].bus||Boolean(row.range&&rows[o].range&&row.range[0]<rows[o].range[1]&&rows[o].range[0]<row.range[1]))));
 const reach=drawn=>{const all=new Set(drawn);for(const r of drawn)for(const o of covered[r]??[])all.add(o);return [...all];};
 const run=(sequence,at,ready,open)=>{
  let base=null,previous=null;
  for(const {item,geo,x} of sequence.placed){
   const ax=at+x;
   if(geo.block){
    const alt=Boolean(base)&&previous!=null&&(item.kind==='arm'&&previous.kind==='arm'||item.kind==='else'&&previous.kind==='if');
    if(!alt)base=[ready.slice(),open.slice()];
    const mine=alt?[base[0].slice(),base[1].slice()]:[ready,open];
    // Everything inside waits for what the block is controlled by; a wire of its own is free from the start.
    let floor=0,loose=0;
    for(const r of geo.controlRows){floor=Math.max(floor,mine[0][r]);loose|=mine[1][r];}
    for(const r of geo.scoped)if(r!=null){mine[0][r]=floor;mine[1][r]=loose;}
    for(const r of geo.rows)if(mine[0][r]<=floor){mine[0][r]=floor;mine[1][r]|=loose;}
    run(geo.inner,ax+PAD+geo.gutter,mine[0],mine[1]);
    if(item.kind==='for'){
     // The passes after the first are not walked.
     for(const r of geo.inner.rows)mine[1][r]=1;
     marks.push({x:ax+geo.w,t:Math.max(0,...geo.inner.rows.map(r=>mine[0][r])),more:true});
    }
    if(alt)for(let r=0;r<ready.length;r++){if(mine[0][r]>ready[r])ready[r]=mine[0][r];open[r]|=mine[1][r];}
   }else{
    const note=noteOf.get(item),touched=reach(geo.rows.filter(r=>r!==noteRow));
    let start=0,more=0;
    for(const r of touched){start=Math.max(start,ready[r]);more|=open[r];}
    const amount=note?.amount??0,wait=(note?.parts??[]).reduce((sum,part)=>sum+(part.tone==='wait'?part.amount??0:0),0);
    // A call without a note takes the time of what it calls, which is not known here.
    const hidden=note?Boolean(note.open):item.kind==='call';
    const end=start+amount;
    // A measured outcome can be used a little after the qubits are free again.
    for(const r of touched){ready[r]=rows[r].cls==='c'?end:end-wait;open[r]=more||hidden?1:0;}
    times.set(item,{start,end,more:Boolean(more),inside:!note&&hidden});
    if(amount>0||hidden)marks.push({x:ax+geo.w,t:end,more:Boolean(more||hidden)});
   }
   previous=item;
  }
 };
 run(top,origin,new Float64Array(rows.length),new Uint8Array(rows.length));
 marks.sort((a,b)=>a.x-b.x||a.t-b.t);
 const out=[{x:n(origin),t:0,more:false}];let most=0,more=false;
 for(const mark of marks){
  const loosened=mark.more&&!more;more=more||mark.more;
  // Nothing is said at the start itself: the first mark is where time has passed.
  if(mark.t>most||(loosened&&most>0)){most=Math.max(most,mark.t);const last=out.at(-1);if(last.x===n(mark.x)){last.t=most;last.more=more;}else out.push({x:n(mark.x),t:most,more});}
 }
 return {marks:out,total:most,more,times};
}

export function drawUnit(unit,file,{annotate=null,laneTitle='time'}={}){
 const table=buildRows(unit,file);
 const L={...table,timed:file.layer==='sysprog',open:new Map()};
 const top=layoutSequence(unit.body,L);
 const lane=annotate?layoutLane(top,annotate,unit):{notes:[],rows:0,most:0};
 const noteOf=new Map(lane.notes.map(note=>[note.item,note]));
 const {rows}=L;
 // Vertical room: captions above operations, title strips of frames, margins below frames.
 const padTop=new Float64Array(rows.length),padBottom=new Float64Array(rows.length);
 const reserve=seq=>{for(const p of seq.placed){if(p.geo.top!=null){padTop[p.geo.top]=Math.max(padTop[p.geo.top],p.geo.up);padBottom[p.geo.bottom]=Math.max(padBottom[p.geo.bottom],p.geo.down??0);}if(p.geo.block)reserve(p.geo.inner);}};
 reserve(top);
 const gutter=Math.max(L.timed?mono('time, ns',10.5):34,lane.rows?sans(laneTitle,10.5):0,...rows.map(row=>mono(shortLabel(row.label),10.5)))+14;
 const laneTop=L.timed?24:4,ruler=(L.timed?22:6)+(lane.rows?lane.rows*LANE_ROW+8:0);
 const cy=[];let y=ruler;
 rows.forEach((row,i)=>{if(i&&rows[i-1].reg!==row.reg)y+=5;y+=padTop[i];cy.push(y+ROW_H[row.cls]/2);y+=ROW_H[row.cls]+padBottom[i];});
 const width=Math.max(gutter+Math.max(top.w,60)+16,...lane.notes.map(note=>gutter+note.cx+note.w/2+6)),height=y+8;
 const back=[],frames=[],marks=[],ops=[],uses=rows.map(()=>[]),segments=[],bars=[];
 // The landmarks of the drawing, for a page that labels them itself: calls, frames, notes and ticks, in drawing units.
 const places=[];
 const use=(row,x,kind='use')=>uses[row].push({x,kind});
 // The thin lines of a shape get an unseen wider copy underneath, so pointing near a connector finds its statement.
 const reach=body=>[...body.matchAll(/<path d="([^"]+)" class="dg-(?:link|spine|rec)(?: [^"]*)?"\/>/g)].map(m=>`<path d="${m[1]}" class="dg-hit"/>`).join('');
 // A call names its callee, so that a page can open the called gadget in its place.
 const group=(item,body)=>`<g class="dg-op${item.unknown?' is-unknown':''}" data-line="${item.line}" data-end="${item.end}"${item.kind==='call'&&item.name?` data-call="${escape(item.name)}"`:''} tabindex="-1"><title>${escape(`${item.line}: ${item.text}`)}</title>${reach(body)}${body}</g>`;
 // A record link: double line from a glyph to a record row. Writes end in an arrowhead, reads start at a dot.
 const stem=(x,from,row,kind)=>{
  const to=cy[row],dir=to>from?1:-1,d=`M${n(x)} ${n(from)}L${n(x)} ${n(kind==='write'?to-dir*5:to)}`;
  use(row,x,kind==='write'?'intro':'use');
  return double(d)+(kind==='write'?`<path d="M${n(x-4)} ${n(to-dir*6)}L${n(x+4)} ${n(to-dir*6)}L${n(x)} ${n(to)}Z" class="dg-rec-head"/>`:`<circle cx="${n(x)}" cy="${n(to)}" r="3" class="dg-rec-dot"/>`);
 };
 const links=(geo,cx,yTop,yBottom)=>{
  let out='';const edge=row=>cy[row]>yBottom?yBottom:yTop;
  geo.reads.forEach((row,i)=>{out+=stem(cx-(geo.writes.length?5:0)-i*4,edge(row),row,'read');});
  geo.writes.forEach((row,i)=>{out+=stem(cx+(geo.reads.length?5:0)+i*4,edge(row),row,'write');});
  return out;
 };
 const caption=(geo,cx,yTop)=>geo.cap?text(cx,yTop-4,geo.cap,'dg-cap'):'';
 const boxAt=(cx,row,w,label,cls='dg-box',textCls='dg-gate')=>rect(cx-w/2,cy[row]-BOX/2,w,BOX,cls)+text(cx,cy[row]+4,label,textCls);

 function drawOp(item,geo,x){
  const cx=x+geo.w/2,yTop=cy[geo.top]-BOX/2,yBottom=cy[geo.bottom]+BOX/2;
  let out='';
  switch(item.kind){
   case 'gate':{
    if(geo.glyph.length>1)out+=line(cx,cy[geo.top],cx,cy[geo.bottom],'dg-link');
    for(const row of geo.glyph){out+=boxAt(cx,row,geo.w,item.label);use(row,cx);}
    break;
   }
   case 'cx':{
    out+=line(cx,cy[geo.top],cx,cy[geo.bottom],'dg-link');
    for(const row of geo.controls){out+=`<circle cx="${n(cx)}" cy="${n(cy[row])}" r="3.4" class="dg-dot"/>`;use(row,cx);}
    for(const row of geo.target){
     use(row,cx);
     if(item.mark==='plus')out+=`<circle cx="${n(cx)}" cy="${n(cy[row])}" r="7" class="dg-plus"/>`+line(cx-7,cy[row],cx+7,cy[row],'dg-link')+line(cx,cy[row]-7,cx,cy[row]+7,'dg-link');
     else if(item.mark==='swap')out+=line(cx-5,cy[row]-5,cx+5,cy[row]+5,'dg-link')+line(cx-5,cy[row]+5,cx+5,cy[row]-5,'dg-link');
     else out+=boxAt(cx,row,geo.w,item.mark);
    }
    if(item.mark==='swap')for(const row of geo.controls)out+=line(cx-5,cy[row]-5,cx+5,cy[row]+5,'dg-link')+line(cx-5,cy[row]+5,cx+5,cy[row]-5,'dg-link');
    break;
   }
   case 'ppm':{
    const bx=x,cw=geo.cell,mx=bx+cw/2,frame=item.mode==='frame';
    if(geo.glyph.length>1)out+=line(mx,cy[geo.top],mx,cy[geo.bottom],frame?'dg-link dg-dash':'dg-spine');
    for(const cell of geo.cells){
     out+=rect(bx,cy[cell.row]-BOX/2,cw,BOX,`${frame?'dg-framebox':item.mode==='rot'?'dg-rotbox':'dg-cell'} ${PAULI[cell.p]}`)+text(mx,cy[cell.row]+4,cell.text,'dg-pauli');
     use(cell.row,mx,item.ends?'term':'use');
    }
    for(const row of geo.extra){out+=`<rect x="${n(mx-3.5)}" y="${n(cy[row]-3.5)}" width="7" height="7" class="dg-port"/>`;use(row,mx);}
    if(!geo.cells.length)out+=boxAt(mx,geo.glyph[0],cw,frame?'frame':'M',frame?'dg-framebox':'dg-box');
    if(item.mode==='measure'){const my=cy[geo.cells.at(-1)?.row??geo.glyph[0]];out+=`<path d="M${n(bx+cw)} ${n(my-6)}a6 6 0 0 1 0 12Z" class="dg-meter"/>`+line(bx+cw+1,my+2,bx+cw+5,my-3,'dg-needle');}
    out+=caption(geo,mx,yTop)+links(geo,mx,yTop,yBottom);
    break;
   }
   case 'prep':{
    for(const row of geo.glyph){
     out+=item.style==='magic'?`<path d="M${n(x)} ${n(cy[row])}L${n(x+10)} ${n(cy[row]-BOX/2)}L${n(x+geo.w-10)} ${n(cy[row]-BOX/2)}L${n(x+geo.w)} ${n(cy[row])}L${n(x+geo.w-10)} ${n(cy[row]+BOX/2)}L${n(x+10)} ${n(cy[row]+BOX/2)}Z" class="dg-magic"/>`:rect(x,cy[row]-BOX/2,geo.w,BOX,'dg-prep');
     out+=text(cx,cy[row]+4,item.label,geo.ket?'dg-ket':'dg-gate');use(row,item.keep?cx:x+geo.w-1,item.keep?'use':'intro');
    }
    if(geo.extra.length){const far=geo.extra.reduce((a,b)=>Math.abs(cy[b]-cy[geo.top])>Math.abs(cy[a]-cy[geo.top])?b:a);out+=line(cx,cy[far]>yBottom?yBottom:yTop,cx,cy[far],'dg-link');for(const row of geo.extra){out+=`<rect x="${n(cx-3.5)}" y="${n(cy[row]-3.5)}" width="7" height="7" class="dg-port"/>`;use(row,cx);}}
    out+=caption(geo,cx,yTop);break;
   }
   case 'alloc':for(const row of geo.glyph){out+=`<path d="M${n(x)} ${n(cy[row]-8)}h13l7 8l-7 8h-13Z" class="dg-alloc${item.mark==='G'?' is-group':''}"/>`+text(x+7.5,cy[row]+3.5,item.mark??(item.patch?'P':'A'),'dg-tiny');use(row,x+19,'intro');}out+=caption(geo,x+10,yTop);break;
   case 'release':for(const row of geo.glyph){out+=line(cx-4.5,cy[row]-4.5,cx+4.5,cy[row]+4.5,'dg-release')+line(cx-4.5,cy[row]+4.5,cx+4.5,cy[row]-4.5,'dg-release');use(row,cx,'term');}break;
   case 'box':{
    if(item.style==='route'){
     // Routing connects the listed sites: a dashed link with a marker on each.
     out+=line(cx,cy[geo.top],cx,cy[geo.bottom],'dg-routeline');
     for(const row of geo.glyph){out+=`<path d="M${n(cx-5)} ${n(cy[row])}l5 -5l5 5l-5 5Z" class="dg-routemark"/>`;use(row,cx);}
     out+=caption(geo,cx,yTop+6);break;
    }
    const cls=item.style==='note'?'dg-note':'dg-generic';
    out+=rect(x,yTop,geo.w,yBottom-yTop,cls,3);
    out+=text(cx,(yTop+yBottom)/2+4,item.label,item.style==='note'?'dg-notetext':'dg-gate');
    for(const row of geo.glyph)use(row,cx);
    out+=caption(geo,cx,yTop)+links(geo,cx,yTop,yBottom);break;
   }
   case 'call':{
    out+=rect(x,yTop,geo.w,yBottom-yTop,'dg-call',4);
    places.push({kind:'call',name:item.name??'',line:item.line,x:n(x),y:n(yTop),w:n(geo.w),h:n(yBottom-yTop),label:geo.lines[0]??''});
    if(geo.single){
     let tx=x+9;
     geo.lines.forEach((value,i)=>{out+=text(tx,(yTop+yBottom)/2+4,value,i?'dg-args':'dg-callname','start');tx+=(i?mono(value,10):sans(value,12))+5;});
    }else{
     const lineH=12,start=(yTop+yBottom)/2-geo.lines.length*lineH/2+9;
     geo.lines.forEach((value,i)=>{out+=text(cx,start+i*lineH,value,i?'dg-args':'dg-callname');});
    }
    for(const row of geo.glyph)use(row,cx);
    break;
   }
   case 'rec':{
    const row=geo.glyph[0],w=geo.w,h=18;
    out+=item.shape==='hex'?`<path d="M${n(x)} ${n(cy[row])}l7 ${-h/2}h${n(w-14)}l7 ${h/2}l-7 ${h/2}h${n(-(w-14))}Z" class="dg-hex"/>`:rect(x,cy[row]-h/2,w,h,'dg-recbox');
    out+=text(cx,cy[row]+4,geo.text,'dg-gate');use(row,cx,geo.home==='write'?'intro':'use');
    for(const other of geo.extra){out+=line(cx+8,cy[other]>cy[row]?cy[row]+h/2:cy[row]-h/2,cx+8,cy[other],'dg-link')+`<rect x="${n(cx+4.5)}" y="${n(cy[other]-3.5)}" width="7" height="7" class="dg-port"/>`;use(other,cx+8);}
    out+=caption(geo,cx,cy[row]-h/2)+links(geo,cx,cy[row]-h/2,cy[row]+h/2);break;
   }
   case 'merge':{
    // Operand patches enter a funnel and leave as one merged patch, which lasts until its split.
    // The Pauli each operand contributes, as in a joint measurement; then the funnel.
    const base=x+22,tip=x+48;
    for(const cell of geo.cells){out+=rect(x,cy[cell.row]-BOX/2,22,BOX,`dg-cell ${PAULI[cell.p]}`)+text(x+11,cy[cell.row]+4,cell.text,'dg-pauli');use(cell.row,x+2);}
    out+=`<path d="M${n(base)} ${n(yTop-3)}L${n(tip)} ${n((yTop+yBottom)/2)}L${n(base)} ${n(yBottom+3)}Z" class="dg-merge"/>`;
    out+=text(tip+8,(yTop+yBottom)/2+3.5,geo.name,'dg-barname','start');
    const ports=[...geo.bridge.map(row=>[row,'bridge']),...geo.checks.map(row=>[row,'checks'])];
    if(ports.length){const far=ports.reduce((a,b)=>Math.abs(cy[b[0]]-cy[geo.top])>Math.abs(cy[a[0]]-cy[geo.top])?b:a)[0];out+=line(x+31,cy[far]>yBottom?yBottom-2:yTop+2,x+31,cy[far],'dg-link');}
    for(const [row,role] of ports){out+=`<rect x="${n(x+27.5)}" y="${n(cy[row]-3.5)}" width="7" height="7" class="dg-port${role==='bridge'?' is-bridge':''}"/>`+text(x+39,cy[row]-5,role,'dg-role','start');use(row,x+31);}
    out+=links(geo,x+geo.w-8,yTop-3,yBottom+3);
    bars.push({name:item.name,from:tip-1,top:yTop,bottom:yBottom,item,rows:geo.glyph});
    break;
   }
   case 'split':{
    out+=`<path d="M${n(x+geo.w)} ${n(yTop-3)}L${n(x)} ${n((yTop+yBottom)/2)}L${n(x+geo.w)} ${n(yBottom+3)}Z" class="dg-split"/>`;
    for(const row of geo.glyph)use(row,x+geo.w-2);
    out+=links(geo,x+geo.w-6,yTop-3,yBottom+3);
    const bar=bars.findLast(b=>b.item===geo.closes&&b.to==null);if(bar)bar.to=x+1;
    break;
   }
   case 'extract':{
    out+=rect(x,yTop,geo.w,yBottom-yTop,'dg-extract',3);
    for(let tx=x+6;tx<x+geo.w-3;tx+=7)out+=line(tx,yTop,tx,yTop-5,'dg-tickmark');
    out+=text(cx,(yTop+yBottom)/2+4,geo.text,'dg-gate');
    for(const row of geo.glyph)if(!geo.onBar)use(row,cx);
    if(geo.extra.length){const far=geo.extra.reduce((a,b)=>Math.abs(cy[b]-cy[geo.top])>Math.abs(cy[a]-cy[geo.top])?b:a);out+=line(cx-8,cy[far]>yBottom?yBottom:yTop,cx-8,cy[far],'dg-link');for(const row of geo.extra){out+=`<rect x="${n(cx-11.5)}" y="${n(cy[row]-3.5)}" width="7" height="7" class="dg-port"/>`;use(row,cx-8);}}
    out+=links(geo,cx+6,yTop,yBottom);break;
   }
   case 'skip':out+=text(cx,cy[geo.glyph[0]]+4,'skip','dg-skip');break;
  }
  // A statement with a note is underlined in the colour of its note, so what takes time can be found on the wires.
  const noted=noteOf.get(item);
  if(noted&&(noted.amount>0||noted.open))out+=rect(x,yBottom+1.8,geo.w,2.6,`dg-priced${noted.parts?.[0]?.tone==='call'?' is-call':''}`,1);
  ops.push(group(item,out));
 }
 const ticks=[];
 function place(sequence,origin){
  for(const tick of sequence.ticks)ticks.push({...tick,x:origin+tick.x});
  for(const {item,geo,x} of sequence.placed){
   const ax=origin+x;
   if(!geo.block){drawOp(item,geo,ax);continue;}
   const y0=cy[geo.top]-ROW_H[rows[geo.top].cls]/2-geo.up+2,y1=cy[geo.bottom]+ROW_H[rows[geo.bottom].cls]/2+geo.down-2;
   let out='';const attrs=`data-line="${item.line}" data-end="${item.end}" tabindex="-1"`,tip=`<title>${escape(`${item.line}: ${item.text}`)}</title>`;
   places.push({kind:'frame',type:item.kind,line:item.line,x:n(ax),y:n(y0),w:n(geo.w),h:n(y1-y0),label:geo.label??''});
   frames.push(`<g class="dg-block" ${attrs}>${tip}${rect(ax,y0,geo.w,y1-y0,`dg-frame dg-frame-${item.kind}${item.empty?' is-empty':''}`,5)}${text(ax+7,y0+11.5,geo.label,`dg-frametitle dg-frametitle-${item.kind}`,'start')}</g>`);
   geo.controls.forEach((ref,i)=>{
    for(const row of L.rowsOf(ref)){
     const inside=cy[row]>y0&&cy[row]<y1,px=inside?ax:ax+10+i*7;
     if(ref.cls==='c'){out+=inside?'':double(`M${n(px)} ${n(cy[row])}L${n(px)} ${n(cy[row]>y1?y1:y0)}`);out+=`<circle cx="${n(px)}" cy="${n(cy[row])}" r="3" class="dg-rec-dot"/>`;}
     else{out+=inside?'':line(px,cy[row],px,cy[row]>y1?y1:y0,'dg-link');out+=`<circle cx="${n(px)}" cy="${n(cy[row])}" r="3.4" class="dg-dot"/>`;}
     use(row,px);
    }
   });
   if(out)marks.push(`<g class="dg-op dg-control" ${attrs}>${tip}${reach(out)}${out}</g>`);
   // Rows that exist only inside this frame.
   for(const [key,ref] of item.scoped)segments.push({row:L.rowsOf(ref)[0],from:ax+PAD+geo.gutter-3,to:ax+geo.w-4,label:ref.label,cls:ref.cls,bundle:Boolean(ref.band)});
   place(geo.inner,ax+PAD+geo.gutter);
  }
 }
 place(top,gutter);
 const right=gutter+Math.max(top.w,60);
 // Merged patches: from the funnel to the matching split, over the operand rows.
 for(const bar of bars){
  const to=bar.to??right;
  back.push(`<rect x="${n(bar.from)}" y="${n(bar.top)}" width="${n(Math.max(to-bar.from,4))}" height="${n(bar.bottom-bar.top)}" class="dg-bar${bar.to==null?' is-open':''}"/>`);
 }
 // Wires. A row begins at the operation that introduces it and ends at the one that releases it.
 const wire=(row,from,to)=>{
  const yy=cy[row.i];
  if(to-from<2)return '';
  if(row.cls==='c')return double(`M${n(from)} ${n(yy)}L${n(to)} ${n(yy)}`);
  if(row.cls==='L')return `<rect x="${n(from)}" y="${n(yy-4)}" width="${n(to-from)}" height="8" class="dg-patch"/>`;
  if(row.cls==='n')return '';
  return line(from,yy,to,yy,row.bundle?'dg-wire dg-bundle':'dg-wire')+(row.bundle?line(from+7,yy+5,from+13,yy-5,'dg-slash')+(row.width!=null?text(from+16,yy-6,row.width,'dg-tiny','start'):''):'');
 };
 const wires=[],labels=[];
 const trimmed=(list,from,to,index)=>{
  const inside=list.filter(u=>u.x>=from-1&&u.x<=to+1).sort((a,b)=>a.x-b.x);
  if(!inside.length)return [from,to];
  let start=inside[0].kind==='intro'?inside[0].x:from;
  // A record read before it is written here begins where an overlapping record is written.
  if(start===from&&index!=null&&rows[index].cls==='c'&&rows[index].range){
   const [lo,hi]=rows[index].range;
   const earlier=rows.flatMap((other,j)=>j!==index&&other.reg===rows[index].reg&&other.range&&other.range[0]<hi&&lo<other.range[1]?uses[j].filter(u=>u.kind==='intro'&&u.x<inside[0].x).map(u=>u.x):[]);
   if(earlier.length)start=Math.min(...earlier);
  }
  return [start,inside.at(-1).kind==='term'?inside.at(-1).x:to];
 };
 rows.forEach((row,i)=>{
  row.i=i;
  if(row.lane)return;
  const [from,to]=trimmed(uses[i],gutter,right,i);
  wires.push(wire(row,from,to));
  labels.push(wireLabel(gutter-8,cy[i]+3.5,row.label,`dg-label${row.cls==='c'?' dg-label-c':''}`));
 });
 for(const seg of segments){
  const row=rows[seg.row],[from,to]=trimmed(uses[seg.row],seg.from,seg.to);
  wires.push(wire({...row,bundle:seg.bundle,width:null},from,to));
  labels.push(wireLabel(seg.from-4,cy[seg.row]+3.5,seg.label,`dg-label dg-label-local${seg.cls==='c'?' dg-label-c':''}`));
 }
 // The ruler of the drawing: the start times a schedule writes, or the times that follow from the notes.
 const timing=!L.timed&&lane.notes.length?timeline(top,rows,L.note,noteOf,gutter):null;
 // A schedule is written in the order of its program, not of its clock: the ruler keeps the latest start time
 // reached so far, so time never runs back along it. Each column's own start time is drawn above the column.
 const written=[];let latest=-Infinity;
 if(L.timed)for(const tick of [...ticks].sort((a,b)=>a.x-b.x)){
  const ns=/^\d+(?:\.\d+)?$/.test(tick.full)?Number(tick.full):null;
  if(ns!=null?ns<=latest:written.at(-1)?.label===tick.full)continue;
  if(ns!=null)latest=ns;
  written.push({x:n(tick.x),label:tick.full,ns});
 }
 // What each line takes and when, for a reader that points at it: the first statement of a line speaks for it.
 const when=new Map();
 const tell=(item,time)=>{
  if(item.line==null||when.has(item.line))return;
  const note=noteOf.get(item);if(!note&&!time)return;
  when.set(item.line,{...(note?{label:note.label,amount:note.amount??0}:{}),...(time?{start:time.start,end:time.end,more:time.more,...(time.inside?{inside:true}:{})}:{})});
 };
 if(timing)for(const [item,time] of timing.times)tell(item,time);
 for(const note of lane.notes)tell(note.item,null);
 const timeRuler=L.timed?(written.length?{written:true,marks:written}:null):timing?{written:false,marks:timing.marks,total:timing.total,more:timing.more}:null;
 const rulerSvg=L.timed&&ticks.length?`<g class="dg-ruler">${text(gutter-8,14,'time, ns','dg-label','end')}${ticks.map(t=>`<g><title>${escape(`time ${t.full} ns`)}</title>${line(t.x,17,t.x,21,'dg-tickmark')}${text(t.x,13,t.label,'dg-tick','start')}</g>`).join('')}</g>`:'';
 // Each chip: the text, and under it a bar as long as its share of the largest amount in this drawing.
 const laneSvg=lane.rows?`<g class="dg-lane">${rect(gutter-4,laneTop-2,width-gutter,lane.rows*LANE_ROW+2,'dg-lane-bg',4)}${text(gutter-8,laneTop+11,laneTitle,'dg-label','end')}${lane.notes.filter(note=>note.row!=null).map(note=>{
  const x=gutter+note.cx,yRow=laneTop+(note.row??0)*LANE_ROW,parts=note.parts??[{amount:note.amount??0}];
  let at=x-LANE_BAR/2,bar='';
  const when=timing?.times.get(note.item);
  places.push({kind:'note',line:note.item.line,x:n(x),y:n(yRow),w:LANE_BAR,h:LANE_ROW,label:note.label,amount:note.amount??parts.reduce((sum,part)=>sum+(part.amount??0),0),...(when?{start:when.start,end:when.end,more:when.more}:{})});
  for(const part of parts){const w=lane.most>0?Math.max(part.amount>0?2:0,part.amount/lane.most*LANE_BAR):0;if(w>0)bar+=`<rect x="${n(at)}" y="${n(yRow+13)}" width="${n(w)}" height="3.5" rx="1" class="dg-cost-bar${part.tone?` is-${part.tone}`:''}"/>`;at+=w;}
  return `<g class="dg-op dg-cost" data-line="${note.item.line}" data-end="${note.item.end}" tabindex="-1"><title>${escape(`${note.item.line}: ${note.item.text}\n${note.title??note.label}`)}</title>${text(x,yRow+10,note.label,'dg-cost-text')}${rect(x-LANE_BAR/2,yRow+13,LANE_BAR,3.5,'dg-cost-track',1)}${bar}</g>`;
 }).join('')}</g>`:'';
 if(rulerSvg)for(const t of ticks)places.push({kind:'tick',x:n(t.x),y:4,w:0,h:12,label:t.label});
 const svg=`<svg class="dg" viewBox="0 0 ${n(width)} ${n(height)}" width="${n(width)}" height="${n(height)}" role="img" aria-label="${escape(unit.title||'Program fragment')}: circuit drawing">${rulerSvg}${laneSvg}<g class="dg-frames">${frames.join('')}</g><g class="dg-wires">${wires.join('')}</g><g class="dg-bars">${back.join('')}</g><g class="dg-labels">${labels.join('')}</g><g class="dg-ops">${marks.join('')}${ops.join('')}</g></svg>`;
 const drawn=new Set();
 const collect=seq=>{for(const p of seq.placed){for(let l=p.item.line;l<=p.item.end&&l<p.item.line+1;l++)drawn.add(l);if(p.geo.block)collect(p.geo.inner);}};
 collect(top);
 const unmatched=[];
 const scan=seq=>{for(const p of seq.placed){if(p.geo.unmatched)unmatched.push({line:p.item.line,text:'split without an open merge'});if(p.geo.block)scan(p.geo.inner);}};
 scan(top);
 for(const bar of bars)if(bar.to==null)unmatched.push({line:bar.item.line,text:`merge ${bar.name||''} is not split in this unit`.replace('  ',' ')});
 return {svg,width,height,gutter,places,ruler:timeRuler,when:[...when],rows:rows.length,lines:[...drawn],issues:unmatched};
}
