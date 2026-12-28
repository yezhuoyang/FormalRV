// Readers for the four program layers. Each turns program text into the same
// small model: declarations, code definitions, and units (programs and gadgets)
// whose bodies are operations and blocks, every one carrying its source lines.
//
// A reader never drops a statement. What it does not recognise becomes a
// labelled box on the wires the statement names, and is counted.
import {canon,pretty} from './expr.js';

export const LAYERS=['prog','qppm','qec','sysprog'];
const RECORDS=new Set(['c','m','syndrome']);
// Record registers: the three built-in ones (also as `c.qec`), and the groups a `records` line declares.
let declaredRecords=new Set();
const isRecord=reg=>RECORDS.has(reg.split('.')[0])||declaredRecords.has(reg);
const DECLARATION=/^(code|codes|params|arrays|amps|use|map|define|spec|machine|maintenance|resource|noise|faults|success|shots|witness|table)\b/;

// ── Lines and blocks ─────────────────────────────────────────────────────
const depthChange=(text,open,close)=>{let d=0;for(const ch of text){if(open.includes(ch))d++;else if(close.includes(ch))d--;}return d;};
export function readTree(text){
 const rows=[];let pending=null;
 String(text).replace(/\r/g,'').split('\n').forEach((raw,i)=>{
  const body=raw.trim(),indent=raw.length-raw.trimStart().length;
  if(pending){
   // A statement continues while a brace is open, or while a bracket is open and the next line is indented further.
   if(pending.depth>0||(pending.open>0&&body&&indent>pending.indent)||(pending.header&&body&&!/:$/.test(pending.text))){
    pending.text+=' '+body;pending.end=i+1;pending.depth+=depthChange(raw,'{','}');pending.open+=depthChange(raw,'([',')]');
    if(pending.depth<=0&&pending.open<=0&&!(pending.header&&!/:$/.test(pending.text))){rows.push(pending);pending=null;}
    return;
   }
   rows.push(pending);pending=null;
  }
  if(!body||body.startsWith('--')||body.startsWith('#'))return;
  const row={n:i+1,end:i+1,indent,text:body,depth:depthChange(body,'{','}'),open:depthChange(body,'([',')]'),kids:[]};
  // A program or gadget header runs until the line that ends in a colon.
  row.header=/^(program|gadget)\b/.test(body)&&!/:$/.test(body);
  if(row.depth>0||row.open>0||row.header)pending=row;else rows.push(row);
 });
 if(pending)rows.push(pending);
 const root={indent:-1,kids:[]},stack=[root];
 for(const row of rows){
  while(stack.at(-1).indent>=row.indent)stack.pop();
  stack.at(-1).kids.push(row);stack.push(row);
 }
 const close=node=>{for(const kid of node.kids)node.end=Math.max(node.end??0,close(kid));return node.end;};
 root.kids.forEach(close);
 return root.kids;
}

// ── Brackets: `[a, b)` is a half-open band, so depth ignores bracket type ─
const OPEN='([{',CLOSE=')]}';
function closing(text,at){let d=0;for(let i=at;i<text.length;i++){if(OPEN.includes(text[i]))d++;else if(CLOSE.includes(text[i])){d--;if(d===0)return i;}}return -1;}
export function splitTop(text,separator=','){
 const parts=[];let d=0,start=0;
 for(let i=0;i<text.length;i++){
  const ch=text[i];
  if(ch==='|'&&/^\|[^|>\s]{0,12}>/.test(text.slice(i))){i=text.indexOf('>',i);continue;}
  if(OPEN.includes(ch))d++;else if(CLOSE.includes(ch))d--;
  else if(d===0&&text.startsWith(separator,i)){parts.push(text.slice(start,i));start=i+separator.length;i+=separator.length-1;}
 }
 parts.push(text.slice(start));
 return parts.map(s=>s.trim()).filter(Boolean);
}
// Every `name[...]` at the top level of a statement.
function scanRefs(text){
 const found=[],pattern=/([\p{L}_][\p{L}\p{N}_.]*)\[/gu;let match;
 while((match=pattern.exec(text))){
  const open=match.index+match[1].length,end=closing(text,open);
  if(end<0)break;
  found.push({name:match[1],inner:text.slice(open+1,end),close:text[end],start:match.index,end:end+1});
  pattern.lastIndex=end+1;
 }
 return found;
}
// The text after each keyword, in order: clauses('a with b -> c',[' with ',' -> ']).
function clauses(text,keys){
 const out={head:text};let rest=text,last='head',d;
 for(const key of keys){
  let at=-1;d=0;
  for(let i=0;i<rest.length;i++){const ch=rest[i];if(OPEN.includes(ch))d++;else if(CLOSE.includes(ch))d--;else if(d===0&&rest.startsWith(key,i)){at=i;break;}}
  if(at<0)continue;
  out[last]=rest.slice(0,at).trim();rest=rest.slice(at+key.length);last=key.trim();out[last]=rest.trim();
 }
 return out;
}

// ── Wire references ──────────────────────────────────────────────────────
const one=(reg,index,cls=isRecord(reg)?'c':'q')=>{const idx=canon(index);return {reg,cls,idx,key:`${reg}[${idx.key}]`,label:`${reg}[${idx.label}]`,vars:idx.vars};};
function band(reg,lo,hi,inclusive,cls=isRecord(reg)?'c':'q'){
 const a=canon(lo),b=canon(hi),end=inclusive?canon(`(${hi}) + 1`):b;
 if(a.symbolic===end.symbolic&&end.offset-a.offset===1)return one(reg,lo,cls);
 return {reg,cls,band:true,lo:a,end,key:`${reg}[${a.key}..${end.key})`,label:inclusive?`${reg}[${a.label}:${b.label}]`:`${reg}[${a.label}, ${b.label})`,vars:new Set([...a.vars,...b.vars]),
  width:a.symbolic===end.symbolic?Math.max(end.offset-a.offset,0):null};
}
const bus=(reg,cls=isRecord(reg)?'c':'q')=>({reg,cls,bus:true,key:`${reg}[*]`,label:reg,vars:new Set()});
// `data[3]`, `data[0:2]` (System, inclusive), `ancilla[0, 6)` (QEC, half-open),
// or `syndrome[8 +24]` (pass printouts: 24 places from 8).
function site(text,cls){
 const ref=scanRefs(text.trim())[0];
 if(!ref)return null;
 const run=/^(.*\S)\s\+(\S+)$/.exec(ref.inner);
 if(run&&ref.close===']')return band(ref.name,run[1],`(${run[1]}) + (${run[2]})`,false,cls);
 if(ref.close===')'){const [lo,hi]=splitTop(ref.inner);return hi==null?one(ref.name,ref.inner,cls):band(ref.name,lo,hi,false,cls);}
 const range=splitTop(ref.inner,':');
 return range.length===2?band(ref.name,range[0],range[1],true,cls):one(ref.name,ref.inner,cls);
}
const sites=(text,cls)=>splitTop(text).map(part=>site(part,cls)).filter(Boolean);
// `p[0],p[1],…,p[8]` is the band `p[0, 9)`: consecutive places of one register are joined.
function joined(refs){
 const out=[];
 for(const ref of refs){
  const last=out.at(-1);
  if(last&&!ref.band&&!ref.bus&&last.reg===ref.reg&&last.cls===ref.cls&&last.lo.symbolic===ref.idx.symbolic&&last.count+last.lo.offset===ref.idx.offset){last.count++;continue;}
  out.push(ref.band||ref.bus?{ref}:{reg:ref.reg,cls:ref.cls,lo:ref.idx,count:1,ref});
 }
 return out.map(run=>run.count>1?band(run.reg,run.lo.label,`${run.lo.symbolic?`${run.lo.symbolic} + `:''}${run.lo.offset+run.count}`,false,run.cls):run.ref);
}
// A code block `Family[b]`, a slot of it `Family[b][l]`, or a band of blocks `Family[a, b)`.
function logical(text){
 const refs=scanRefs(text.trim());
 if(!refs.length)return null;
 const first=refs[0];
 if(first.close===')'){const ref=site(text,'L');return ref;}
 const block=one(first.name,first.inner,'L');
 const slot=refs[1]&&refs[1].start===first.end&&refs[1].name===''?canon(refs[1].inner):null;
 return {...block,slot};
}
function logicalSlot(inner){
 // `LogicData[b][l]`: the second bracket is the logical index inside the block.
 const open=inner.indexOf('['),end=closing(inner,open);
 if(open<0||end<0)return null;
 const block=one(inner.slice(0,open).trim(),inner.slice(open+1,end),'L');
 const rest=inner.slice(end+1).trim();
 const slot=rest.startsWith('[')?canon(rest.slice(1,closing(rest,0))):null;
 return {...block,slot};
}

// ── Pauli products ───────────────────────────────────────────────────────
// QParamPPM and QParamSys: `Z q[i] X anc[a]^m[k]`.
function productSites(text){
 const factors=[],pattern=/([XYZ])\s*([\p{L}_][\p{L}\p{N}_.]*)\[/gu;let match;
 while((match=pattern.exec(text))){
  const open=match.index+match[0].length-1,end=closing(text,open);if(end<0)break;
  const factor={p:match[1],ref:site(text.slice(match.index+match[1].length,end+1).trim())};
  let next=end+1;
  if(text[next]==='^'){const sel=scanRefs(text.slice(next+1))[0];if(sel&&sel.start===0){factor.sel=site(text.slice(next+1,next+1+sel.end),'c');next+=1+sel.end;}}
  factors.push(factor);pattern.lastIndex=next;
 }
 return {factors};
}
// QParamQEC: `Z[LogicData[0][0]] X[LogicalAncilla[1][0]]^c[4,6)`.
function productLogical(text){
 const factors=[];let rest=text.trim(),note='';
 while(rest){
  const match=/^(-?)([XYZ])\[/.exec(rest);
  if(!match){note=rest;break;}
  const open=match[0].length-1,end=closing(rest,open);if(end<0){note=rest;break;}
  const ref=logicalSlot(rest.slice(open+1,end));if(!ref){note=rest;break;}
  const factor={p:match[2],ref,slot:ref.slot};
  rest=rest.slice(end+1).trim();
  if(rest.startsWith('^')){const sel=scanRefs(rest.slice(1))[0];if(sel&&sel.start===0){factor.sel=site(rest.slice(1,1+sel.end),'c');rest=rest.slice(1+sel.end).trim();}}
  factors.push(factor);
  if(rest.startsWith('*')||rest.startsWith('&'))rest=rest.slice(1).trim();
 }
 return {factors,note};
}
// Record selectors: `c[4,6)`, `syndrome[0,24)`, `source m[j]`, `¬…`, joined by commas.
function selectors(text){
 return splitTop(text).map(part=>{const negated=/^[¬!~]/.test(part);const body=part.replace(/^[¬!~]\s*/,'').replace(/^source\s+/,'');const ref=site(body,'c');return ref?{...ref,negated}:null;}).filter(Boolean);
}

const KET=text=>`|${text.replace(/^\|/,'').replace(/>$/,'')}⟩`;
const ANGLE=text=>text.replace(/pi/g,'π').replace(/\s+/g,'').replace(/^-/,'−');
const RELATION={'<=':'≤','>=':'≥','≤':'≤','≥':'≥','<':'<','>':'>'};

// ── Blocks shared by all layers ──────────────────────────────────────────
// The timestamp of a scheduled statement: `@` an expression, then a unit standing on its own, then the statement.
// The unit is looked for outside brackets only, so a time such as `@(Σ k < len[i - s + 2] . step[k]) ns` is
// not cut at the loop variable `s`.
const UNIT=/^(ns|us|µs|ms|s)(?=\s)/;
function timestamp(text){
 if(text[0]!=='@')return null;
 const packed=/^@\s*(\d+)(ns|us|µs|ms|s)\s+(.*)$/.exec(text);if(packed)return packed;
 let depth=0;
 for(let i=1;i<text.length;i++){
  const ch=text[i];
  if(ch==='('||ch==='['||ch==='{')depth++;
  else if(ch===')'||ch===']'||ch==='}')depth=Math.max(0,depth-1);
  else if(depth===0&&/\s/.test(ch)&&!/\s/.test(text[i+1]??' ')){
   const unit=UNIT.exec(text.slice(i+1));
   if(unit){const time=text.slice(1,i).trim(),rest=text.slice(i+1+unit[1].length).trim();if(time&&rest)return [text,time,unit[1],rest];}
  }
 }
 return null;
}
const FOR=/^for\s+(.+?)\s*(<=|≤|<|>=|≥|>)\s*([\p{L}_][\p{L}\p{N}_]*)\s*(<=|≤|<|>=|≥|>)\s*(.+?)(?:\s+(every|step)\s+(.+?)\s*(ns|us|µs|ms|s))?\s*:$/u;
function blockOf(row,body,reader){
 const text=row.text,base={t:'block',line:row.n,end:row.end,body,text};
 let match;
 if((match=FOR.exec(text))){
  const [,a,r1,name,r2,b,mode,period,unit]=match;
  // A loop whose bounds are numbers and leave no index never runs: it is drawn greyed.
  const lo=canon(a).value,hi=canon(b).value,up=r1==='<'||r1==='<='||r1==='≤';
  const first=up?lo+(r1==='<'?1:0):hi+(r2==='>'?1:0),last=up?hi-(r2==='<'?1:0):lo-(r1==='>'?1:0);
  const empty=lo!=null&&hi!=null&&last<first;
  return {...base,kind:'for',binds:[name],empty,label:`for ${pretty(a)} ${RELATION[r1]} ${name} ${RELATION[r2]} ${pretty(b)}`,note:[mode?`${mode} ${pretty(period)} ${unit}`:'',empty?'never runs':''].filter(Boolean).join(' · ')};
 }
 if(/^else\s*:$/.test(text))return {...base,kind:'else',label:'else'};
 if((match=/^if\s+(.+):$/.exec(text)))return {...base,kind:'if',label:`if ${pretty(match[1])}`};
 if((match=/^case\s+(.+):$/.exec(text)))return {...base,kind:'case',label:`case ${pretty(match[1])}`};
 if((match=/^(\d+)\s*:$/.exec(text)))return {...base,kind:'arm',label:`= ${match[1]}`};
 if((match=/^@\s*(.+):$/.exec(text)))return {...base,kind:'embed',label:`@ ${match[1]}`};
 if((match=/^ctrl\s+(.+):$/.exec(text)))return {...base,kind:'ctrl',label:'ctrl',ctlQ:[reader.qubit(match[1])]};
 if((match=/^when\s+⊕\s*([\p{L}_][\p{L}\p{N}_]*)\s*<\s*(.+?)\s*\.\s*\((.+)\)\s*:$/u.exec(text))){
  const [,name,bound,test]=match,[first,...more]=splitTop(test,'∧');
  return {...base,kind:'when',binds:[name],label:`when ⊕ ${name} < ${pretty(bound)}`,note:more.length?`∧ ${more.map(pretty).join(' ∧ ')}`:'',ctl:selectors(first)};
 }
 if((match=/^when\s+(.+):$/.exec(text)))return {...base,kind:'when',label:'when',ctl:selectors(match[1])};
 return null;
}

// ── Statements ───────────────────────────────────────────────────────────
const op=(row,kind,fields)=>({t:'op',kind,line:row.n,end:row.end,text:row.text,...fields});
const unknown=(row,refs)=>op(row,'box',{style:'note',label:row.text.split(/\s+/).slice(0,2).join(' '),refs,unknown:true});
const GATE1=new Set(['X','Y','Z','H','S','T','Sdg','Tdg','SX']);
const CONTROLLED={CX:'plus',CNOT:'plus',CCX:'plus',CZ:'Z',CCZ:'Z',CY:'Y'};
const dagger=name=>name.replace(/dg$/,'†');
function callOp(row,match,layer){
 let [,un,name,args,placement]=match;
 // The arguments end at the bracket that closes them; what follows `@` places the call (`f(n) @ shift(a, b)`).
 let depth=1,close=-1;
 for(let i=0;i<args.length&&close<0;i++){if(args[i]==='(')depth++;else if(args[i]===')'&&--depth===0)close=i;}
 if(close>=0){const rest=args.slice(close+1).trim();if(rest.startsWith('@')){placement=`${rest.slice(1).trim()})`;args=args.slice(0,close);}}
 const control=/^!ctl!/.test(name);
 return op(row,'call',{name:name.replace(/^!ctl!/,''),controlled:control,args:splitTop(args).map(pretty),placement:placement?.trim(),uncompute:Boolean(un),layer});
}

const readers={
 // QParam: a circuit over q[·] with records c[·].
 prog:{
  qubit:text=>one('q',text),
  statement(row){
   const text=row.text;let match;
   if((match=/^measure\s+(.+?)\s*(?:↦|->|→)\s*(.+)$/.exec(text)))return op(row,'ppm',{mode:'measure',factors:[{p:'Z',ref:this.qubit(match[1])}],out:[site(match[2],'c')].filter(Boolean)});
   if((match=/^(uncompute\s+)?([\p{L}_!][\p{L}\p{N}_.'!]*)\s*\((.*)\)\s*(?:@\s*(.+))?$/u.exec(text))){
    const [,un,name,inner,placement]=match,args=splitTop(inner);
    if(!un&&!placement){
     if(GATE1.has(name)&&args.length===1)return op(row,'gate',{label:dagger(name),targets:[this.qubit(args[0])]});
     if(name==='Rz'&&args.length===2)return op(row,'gate',{label:`Rz(${pretty(args[1])})`,targets:[this.qubit(args[0])],wide:true});
     if(CONTROLLED[name]&&args.length>=2)return op(row,'cx',{controls:args.slice(0,-1).map(a=>this.qubit(a)),target:this.qubit(args.at(-1)),mark:CONTROLLED[name]});
     if(name==='SWAP'&&args.length===2)return op(row,'cx',{controls:[this.qubit(args[0])],target:this.qubit(args[1]),mark:'swap'});
    }
    return callOp(row,match,'prog');
   }
   if(text==='skip')return op(row,'skip',{});
   return unknown(row,[]);
  },
 },
 // QParamPPM: Pauli-product measurements, frames, prepared states.
 qppm:{
  qubit:text=>site(text),
  statement(row){
   const text=row.text;let match;
   if((match=/^measure\s+(.+?)\s*->\s*(.+)$/.exec(text)))return op(row,'ppm',{mode:'measure',factors:productSites(match[1]).factors,out:[site(match[2],'c')].filter(Boolean)});
   if((match=/^frame\s*\(([^)]*)\)\s*(.+)$/.exec(text)))return op(row,'ppm',{mode:'frame',factors:productSites(match[2]).factors,tag:ANGLE(match[1])});
   if((match=/^frame\s+(.+)$/.exec(text)))return op(row,'ppm',{mode:'frame',factors:productSites(match[1]).factors});
   if((match=/^prepare\s+\|([^>]+)>\s*->\s*(.+)$/.exec(text))){
    const ref=site(match[2]),ports=match[1]==='CCZ'?3:match[1]==='AutoCCZ'?9:1;
    return op(row,'prep',{label:KET(match[1]),targets:[ports>1&&ref&&!ref.band?band(ref.reg,ref.idx.label,`${ref.idx.label} + ${ports}`,false):ref].filter(Boolean),style:'state'});
   }
   // Pass printouts mark how a rotation will be realised: `quarter rot …  [anc 1, rec 2]`.
   if((match=/^(?:(quarter|inject)\s+)?rot\s+(.+?)\s+by\s+(.+?)(?:\s+\[([^\]]*)\])?$/.exec(text)))return op(row,'ppm',{mode:'rot',factors:productSites(match[2]).factors,tag:[match[1],ANGLE(match[3])].filter(Boolean).join(' '),sub:match[4]??''});
   if((match=/^ppmrot\s*\(([^)]*)\)\s*(.+?)\s+with\s+(.+?)\s+magic\s+states\s+(.+)$/.exec(text))){
    const refs=sites(match[4].replace(/\)\s+(?=\w+\[)/g,'), '));
    return op(row,'ppm',{mode:'rot',factors:productSites(match[2]).factors,tag:`ppmrot ${ANGLE(match[1])}`,sub:`${pretty(match[3])} magic states`,extra:refs.filter(r=>r.cls==='q'),out:refs.filter(r=>r.cls==='c')});
   }
   if((match=/^gate\s+(\w+)\s+(.+)$/.exec(text))){
    const refs=sites(match[2]);
    if(GATE1.has(match[1])&&refs.length===1)return op(row,'gate',{label:dagger(match[1]),targets:refs});
    if(CONTROLLED[match[1]]&&refs.length>=2)return op(row,'cx',{controls:refs.slice(0,-1),target:refs.at(-1),mark:CONTROLLED[match[1]]});
   }
   if((match=/^parity\s+(.+?)\s*<-\s*(.+)$/.exec(text))){
    const refs=scanRefs(match[2]).filter(r=>isRecord(r.name)).map(r=>site(match[2].slice(r.start,r.end),'c'));
    return op(row,'rec',{label:'⊕',sub:pretty(match[2].replace(/^⊕\s*/,'')),ins:refs,out:[site(match[1],'c')].filter(Boolean)});
   }
   if((match=/^(uncompute\s+)?([\p{L}_!][\p{L}\p{N}_.'!]*)\s*\((.*)\)\s*(?:@\s*(.+))?$/u.exec(text)))return callOp(row,match,'qppm');
   if(text==='skip')return op(row,'skip',{});
   return unknown(row,scanRefs(text).map(r=>site(text.slice(r.start,r.end))).filter(Boolean));
  },
 },
 // QParamQEC: code blocks, merges and splits, extraction and decoding.
 qec:{
  qubit:text=>site(text),
  statement(row,ctx){
   const text=row.text;let match;
   if((match=/^alloc\s+(.+)$/.exec(text))){const ref=this.place(match[1],ctx);if(ref)return op(row,'alloc',{targets:[ref],patch:ref.cls==='L'});}
   if((match=/^prepare\s+(lanes\s+)?(.+?)\s*->\s*(.+)$/.exec(text))){
    const state=match[2].trim();
    return op(row,'prep',{label:/^\|/.test(state)?KET(state):pretty(state),sub:match[1]?'lanes':'',targets:[this.place(match[3],ctx)],style:'state',keep:true});
   }
   if((match=/^(?:(.+?)\s+)?magic\s+(lanes\s+)?\|([^>]+)>\s*->\s*(.+)$/.exec(text)))return op(row,'prep',{label:KET(match[3]),sub:match[1]?`× ${pretty(match[1])}`:match[2]?'lanes':'',targets:[this.place(match[4],ctx)],style:'magic',keep:true});
   if(/^(?:\w+\s+\w+\s*=\s*)?(merge|mergebatch|surgery)\b/i.test(text)){
    // `surgery P on Block …` measures one block's operator through an ancilla system; like a merge, it stays open until its split.
    const head=/^(?:(\w+)\s+(\w+)\s*=\s*)?(merge|mergebatch|surgery)\s+(.*)$/i.exec(text),parts=clauses(head[4],[' on ',' with ',' checks ',' -> ',' commuting=',' distinct=']);
    const products=splitTop(parts.head,'&').map(productLogical);
    ctx.merged.add(head[2]??'');
    return op(row,'merge',{name:head[2]??'',type:head[1]??'',batch:/^mergebatch$/i.test(head[3]),surgery:head[3]==='surgery',factors:products.flatMap(p=>p.factors),products:products.length,note:products.map(p=>p.note).filter(Boolean).join(' '),
     bridge:parts.with?sites(parts.with):[],checks:parts.checks?sites(parts.checks):[],out:parts['->']?sites(parts['->'],'c'):[],evidence:parts['commuting=']??''});
   }
   if((match=/^(.+?)\s*=\s*split\s+(\w+)\s*(?:->\s*(.+))?$/.exec(text)))return op(row,'split',{name:match[2],factors:productLogical(match[1]).factors,out:match[3]?sites(match[3],'c'):[]});
   if(text==='split')return op(row,'split',{name:'',factors:[],out:[]});
   if((match=/^extract\s+(.*)$/.exec(text))){
    const parts=clauses(match[1],[' phase=',' over ',' rounds=',' using ',' -> ']);
    const target=parts.head,name=/^[\p{L}_][\p{L}\p{N}_]*/u.exec(target)?.[0]??'';
    return op(row,'extract',{target:ctx.merged.has(name)?null:logicalSlot(target),merged:ctx.merged.has(name)?name:null,rounds:pretty((parts['rounds=']??'').split(/\s/)[0]||'?'),phase:parts['phase=']??'',over:parts.over??'',
     using:[...(parts.over?[this.place(parts.over.split(/\s+rounds=/)[0],ctx)].filter(Boolean):[]),...(parts.using?sites(parts.using):[])],out:parts['->']?sites(parts['->'],'c'):[]});
   }
   if((match=/^decode\s+rounds=(\S+)\s*(.*)$/.exec(text)))return op(row,'rec',{shape:'hex',label:'D',sub:`${pretty(match[1])} rounds`,ins:match[2]?sites(match[2],'c'):[],out:[]});
   if((match=/^measure\s+(.+?)\s*->\s*(.+)$/.exec(text)))return op(row,'ppm',{mode:'measure',factors:productLogical(match[1]).factors,out:sites(match[2],'c')});
   if((match=/^frame\s+(.*)$/.exec(text))){
    let body=match[1],ctl=[];
    if(body.startsWith('on ')){const at=body.search(/(^|\s)-?[XYZ]\[/);ctl=selectors(body.slice(3,at<0?body.length:at));body=at<0?'':body.slice(at).trim();}
    const product=productLogical(body);
    return op(row,'ppm',{mode:'frame',factors:product.factors,ctl,sub:product.note});
   }
   if((match=/^parity\s+(.+?)\s*<-\s*(.+)$/.exec(text))){
    const refs=scanRefs(match[2]).filter(r=>isRecord(r.name)).map(r=>site(match[2].slice(r.start,r.end),'c'));
    return op(row,'rec',{label:'⊕',sub:pretty(match[2].replace(/^⊕\s*/,'')),ins:refs,out:sites(match[1],'c')});
   }
   if((match=/^source\s+(.+?)\s*<-\s*(.+)$/.exec(text)))return op(row,'rec',{label:'store',ins:sites(match[2],'c'),out:sites(match[1],'c')});
   if((match=/^transversal\s+(\w+)\s+(.+)$/.exec(text))){
    // Operands are code blocks, or one logical operator of a block: `X[Aux[b][0]]`.
    const refs=splitTop(match[2],' ').map(part=>/^-?[XYZ]\[/.test(part)?logicalSlot(part.slice(part.indexOf('[')+1,-1)):this.place(part,ctx)).filter(Boolean);
    if(!refs.length)return unknown(row,[]);
    if(refs.length===1)return op(row,'gate',{label:dagger(match[1]),targets:refs,sub:'transversal'});
    return op(row,'cx',{controls:refs.slice(0,-1),target:refs.at(-1),mark:match[1]==='CX'?'plus':match[1]==='CZ'?'Z':match[1],sub:'transversal'});
   }
   if((match=/^(lanecnot|lanecz)\s+(.+?)\s*->\s*(\S+)\s*(.*)$/.exec(text)))return op(row,'cx',{controls:[this.place(match[2],ctx)],target:this.place(match[3],ctx),mark:match[1]==='lanecnot'?'plus':'Z',sub:`lanes ${match[4]}`.trim()});
   if((match=/^ppmrot\s*\((.*?)\)\s+(-?[XYZ]\[.+?)\s+with\s+(.+?)\s+magic\s+states\s*(.*)$/.exec(text))){
    const refs=scanRefs(match[4]).map(r=>site(match[4].slice(r.start,r.end))),rounds=/rounds=(\S+)/.exec(match[4])?.[1];
    return op(row,'ppm',{mode:'rot',factors:productLogical(match[2]).factors,tag:`ppmrot ${ANGLE(match[1])}`,sub:`${pretty(match[3])} magic states${rounds?` · ${pretty(rounds)} rounds`:''}`,extra:refs.filter(r=>r&&r.cls==='q'),out:refs.filter(r=>r&&r.cls==='c')});
   }
   if((match=/^readout\s+([XYZ])\s+(.+?)\s*->\s*(.+)$/.exec(text)))return op(row,'ppm',{mode:'measure',factors:[{p:match[1],ref:this.place(match[2],ctx)}],out:sites(match[3],'c'),sub:'readout',ends:true});
   if((match=/^(uncompute\s+)?([\p{L}_!][\p{L}\p{N}_.'!]*)\s*\((.*)\)$/u.exec(text)))return callOp(row,match,'qec');
   if(text==='skip')return op(row,'skip',{});
   const refs=scanRefs(text).map(r=>ctx.families.has(r.name)?logical(text.slice(r.start,r.end)):isRecord(r.name)||r.name==='ancilla'?site(text.slice(r.start,r.end)):null).filter(Boolean);
   return op(row,'box',{style:/^(lanemeasure|condmerge|syscall)\b/.test(text)?'generic':'note',label:text.split(/\s+/).slice(0,/^syscall/.test(text)?2:1).join(' '),refs:refs.filter(r=>r.cls!=='c'),ctl:[],out:refs.filter(r=>r.cls==='c'),unknown:!/^(lanemeasure|condmerge|syscall)\b/.test(text)});
  },
  // A destination: a code-block family (`LogicalAncilla[0,1)`) or physical scratch (`ancilla[0,6)`).
  place(text,ctx){const name=/^[\p{L}_][\p{L}\p{N}_]*/u.exec(text.trim())?.[0];return ctx.families.has(name)?logical(text):site(text);},
 },
 // QParamSys: timed physical operations and service calls.
 sysprog:{
  qubit:text=>site(text),
  statement(row,ctx){
   // A timestamp is an expression followed by a unit standing on its own: `@120 ns`, `@326600*bits + 1250105 ns`.
   const timed=timestamp(row.text);
   // Without a timestamp the statement is not scheduled yet: it is drawn in source order, off the ruler.
   const [,time,unit,text]=timed??[null,null,null,row.text],at=timed?{time:pretty(time),unit}:{};let match;
   if(text==='skip')return op(row,'skip',at);
   if(!timed){
    // The scheduler's pass printouts: named groups of qubits and records, not yet placed or timed.
    if((match=/^group\s+([\w.]+)\[(.+)\]\s*(\w+)?$/.exec(text))){ctx.groups.set(match[1],match[2]);return op(row,'alloc',{targets:[band(match[1],'0',match[2],false,'q')],mark:'G',sub:match[3]??''});}
    if((match=/^(request|release)\s+([\w.]+)$/.exec(text))){const size=ctx.groups.get(match[2]);return op(row,match[1]==='request'?'alloc':'release',{targets:[size?band(match[2],'0',size,false,'q'):bus(match[2],'q')]});}
    if((match=/^(request|release)\s+([\w.]+\[.*\])$/.exec(text))){const ref=site(match[2]);if(ref)return op(row,match[1]==='request'?'alloc':'release',{targets:[ref]});}
    if((match=/^records\s+(\w+)\s+([\w.]+)\[(.+)\]$/.exec(text))){declaredRecords.add(match[2]);return op(row,'rec',{label:'records',sub:match[1],ins:[],out:[band(match[2],'0',match[3],false,'c')]});}
    if((match=/^measure\s+([XYZ])\s+(\S.*?)\s*->\s*(.+)$/.exec(text)))return op(row,'ppm',{mode:'measure',factors:sites(match[2]).map(ref=>({p:match[1],ref})),out:sites(match[3],'c'),physical:true});
    if((match=/^magic\s+\|([^>]+)>\s*->\s*(.+?)(?:\s+with\s+(.+))?$/.exec(text)))return op(row,'prep',{label:KET(match[1]),targets:joined(sites(match[2])),style:'magic',keep:true,extra:match[3]?joined(sites(match[3])):[],sub:match[3]?'factory':''});
    if(/^frame\s+\[/.test(text)){const open=text.indexOf('['),end=closing(text,open);if(end>0)return op(row,'ppm',{mode:'frame',factors:productSites(text.slice(end+1)).factors,ctl:selectors(text.slice(open+1,end))});}
   }
   // `ancilla[a:a+1]` names the pair itself: a short band stands for its members, in order.
   const members=refs=>refs.flatMap(ref=>ref.band&&ref.width>=2&&ref.width<=4?Array.from({length:ref.width},(_,i)=>one(ref.reg,ref.lo.symbolic?`${ref.lo.symbolic} + ${ref.lo.offset+i}`:String(ref.lo.offset+i),ref.cls)):[ref]);
   if((match=/^(H|S|Sdg|X|Y|Z|T|Tdg)\s+(\w+\[.*)$/.exec(text)))return op(row,'gate',{...at,label:dagger(match[1]),targets:sites(match[2])});
   if((match=/^(CNOT|CX|CZ|CY)\s+(.+)$/.exec(text))){const refs=members(sites(match[2]));if(refs.length>=2)return op(row,'cx',{...at,controls:refs.slice(0,-1),target:refs.at(-1),mark:CONTROLLED[match[1]]});}
   // Record arithmetic: `c[a:b] -> parity bits=n ⊕ … -> c[k]`.
   {const flow=splitTop(text,'->');if(flow.length===3&&/^parity\b/.test(flow[1])){const bits=/bits=(\S+)/.exec(flow[1])?.[1];return op(row,'rec',{...at,label:'⊕',sub:bits?`${pretty(bits)} bits`:'',ins:selectors(flow[0]),out:selectors(flow[2])});}}
   if((match=/^measure\s+basis=([XYZ])\s+(.+?)\s*(?:->\s*(.+))?$/.exec(text)))return op(row,'ppm',{...at,mode:'measure',factors:sites(match[2]).map(ref=>({p:match[1],ref})),out:match[3]?sites(match[3],'c'):[],physical:true});
   if((match=/^(request_ancilla|release_ancilla)\s+count=(.+)$/.exec(text))){
    const refs=scanRefs(match[2]),last=refs.at(-1);
    if(last)return op(row,match[1]==='request_ancilla'?'alloc':'release',{...at,targets:[site(match[2].slice(last.start))],count:pretty(match[2].slice(0,last.start).replace(/\bpatch\b/,'').trim()),patch:/\bpatch\b/.test(match[2])});
   }
   if((match=/^ppm_rotate\s+(.*)$/.exec(text))){
    const at0=match[1].search(/(^|\s)[XYZ]\s*[\p{L}_][\p{L}\p{N}_]*\[/u),head=at0<0?match[1]:match[1].slice(0,at0),field=key=>new RegExp(`${key}=(.+?)(?=\\s+\\w+=|$)`).exec(head)?.[1]?.trim();
    return op(row,'ppm',{...at,mode:'rot',factors:at0<0?[]:productSites(match[1].slice(at0)).factors,tag:`rotate ${ANGLE(field('angle')??'')}`,sub:[field('magic')&&`${pretty(field('magic'))} magic states`,field('rounds')&&`${pretty(field('rounds'))} rounds`].filter(Boolean).join(' · ')});
   }
   if((match=/^route\s+(.+)$/.exec(text)))return op(row,'box',{...at,style:'route',label:'route',refs:sites(match[1])});
   if((match=/^(?:(.+?)\s+)?request_magic\s+state=\|([^>]+)>\s*(?:with\s+)?(.*)$/.exec(text))){
    const output=match[1]?sites(match[1]):sites(match[3]),workspace=match[1]&&match[3]?sites(match[3]):[];
    return op(row,'prep',{...at,label:KET(match[2]),targets:output,style:'magic',keep:true,extra:workspace,sub:workspace.length?'factory':''});
   }
   if((match=/^(?:(.+?)\s*->\s*)?decode_syndrome\s*(.*)$/.exec(text)))return op(row,'rec',{...at,shape:'hex',label:'D',sub:match[2].replace(/rounds=(\S+)/,'$1 rounds').replace(/\s+/g,' ').trim(),ins:match[1]?sites(match[1],'c'):[],out:[],extra:scanRefs(match[2]).map(r=>site(match[2].slice(r.start,r.end))).filter(r=>r&&r.cls==='q')});
   if((match=/^(?:(.+?)\s*->\s*)?pauli_frame_update\s*(.*)$/.exec(text)))return op(row,'ppm',{...at,mode:'frame',factors:productSites(match[2]).factors,ctl:match[1]?sites(match[1],'c'):[]});
   if((match=/^call\s+(uncompute\s+)?([\p{L}_!][\p{L}\p{N}_.'!]*)\s*\((.*)\)$/u.exec(text)))return {...callOp(row,[null,match[1],match[2],match[3]],'sysprog'),...at};
   if((match=/^idle_extract\s+(.+)$/.exec(text))){const refs=scanRefs(match[1]);return op(row,'box',{...at,style:'generic',label:'idle extract',sub:match[1].slice(0,refs[0]?.start??match[1].length).trim(),refs:refs.map(r=>site(match[1].slice(r.start,r.end))).filter(Boolean)});}
   // A member that is not lowered to physical operations yet still holds QParamQEC statements.
   if(!timed)return readers.qec.statement(row,ctx);
   const refs=scanRefs(text).map(r=>site(text.slice(r.start,r.end))).filter(Boolean);
   return op(row,'box',{...at,style:'note',label:text.split(/\s+/)[0],refs:refs.filter(r=>r.cls==='q'),out:refs.filter(r=>r.cls==='c'),unknown:true});
  },
 },
};

function bodyOf(rows,reader,ctx){
 const out=[];
 for(const row of rows){
  if(row.kids.length||/:$/.test(row.text)&&/^(for|if|else|when|ctrl|case|@|\d+\s*:)/.test(row.text)){
   const block=blockOf(row,bodyOf(row.kids,reader,ctx),reader);
   if(block){out.push(block);continue;}
   // Not a block header: an ordinary statement whose following lines are indented too far. Read both.
   out.push(/:$/.test(row.text)?unknown(row,[]):reader.statement(row,ctx),...bodyOf(row.kids,reader,ctx));continue;
  }
  out.push(reader.statement(row,ctx));
 }
 return out;
}

// ── Headers, declarations and code definitions ───────────────────────────
function unitOf(row,layer,reader,ctx){
 const head=/^(program|gadget)\s*([\p{L}_][\p{L}\p{N}_.']*)?\s*(.*):$/u.exec(row.text);
 const kind=head[1],name=head[2]??'',rest=head[3];
 const extents=[],params=[],families=new Set(ctx.families);
 let cursor=0;
 if(rest[cursor]==='['){const end=closing(rest,cursor);for(const part of splitTop(rest.slice(cursor+1,end))){const [key,...value]=part.split(':');if(value.length)extents.push({reg:key.trim(),size:pretty(value.join(':').trim())});}cursor=end+1;}
 const open=rest.indexOf('(',cursor);
 if(open>=0){const end=closing(rest,open);for(const part of splitTop(rest.slice(open+1,end))){const typed=/^\S+\[.*\]\s+([\p{L}_][\p{L}\p{N}_]*)$/u.exec(part);if(typed)families.add(typed[1]);else params.push(part);}cursor=end+1;}
 const tail=rest.slice(cursor).trim();
 const scope={...ctx,families,merged:new Set(),groups:new Map()};
 // `requires …` states what the caller must guarantee; it is a condition on the unit, not an operation.
 const requires=row.kids.filter(kid=>/^requires\s/.test(kid.text)&&!kid.kids.length).map(kid=>({line:kid.n,end:kid.end,text:kid.text.replace(/^requires\s+/,'')}));
 return {kind,name,line:row.n,end:row.end,title:row.text.replace(/:$/,''),extents,params,families:[...families],tail,requires,body:bodyOf(row.kids.filter(kid=>!(/^requires\s/.test(kid.text)&&!kid.kids.length)),reader,scope)};
}
function codesOf(row){
 const codes=[],types=[];
 for(const item of row.kids){
  const head=/^([\p{L}_][\p{L}\p{N}_]*)\s*\[\[\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*\]\]\s*:$/u.exec(item.text);
  if(!head){types.push({line:item.n,text:item.text});continue;}
  const rows=[],other=[];
  for(const line of item.kids){
   const match=/^(stab|logX|logZ)\s*(?:\[(\d+)\])?\s+(-?)\s*(.+)$/.exec(line.text);
   const factors=match?[...match[4].matchAll(/([XYZ])\s*\[\s*(\d+)\s*\]/g)].map(m=>({p:m[1],at:Number(m[2])})):[];
   if(match&&factors.length&&match[4].replace(/[XYZ]\s*\[\s*\d+\s*\]/g,'').trim()==='')rows.push({kind:match[1],index:match[2]==null?null:Number(match[2]),negative:match[3]==='-',factors,line:line.n});
   else other.push({line:line.n,text:line.text});
  }
  codes.push({name:head[1],n:Number(head[2]),k:Number(head[3]),d:Number(head[4]),rows,other,line:item.n,end:item.end});
 }
 return {codes,types};
}

export function parseProgram(text,layer){
 if(!readers[layer])throw new Error(`unknown layer: ${layer}`);
 const reader=readers[layer],rows=readTree(text);
 const file={layer,context:[],codes:[],units:[],lines:String(text).split('\n').length};
 declaredRecords=new Set();
 const ctx={families:new Set(layer==='qec'||layer==='sysprog'?['LogicData','LogicalAncilla']:[]),merged:new Set(),groups:new Map()};
 const loose=[];
 for(const row of rows){
  if(/^(program|gadget)\b.*:$/.test(row.text)){file.units.push(unitOf(row,layer,reader,ctx));continue;}
  if(layer==='qec'&&/^codes\s*:$/.test(row.text)){const {codes,types}=codesOf(row);file.codes.push(...codes);for(const type of types)file.context.push({kind:'type',label:type.text.split(/\s*=\s*/)[0],detail:type.text,line:type.line});continue;}
  if(DECLARATION.test(row.text)){
   const kind=DECLARATION.exec(row.text)[1];
   file.context.push({kind,label:kind==='spec'?row.text.replace(/:$/,''):kind==='machine'||kind==='resource'?kind:row.text.replace(/\s+/g,' ').slice(0,60),detail:[row.text,...row.kids.map(k=>k.text)].join('\n'),line:row.n,end:row.end});
   continue;
  }
  // Pass printouts head a gadget with its bare name: `loadConst:`.
  if(row.kids.length&&/^[\p{L}_][\p{L}\p{N}_.']*\s*(\(.*\))?\s*:$/u.test(row.text)&&!/^(else|codes|spec)\b/.test(row.text)){file.units.push(unitOf({...row,text:`gadget ${row.text}`},layer,reader,ctx));continue;}
  loose.push(row);
 }
 // Statements outside any header (a fragment in a lesson) form one unnamed unit.
 if(loose.length)file.units.unshift({kind:'fragment',name:'',line:loose[0].n,end:loose.at(-1).end,title:'',extents:[],params:[],families:[...ctx.families],tail:'',requires:[],body:bodyOf(loose,reader,{...ctx,merged:new Set(),groups:new Map()})});
 return file;
}

// Which of the four languages a fragment is written in, from the statements only that language has.
// Null when nothing tells; a caller should still check that the drawing has no unread statement.
export function detectLayer(text){
 const has=pattern=>pattern.test(text);
 if(has(/^\s*@\s*\S.*?\s(ns|us|µs|ms)\s/m)||has(/^\s*(request_ancilla|release_ancilla|route|measure\s+basis=)\b/m))return 'sysprog';
 if(has(/^\s*codes\s*:/m)||has(/(^|\s)-?[XYZ]\[[\p{L}_][\p{L}\p{N}_]*\[/mu)||has(/^\s*(alloc|extract|decode|readout|transversal)\s/m)||has(/=\s*(merge|mergebatch|split|surgery)\b/))return 'qec';
 if(has(/^\s*(measure|frame(\s*\([^)]*\))?|rot|ppmrot\s*\([^)]*\))\s+-?[XYZ]\s+[\p{L}_]/mu)||has(/^\s*prepare\s+\|/m))return 'qppm';
 if(has(/^\s*(program|gadget)\b/m)||has(/^\s*[\p{L}_][\p{L}\p{N}_.']*\s*\(.*\)\s*(@.*)?$/mu)||has(/^\s*measure\s+\S+\s*(↦|->)/m))return 'prog';
 return null;
}

// Every operation and block of a unit, depth first.
export function* walk(items){for(const item of items){yield item;if(item.t==='block')yield* walk(item.body);}}
export {bus,band,one};
