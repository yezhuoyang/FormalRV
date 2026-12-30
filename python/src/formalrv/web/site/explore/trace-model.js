// Pure functions over a compile trace (the JSON that bridge/compile.mjs produces).
// The Compiler Explorer, the exercises and the Node tests all use this module,
// so a stored trace and a live compile are rendered and judged the same way.

export const layerOrder=['prog','qppm','qec','sysprog'];
export const layerInfo={
 prog:{ext:'.prog',name:'Algorithm',about:'A program over logical qubits, with gates, loops, gadgets and a contract.'},
 qppm:{ext:'.qppm',name:'Measurements',about:'The same program as Pauli-product measurements, frame updates and magic states.'},
 qec:{ext:'.qec',name:'Error correction',about:'Code blocks, lattice surgery, syndrome extraction and decoding.'},
 sysprog:{ext:'.sysprog',name:'Machine schedule',about:'Timed physical operations and service calls on a declared machine.'},
};

// Every documented pass of the three compilers. `dump` marks the passes whose
// result the compiler can print today; the others are listed with their purpose.
export const stageInfo={
 'prog-qppm':{from:'prog',to:'qppm',tool:'prepare_qppm',title:'Algorithm → Measurements',passes:[
  {id:'P0',name:'load',purpose:'Expand `use` lines and parse the program.'},
  {id:'P1',name:'check',purpose:'Check that every statement is well formed: registers, bounds, calls.'},
  {id:'P2',name:'elaborate',purpose:'Resolve record bases, eliminate `ctrl` blocks and reversed calls.'},
  {id:'P3',name:'dictionary',dump:true,purpose:'Rewrite each gate as Pauli rotations.'},
  {id:'P4',name:'merge',dump:true,purpose:'Merge Clifford rotations inside each run.'},
  {id:'P5',name:'select',dump:true,purpose:'Choose a measurement template for each rotation.'},
  {id:'P6',name:'allocate',dump:true,purpose:'Give every template its ancilla and record cells.'},
  {id:'P7',name:'account',purpose:'Count measurements, frames and magic states for the resource line.'},
  {id:'P8',name:'emit',purpose:'Carry the contract across and print the .qppm file.'},
 ]},
 'qppm-qec':{from:'qppm',to:'qec',tool:'prepare_qec',title:'Measurements → Error correction',passes:[
  {id:'L0',name:'parse',purpose:'Parse the measurement program.'},
  {id:'L1',name:'admit',purpose:'Check names, scopes and effects, and select the code.'},
  {id:'L2',name:'order',purpose:'Order gadgets so each callee comes before its caller.'},
  {id:'L3',name:'desugar',purpose:'Rewrite shorthand statements into the core forms.'},
  {id:'L4',name:'select',purpose:'Turn each measurement into a surgery protocol on code blocks.'},
  {id:'L5',name:'layout',purpose:'Place records, ports and ancilla bands.'},
  {id:'L6',name:'assemble',purpose:'Write the code declarations, headers and totals, and print the .qec file.'},
 ]},
 'qec-sysprog':{from:'qec',to:'sysprog',tool:'qec_sys_staged',title:'Error correction → Machine schedule',passes:[
  {id:'P0',name:'parse',purpose:'Parse the program, the machine and the contracts.'},
  {id:'P1',name:'admit',purpose:'Check the code and the order of each surgery protocol.'},
  {id:'P2',name:'expand',dump:true,purpose:'Expand each statement into physical gates and measurements on virtual qubits.'},
  {id:'P3',name:'maintain',purpose:'Add stabilizer rounds for blocks that sit idle.'},
  {id:'P4',name:'syscalls',dump:true,purpose:'Insert ancilla requests, releases and routes.'},
  {id:'P5',name:'allocate',dump:true,purpose:'Map virtual qubits to ancilla indices and records to bands.'},
  {id:'P6',name:'schedule',purpose:'Give every operation a start time within the machine capacities.'},
  {id:'P7',name:'assemble',purpose:'Write gadget headers, the machine and the bounds, and print the .sysprog file.'},
 ]},
 vm:{from:'sysprog',to:null,tool:'resource_vm',title:'Resource check',passes:[]},
};

export const errorCodes={
 CAPACITY_NOT_ADMITTED:'The schedule asks for more of a machine capacity than the machine declares.',
 PROGRAM_BUDGET:'The program uses more than its own `spec program` bound allows.',
 QUBIT_BUSY:'An operation starts on a qubit that an earlier operation still holds.',
 ANCILLA_LEAK:'Ancillas are still allocated when the program returns.',
 USE_BEFORE_ALLOCATION:'An ancilla is used without a request_ancilla before it.',
 RECORD_NOT_READY:'A record bit is read before the measurement that writes it has finished.',
 LOOP_BORROW_OVERLAP:'Loop trips overlap in time while sharing a qubit or record.',
 REGISTER_BOUNDS:'An operand lies outside the registers the program declares.',
 OPCODE:'The statement is not an operation the machine language knows.',
 MACHINE:'The listing has no usable machine declaration.',
 SPEC:'A `spec` block is missing or malformed.',
 DURATION:'An operation has a zero or undefined duration.',
 MAINTENANCE_ROUND:'The maintenance gadget does not fit the data register.',
 DOUBLE_ALLOCATION:'Two live allocations claim the same ancilla.',
};

const integer=new Intl.NumberFormat('en-US');
const short=new Intl.NumberFormat('en-US',{maximumSignificantDigits:4});
export const formatCount=v=>v==null?'—':integer.format(v);
// 36,875 ns reads better as 36.88 µs; exact nanoseconds stay available as the title.
export function formatNs(ns){
 if(ns==null)return '—';
 if(ns<10_000)return `${integer.format(ns)} ns`;
 if(ns<10_000_000)return `${short.format(ns/1e3)} µs`;
 if(ns<10_000_000_000)return `${short.format(ns/1e6)} ms`;
 return `${short.format(ns/1e9)} s`;
}

// ── Steps ────────────────────────────────────────────────────────────────
// One step per pass and one per emitted file, in compile order. A step with
// `text` shows the program at that point; a step without it is a pass the
// compiler cannot print yet, listed with its purpose.
export function stepsOf(trace){
 const steps=[{key:'source',kind:'source',stage:null,layer:trace.source.layer,title:`Your ${layerInfo[trace.source.layer].ext} program`,purpose:layerInfo[trace.source.layer].about,text:trace.source.text,status:'ok'}];
 for(const stage of trace.stages){
  const info=stageInfo[stage.id];
  if(stage.id==='vm'){steps.push({key:'vm',kind:'verdict',stage:'vm',layer:null,title:'Resource VM verdict',purpose:'The VM walks the schedule and checks qubits, timing and every machine capacity.',text:null,status:stage.status});continue;}
  const dumped=new Map((stage.passes??[]).map(p=>[p.id,p]));
  const ran=stage.status!=='skipped';
  for(const pass of info.passes){
   const dump=dumped.get(pass.id);
   steps.push({key:`${stage.id}:${pass.id}`,kind:'pass',stage:stage.id,layer:info.to,passId:pass.id,title:`${pass.id} ${pass.name}`,purpose:pass.purpose,text:dump?dump.text:null,status:!ran?'skipped':stage.status==='failed'&&!dump?'unknown':'ok'});
  }
  const text=trace.layers[info.to]??null;
  steps.push({key:`${stage.id}:out`,kind:'output',stage:stage.id,layer:info.to,title:`${layerInfo[info.to].ext} file`,purpose:layerInfo[info.to].about,text,status:stage.status});
  if(stage.status!=='ok')break;
 }
 return steps;
}
// The nearest earlier step that has text, to diff against.
export function previousText(steps,index){
 for(let i=index-1;i>=0;i--)if(steps[i].text!=null)return steps[i];
 return null;
}

// ── Line diff ────────────────────────────────────────────────────────────
// A plain longest-common-subsequence diff. Common head and tail are stripped
// first, and inputs too large for the table fall back to "replace the middle".
export function diffLines(before,after,{limit=4_000_000}={}){
 const a=before.split('\n'),b=after.split('\n');
 let head=0;while(head<a.length&&head<b.length&&a[head]===b[head])head++;
 let tail=0;while(tail<a.length-head&&tail<b.length-head&&a[a.length-1-tail]===b[b.length-1-tail])tail++;
 const out=[];
 for(let i=0;i<head;i++)out.push({type:'same',text:a[i],a:i+1,b:i+1});
 const am=a.slice(head,a.length-tail),bm=b.slice(head,b.length-tail);
 if(am.length*bm.length>limit){
  am.forEach((text,i)=>out.push({type:'del',text,a:head+i+1,b:null}));
  bm.forEach((text,i)=>out.push({type:'add',text,a:null,b:head+i+1}));
 }else{
  const n=am.length,m=bm.length,width=m+1,table=new Uint32Array((n+1)*width);
  for(let i=n-1;i>=0;i--)for(let j=m-1;j>=0;j--)table[i*width+j]=am[i]===bm[j]?table[(i+1)*width+j+1]+1:Math.max(table[(i+1)*width+j],table[i*width+j+1]);
  let i=0,j=0;
  while(i<n&&j<m){
   if(am[i]===bm[j]){out.push({type:'same',text:am[i],a:head+i+1,b:head+j+1});i++;j++;}
   else if(table[(i+1)*width+j]>=table[i*width+j+1]){out.push({type:'del',text:am[i],a:head+i+1,b:null});i++;}
   else{out.push({type:'add',text:bm[j],a:null,b:head+j+1});j++;}
  }
  for(;i<n;i++)out.push({type:'del',text:am[i],a:head+i+1,b:null});
  for(;j<m;j++)out.push({type:'add',text:bm[j],a:null,b:head+j+1});
 }
 for(let i=0;i<tail;i++)out.push({type:'same',text:a[a.length-tail+i],a:a.length-tail+i+1,b:b.length-tail+i+1});
 return out;
}
export function diffSummary(rows){let added=0,removed=0;for(const r of rows){if(r.type==='add')added++;else if(r.type==='del')removed++;}return {added,removed,changed:added+removed>0};}

// ── Schedule ─────────────────────────────────────────────────────────────
// The start times a .sysprog listing prints for its main program, with
// durations taken from the machine line of the same listing. It is a picture
// of the listing, not a second resource analysis: the VM verdict is the result.
const unitNs={ns:1,'µs':1e3,us:1e3,ms:1e6,s:1e9};
const durationKey={H:'gate1q_ns',S:'gate1q_ns',Sdg:'gate1q_ns',X:'gate1q_ns',Z:'gate1q_ns',CNOT:'gate2q_ns',CZ:'gate2q_ns',CY:'gate2q_ns',measure:'measure_ns',request_ancilla:'reset_ns',route:'route_latency_ns',decode_syndrome:'decoder_latency_ns',request_magic:'magic_state_latency_ns',pauli_frame_update:'pauli_frame_update_ns',release_ancilla:null};
// Service statements name a Pauli or a gate as an argument (`c[0] -> pauli_frame_update X data[0]`), so they are recognised first.
const opWords=['pauli_frame_update','decode_syndrome','request_magic','request_ancilla','release_ancilla','route','measure','CNOT','CZ','CY','Sdg','H','S','X','Z'];
export function machineOf(text){
 const line=text.split('\n').find(l=>/^machine\s*\{/.test(l));if(!line)return null;
 const out={};for(const m of line.matchAll(/([a-z_0-9]+):\s*(\d+)/g))out[m[1]]=Number(m[2]);
 return out;
}
export function scheduleOf(text){
 const lines=text.split('\n');
 const start=lines.findIndex(l=>/^program\[/.test(l));
 if(start<0)return null;
 const machine=machineOf(text)??{};
 const events=[];let loops=0,calls=0,symbolic=0;
 for(let i=start+1;i<lines.length;i++){
  const line=lines[i];
  if(!line.trim())continue;
  if(!/^\s/.test(line))break;
  const indent=line.match(/^\s*/)[0].length;
  if(/^\s*for\b/.test(line)){loops++;continue;}
  const m=line.match(/^\s*@\s*(\S+)\s*(ns|µs|us|ms|s)\s+(.*)$/);
  if(!m)continue;
  if(indent>2||!/^\d+(\.\d+)?$/.test(m[1])){symbolic++;continue;}
  const body=m[3].trim();
  if(/^call\b/.test(body)){calls++;continue;}
  const op=opWords.find(w=>new RegExp(`(^|\\s)${w}(\\s|$)`).test(body));
  if(!op)continue;
  const key=durationKey[op];
  events.push({line:i+1,start:Number(m[1])*unitNs[m[2]],duration:key?machine[key]??0:0,op,text:body.replace(/\s+/g,' ')});
 }
 const end=Math.max(0,...events.map(e=>e.start+e.duration));
 return {events,end,loops,calls,symbolic,complete:loops===0&&calls===0&&symbolic===0};
}
// The bounds a listing declares for itself: `spec program:` / `resource { qubits: N total, runtime: T ns }`.
export function declaredBounds(text){
 const lines=text.split('\n');
 const at=lines.findIndex(l=>/^spec program:/.test(l));if(at<0)return null;
 const clause=lines.slice(at+1).find(l=>/resource\s*\{/.test(l))??'';
 const qubits=clause.match(/\bqubits:\s*(\d+)/),runtime=clause.match(/\bruntime:\s*(\d+)\s*(ns|µs|us|ms|s)?/);
 return {qubits:qubits?Number(qubits[1]):null,runtimeNs:runtime?Number(runtime[1])*unitNs[runtime[2]??'ns']:null};
}

// ── Judge ────────────────────────────────────────────────────────────────
// Program text compared up to blank lines, trailing spaces and `spec` blocks.
export function normalizeProgram(text){
 const out=[];let inSpec=false;
 for(const raw of String(text).split('\n')){
  const line=raw.replace(/\s+$/,'');
  if(!line.trim())continue;
  if(/^spec\b/.test(line)){inSpec=true;continue;}
  if(inSpec&&/^\s/.test(line))continue;
  inSpec=false;
  if(/^resource\s*\{/.test(line))continue;
  out.push(line);
 }
 return out.join('\n');
}
const compileStages=['prog-qppm','qppm-qec','qec-sysprog'];
const within=(value,{min,max,equals})=>value!=null&&(min==null||value>=min)&&(max==null||value<=max)&&(equals==null||value===equals);
const range=({min,max,equals})=>equals!=null?`exactly ${formatCount(equals)}`:min!=null&&max!=null?`from ${formatCount(min)} to ${formatCount(max)}`:min!=null?`at least ${formatCount(min)}`:`at most ${formatCount(max)}`;
const findingNames={gate_without_route:'two-qubit gates with no route before them',read_before_decode:'record bits read before they are decoded',read_unwritten:'record bits read but never written',syndrome_never_decoded:'syndrome bits that are never decoded',record_overwrite:'record bits written twice',record_rewritten_before_read:'record bits rewritten before they are read'};

// Each check kind: a sentence for the exercise page, and a test that returns
// {ok, got} where `got` says what the trace actually had.
export const checkKinds={
 compiles:{label:()=>'Every compiler stage accepts the program.',test:t=>{const failed=t.stages.find(s=>compileStages.includes(s.id)&&s.status==='failed');return {ok:!failed&&t.stages.some(s=>compileStages.includes(s.id)||s.id==='vm'),got:failed?`${stageInfo[failed.id].tool} refused it`:'compiled'};}},
 validated:{label:()=>'The resource VM validates the schedule.',test:t=>({ok:t.result.ok,got:t.result.ok?'RESOURCE_VALIDATED':t.result.code??t.result.status})},
 refused:{label:c=>`The program is refused${c.stage?` by ${stageInfo[c.stage].tool}`:''}${c.code?` with ${c.code}`:''}${c.includes?` (“${c.includes}”)`:''}.`,test:(t,c)=>{const d=t.diagnostics.find(x=>x.severity==='error'&&(!c.stage||x.stage===c.stage)&&(!c.code||x.code===c.code)&&(!c.includes||x.message.includes(c.includes)));return {ok:Boolean(d),got:t.result.ok?'accepted':t.diagnostics.find(x=>x.severity==='error')?.message??t.result.status};}},
 peakQubits:{label:c=>`Peak physical qubits: ${range(c)}.`,test:(t,c)=>({ok:t.result.ok&&within(t.result.peakQubits,c),got:t.result.peakQubits==null?'no result':formatCount(t.result.peakQubits)})},
 runtime:{label:c=>`Running time: ${range(c)} ns.`,test:(t,c)=>({ok:t.result.ok&&within(t.result.runtimeNs,c),got:t.result.runtimeNs==null?'no result':`${formatCount(t.result.runtimeNs)} ns`})},
 opcode:{label:c=>`Executed \`${c.name}\` operations: ${range(c)}.`,test:(t,c)=>{const n=t.result.opcodes?(t.result.opcodes[c.name]??0):null;return {ok:t.result.ok&&within(n,c),got:n==null?'no result':formatCount(n)};}},
 service:{label:c=>`Peak use of ${c.name.replaceAll('_',' ')}: ${range(c)}.`,test:(t,c)=>{const n=t.result.services?.[c.name]??null;return {ok:t.result.ok&&within(n,c),got:n==null?'no result':formatCount(n)};}},
 finding:{label:c=>`${findingNames[c.name]?findingNames[c.name][0].toUpperCase()+findingNames[c.name].slice(1):c.name}: ${range({max:c.max??0,min:c.min,equals:c.equals})}.`,test:(t,c)=>{const n=t.result.findings?(t.result.findings[c.name]?.count??0):null;return {ok:t.result.ok&&within(n,{max:c.max??0,min:c.min,equals:c.equals}),got:n==null?'no result':formatCount(n)};}},
 declared:{label:c=>`The declared ${c.field==='runtime'?'running time':'qubit count'} in \`spec program\` equals what the VM measures.`,test:(t,c)=>{const d=t.layers.sysprog?declaredBounds(t.layers.sysprog):null;const said=d?(c.field==='runtime'?d.runtimeNs:d.qubits):null;const measured=c.field==='runtime'?t.result.runtimeNs:t.result.peakQubits;return {ok:t.result.ok&&said!=null&&said===measured,got:said==null?'no declared bound':`declared ${formatCount(said)}, measured ${formatCount(measured)}`};}},
 machine:{label:c=>`Machine ${c.name.replaceAll('_',' ')}: ${range(c)}.`,test:(t,c)=>{const m=machineOf(t.layers.sysprog??'')??machineOf(t.options?.machine??'');const n=m?m[c.name]??null:null;return {ok:t.result.ok&&within(n,c),got:n==null?'no machine':formatCount(n)};}},
 includes:{label:c=>`The ${layerInfo[c.layer].ext} text contains \`${c.text}\`.`,test:(t,c)=>{const text=t.layers[c.layer];return {ok:text!=null&&text.replace(/[ \t]+/g,' ').includes(c.text.replace(/[ \t]+/g,' ')),got:text==null?`no ${layerInfo[c.layer].ext} produced`:'not found'};}},
 excludes:{label:c=>`The ${layerInfo[c.layer].ext} text does not contain \`${c.text}\`.`,test:(t,c)=>{const text=t.layers[c.layer];return {ok:text!=null&&!text.replace(/[ \t]+/g,' ').includes(c.text.replace(/[ \t]+/g,' ')),got:text==null?`no ${layerInfo[c.layer].ext} produced`:'found'};}},
 matches:{label:c=>`The ${layerInfo[c.layer].ext} program equals the reference (ignoring blank lines and \`spec\` blocks).`,test:(t,c)=>{const text=t.layers[c.layer];return {ok:text!=null&&normalizeProgram(text)===c.expected,got:text==null?`no ${layerInfo[c.layer].ext} produced`:'differs from the reference'};}},
};
export const describeCheck=check=>checkKinds[check.kind]?.label(check)??`Unknown check “${check.kind}”.`;
export function judge(trace,checks){
 const results=checks.map(check=>{
  const kind=checkKinds[check.kind];
  if(!kind)return {check,label:describeCheck(check),ok:false,got:'unknown check'};
  const {ok,got}=kind.test(trace,check);
  return {check,label:kind.label(check),ok:Boolean(ok),got:ok?null:got};
 });
 return {passed:results.length>0&&results.every(r=>r.ok),results};
}

// ── URL state ────────────────────────────────────────────────────────────
// A shared link names a stored example and a step, or carries an edited
// program (base64url of UTF-8) with its layer and options.
const b64encode=text=>{const bytes=new TextEncoder().encode(text);let s='';for(const b of bytes)s+=String.fromCharCode(b);return btoa(s).replaceAll('+','-').replaceAll('/','_').replace(/=+$/,'');};
const b64decode=code=>{const s=atob(code.replaceAll('-','+').replaceAll('_','/'));return new TextDecoder().decode(Uint8Array.from(s,c=>c.charCodeAt(0)));};
export const shareLimit=6000;
export function readExploreState(search){
 const p=new URLSearchParams(search);const state={example:null,step:null,layer:null,text:null,machine:null,inputs:null,distance:null,diff:p.get('diff')!=='0'};
 if(/^[a-z0-9-]{1,60}$/.test(p.get('example')??''))state.example=p.get('example');
 if(/^[a-z0-9:A-Z-]{1,40}$/.test(p.get('step')??''))state.step=p.get('step');
 if(layerOrder.includes(p.get('layer')))state.layer=p.get('layer');
 for(const key of['text','machine','inputs'])if(p.get(key)){try{state[key]=b64decode(p.get(key));}catch{state[key]=null;}}
 const d=Number(p.get('d'));if(Number.isInteger(d)&&d>=1&&d<=99)state.distance=d;
 return state;
}
export function queryExploreState({example,step,layer,text,machine,inputs,distance,diff}){
 const p=new URLSearchParams();
 if(example)p.set('example',example);
 if(text!=null){p.set('layer',layer);p.set('text',b64encode(text));if(machine)p.set('machine',b64encode(machine));if(inputs)p.set('inputs',b64encode(inputs));if(distance)p.set('d',String(distance));}
 if(step&&step!=='source')p.set('step',step);
 if(diff===false)p.set('diff','0');
 return p.toString();
}
