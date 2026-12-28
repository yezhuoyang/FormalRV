// Index expressions, as far as a drawing needs them: which wire an address
// names, whether two addresses are provably the same wire, and how to print one.
//
// Two addresses share a wire only when they are equal after folding constants
// and collecting sums and constant multiples. Subtraction truncates at zero and
// division floors in these languages, so neither is rearranged: `a - 1 + 1`
// stays its own wire, because it is not `a` when a = 0.

const WORD=/[\p{L}_][\p{L}\p{N}_.']*/yu;
const SYMBOLS=['//','>>','<<','<=','>=','!=','≤','≥','≠','+','-','−','*','·','/','%','^','(',')','[',']',',','<','>','=','⊕','∧','∨','¬','!','.','?',':','|','&','→'];

export function tokens(text){
 const out=[];let i=0;
 while(i<text.length){
  const ch=text[i];
  if(/\s/.test(ch)){i++;continue;}
  if(/[0-9]/.test(ch)){let j=i;while(j<text.length&&/[0-9]/.test(text[j]))j++;out.push({t:'n',v:text.slice(i,j)});i=j;continue;}
  WORD.lastIndex=i;const word=WORD.exec(text);
  if(word){out.push({t:'w',v:word[0]});i+=word[0].length;continue;}
  const symbol=SYMBOLS.find(s=>text.startsWith(s,i));
  if(symbol){out.push({t:'s',v:symbol});i+=symbol.length;continue;}
  out.push({t:'s',v:ch});i++;
 }
 return out;
}

// Precedence climbing over the arithmetic the four languages share.
const BIN=[['>>','<<'],['⊕'],['+','-','−'],['*','·','/','//','%','mod']];
function parseTokens(toks){
 let p=0;
 const peek=()=>toks[p],is=v=>toks[p]&&toks[p].v===v&&toks[p].t!=='n',take=()=>toks[p++];
 const fail=()=>{throw new Error('expr');};
 function level(k){
  if(k===BIN.length)return power();
  let left=level(k+1);
  while(peek()&&peek().t!=='n'&&BIN[k].includes(peek().v)){const op=take().v;left={t:'b',op:op==='−'?'-':op==='·'?'*':op,a:left,b:level(k+1)};}
  return left;
 }
 function power(){const base=unary();if(is('^')){take();return {t:'b',op:'^',a:base,b:power()};}return base;}
 function unary(){if(is('-')||is('−')){take();return {t:'neg',a:unary()};}return atom();}
 function args(close){const list=[];if(is(close)){take();return list;}for(;;){list.push(level(0));if(is(',')){take();continue;}if(is(close)){take();return list;}fail();}}
 function atom(){
  const tok=take();if(!tok)fail();
  if(tok.t==='n')return {t:'n',v:Number(tok.v)};
  if(tok.v==='('){const inner=level(0);if(!is(')'))fail();take();return {t:'p',a:inner};}
  if(tok.t==='w'){
   if(tok.v==='if'){const a=level(0);const rel=take();const b=level(0);if(!is('then'))fail();take();const x=level(0);if(!is('else'))fail();take();const y=level(0);return {t:'if',a,rel:rel.v,b,x,y};}
   let node={t:'v',name:tok.v};
   if(is('(')){take();node={t:'call',name:tok.v,args:args(')')};}
   while(is('[')){take();node={t:'idx',base:node,args:args(']')};}
   return node;
  }
  fail();
 }
 const tree=level(0);if(p!==toks.length)fail();
 return tree;
}
export function parseExpr(text){
 const source=String(text).trim();
 try{return parseTokens(tokens(source));}catch{return {t:'raw',text:source.replace(/\s+/g,' ')};}
}

// Constant folding with the languages' natural-number arithmetic.
export function evaluate(node){
 switch(node.t){
  case 'n':return node.v;
  case 'p':return evaluate(node.a);
  case 'b':{
   const a=evaluate(node.a),b=evaluate(node.b);if(a==null||b==null)return null;
   const value=node.op==='+'?a+b:node.op==='-'?Math.max(a-b,0):node.op==='*'?a*b:node.op==='/'||node.op==='//'?(b===0?0:Math.floor(a/b)):node.op==='%'||node.op==='mod'?(b===0?a:a%b):node.op==='^'?a**b:node.op==='>>'?Math.floor(a/2**b):node.op==='<<'?a*2**b:node.op==='⊕'?Number(BigInt(a)^BigInt(b)):null;
   return value!=null&&Number.isSafeInteger(value)?value:null;
  }
  default:return null;
 }
}

const OPTEXT={'*':'·','-':'−','%':' mod ','mod':' mod ','>>':' ≫ ','<<':' ≪ ','//':' // ','/':'/','^':'^','+':' + ','⊕':' ⊕ '};
const RELTEXT={'<=':'≤','>=':'≥','!=':'≠'};
export function format(node){
 switch(node.t){
  case 'n':return String(node.v);
  case 'v':return node.name;
  case 'raw':return node.text;
  case 'p':return `(${format(node.a)})`;
  case 'neg':return `−${format(node.a)}`;
  case 'call':return `${node.name}(${node.args.map(format).join(', ')})`;
  case 'idx':return `${format(node.base)}[${node.args.map(format).join(', ')}]`;
  case 'if':return `if ${format(node.a)} ${RELTEXT[node.rel]??node.rel} ${format(node.b)} then ${format(node.x)} else ${format(node.y)}`;
  case 'b':return node.op==='-'?`${format(node.a)} − ${format(node.b)}`:`${format(node.a)}${OPTEXT[node.op]??` ${node.op} `}${format(node.b)}`;
 }
 return '';
}
export function freeVars(node,into=new Set()){
 switch(node.t){
  case 'v':into.add(node.name);break;
  case 'raw':for(const tok of tokens(node.text))if(tok.t==='w')into.add(tok.v);break;
  case 'p':case 'neg':freeVars(node.a,into);break;
  case 'b':freeVars(node.a,into);freeVars(node.b,into);break;
  case 'call':node.args.forEach(a=>freeVars(a,into));break;
  case 'idx':freeVars(node.base,into);node.args.forEach(a=>freeVars(a,into));break;
  case 'if':[node.a,node.b,node.x,node.y].forEach(a=>freeVars(a,into));break;
 }
 return into;
}

// A sum of constant multiples of atoms plus a constant. Anything that is not
// a sum or a constant multiple is an atom, named by its own text.
function linear(node){
 const constant=evaluate(node);
 if(constant!=null)return {c:constant,terms:new Map()};
 if(node.t==='p')return linear(node.a);
 if(node.t==='b'&&node.op==='+'){
  const a=linear(node.a),b=linear(node.b),terms=new Map(a.terms);
  for(const [key,k] of b.terms)terms.set(key,(terms.get(key)??0)+k);
  return {c:a.c+b.c,terms};
 }
 if(node.t==='b'&&node.op==='*'){
  const ka=evaluate(node.a),kb=evaluate(node.b);
  const [k,rest]=ka!=null?[ka,node.b]:kb!=null?[kb,node.a]:[null,null];
  if(k!=null){const inner=linear(rest),terms=new Map();for(const [key,v] of inner.terms)terms.set(key,v*k);return {c:inner.c*k,terms};}
 }
 return {c:0,terms:new Map([[format(node.t==='p'?node.a:node),1]])};
}

// The canonical form of an address: the same string for the same wire.
export function canon(text){
 const node=typeof text==='string'?parseExpr(text):text;
 const form=linear(node);
 const terms=[...form.terms].filter(([,k])=>k!==0).sort(([a],[b])=>a<b?-1:a>b?1:0);
 const needsParens=key=>/ [+−] /.test(key);
 const symbolic=terms.map(([key,k])=>k===1?key:`${k}·${needsParens(key)?`(${key})`:key}`).join(' + ');
 const label=symbolic?(form.c?`${symbolic} + ${form.c}`:symbolic):String(form.c);
 return {key:label,label,value:symbolic?null:form.c,symbolic,offset:form.c,vars:freeVars(node)};
}
// Order for wires of one register: numbers first, then by symbolic part and offset.
export function compareIndex(a,b){
 if(a.value!=null&&b.value!=null)return a.value-b.value;
 if(a.value!=null)return -1;
 if(b.value!=null)return 1;
 return a.symbolic<b.symbolic?-1:a.symbolic>b.symbolic?1:a.offset-b.offset;
}
// Text of a bound or a test, tidied for a label; unknown shapes pass through.
const RELATIONS={'=':'=','!=':'≠','≠':'≠','<':'<','<=':'≤','≤':'≤','>':'>','>=':'≥','≥':'≥'};
export function pretty(text){
 const source=String(text).trim(),node=parseExpr(source);
 if(node.t!=='raw')return format(node);
 const negated=/^not\s+/.exec(source);
 if(negated)return `not ${pretty(source.slice(negated[0].length))}`;
 // A comparison: tidy each side.
 const toks=tokens(source);let depth=0;
 for(let i=0;i<toks.length;i++){
  const tok=toks[i];
  if(tok.t==='s'&&'([{'.includes(tok.v))depth++;else if(tok.t==='s'&&')]}'.includes(tok.v))depth--;
  else if(depth===0&&tok.t==='s'&&RELATIONS[tok.v]&&i>0&&i<toks.length-1){
   const side=part=>pretty(part.map(t=>t.v).join(' '));
   return `${side(toks.slice(0,i))} ${RELATIONS[tok.v]} ${side(toks.slice(i+1))}`;
  }
 }
 return node.text.replace(/<=/g,'≤').replace(/>=/g,'≥').replace(/!=/g,'≠').replace(/>>/g,'≫');
}
