"""Tight (packed) re-evaluation of the adder chain: every loop's trips are charged their own length
instead of the loop's declared pitch.  Same arithmetic as sysprog_span.  Leaves = declared spans."""
import re, sys
exec(open('attribution_eval.py',encoding='utf-8').read().split('d=8.64e13')[0])
B={}; cur=None
for l in open('attribution_adder_bodies.txt',encoding='utf-8'):
    l=l.rstrip('\n')
    if l.startswith('gadget '): cur=l[7:l.index('[')]; B[cur]=[]
    elif cur and l.strip(): B[cur].append(l)
def indent(l): return len(l)-len(l.lstrip(' '))
def parse_block(lines, i, ind):
    out=[]
    while i<len(lines) and indent(lines[i])>=ind:
        l=lines[i]; s=l.strip()
        if indent(l)>ind: raise SyntaxError(l[:80])
        m=re.match(r'for (?:(.+?) <= )?(\w+) < (.+) every (.+) ns:$', s)
        if m:
            sub,i=parse_block(lines,i+1,ind+2); out.append(('for',m.group(1) or '0',m.group(2),m.group(3),m.group(4),sub)); continue
        m=re.match(r'case (.+):$', s)
        if m:
            arms={}; i+=1
            while i<len(lines) and indent(lines[i])==ind+2:
                lab=lines[i].strip().rstrip(':'); sub,i=parse_block(lines,i+1,ind+4); arms[lab]=sub
            out.append(('case',m.group(1),arms)); continue
        m=re.match(r'@(.+?) ns\s+call (\w+)\((.*)\)$', s)
        if m: out.append(('call',m.group(1),m.group(2),m.group(3))); i+=1; continue
        if s=='skip': i+=1; continue
        out.append(('other',s)); i+=1
    return out,i
P={g:parse_block(ls,0,2)[0] for g,ls in B.items()}
E=lambda x,env: S.ev(S.parse(x),env,tables)
def blk(items, env):
    """returns (declared_end, tight_len) of a block run sequentially"""
    dend=0; tight=0
    for it in items:
        if it[0]=='call':
            st=E(it[1],env); ce=call_env(it[2],it[3],env); sp=span(it[2],ce)
            dend=max(dend,st+sp); tight+=tg(it[2],ce)
        elif it[0]=='for':
            a=E(it[1],env); n=E(it[3],env); tt=0; dd=0
            for v in range(a,n):
                e2=dict(env); e2[it[2]]=v; pitch=E(it[4],e2)
                de,t=blk(it[5],e2); tt+=t; dd=max(dd,(v-a)*pitch+de)
            dend=max(dend,dd); tight+=tt
        elif it[0]=='case':
            val=str(E(it[1],env)); arm=it[2].get(val, [])
            de,t=blk(arm,env); dend=max(dend,de); tight+=t
        else: raise ValueError(it)
    return dend,tight
memo={}
def tg(g,env):
    if g not in P: return span(g,env)
    key=(g,tuple(sorted((k,v) for k,v in env.items() if not k.startswith('rv_'))))
    if key in memo: return memo[key]
    de,t=blk(P[g],env); memo[key]=t
    sp=span(g,env)
    if de!=sp: print(f'  [check] {g}: declared span {sp/1e9:.3f} s, block end {de/1e9:.3f} s')
    return t
d=8.64e13
for n_,l in body('program'):
    m=re.search(r'call (cxModExp)\((.*)\)\s*$', l)
    if m: eME=call_env('cxModExp', m.group(2), env0)
z={v:0 for v in ['i','j','k','m','rv_d0','e']}
_,eMu=find_call('cxModExp','cxMultiplication',{**eME,**z})
_,eMA=find_call('cxMultiplication','cxMultiplyAdd',{**eMu,**z})
_,eLA=find_call('cxMultiplyAdd','cxLaAt',{**eMA,**z})
nRA,eRA=find_call('cxLaAt','cxLaRunwayAt',eLA)
n,ec=find_call('cxLaRunwayAt','qclaRunwayAddC',eRA)
decl=span('qclaRunwayAddC',ec); t=tg('qclaRunwayAddC',ec)
print(f'qclaRunwayAddC declared {decl/1e9:,.1f} s; packed {t/1e9:,.1f} s; ratio {decl/t:.3f}')
for g in ['qclaPRounds','qclaGRounds','qclaCRounds','qclaPRoundsInv','qclaGRoundsInv','qclaCRoundsInv']:
    for (gg,k),v in memo.items():
        if gg==g:
            kk=dict(k); print(f'  {g} n={kk.get("n")} lg={kk.get("lg")}: declared {span(g,kk)/1e9:,.1f} s packed {v/1e9:,.1f} s  Toffoli slots declared {span(g,kk)/7030869000:,.0f} packed {v/7030869000:,.0f}')

# ---- parallel-layer model (MODEL): independent trips of a leaf run together, Toffolis up to P=1160 at once
import math
UNIT={'qclaInitG':7030869000,'qclaPLevel':7030869000,'qclaGLevel':7030869000,'qclaCLevel':7030869000,
      'qclaInitP':1567328000,'qclaSumOut':1567328000,'qclaSumIn':1567328000,'qclaNotB':1000}
PF=int(sys.argv[1]) if len(sys.argv)>1 else 1160
stats={'tof_layers':0,'cx_layers':0,'tof':0,'cx':0}
def leafpar(g,env):
    sp=span(g,env); u=UNIT.get(g)
    if not u: return sp
    trips=sp//u
    if trips==0: return 0
    if u==7030869000:
        stats['tof']+=trips; L=math.ceil(trips/PF); stats['tof_layers']+=L; return L*u
    stats['cx']+=trips; stats['cx_layers']+=1; return u
def blkp(items, env):
    tot=0
    for it in items:
        if it[0]=='call': tot+=tgp(it[2],call_env(it[2],it[3],env))
        elif it[0]=='for':
            a=E(it[1],env); n=E(it[3],env)
            for v in range(a,n):
                e2=dict(env); e2[it[2]]=v; tot+=blkp(it[5],e2)
        elif it[0]=='case':
            tot+=blkp(it[2].get(str(E(it[1],env)),[]),env)
    return tot
def tgp(g,env):
    if g not in P: return leafpar(g,env)
    return blkp(P[g],env)
tp=tgp('qclaRunwayAddC',ec)
print(f'parallel-layer model (P={PF}): adder {tp/1e9:,.1f} s; Toffolis {stats["tof"]:,} in {stats["tof_layers"]} layers; CX {stats["cx"]:,} in {stats["cx_layers"]} layers')
