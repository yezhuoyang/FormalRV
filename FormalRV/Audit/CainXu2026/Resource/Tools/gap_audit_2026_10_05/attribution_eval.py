import re, sys
sys.path.insert(0, r'C:\Users\yezhu\Documents\FormalRV\FormalRV\Audit\GidneyEkera2021\Resource\Tools')
import sysprog_span as S
INP=r'C:\Users\yezhu\Documents\FormalRV\FormalRV\Audit\CainXu2026\Resource\System\Full\CainXu2026.paper_point.inputs'
env0, tables = S.read_inputs(INP)
gad={}
for line in open('attribution_headers.txt',encoding='utf-8'):
    if line.startswith('table '):
        m = re.match(r'table (\w+) = \[(.*)\]', line.strip()); tables[m.group(1)] = [int(x) for x in m.group(2).split(',') if x.strip()]
    elif line.startswith('gadget '):
        name = line[7:line.index('[')]
        m = re.search(r'\]\(([^)]*)\) spans (.*) ns:\s*$', line)
        if m: gad[name] = ([f.strip() for f in m.group(1).split(',')], m.group(2))
def body(g):
    out=[]
    for l in open(f'attribution_g_{g}.txt',encoding='utf-8'):
        n, rest = l.split(': ',1); out.append((int(n), rest.rstrip('\n')))
    return out[1:]
def span(g, env): return S.ev(S.parse(gad[g][1]), env, tables)
def call_env(g, argstr, penv):
    args=[S.ev(S.parse(a), penv, tables) for a in S.split_args(argstr)]
    return dict(zip(gad[g][0], args))
def find_call(parent, callee, penv):
    for n,l in body(parent):
        m=re.search(r'call (\w+)\((.*)\)\s*$', l)
        if m and m.group(1)==callee: return n, call_env(callee, m.group(2), penv)
    raise KeyError(callee)
def terms(g, env, top=40):
    e=S.parse(gad[g][1]); res=[]
    for t in S.expand_terms(e):
        try: v=S.ev(t, dict(env), tables)
        except Exception as ex: v=None
        res.append((v, S.show(t)))
    res=[r for r in res if r[0]]
    res.sort(key=lambda r:-r[0])
    return res[:top]
d=8.64e13
# program -> cxModExp
prog=[(i,l) for i,l in body('program')]
for n,l in prog:
    m=re.search(r'call (cxModExp)\((.*)\)\s*$', l)
    if m: nME=n; eME=call_env('cxModExp', m.group(2), env0)
print('cxModExp line', nME, 'span d', span('cxModExp',eME)/d)
nMu,eMu=find_call('cxModExp','cxMultiplication',{**eME, **{v:0 for v in ['i','j','k','m','rv_d0','e']}})
print('cxMultiplication line',nMu,'span d',span('cxMultiplication',eMu)/d)
nMA,eMA=find_call('cxMultiplication','cxMultiplyAdd',{**eMu, **{v:0 for v in ['i','j','k','m']}})
print('cxMultiplyAdd line',nMA,'span d',span('cxMultiplyAdd',eMA)/d)
nLA,eLA=find_call('cxMultiplyAdd','cxLaAt',{**eMA, **{v:0 for v in ['i','j','k','m']}})
print('cxLaAt line',nLA,'span s',span('cxLaAt',eLA)/1e9, 'env', {k:v for k,v in eLA.items() if not k.startswith('rv_')})
nRA,eRA=find_call('cxLaAt','cxLaRunwayAt',eLA)
print('cxLaRunwayAt span s',span('cxLaRunwayAt',eRA)/1e9, {k:v for k,v in eRA.items() if not k.startswith('rv_')})
for c in ['unaryQROMSegCoh','qclaRunwayAddC','cxUnlookup']:
    n,ec=find_call('cxLaRunwayAt',c,eRA)
    print(f'== {c} (call at line {n}) span s', span(c,ec)/1e9, {k:v for k,v in ec.items() if not k.startswith('rv_') and k!='rv_span'})
    if c=='unaryQROMSegCoh':
        print('   rv_span arg terms: see cxLaRunwayAt line', n)
    for v,t in terms(c,ec,25): print(f'   {v/1e9:16,.3f} s  {100*v/span(c,ec):6.2f}%  {t[:160]}')
    if c=='cxUnlookup':
        for c2 in ['cxPhaseFixup','powerProductRelease']:
            n2,e2=find_call('cxUnlookup',c2,ec); print(f'   -- {c2} line {n2} span s', span(c2,e2)/1e9)
            for v,t in terms(c2,e2,12): print(f'      {v/1e9:16,.3f} s  {t[:160]}')
