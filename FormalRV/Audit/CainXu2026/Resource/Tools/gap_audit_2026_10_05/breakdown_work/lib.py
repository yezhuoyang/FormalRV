import re,sys,pickle,os
sys.setrecursionlimit(100000)
sys.path.insert(0, r'C:\Users\yezhu\Documents\FormalRV\FormalRV\Audit\GidneyEkera2021\Resource\Tools')
import sysprog_span as S
L=r'C:\Users\yezhu\AppData\Local\Temp\claude\c--Users-yezhu-Documents-FormalRV\dd7257be-a9fc-431f-8109-e279e2f22068\scratchpad\final3\CainXu2026\CainXu2026.sysprog'
INP=r'C:\Users\yezhu\Documents\FormalRV\FormalRV\Audit\CainXu2026\Resource\System\Full\CainXu2026.paper_point.inputs'
APP_FROM=3862032
def load():
    if os.path.exists('cache.pkl'): return pickle.load(open('cache.pkl','rb'))
    env0,tables=S.read_inputs(INP)
    gad={}; prog=[]; bodies={}; cur=None; inprog=False; hdrline={}
    with open(L,encoding='utf-8') as f:
        for i,line in enumerate(f,1):
            if line.startswith('table '):
                m=re.match(r'table (\w+) = \[(.*)\]', line.strip())
                tables[m.group(1)]=[int(x) for x in m.group(2).split(',') if x.strip()]
            elif line.startswith('gadget '):
                name=line[7:line.index('[')]
                m=re.search(r'\]\(([^)]*)\) spans (.*) ns:\s*$', line)
                gad[name]=([x.strip() for x in m.group(1).split(',')], m.group(2)); hdrline[name]=i
                cur=name if i>=APP_FROM else None
                if cur: bodies[cur]=[]
            elif line.startswith('program['):
                inprog=True; cur=None
            elif inprog: prog.append((i,line.rstrip('\n')))
            elif cur is not None: bodies[cur].append((i,line.rstrip('\n')))
    d=(env0,tables,gad,prog,bodies,hdrline)
    pickle.dump(d,open('cache.pkl','wb'))
    return d
def body(name,lo,hi):
    out=[]
    with open(L,encoding='utf-8') as f:
        for i,line in enumerate(f,1):
            if i<lo: continue
            if i>hi: break
            out.append((i,line.rstrip('\n')))
    return out
