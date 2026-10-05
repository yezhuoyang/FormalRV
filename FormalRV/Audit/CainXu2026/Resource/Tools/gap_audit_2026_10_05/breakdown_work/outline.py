import re,sys
sys.stdout.reconfigure(encoding="utf-8")
L=r'C:\Users\yezhu\AppData\Local\Temp\claude\c--Users-yezhu-Documents-FormalRV\dd7257be-a9fc-431f-8109-e279e2f22068\scratchpad\final3\CainXu2026\CainXu2026.sysprog'
idx={}
for l in open('idx.tsv'):
    p=l.rstrip('\n').split('\t')
    if p[0].startswith('gadget '): idx[p[0][7:]]=(int(p[1]),int(p[2]))
names=sys.argv[1].split(','); W=int(sys.argv[2]) if len(sys.argv)>2 else 200
rng={idx[n][0]:(n,idx[n][1]) for n in names}
starts=sorted(rng)
def kind(t):
    m=re.match(r'@(.*?) ns\s+(.*)$',t)
    if not m: return None
    rest=m.group(2); w=rest.split()[0]
    if w in ('call',): return None
    if '-> decode' in rest: return None
    if 'request_magic' in rest: return None
    return w
with open(L,encoding='utf-8') as f:
    i=0; active=None; run=None
    def flush():
        global run
        if run: print(f'{run[3]}: {" "*run[4]}[{run[0]} x{run[1]}] first@{run[2][:90]} last@{run[5][:90]}'); run=None
    for line in f:
        i+=1
        if i in rng: flush(); active=rng[i]; 
        if active is None: continue
        if i==idx[active[0]][0]:
            m=re.search(r'\]\(([^)]*)\) spans (.*) ns:\s*$', line)
            print('=== ',active[0],'(',m.group(1),')'); print('  span:',m.group(2)[:W*3]); continue
        s=line.rstrip('\n'); t=s.strip(); ind=len(s)-len(s.lstrip(' '))
        k=kind(t)
        if k:
            tm=re.match(r'@(.*?) ns',t).group(1)
            if run and run[0]==k and run[4]==ind: run[1]+=1; run[5]=tm
            else: flush(); run=[k,1,tm,i,ind,tm]
        else:
            flush()
            if t: print(f'{i}: '+s[:W])
        if i==active[1]: flush(); active=None
        if i>max(b for _,b in rng.values()): break
