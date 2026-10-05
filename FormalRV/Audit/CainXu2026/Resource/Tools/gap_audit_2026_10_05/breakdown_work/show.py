import re,sys
sys.stdout.reconfigure(encoding="utf-8")
L=r'C:\Users\yezhu\AppData\Local\Temp\claude\c--Users-yezhu-Documents-FormalRV\dd7257be-a9fc-431f-8109-e279e2f22068\scratchpad\final3\CainXu2026\CainXu2026.sysprog'
idx={}
for l in open('idx.tsv'):
    p=l.rstrip('\n').split('\t')
    if p[0].startswith('gadget '): idx[p[0][7:]]=(int(p[1]),int(p[2]))
names=sys.argv[1].split(','); W=int(sys.argv[2]) if len(sys.argv)>2 else 300
maxbody=int(sys.argv[3]) if len(sys.argv)>3 else 60
want={}
for n in names: want[idx[n][0]]=n
rng=sorted(idx[n] for n in names)
import itertools
with open(L,encoding='utf-8') as f:
    i=0
    for line in f:
        i+=1
        for a,b in rng:
            if a<=i<=b:
                if i==a:
                    m=re.search(r'\]\(([^)]*)\) spans (.*) ns:\s*$', line)
                    print('=== ',want[a],'formals:',m.group(1) if m else '?')
                    print('    span:',(m.group(2) if m else line)[:W*4])
                elif i-a<=maxbody:
                    print(f'{i}: '+line.rstrip('\n')[:W])
        if i>rng[-1][1]: break
