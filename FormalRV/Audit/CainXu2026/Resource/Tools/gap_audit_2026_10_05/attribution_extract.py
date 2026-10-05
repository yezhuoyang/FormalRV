import sys
L=r'C:\Users\yezhu\AppData\Local\Temp\claude\c--Users-yezhu-Documents-FormalRV\dd7257be-a9fc-431f-8109-e279e2f22068\scratchpad\final3\CainXu2026\CainXu2026.sysprog'
idx={}
for l in open('attribution_index.txt',encoding='utf-8'):
    s,e,n,b,h=l.rstrip('\n').split('\t',4)
    if h.startswith('gadget '): idx[h[7:h.index('[')]]=(int(s),int(e))
    elif h.startswith('program['): idx['program']=(int(s),int(e))
name=sys.argv[1]; out=sys.argv[2]
s,e=idx[name]
with open(L,encoding='utf-8') as f, open(out,'w',encoding='utf-8') as g:
    for i,line in enumerate(f,1):
        if i<s: continue
        if i>e: break
        g.write(f'{i}: {line}')
