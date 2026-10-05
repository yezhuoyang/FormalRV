import sys
L=r'C:\Users\yezhu\AppData\Local\Temp\claude\c--Users-yezhu-Documents-FormalRV\dd7257be-a9fc-431f-8109-e279e2f22068\scratchpad\final3\CainXu2026\CainXu2026.sysprog'
cur=None; start=0; nbytes=0; out=[]
with open(L,encoding='utf-8') as f:
    for i,line in enumerate(f,1):
        if line.startswith('gadget ') or line.startswith('program[') or (line and not line.startswith(' ') and not line.startswith('\n')):
            if cur: out.append((cur,start,i-1,nbytes))
            cur=line[:200].rstrip('\n'); start=i; nbytes=0
        nbytes+=len(line)
    out.append((cur,start,i,nbytes))
with open('attribution_index.txt','w',encoding='utf-8') as g:
    for c,s,e,n in out:
        g.write(f'{s}\t{e}\t{e-s+1}\t{n}\t{c}\n')
