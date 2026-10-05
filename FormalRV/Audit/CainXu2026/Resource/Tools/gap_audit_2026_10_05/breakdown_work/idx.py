import sys
L=r'C:\Users\yezhu\AppData\Local\Temp\claude\c--Users-yezhu-Documents-FormalRV\dd7257be-a9fc-431f-8109-e279e2f22068\scratchpad\final3\CainXu2026\CainXu2026.sysprog'
cur=None; start=0; nlines=0; out=[]
with open(L,encoding='utf-8') as f:
    for i,line in enumerate(f,1):
        if line.startswith('gadget ') or line.startswith('program['):
            if cur: out.append((cur,start,i-1,nlines,hlen))
            cur=line[:line.index('[')] if '[' in line else line[:40]; start=i; nlines=0; hlen=len(line)
        elif line[:1] not in (' ','\n') :
            if cur: out.append((cur,start,i-1,nlines,hlen)); cur=None
            out.append(('TOP:'+line[:60].rstrip(),i,i,0,len(line)))
        else: nlines+=1
if cur: out.append((cur,start,i,nlines,hlen))
for o in out: print(*o, sep='\t')
