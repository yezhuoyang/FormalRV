import re,collections,sys
sys.stdout.reconfigure(encoding='utf-8')
L=r'C:\Users\yezhu\AppData\Local\Temp\claude\c--Users-yezhu-Documents-FormalRV\dd7257be-a9fc-431f-8109-e279e2f22068\scratchpad\final3\CainXu2026\CainXu2026.sysprog'
lo,hi=int(sys.argv[1]),int(sys.argv[2])
c=collections.Counter(); ex={}
with open(L,encoding='utf-8') as f:
    for i,line in enumerate(f,1):
        if i<lo: continue
        if i>hi: break
        s=line.rstrip('\n'); ind=len(s)-len(s.lstrip(' ')); t=s.strip()
        if t.startswith('@'):
            m=re.match(r'@(.*?) ns\s+(\S+)(?:\s+(\w+))?',t)
            k=('@',m.group(2),m.group(3) if m.group(2) in('call','seq','par') else '') if m else ('@?',)
        else:
            k=(t.split(' ')[0],)
        c[k]+=1; ex.setdefault(k,(i,s[:200]))
for k,v in c.most_common(): print(v,k,ex[k][0],ex[k][1][:200])
