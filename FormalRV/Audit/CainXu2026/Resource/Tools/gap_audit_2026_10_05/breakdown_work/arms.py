import re,sys,statistics,json
L=r'C:\Users\yezhu\AppData\Local\Temp\claude\c--Users-yezhu-Documents-FormalRV\dd7257be-a9fc-431f-8109-e279e2f22068\scratchpad\final3\CainXu2026\CainXu2026.sysprog'
R={'Z':(2142973,3197417),'Y':(463120,2033333),'X':(3204501,3862031)}
res={}
with open(L,encoding='utf-8') as f:
    i=0; cur=None; arm=None; d={}
    for line in f:
        i+=1
        for k,(a,b) in R.items():
            if a<=i<=b: cur=k; break
        else:
            cur=None
        if cur is None: continue
        if i==R[cur][0]: d[cur]={}; continue
        m=re.match(r'    (\d+):\s*$',line)
        if m: arm=int(m.group(1)); d[cur][arm]=[0,0,set()]; continue
        m=re.match(r'\s+@(\d+) ns\s+(\S+)',line)
        if m and arm is not None:
            t=int(m.group(1)); op=m.group(2); r=d[cur][arm]
            r[0]=max(r[0],t); r[1]+=1; r[2].add(op)
out={}
for k,v in d.items():
    ends=[v[a][0] for a in sorted(v)]; cnt=[v[a][1] for a in sorted(v)]
    ops=set().union(*[v[a][2] for a in v])
    out[k]={'arms':len(v),'last_op_max':max(ends),'last_op_min':min(ends),'mean':statistics.mean(ends),'median':statistics.median(ends),'ops_max':max(cnt),'ops_mean':statistics.mean(cnt),'ops':sorted(ops)}
    json.dump({a:v[a][:2] for a in v},open(f'arms_{k}.json','w'))
print(json.dumps(out,indent=1))
