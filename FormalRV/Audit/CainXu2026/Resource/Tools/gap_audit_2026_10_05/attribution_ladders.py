import re, statistics
L=r'C:\Users\yezhu\AppData\Local\Temp\claude\c--Users-yezhu-Documents-FormalRV\dd7257be-a9fc-431f-8109-e279e2f22068\scratchpad\final3\CainXu2026\CainXu2026.sysprog'
ranges={'logicalLadderZ':(2142973,3197417),'logicalLadderX':(3204501,3862031),'logicalLadderY':(463120,2033333)}
res={k:{} for k in ranges}
with open(L,encoding='utf-8') as f:
    for i,line in enumerate(f,1):
        if i<463120: continue
        if i>3862031: break
        for k,(a,b) in ranges.items():
            if a<i<=b:
                m=re.match(r'^    (\d+):$', line)
                if m: cur=int(m.group(1)); res[k][cur]=[0,0]; continue
                m=re.match(r'^      @(\d+) ns  (CZ|CX|CNOT|CY)', line)
                if m: r=res[k][cur]; r[0]+=1; r[1]=max(r[1],int(m.group(1)))
with open('attribution_ladders.out','w') as g:
    for k,d in res.items():
        w=[v[0] for v in d.values()]; t=[v[1] for v in d.values()]
        s=f'{k}: cases {len(w)}; weight min {min(w)} median {statistics.median(w)} mean {statistics.mean(w):.1f} max {max(w)}; last-gate time max {max(t)/1e6:.3f} ms mean {statistics.mean(t)/1e6:.3f} ms'
        print(s); g.write(s+'\n')
        hist={}
        for x in w: hist[x//100*100]=hist.get(x//100*100,0)+1
        g.write('  hist(100s): '+str(sorted(hist.items()))+'\n')
