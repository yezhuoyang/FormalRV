"""Skeleton of gadget bodies in a .sysprog: collapse runs of same-kind timed ops.
usage: skel.py LISTING gadget1 gadget2 ...   (streams the file; writes skel_<g>.txt)"""
import re,sys
L=sys.argv[1]; want=set(sys.argv[2:])
lines=dict((l.split('\t')[0],(int(l.split('\t')[1]),int(l.split('\t')[2]))) for l in open('gadget_lines.txt'))
rx=re.compile(r'^(\s*)@(\d+) ns\s+(\S+)')
def flush(out,run):
    if not run: return
    ind,kind,offs,ex=run
    if len(offs)==1: out.write(f'{ind}@{offs[0]:,} {kind}  | {ex[:200]}\n')
    else:
        d=sorted(set(b-a for a,b in zip(offs,offs[1:])))
        out.write(f'{ind}[{len(offs)} x {kind}] @{offs[0]:,}..{offs[-1]:,} steps {d[:5]}  | {ex[:160]}\n')
targets=sorted((lines[g][0],lines[g][1],g) for g in want)
with open(L,encoding='utf-8') as f:
    ti=0; i=0; out=None; run=None
    for i,line in enumerate(f,1):
        if ti>=len(targets): break
        s,e,g=targets[ti]
        if i<s: continue
        if i==s:
            out=open(f'skel_{g}.txt','w',encoding='utf-8'); out.write(line[:3000]+'\n'); run=None; continue
        m=rx.match(line)
        if m:
            ind,off,kind=m.group(1),int(m.group(2)),m.group(3)
            if kind in('call',): kind='call '+line.split('call ')[1].split('(')[0]
            if run and run[0]==ind and run[1]==kind: run[2].append(off)
            else:
                flush(out,run); run=[ind,kind,[off],line.strip()]
        else:
            flush(out,run); run=None; out.write(line.rstrip('\n')[:300]+'\n')
        if i==e:
            flush(out,run); run=None; out.close(); ti+=1
