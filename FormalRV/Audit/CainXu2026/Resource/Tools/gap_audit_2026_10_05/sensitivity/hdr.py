import re,sys
L=sys.argv[1]
out=open('gadget_headers.txt','w',encoding='utf-8')
cur=None;n=0;start=0
stats=[]
with open(L,encoding='utf-8') as f:
    for i,line in enumerate(f,1):
        if line.startswith('gadget ') or line.startswith('program['):
            if cur: stats.append((cur,start,i-1))
            cur=line[7:line.index('[')] if line.startswith('gadget ') else 'program'; start=i
            m=re.search(r'\]\(([^)]*)\) spans (.*) ns:\s*$',line)
            sp=m.group(2) if m else line[-400:]
            out.write(f'{i}\t{cur}\t({m.group(1) if m else ""})\tSPAN={sp}\n')
if cur: stats.append((cur,start,i))
o2=open('gadget_lines.txt','w')
for c,s,e in stats: o2.write(f'{c}\t{s}\t{e}\t{e-s+1}\n')
