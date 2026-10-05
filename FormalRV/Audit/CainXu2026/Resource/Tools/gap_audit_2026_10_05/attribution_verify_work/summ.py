import re,sys
run=0; maxind=int(sys.argv[2])
for l in open(sys.argv[1],encoding='utf-8'):
    m=re.match(r'^(\d+): (.*)$',l.rstrip('\n'))
    if m: n,s=m.group(1),m.group(2)
    else: n,s='?',l.rstrip('\n')
    s=re.sub(r'ancilla\[[^\]]*\]','A',s); s=re.sub(r'c\[[^\]]*\]','C',s); s=re.sub(r'syndrome\[[^\]]*\]','S',s)
    ind=len(s)-len(s.lstrip())
    if ind>maxind: continue
    if (re.search(r' (CZ|CX|CNOT|H|measure|route|request_ancilla|release_ancilla) ',s) or '->' in s) and 'call' not in s:
        run+=1; continue
    if run: print(f'   [{run} prims]'); run=0
    print(n, s[:200].encode('ascii','replace').decode())
