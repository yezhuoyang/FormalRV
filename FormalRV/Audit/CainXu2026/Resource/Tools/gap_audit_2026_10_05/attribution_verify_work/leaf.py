import re,sys
L=r'C:\Users\yezhu\AppData\Local\Temp\claude\c--Users-yezhu-Documents-FormalRV\dd7257be-a9fc-431f-8109-e279e2f22068\scratchpad\final3\CainXu2026\CainXu2026.sysprog'
a,b=int(sys.argv[1]),int(sys.argv[2])
run=0;first=None
with open(L,encoding='utf-8') as f:
  for i,l in enumerate(f,1):
    if i<a: continue
    if i>b: break
    s=re.sub(r'ancilla\[[^\]]*\]','A',l.rstrip()); s=re.sub(r'c\[[^\]]*\]','C',s); s=re.sub(r'syndrome\[[^\]]*\]','S',s)
    if re.search(r' (CZ|CX|CNOT) ',s) and not s.lstrip().startswith('for'):
      run+=1; last=(i,s[:120]); 
      if run==1: first=(i,s[:120])
      continue
    if run: print(f'  [{run} 2q gates L{first[0]}..L{last[0]}: {first[1].strip()} ... {last[1].strip()}]'); run=0
    print(i, s[:230])
