import re
cur=None; out=[]
for line in open('authored_tail.sysprog',encoding='utf-8'):
    if line.startswith('gadget ') or line.startswith('program['):
        cur=line[7:line.index('[')] if line.startswith('gadget') else 'program'
        sp=re.search(r'spans (.*) ns:\s*$',line)
        out.append(f'== {cur} spans {sp.group(1)[:150] if sp else "-"}')
        continue
    s=line.rstrip('\n'); ind=len(s)-len(s.lstrip())
    t=s.strip()
    if t.startswith('for ') or t.startswith('case') or t.startswith('if') or t.startswith('else') or ('call ' in t and not re.search(r'call (logical|surfaceRound|encode)',t)) or 'request_magic' in t:
        out.append(' '*ind + t[:220])
open('structure.txt','w',encoding='utf-8').write('\n'.join(out))
print(len(out))
