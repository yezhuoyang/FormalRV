import lib,re,sys
from descend import *
# capture envs of selected gadgets along first path
want=set(sys.argv[1].split(','))
found={}
def walk2(g,env,depth):
    if g in want and g not in found: found[g]=env
    if g not in bodies or depth>12: return
    stack=[]
    for i,l in bodies[g]:
        s=l.rstrip(); t=s.strip()
        if not t: continue
        ind=len(s)-len(s.lstrip(' '))
        while stack and stack[-1][0]>=ind: stack.pop()
        e=dict(env)
        for st in stack: e[st[1]]=0
        m=re.match(r'for (?:(\S+) <= )?(\w+) < (.*) every (.*) ns:$',t)
        if m:
            lo=m.group(1); v=m.group(2)
            stack.append((ind,v)); continue
        m=re.search(r'call (\w+)\((.*)\)\s*$',t)
        if m and m.group(1) in gad and not m.group(1).startswith(SKIP) and m.group(1) not in found:
            try: walk2(m.group(1),callenv(m.group(1),m.group(2),e),depth+1)
            except Exception as ex: pass
for r in ('cxModExp','cosetPrepFromZero','cxIQFT'): walk2(r,top[r],0)
import pickle; pickle.dump(found,open('envs.pkl','wb'))
for g,e in found.items(): print(g,{k:v for k,v in e.items() if not k.startswith('rv_') and v<10**12})
