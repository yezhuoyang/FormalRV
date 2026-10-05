import sys,os,re,collections
W=r'C:\Users\yezhu\AppData\Local\Temp\claude\c--Users-yezhu-Documents-FormalRV\dd7257be-a9fc-431f-8109-e279e2f22068\scratchpad\report2\breakdown_work'
os.chdir(W); sys.path.insert(0,W)
from descend import S,gad,tables,ev,top,bodies,callenv
sys.stdout.reconfigure(encoding='utf-8')
# capture envs by walking down first path
want=['cxLaRunwayAt','unaryQROMSegCoh','qclaRunwayAddC','cxUnlookup','cxPhaseFixup','maskedPhaseFlips','qclaPRounds','qclaGRounds','qclaCRounds','qclaPRoundsInv','qclaGRoundsInv','qclaCRoundsInv','qclaCarry','qclaInitG','qclaPLevel']
found={}
def walk(g,env,depth):
    if g not in found: found[g]=env
    if g not in bodies or depth>9: return
    stack=[]
    for i,l in bodies[g]:
        s=l.rstrip(); t=s.strip()
        if not t: continue
        ind=len(s)-len(s.lstrip(' '))
        while stack and stack[-1][0]>=ind: stack.pop()
        e=dict(env)
        for st in stack: e[st[1]]=st[2]
        m=re.match(r'for (?:(\S+) <= )?(\w+) < (.*) every (.*) ns:$',t)
        if m:
            lo=0
            try: lo=ev(m.group(1),e) if m.group(1) else 0
            except Exception: pass
            stack.append((ind,m.group(2),lo)); continue
        m=re.search(r'call (\w+)\((.*)\)\s*$',t)
        if m and m.group(1) in gad and not m.group(1).startswith(('surfaceRound','logical')) and m.group(1) not in found:
            try: walk(m.group(1),callenv(m.group(1),m.group(2),e),depth+1)
            except Exception as ex: print('fail',m.group(1),ex)
walk('cxModExp',top['cxModExp'],0)
for g in want:
    if g in found:
        e=found[g]; sp=ev(gad[g][1],e)
        print(g, {k:v for k,v in e.items() if not k.startswith('rv_') and v<10**9}, 'span s', sp/1e9)
import pickle; pickle.dump(found,open(r'..\breakdown_verify_work\envs_v.pkl','wb'))
