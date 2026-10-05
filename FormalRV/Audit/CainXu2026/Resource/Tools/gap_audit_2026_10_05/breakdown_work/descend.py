import lib,re,sys
S=lib.S
sys.stdout.reconfigure(encoding='utf-8')
env0,tables,gad,prog,bodies,hdr=lib.load()
D=8.64e13
def ev(s,env): return S.ev(S.parse(s),env,tables)
def callenv(g,argstr,penv):
    args=[S.ev(S.parse(a),penv,tables) for a in S.split_args(argstr)]
    return dict(zip(gad[g][0],args))
top={}
for i,l in prog:
    if not l.startswith('  @'): continue
    m=re.search(r'call (\w+)\((.*)\)\s*$',l)
    if m: top.setdefault(m.group(1),callenv(m.group(1),m.group(2),env0))
SKIP=('surfaceRound','logicalFrame')
def walk(g,env,mult,depth,maxd,out,path):
    sp=ev(gad[g][1],env)
    out.append((depth,g,mult,sp,'call'))
    if depth>=maxd or g not in bodies: return
    stack=[]  # (indent, var, trips, pitch)
    for i,l in bodies[g]:
        s=l.rstrip(); t=s.strip()
        if not t: continue
        ind=len(s)-len(s.lstrip(' '))
        while stack and stack[-1][0]>=ind: stack.pop()
        e=dict(env)
        for st in stack: e[st[1]]=0
        m=re.match(r'for (?:(\S+) <= )?(\w+) < (.*) every (.*) ns:$',t)
        if m:
            try:
                lo=ev(m.group(1),e) if m.group(1) else 0
                n=max(0,ev(m.group(3),e)-lo); p=ev(m.group(4),e)
            except Exception as ex: n,p=None,None
            stack.append((ind,m.group(2),n,p))
            if n and p and p>=10**8 and depth<maxd:
                mm=mult
                for st in stack[:-1]: mm*= (st[2] or 1)
                out.append((depth+1,f'loop {m.group(2)} x{n:,} pitch {p/1e9:.6f}s',mm,n*p,'loop'))
            continue
        m=re.search(r'call (\w+)\((.*)\)\s*$',t)
        if m and m.group(1) in gad and not m.group(1).startswith(SKIP):
            mm=mult
            for st in stack: mm*=(st[2] if st[2] is not None else 1)
            try: ce=callenv(m.group(1),m.group(2),e)
            except Exception as ex:
                out.append((depth+1,m.group(1)+' (eval fail)',mm,0,'call')); continue
            walk(m.group(1),ce,mm,depth+1,maxd,out,path+[g])
if __name__=='__main__':
    g=sys.argv[1]; maxd=int(sys.argv[2])
    out=[]; walk(g,top[g],1,0,maxd,out,[])
    T=ev(gad[g][1],top[g])
    for depth,name,mult,sp,k in out:
        print(f'{"  "*depth}{name}: x{mult:,} * {sp/1e9:,.4f} s = {mult*sp/D:,.4f} d ({100*mult*sp/T:.3f}% of {g})')
