import sys,os,re,pickle
W=r'C:\Users\yezhu\AppData\Local\Temp\claude\c--Users-yezhu-Documents-FormalRV\dd7257be-a9fc-431f-8109-e279e2f22068\scratchpad\report2\breakdown_work'
os.chdir(W); sys.path.insert(0,W)
import descend
from descend import S,gad,tables,ev
sys.stdout.reconfigure(encoding='utf-8')
found=pickle.load(open(r'..\breakdown_verify_work\envs_v.pkl','rb'))
g=sys.argv[1]; d=int(sys.argv[2])
out=[]; descend.walk(g,found[g],1,0,d,out,[])
T=ev(gad[g][1],found[g])
for depth,name,mult,sp,k in out:
    print(f'{"  "*depth}{name}: x{mult:,} * {sp/1e9:,.4f} s = {mult*sp/1e9:,.1f} s ({100*mult*sp/T:.3f}%)')
