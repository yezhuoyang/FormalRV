import pickle,collections,sys
from descend import S,gad,tables,ev,top
D=8.64e13
envs=pickle.load(open('envs.pkl','rb'))
prog_end=5541160853073787024000
# 1. verify serial structure
mx=top['cxModExp']; tot_mx=ev(gad['cxModExp'][1],mx)
la=None
import re
# cxLaAt env from walk
from envs import found
print('cxLaAt env', {k:v for k,v in found.get('cxLaAt',{}).items() if not k.startswith('rv_')} if 'cxLaAt' in found else None)
