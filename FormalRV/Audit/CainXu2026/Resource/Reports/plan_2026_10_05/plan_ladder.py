import datetime
print(datetime.date(2026,10,5).strftime('%A'))
# components today, days (report 4.2)
C=dict(F=39.089531e6,L=19.385103e6,Aslack=4.513701e6,Apack=0.932412e6,nodes=0.105267e6,
       rd=0.087871e6,pp=0.012993e6,iqft=0.004426e6,coset=0.002318e6,misc=0.000184e6)
tot=lambda c:sum(c.values())
print('today',tot(C)/1e6)
def S2(c): c=dict(c); c['F']=19086.0; return c
def S4(c,k): # merge-dominated scale; readout/misc not scaled
    c=dict(c)
    for key in ['F','Aslack','Apack','nodes','pp','iqft','coset']: c[key]/=k
    c['L']*=0.129/1.576 if k>11 else 0.15/1.576
    return c
def S1(c,afterS4): c=dict(c); c['L']/= (3.7 if afterS4 else 2.14); return c
def S3(c): c=dict(c); c['Aslack']=c['Apack']*(159579.2/159016.7-1); return c
for k in (10.5,12.0):
  c=S2(C); print('S2',round(tot(c)/1e6,3))
  c=S4(c,k); print(' S4 k=%.1f'%k,round(tot(c)/1e6,3),{x:round(v/1e3,1) for x,v in c.items()})
  c=S1(c,True); print(' S1',round(tot(c)/1e6,3))
  c=S3(c); print(' S3',round(tot(c)/1e6,4),{x:round(v/1e3,1) for x,v in c.items()})
  for f in (1.9,3.2): print('  S5 x',f,round(tot(c)/f/1e3,1),'k d')
# alt: S3 alone first on today's
print('S3 alone',tot(S3(C))/1e6, 'S1 alone', tot(S1(C,False))/1e6)
