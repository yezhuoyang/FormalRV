import math
N=lambda n,k: n+(n-k)//2
N2=lambda n,k: 2*n-k
codes=dict(lp20=(4350,1224),lp24=(5278,1480),bb=(248,10),lpp=(1122,148),surf=(49,1))
for c,(n,k) in codes.items(): print(c,'N one-basis',N(n,k),'both-bases',N2(n,k))
res=5*N(248,10)+10*N(49,1); print('resource',res)
anc=dict(m20=(342,200,143),m24=(364,208,157),pbb=(189,104,86),plp=(813,460,357),f=(39,20,20))
def op(keys,both=False): return sum(a+x+(z if both else 0) for a,x,z in (anc[k] for k in keys))
for name,mem,proc,keys in [('SE lp20','lp20','bb',('m20','pbb','f')),('SE lp24','lp24','bb',('m24','pbb','f')),('BAL lp20','lp20','lpp',('m20','plp','f')),('BAL lp24','lp24','lpp',('m24','plp','f'))]:
    t=N(*codes[mem])+N(*codes[proc])+res+op(keys)
    res2=5*N2(248,10)+10*N2(49,1)
    t2=N2(*codes[mem])+N2(*codes[proc])+res2+op(keys,True)
    print(name,'op',op(keys),'total',t,'| both-bases total',t2,'ratio %.3f'%(t2/t))
print('--- tau_toff')
kp=10; qw=33; qa=6
print('SE RSA lookup approx 15qw/(kp-3)=',15*qw/(kp-3))
for den in (kp-1,kp-3):
    per=2*(kp-1)+4*5*0.5*2**qa+5*2**qa; print(' exact formula, word chunk',den,':',math.ceil(qw/den)*per/2**qa,'tau_s per original Toffoli; Toffoli multiplier',math.ceil(qw/den))
print('SE RSA 0.5*25+0.5*71 =',0.5*25+0.5*71,'(paper prints 43); 0.5*15+0.5*71=',0.5*15+0.5*71)
print('BAL RSA lookup 4qw/2^qa+5=',4*qw/2**qa+5,'exact',(4*(2*qa+qw)+5*2**qa)/2**qa,' mix',0.5*13+0.5*(4*qw/2**qa+5))
print('ECC SE lookup',15*256/7,'mix',0.4*25+0.5*15+0.1*550,' BAL lookup',5*256/(148-32),'mix',0.4*25+0.5*15+0.1*11)
print('--- runtimes (1 ms cycle)')
day=86400e3
for lab,tt,ntof in [('RSA SE',43,6.5e9),('RSA SE (48)',48,6.5e9),('RSA BAL',10,6.5e9),('ECC SE',72,9e7),('ECC BAL',19,9e7)]:
    print(lab,{ts:round(tt*ts*ntof/day) for ts in (12,13.333,15)},'days for tau_s=12/13.33/15')
print('--- factory'); pT=1e-6; pccz=28*(2*pT)**2; print('pCCZ',pccz,'time',8*(5+2*5),'cycles /10 =',12)
for lab,n in [('6.5e9 total',6.5e9),('per shot 6.5e9/9.2',6.5e9/9.2),('SE x3 CCZ (lookup x5 on half)',6.5e9*3)]:
    print(' CCZ faults expected',lab,n*pccz,'survival',math.exp(-n*pccz))
print('--- memory error budget, P_L(p)=1e-11*(p/1e-3)^12 for lp24')
for lab,tt,ts,ntof in [('ECC BAL(19)',19,13.333,9e7),('RSA BAL',10,13.333,6.5e9),('RSA SE',43,13.333,6.5e9),('RSA BAL per-shot',10,13.333,6.5e9/9.2),('RSA SE per-shot',43,13.333,6.5e9/9.2)]:
    cyc=tt*ts*ntof; PL=-math.log(0.9)/cyc; p=1e-3*(PL/1e-11)**(1/12)
    print(lab,'cycles %.3g'%cyc,'needed P_L %.3g'%PL,'needed p %.4f%%'%(p*100),'| at p=0.1%%: expected faults %.3g survival %.3g'%(cyc*1e-11,math.exp(-cyc*1e-11)))
print(' n_Toff boxes with tau=19*2d/3: lp24 p=0.093%%: %.3g'%(-math.log(0.9)/(19*13.333*1e-11*0.93**12)))
print('--- time-efficient (MY model): CLA Toffolis~10n, 4log2 n layers, batch = 8*15*nb + 3*tau_s(=40)')
n=2048
for P,nb in ((100,2),(1160,2)):
    b=math.ceil(10*n/P); 
    for extra,lab in ((0,'A: 40/batch'),(max(0,44-b)*40,'B: +40 per extra layer')):
        t=b*(120*nb+40)+extra; su=25*n*13.333/t; sc=30*n*13.333/t
        print(' P',P,lab,'cycles',t,'speedup unc %.1f ctl %.1f avg %.1f'%(su,sc,(su+sc)/2),'implied baseline days %.0f'%(((su+sc)/2)*(870 if P==100 else 97)))
L=3*n+0.002*n*11+n-22
for P,r,nb in ((100,0.2,2),(1160,0.3,2)):
    nd=L/r; proc=nd+(nd-L)/2; fb=P/r; fac=5*(fb+(fb-P)/2); surf=P/nb*73; freed=surf+2*(fb+(fb-P)/2)
    for g in (1,2,3):
        for f,lab in ((1,'data only'),(1+(1-r)/2,'with one-basis checks')):
            opz=max(0,g*6*P/r*f-freed); print(' P',P,'gamma',g,lab,'proc %.0f fac %.0f surf %.0f op %.0f total %.0f'%(proc,fac,surf,opz,proc+fac+surf+opz))
