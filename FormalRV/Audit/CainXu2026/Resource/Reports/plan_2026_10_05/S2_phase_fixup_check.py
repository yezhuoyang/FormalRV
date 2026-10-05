# Brute-force check: CainXu per-bit fix-up tail == parity-grid tail (records classical).
# Wires: pos[0..W) , ppLow[0..2^kL), ppHigh[0..2^kH). Records c (classical, given).
import itertools, random
import numpy as np
def run(W,kL,kH,tbar,c,per_bit):
    nL,nH=2**kL,2**kH; n=W+nL+nH
    pos=list(range(W)); pl=[W+i for i in range(nL)]; ph=[W+nL+i for i in range(nH)]
    def U_cz(a,b):
        d=np.ones(2**n); 
        for z in range(2**n):
            if (z>>a)&1 and (z>>b)&1: d[z]=-1
        return np.diag(d)
    def U_x(a):
        P=np.zeros((2**n,2**n))
        for z in range(2**n): P[z^(1<<a),z]=1
        return P
    U=np.eye(2**n)
    t=lambda i,mL,mH:(tbar[i*nL+mL]>>mH)&1
    if per_bit:
        for i in range(W):
            if c[i]:
                for mL in range(nL):
                    for mH in range(nH):
                        if t(i,mL,mH): U=U_cz(pl[mL],ph[mH])@U
                U=U_x(pos[i])@U
    else:
        for mL in range(nL):
            for mH in range(nH):
                if sum(c[i]&t(i,mL,mH) for i in range(W))%2: U=U_cz(pl[mL],ph[mH])@U
        for i in range(W):
            if c[i]: U=U_x(pos[i])@U
    return U
random.seed(1); bad=0; cases=0
for W,kL,kH in [(1,1,1),(2,1,1),(3,1,1),(2,1,2),(3,2,1)]:
    for _ in range(12):
        tbar=[random.randrange(2**(2**kH)) for _ in range(W*2**kL)]
        for c in itertools.product([0,1],repeat=W):
            cases+=1
            if not np.allclose(run(W,kL,kH,tbar,c,True),run(W,kL,kH,tbar,c,False)): bad+=1
print("cases",cases,"mismatches",bad)
# cost at the RSA-2048 point (report numbers)
W,kL,kH=2048,5,5; slot=3.179; d=86400
old=W*2**kL*2**kH*slot/d; new=2**kL*2**kH*slot/d
print("fixup per unlookup old %.3f d new %.4f d"%(old,new))
tot=64133806.2; comp1=39089531; n=506616
after=tot-comp1+new*n
print("program after S2 alone: %.0f d (x%.2f); fixup total new %.0f d"%(after,tot/after,new*n))
