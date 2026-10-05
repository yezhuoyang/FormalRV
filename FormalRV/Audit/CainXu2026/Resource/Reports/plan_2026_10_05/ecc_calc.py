import math
ms_cycle=1e-3
for name,kp,lk in [("space-eff bb18",10,None),("balanced lpproc",148,None)]:
    qa,qw=16,256
    add,cadd=25,15
    if kp==10:
        chunks=math.ceil(qw/(kp-3)); lk_tau=15*qw/(kp-3)
    else:
        chunks=math.ceil(qw/(kp-2*qa)); lk_tau=5*qw/(kp-2*qa)
    tt=0.4*add+0.5*cadd+0.1*lk_tau
    print(name,"lookup chunks",chunks,"lookup tau/Toff %.1f"%lk_tau,"tau_Toff %.2f"%tt)
    for tau_s in (12,13.33,15):
        for T in (9.0e7,7.0e7):
            d=T*tt*tau_s*ms_cycle/86400
            print("   tau_s=%5.2f T=%.1e -> %.0f days"%(tau_s,T,d))
    # CCZ multiplier from repeating address Toffolis per chunk
    mult=0.9+0.1*chunks
    print("   CCZ states per counted Toffoli: %.2f"%mult)
# component sizes for tests
print("adder 256: qubits",3*256,"Toff",256,"; ctrl adder Toff",512)
print("lookup qa=16 qw=256: qubits",2*16+256,"Toff",2**16)
print("lookups in ECC(1) at 10%:",0.1*9e7/2**16)
