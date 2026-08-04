import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

D=[3,5,7]
# Column 1 (rigorous, rotated canonicalXSurgery at tau = ceil(2d/3))
rig={"physQ":[20,52,100],"cx":[29,87,177],"meas":[10,26,50],"rounds":[2,4,5]}
# Column 2 (syscall model, k=1, rotatedPhys + stripRouting, CycleModel qubit law)
mdl={"physQ":[35,77,135],"cx":[36,100,196],"meas":[9,25,49],"rounds":[3,5,7]}

lbl={"physQ":"physical qubits","cx":"CNOTs / round","meas":"measurements / round","rounds":"rounds"}
col={"physQ":"#4C6EF5","cx":"#12B886","meas":"#F59F00","rounds":"#E03131"}

fig,ax=plt.subplots(1,2,figsize=(11,4.2))
for k in rig:
    r=[mdl[k][i]/rig[k][i] for i in range(3)]
    ax[0].plot(D,r,marker="o",color=col[k],label=lbl[k],lw=2)
ax[0].axhline(1.0,color="#868E96",ls="--",lw=1)
ax[0].axhline(1.5,color="#E03131",ls=":",lw=1)
ax[0].text(6.75,1.52,"3/2",color="#E03131",fontsize=9)
ax[0].set_xlabel("code distance $d$"); ax[0].set_ylabel(r"ratio  model $/$ rigorous")
ax[0].set_title("(a) Same code family (rotated): three ratios $\to 1$, rounds does not")
ax[0].set_xticks(D); ax[0].legend(fontsize=8); ax[0].grid(alpha=.25)

# asymptotic closed forms
import numpy as np
dd=np.linspace(3,60,400)
ax[1].plot(dd,(2*dd**2+5*dd+2)/(2*dd**2+2),color=col["physQ"],label="qubits $(2d^2{+}5d{+}2)/(2d^2{+}2)$",lw=2)
ax[1].plot(dd,(4*dd**2)/(4*dd**2-3*dd+2),color=col["cx"],label="CNOTs $4d^2/(4d^2{-}3d{+}2)$",lw=2)
ax[1].plot(dd,(dd**2)/(dd**2+1),color=col["meas"],label="checks $d^2/(d^2{+}1)$",lw=2)
ax[1].plot(dd,dd/np.ceil(2*dd/3),color=col["rounds"],label=r"rounds $d/\lceil 2d/3\rceil$",lw=2)
ax[1].axhline(1.0,color="#868E96",ls="--",lw=1)
ax[1].set_xlabel("code distance $d$"); ax[1].set_ylabel("ratio")
ax[1].set_title("(b) Closed forms: only the round ratio fails to converge")
ax[1].legend(fontsize=8); ax[1].grid(alpha=.25); ax[1].set_ylim(0.9,2.0)
plt.tight_layout(); plt.savefig("report/ratios.pdf"); plt.close()

# cross-family artefact
fig,ax=plt.subplots(figsize=(6.2,4.0))
q=["physQ","cx","meas","rounds"]
same=[35/20,36/29,9/10,3/2]
cross=[35/28,36/45,9/14,3/2]
x=range(4); w=0.36
ax.bar([i-w/2 for i in x],same,w,label="same family (rotated)",color="#4C6EF5")
ax.bar([i+w/2 for i in x],cross,w,label="cross family (vs unrotated $surfaceHGP\,3$)",color="#F76707")
ax.axhline(1.0,color="#868E96",ls="--",lw=1)
ax.set_xticks(list(x)); ax.set_xticklabels([lbl[k] for k in q],fontsize=8,rotation=12)
ax.set_ylabel("ratio  model $/$ rigorous  ($d=3$)")
ax.set_title("Comparing across code families inverts two of four biases")
ax.legend(fontsize=8); ax.grid(alpha=.25,axis="y")
plt.tight_layout(); plt.savefig("report/crossfamily.pdf"); plt.close()

# adder scaling
n=[2,3,4,5,6,7]; merges=[180,270,360,450,540,630]; tstates=[28,42,56,70,84,98]; rounds=[540,810,1080,1350,1620,1890]
fig,ax=plt.subplots(figsize=(6.2,4.0))
ax.plot(n,merges,marker="o",label="merges ($90n$)",color="#4C6EF5",lw=2)
ax.plot(n,rounds,marker="s",label=r"rounds @ $d{=}3$ ($270n$)",color="#E03131",lw=2)
ax.plot(n,tstates,marker="^",label=r"$|T\rangle$ states ($14n$)",color="#12B886",lw=2)
ax.set_yscale("log"); ax.set_xlabel("adder width $n$ (bits)"); ax.set_ylabel("count (log scale)")
ax.set_title("Cuccaro adder through $compileFlat$: exactly linear in width")
ax.legend(fontsize=8); ax.grid(alpha=.25,which="both")
plt.tight_layout(); plt.savefig("report/adder.pdf"); plt.close()
print("figures written")
