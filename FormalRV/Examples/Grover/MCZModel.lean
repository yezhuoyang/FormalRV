import FormalRV.Examples.Grover.CCXCompactCertificate
import FormalRV.Examples.Grover.CZCompiled
import FormalRV.Examples.Grover.Proof

/-! Numeric view of the actual scoped Grover multi-control cell. The static branch
layout reserves both arms; the selected branch uses its corresponding fresh interval. -/
set_option autoImplicit false
namespace FormalRV.Examples.Grover.MCZModel
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.ContextualAllocation

def cfg (AB MB M : Nat) : Placement := ⟨.lit AB,.lit MB,.lit M,.lit 0⟩
def cursor : Cursor := ⟨.lit 0,[]⟩
noncomputable def ccx (dim a b t AB MB M : Nat) : BaseCom dim :=
  CCXCompact.command (cfg AB MB M) cursor [] [] dim (.lit 0) (.lit a) (.lit b) (.lit t)
noncomputable def ccxJ (dim a b t AB MB M : Nat) : DensityMat dim→DensityMat dim :=
  CCXCompact.junk (cfg AB MB M) cursor [] [] dim (.lit 0) (.lit a) (.lit b) (.lit t)
noncomputable def cz (dim a b AB MB M : Nat) : BaseCom dim :=
  CZCompiled.threeCommand (cfg AB MB M) cursor [] [] dim (.lit 0) (.lit a) (.lit b)
noncomputable def czJ (dim AB MB M : Nat) : DensityMat dim→DensityMat dim :=
  CXCompilerCertificate.junk (cfg AB MB M) cursor [] [] dim (.lit 0)

def width (n : Nat) : Nat := 42*(n-3)+48
noncomputable def forward (dim m anc AB MB M : Nat) : BaseCom dim :=
  (List.range m).foldl (fun C i => Com.useq C
    (ccx dim (i+2) (anc+i) (anc+i+1) (AB+21+21*i) (MB+63+63*i) M)) Com.cskip
noncomputable def reverse (dim m anc AB MB M : Nat) : BaseCom dim :=
  (List.range m).foldl (fun C i => Com.useq C
    (ccx dim (m+1-i) (anc+m-1-i) (anc+m-i)
      (AB+24+21*m+21*i) (MB+72+63*m+63*i) M)) Com.cskip
noncomputable def large (dim m anc AB MB M : Nat) : BaseCom dim :=
  Com.useq (ccx dim 0 1 anc AB MB M)
    (Com.useq (forward dim m anc AB MB M)
      (Com.useq (cz dim (anc+m) (m+2) (AB+21+21*m) (MB+63+63*m) M)
        (Com.useq (reverse dim m anc AB MB M)
          (ccx dim 0 1 anc (AB+24+42*m) (MB+72+126*m) M))))
noncomputable def command (dim n anc AB MB M : Nat) : BaseCom dim :=
  if n-2≠0 then large dim (n-3) anc AB MB M
  else cz dim 0 1 (AB+45) (MB+135) M
noncomputable def source (dim n anc : Nat) : BaseCom dim :=
  if n-2≠0 then mczCom dim (n-3) anc else czCom dim 0 1

end FormalRV.Examples.Grover.MCZModel
