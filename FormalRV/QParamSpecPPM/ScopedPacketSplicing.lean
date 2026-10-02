import FormalRV.QParamSpecPPM.AllocatedAssociation
import FormalRV.QParamSpecPPM.ScopedGuardedPacket
import FormalRV.QParamSpecPPM.ClosedScopeSpine

/-! Compose local quantum packets into the actual saved instruction spine. Only sequence
association and terminal nops change. Both returned allocator components, the complete
frame-corrected channel, and the existing approximation recurrence are preserved. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.AllocatedAssociation

open FormalRV.QParamPPM ClosedScopeSpine

def Shape.plug (xs : List QParamPPMAST) (tail : QParamPPMAST) :
    Shape (.app (plug xs .nop) tail) (plug xs tail) := by
  induction xs with
  | nil => exact .dropLeft tail
  | cons x xs ih =>
      exact .trans (.assoc x (ClosedScopeSpine.plug xs .nop) tail) (.app (.refl x) ih)

#verify_clean Shape.plug

end FormalRV.QParamSpecPPM.AllocatedAssociation

namespace FormalRV.QParamSpecPPM.ScopedGuardedPacket

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM ContextualAllocation ClosedScopeSpine

variable {gs : GadgetEnv} {sf : Nat} {cfg : Placement} {s0 s1 s2 : Cursor}
variable {ae : ArrEnv} {dim : Nat} {env : VarEnv} {off D M lo mid hi : Nat}
variable {G1 G2 : List Nat} {a b : Circ} {x y : QParamPPMAST}
variable {P1 P2 S1 S2 : BaseCom dim} {J1 J2 : DensityMat dim → DensityMat dim}
variable {e1 e2 K1 K2 L1 L2 B1 B2 : ℝ}

theorem Packet.shape (h : Packet gs sf cfg s0 s1 ae dim env off D M lo mid G1
    a x P1 S1 J1 e1 K1 L1 B1) (s : AllocatedAssociation.Shape x y) :
    Packet gs sf cfg s0 s1 ae dim env off D M lo mid G1 a y P1 S1 J1 e1 K1 L1 B1 :=
  ⟨h.source, s.allocated h.allocated, h.region⟩

theorem Packet.splice (xs : List QParamPPMAST)
    (h1 : Packet gs sf cfg s0 s1 ae dim env off D M lo mid G1
      a (plug xs .nop) P1 S1 J1 e1 K1 L1 B1)
    (h2 : Packet gs sf cfg s1 s2 ae dim env off D M mid hi G2 b y P2 S2 J2 e2 K2 L2 B2)
    (hr : GuardedRegionComposition.ReadsOnly G1 S2) :
    Packet gs (sf+1) cfg s0 s2 ae dim env off D M lo hi (G1 ++ G2)
      (.seq a b) (plug xs y) (Com.useq P1 P2) (Com.useq S1 S2)
      (J2 ∘ J1) (L2*e1 + e2*K1) (K2*K1) (L2*L1) (B2*B1) :=
  (h1.seq h2 hr).shape (.plug xs y)

#verify_clean Packet.shape
#verify_clean Packet.splice

end FormalRV.QParamSpecPPM.ScopedGuardedPacket
