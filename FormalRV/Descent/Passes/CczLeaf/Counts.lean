import FormalRV.Descent.Passes.CczLeaf.Text
import FormalRV.Descent.Passes.Noise.LogicalNoise

/-!
# What `S-CCZ` saves, per Toffoli

The ground `|CCZ>` template has 33 locations charged `pL` and one charged `pT`
(`ccz_counts`); the seven per-rotation templates it replaces have 44 and 7 (`inject7_counts`).
These are the figures `progc --ccz` prints: `N_T` 7 → 1, `N_L` − 11.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM

theorem ccz_counts (s m : Nat → GExpr) (a b c : GExpr) :
    countL (QParamPPMAST.seqAll (cczList s m a b c)) = 33 ∧
      countT (QParamPPMAST.seqAll (cczList s m a b c)) = 1 := by
  simp [cczList, czList, NamedQuarterAllocation.instructions, QParamPPMAST.seqAll, countL, countT]

/-- The seven π/8 templates of one Toffoli, at literal sites and keys. -/
def inject7 (a b c : GExpr) (n mn : Nat) : List QParamPPMAST :=
  ((cczRotsSym a b c).map fun r ↦
    tmplList (.lit n) (.lit (n + 1)) (.lit (n + 2)) (fun k ↦ .lit (mn + k)) r).flatten

theorem inject7_counts (a b c : GExpr) (n mn : Nat) :
    countL (QParamPPMAST.seqAll (inject7 a b c n mn)) = 44 ∧
      countT (QParamPPMAST.seqAll (inject7 a b c n mn)) = 7 := by
  simp [inject7, cczRotsSym, tmplList, PrimitiveRotation.depth, FormalRV.Symbolic.NExpr.eval,
    NamedTAllocation.instructions,
    NamedQuarterAllocation.instructions, QParamPPMAST.seqAll, countL, countT]

end FormalRV.Descent.Passes
