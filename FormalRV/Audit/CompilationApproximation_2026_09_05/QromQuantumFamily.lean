import FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantumSpecTransport

/-! A fully admitted family for every Lookup recursion depth and output width. This
instantiates the scalar quantum contract and physical capacities, including width zero.
It checks that the all-depth theorem has usable premises, not merely an abstract interface. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantumFamily

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open QromTargetParameters QromSourceCallFacts QromQuantumGeometry ClosedQromData
open QromAllDepthScoping QromAllDepthAllocation

def parameters (d W : Nat) : Parameters :=
  ⟨.lit d,.lit W,.lit 0,.lit d,.lit (2*d),.lit 1,.lit W,.lit 0,
    .lit (2*d+W),.lit 0,.lit 0,.lit (2*d+W+1)⟩

def dataLimit (d W : Nat) : Nat := 2*d+W+1+(2^d-1)
def privateStart (d W : Nat) : Nat := dataLimit d W+sites d W
def syndrome (d W : Nat) : Nat := privateStart d W+slots d W

theorem geometry (d W : Nat) : Geometry (2*d+W+1) (dataLimit d W) (parameters d W) := by
  constructor
  · change 0+d ≤ d
    omega
  · change d+d ≤ 2*d+W
    omega
  · change d+d ≤ 2*d
    omega
  · change 2*d+W < 2*d+W+1
    omega
  · intro k hk
    change k < W at hk
    have hm := Nat.mod_lt (W-1-k) (by omega : 0 < W)
    change 2*d+0*((W-1-k)/W)+1*((W-1-k)%W) < 2*d+W+1
    omega
  · intro k hk
    change k < W at hk
    have hm := Nat.mod_lt (W-1-k) (by omega : 0 < W)
    change 2*d+W ≠ 2*d+0*((W-1-k)/W)+1*((W-1-k)%W)
    omega
  · exact le_rfl
  · exact le_rfl

theorem correct (d W : Nat) (ae : ArrEnv) (env : VarEnv) :
    ∃ (S actual : BaseCom (syndrome d W+1))
      (J : DensityMat (syndrome d W+1) → DensityMat (syndrome d W+1)),
      PendingCompiler.SourceAt [lookup_source] (16*d+64) ae (syndrome d W+1) env 0
        (.call lookup_source.name (parameters d W).args MapExpr.idM) S ∧
      ClosedBranchInterpretation.denoteExact [lookup_target] (95*d+512) ae (syndrome d W+1)
        (.lit (dataLimit d W)) (.lit (privateStart d W)) (.lit (syndrome d W)) env
        (.call lookup_target.name (parameters d W).args MapExpr.idM) = some actual ∧
      Junk.ApproxLowersUpToJunkOn (RegionComposition.pool (syndrome d W) (privateStart d W)
        (privateStart d W+slots d W)) actual S J 0 := by
  obtain ⟨S,actual,J,B,guards,hs,ha,hl,hg,htransport⟩ := QromQuantumSpecTransport.compiled_spec
    [lookup_source] (16*d+64) (95*d+512) (syndrome d W+1) (2*d+W+1)
    (dataLimit d W) (syndrome d W) (dataLimit d W) (privateStart d W) d ae env
    (parameters d W) rfl (by rfl) le_rfl le_rfl (geometry d W) le_rfl le_rfl le_rfl
    (Nat.lt_succ_self _)
  exact ⟨S,actual,J,hs,ha,hl⟩

#verify_clean geometry
#verify_clean correct

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantumFamily
