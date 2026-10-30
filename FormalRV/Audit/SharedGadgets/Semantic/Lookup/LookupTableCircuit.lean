import FormalRV.Audit.Semantic.Shared.Lookup.PhaseAction
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.PPReleaseLowering

/-!
# ANF table loop of `lookupPP` as a lowered circuit: the part that reads no program

The declarations of `FormalRV.Audit.Gidney2025.Semantic.Lookup.LookupTableCircuit` that read no program:
`actFold_eq_foldl`. `FormalRV.Audit.Gidney2025.Semantic.Lookup.LookupTableCircuit` keeps the rows that read
`Gidney2025.prog`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.TableLoop

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.QParamSpec (BasisFn)
open FormalRV.QParamSpec.BasisRail (pureOf c_eval_cx_pure toBaseCom_unrollAsc)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt toBaseCom_CX)
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Audit.Gidney2025.PPRelease (actFold)

/-! ## §2b.  `actFold` is the action fold `LookupTableLoop` is stated over. -/

theorem actFold_eq_foldl (act : Nat → BasisFn → BasisFn) :
    ∀ (m : Nat) (f : BasisFn), actFold act m f = (List.range m).foldl (fun g i => act i g) f := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
      intro f
      show act m (actFold act m f) = _
      rw [ih f, List.range_succ, List.foldl_append]
      rfl

end FormalRV.Audit.Gidney2025.TableLoop
