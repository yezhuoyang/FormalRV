import FormalRV.Audit.Gidney2025Fixed.Semantic.Validation.LanePointTables
import FormalRV.Audit.Gidney2025Fixed.Semantic.Validation.PointRequires
import FormalRV.Audit.Gidney2025.Semantic.Composition.Top.TopNonvacuous

/-!
# The lane program's top `requires` holds at the `s = 1` RSA-2048 point

This module proves `lane_point_satisfies_requires`: at the Ekerå–Håstad `s = 1` RSA-2048 point of
the prime-lane program `Gidney2025FixedLanes`, its parsed top `requires` (`Lanes.trowL`, 78
conjuncts) holds. The point is Gidney2025Fixed's instance (`PointTables`, `P = 50064` primes, a
multiple of `K = 16`) with the lanes' layout (`top = 8164`).

- The conjuncts the lane program takes verbatim from Gidney2025's top `requires` and that read no
  name of the lanes' layout (the instance tables, the residue system, the table leaves, the
  Ekerå–Håstad instance) hold at Gidney2025Fixed's point (`PointRequires`) and carry over to the
  lane context, which agrees with it off those names (`serial_at`).
- The layout conjuncts are arithmetic at the lane point's values; the lanes' record top (`recTopL`)
  and the lanes' tables (`LanePointTables.cLF_holds`, `cLT_holds`, `cLZ_holds`) are proved here.

The statement is at every fuel `F + 101028`: `dlogAfter(P+1, y)` unfolds `P + 1 = 50065` times.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 5000

namespace FormalRV.Audit.Gidney2025Fixed.LanePointRequires

open FormalRV.Audit.Gidney2025
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.WitnessPoint (gAdmTopReq gAdmDefs gAdmDefs_is_gDefs)
open FormalRV.Audit.Gidney2025.PointContext (pointCtx_vars)
open FormalRV.Audit.Gidney2025Fixed.PointTables (pctx layout)
open scoped FormalRV.Audit.Gidney2025.BlockTables.Layout
open FormalRV.Audit.Gidney2025Fixed.LanePointTables (pctxL paramsL layoutNames ag_pctxL
  pvL_K pvL_recBase pvL_recTop)
open FormalRV.Audit.Gidney2025Fixed.PointRequires (point_satisfies_parsed_requires)
open FormalRV.Shor.Program.GateLang (GExpr)

/-- the lane point's values, read the way the program reads its environment -/
def uL (s : String) : Nat := (GExpr.var s).eval paramsL []

theorem hu_L : ∀ s, pctxL.lookupVar s = (uL s : ℂ) := by
  intro s
  show (((pctxL.vars).find? (fun p => p.1 == s)).map (·.2)).getD 0 = _
  rw [show pctxL.vars = FormalRV.QParamSpec.QParamSpec.Binding.natEnv paramsL from
    pointCtx_vars, TopFramed.find_natEnv]
  rfl

theorem pW_uL : OnePrimeFramed.pW uL = 84876 := by
  unfold OnePrimeFramed.pW; decide

/-- no definition of the program reads a name of the lanes' layout -/
theorem envOK_layout : OnePrimeFramed.Subst.envOK gDefs layoutNames = true := by decide

/-- a conjunct of Gidney2025's parsed top `requires` that reads no name of the lanes' layout holds
at the lane point: it holds at Gidney2025Fixed's point, whose context agrees with the lane point's
off those names. -/
theorem serial_at (F i : Nat)
    (hok : OnePrimeFramed.Subst.okP gDefs layoutNames [] []
    (OnePrimeFramed.conj i gAdmTopReq.requires) = true) :
    SProp'.holds gAdmDefs (F + 101028) pctxL (OnePrimeFramed.conj i gAdmTopReq.requires) := by
  have h := point_satisfies_parsed_requires F
  rw [gAdmDefs_is_gDefs] at h ⊢
  exact (PrimesFramed.holds_agree layoutNames envOK_layout _ _ hok pctx pctxL ag_pctxL).mp
    (OnePrimeFramed.holds_conj _ _ _ i _ h)

/-- **Every conjunct of the lane program's parsed top `requires` holds at the lane point**,
with the certified residue-system tables, at every fuel above `101028`. -/
theorem lane_point_satisfies_requires (F : Nat) :
    SProp'.holds gAdmDefs (F + 101028) pctxL Lanes.trowL.requires := by
  refine ⟨
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?primeArrays, ?dlogB, ?dlogZ,
    ?_, ?_, ?_, ?_, ?_, ?ehpos, ?ehlt, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?recTopL,
    ?_, ?_, ?_, ?_, ?_, ?_,
    ?dwBound, ?dwLaw, ?t57, ?t58, ?laneF, ?laneT, ?laneZ, ?mpos, ?tpin, ?lbound, ?delta,
      ?hrel, ?crt⟩
  case primeArrays => exact serial_at F 25 (by decide)
  case dlogB => exact serial_at F 26 (by decide)
  case dlogZ => exact serial_at F 27 (by decide)
  case ehpos => exact serial_at F 33 (by decide)
  case ehlt => exact serial_at F 34 (by decide)
  case dwBound => exact serial_at F 55 (by decide)
  case dwLaw => exact serial_at F 56 (by decide)
  case t57 => exact serial_at F 57 (by decide)
  case t58 => exact serial_at F 58 (by decide)
  case mpos => exact serial_at F 59 (by decide)
  case tpin => exact serial_at F 60 (by decide)
  case lbound => exact serial_at F 61 (by decide)
  case delta => exact serial_at F 62 (by decide)
  case hrel => exact serial_at F 63 (by decide)
  case crt => exact serial_at F 64 (by decide)
  case laneF =>
    rw [gAdmDefs_is_gDefs, show F + 101028 = (F + 14) + 101014 by omega]
    exact LanePointTables.cLF_holds (F + 14)
  case laneT =>
    rw [gAdmDefs_is_gDefs, show F + 101028 = (F + 14) + 101014 by omega]
    exact LanePointTables.cLT_holds (F + 14)
  case laneZ =>
    rw [gAdmDefs_is_gDefs, show F + 101028 = (F + 14) + 101014 by omega]
    exact LanePointTables.cLZ_holds (F + 14)
  case recTopL =>
    have p := LanePointTables.pctxL_at F
    rw [gAdmDefs_is_gDefs]
    exact holds_le gDefs (F + 101028) pctxL _ _ _ 12485130275
      (evalF_add_nat _ _ _ _ _ _ 1852368 (evalF_add_nat _ _ _ _ _ _ _
        (evalF_add_nat _ _ _ _ _ 4249403071 987712 (valN_var _ _ _ _ _ pvL_recBase)
        (by at_point [pvL_K, layout]))
        (PrimesFramed.cw_at (F + 101028) (by omega) pctxL uL hu_L (by decide) (by decide)
          (by decide) _ 96999 (by at_point [pvL_K, layout])))
        (by at_point [pvL_K, layout]))
      (valN_var _ _ _ _ _ pvL_recTop) (by rw [pW_uL])
  all_goals norm_num [SProp'.holds, CmpOp.rel, evalF_var_any, evalF_lit_any, evalF_add_any,
    evalF_sub_any, evalF_mul_any, evalF_pow_any, evalF_fdiv_any, toI,
    (by decide : Int.fdiv 5 2 = 2), (by decide : Int.fdiv 6 2 = 3),
    (by decide : Int.fdiv 50064 16 = 3129)]

#verify_clean serial_at
#verify_clean lane_point_satisfies_requires

end FormalRV.Audit.Gidney2025Fixed.LanePointRequires
