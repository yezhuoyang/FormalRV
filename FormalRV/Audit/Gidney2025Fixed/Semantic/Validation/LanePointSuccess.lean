import FormalRV.Audit.Gidney2025Fixed.Semantic.Compilation.LaneSuccess
import FormalRV.Audit.Gidney2025Fixed.Semantic.Validation.LanePointRequires
import FormalRV.Audit.Gidney2025Fixed.Semantic.Validation.PointSuccess

/-!
# Gidney2025FixedLanes: single-shot recovery at the lane point

At the lane point (`LanePointTables.pctxL`: Gidney2025Fixed's Ekerå–Håstad `s = 1` instance,
`P = 50064` primes, with the lanes' layout, `K = 16`, `top = 8164`) a run of the lane artifact is
judged by recovery itself, the event `recPred A r₀` with `A = 2^1030` and `r₀ = 2^1006`, as at
Gidney2025Fixed's point (`PointSuccess`). The lane point sets the instance's values as that point
does (`uL_inst`), so its top row's fuel and its recoverable margin of `b = 0.887` are
`PointSuccess.topFuel_ge_of` and `PointSuccess.rec_margin_of` there:

* `lane_requires_at_top_fuel`: the lane program's parsed `requires` holds at the point at the top
  row's fuel;
* ★ `lane_rec_mass`: under the paper's Assumption 2 for the recoverable event, the program recovers
  with probability at least `0.887`;
* ★★ `lane_point_success_fault`: every realisation of the compiled lane artifact under independent
  stochastic faults of budget `Λ` recovers with probability at least `exp(−Λ)·(0.887 − 2·10⁻⁹·32)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Gidney2025Fixed.LanePointSuccess

open FormalRV.Audit.Gidney2025.HoareDlogTables (Tables)
open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Descent.Passes.CliffordT (ctPolicy)
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.TopFramed
open FormalRV.Audit.Gidney2025.Compilation
open FormalRV.Audit.Gidney2025Fixed.PointTables (TR tbarR)
open FormalRV.Audit.Gidney2025.PointContext (pointCtx_tables)
open FormalRV.Audit.Gidney2025Fixed.LanePointTables (pctxL paramsL ag_pctxL)
open FormalRV.Audit.Gidney2025Fixed.PointSuccess (uS aenvS instNames ht_S hb_S hPmA_S hPm1A_S hT_S
  topFuel_ge_of rec_margin_of ehTail_point)
open FormalRV.Audit.Gidney2025Fixed.LanePointRequires (lane_point_satisfies_requires uL hu_L)
open FormalRV.Audit.Gidney2025Fixed.Lanes (trowL)
open FormalRV.Audit.Gidney2025Fixed.Compilation (lArtifact lane_rec_success_fault)

/-! ## §1  The lane point's program environments -/

theorem uL_recTop : uL "recTop" = 12485130275 := rfl
theorem uL_dim : uL "dim" = 36893488159904233508 := rfl

/-- The layout premises of the lane point's theorems are jointly satisfiable: the data region is
`[0, recTop)`, and above it a pool of `2^64` ancilla sites and then `2^64` record slots fit below
`dim`. -/
theorem lane_layout_satisfiable :
    ∃ D Bmax Rmax ab mb ma : Nat, uL "recTop" ≤ D ∧ D ≤ ab ∧ ab + Bmax ≤ mb ∧ mb + Rmax ≤ ma ∧
      ma < uL "dim" ∧ Bmax = 2 ^ 64 ∧ Rmax = 2 ^ 64 :=
  ⟨uL "recTop", 2 ^ 64, 2 ^ 64, uL "recTop", uL "recTop" + 2 ^ 64, uL "recTop" + 2 ^ 64 + 2 ^ 64,
    le_rfl, le_rfl, le_rfl, le_rfl, by rw [uL_recTop, uL_dim]; norm_num, rfl, rfl⟩

/-- ★ the lane point sets the instance's values as Gidney2025Fixed's point does -/
theorem uL_inst : ∀ s ∈ instNames, uL s = uS s := by decide

theorem hrb_L : pctxL.recBase = uL "top" := rfl

/-! The lane point's arrays are Gidney2025Fixed's point's (`ag_pctxL`). -/

theorem ht_L : ∀ n, pctxL.lookupArr "Tanf" n = (arrAt aenvS "Tanf" n : ℂ) := by
  rw [← ag_pctxL.lookupArr]; exact ht_S

theorem hb_L : ∀ n, pctxL.lookupArr "Tbar" n = (tbarR n : ℂ) := by
  rw [← ag_pctxL.lookupArr]; exact hb_S

theorem hPmA_L : ∀ n, pctxL.lookupArr "Pmod" n = (arrAt aenvS "Pmod" n : ℂ) := by
  rw [← ag_pctxL.lookupArr]; exact hPmA_S

theorem hPm1A_L : ∀ n, pctxL.lookupArr "Pm1" n = (arrAt aenvS "Pm1" n : ℂ) := by
  rw [← ag_pctxL.lookupArr]; exact hPm1A_S

theorem hv_L : ∀ s, (GExpr.var s).eval paramsL aenvS = uL s := fun _ ↦ rfl

/-! ## §2  The top row's fuel -/

/-- ★ **The lane program's parsed top `requires` holds at the point at the top row's own fuel.** -/
theorem lane_requires_at_top_fuel (F : Nat) :
    SProp'.holds gDefs (topFuel F uL) pctxL trowL.requires := by
  obtain ⟨G, hG⟩ : ∃ G, topFuel F uL = G + 101028 :=
    ⟨topFuel F uL - 101028, by have := topFuel_ge_of F uL uL_inst; omega⟩
  have h := lane_point_satisfies_requires G
  rw [WitnessPoint.gAdmDefs_is_gDefs] at h
  rw [hG]
  exact h

/-- Gidney2025's top `requires` at the point, from the lane program's -/
theorem serial_requires_at_top_fuel (F : Nat) :
    SProp'.holds gDefs (topFuel F uL) pctxL trow.requires :=
  Lanes.top_req_ofL _ (by have := topFuel_three F uL; omega) pctxL uL hu_L
    (lane_requires_at_top_fuel F)

/-! ## §3  The success of a run at the point -/

/-- ★★★ **The recoverable mass at the lane point.** Under the paper's Assumption 2 for the
recoverable event, the program recovers the logarithm with probability at least `0.887`. -/
theorem lane_rec_mass (hA2 : Assumption2On (recEv (2 ^ 1030) (2 ^ 1006) uL) uL) :
    (887 / 1000 : ℝ) ≤ progMassOn (wordEv (recEv (2 ^ 1030) (2 ^ 1006) uL) uL) TR uL :=
  progMassOn_recEv_ge (topFuel 0 uL) pctxL TR uL hu_L hrb_L (pointCtx_tables : TR.At pctxL)
    (serial_requires_at_top_fuel 0) (2 ^ 1030) (2 ^ 1006) (by decide) (by positivity)
    (by positivity)
    (by rw [show uL "mx" = 2028 from rfl, show uL "my" = 1005 from rfl]
        exact Nat.pow_le_pow_right (by norm_num) (by norm_num))
    (by rw [show uL "my" = 1005 from rfl, show uL "mx" = 2028 from rfl]
        exact ehTail_point.trans (by norm_num))
    (residue_fuel_le (0 + 1) uL) hA2 (887 / 1000) (rec_margin_of uL uL_inst)

/-- ★★★★ **A run of `Gidney2025FixedLanes.qppm` at the point, under independent stochastic faults.**
Every realisation `N` of the artifact with stochastic faults at rates `qs` below one and budget
`Σ q/(1 − q) ≤ Λ` recovers the logarithm with probability at least `exp(−Λ)·(0.887 − 2·10⁻⁹·32)`,
from every admitted input, under the paper's Assumption 2 for the recoverable event. -/
theorem lane_point_success_fault
    (hA2 : Assumption2On (recEv (2 ^ 1030) (2 ^ 1006) uL) uL)
    (D Bmax Rmax ab mb ma n : Nat) (hdata : uL "recTop" ≤ D)
    (hD : D ≤ ab) (hA' : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < uL "dim")
    (hadm : (dict Lanes.lProgC).map (fun R ↦ admitLB D aenvS
      (admitCallB Lanes.lGadgets D aenvS (synthOKB D aenvS) n) (synthOKB D aenvS) paramsL 0 R) =
        some true)
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenvS) lArtifact.gadgets f F' aenvS ab mb ma paramsL
      lArtifact.prog = some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (uL "dim") → Square (uL "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenvS) lArtifact.gadgets f F' aenvS (uL "dim") ab mb ma paramsL
      lArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (uL "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds gDefs (topFuel 0 uL) pctxL (uL "dim") trowL.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (uL "dim") (pool ma mb (mb + r)) ρ) :
    Real.exp (-Λ) * (887 / 1000 - 2 / 10 ^ 9 * 32) ≤
      (eventProb gDefs (topFuel 0 uL) pctxL (uL "dim") (N ρ)
        (recPred (2 ^ 1030) (2 ^ 1006))).re := by
  have h := lane_rec_success_fault 0 pctxL TR uL aenvS paramsL tbarR hu_L hrb_L ht_L hb_L
    (pointCtx_tables : TR.At pctxL) hPmA_L hPm1A_L hT_S hv_L (lane_requires_at_top_fuel 0)
    (2 ^ 1030) (2 ^ 1006) (by decide)
    (by positivity) (by positivity)
    (by rw [show uL "mx" = 2028 from rfl, show uL "my" = 1005 from rfl]
        exact Nat.pow_le_pow_right (by norm_num) (by norm_num))
    (by rw [show uL "my" = 1005 from rfl, show uL "mx" = 2028 from rfl]
        exact ehTail_point.trans (by norm_num))
    hA2 (.div (.lit 887) (.lit 1000)) (887 / 1000) (by simp only [SExpr.evalF]; norm_num)
    (rec_margin_of uL uL_inst) D Bmax Rmax ab mb ma n hdata hD hA' hR hM hadm f F' sites r hfit hsites hrec
    N qs hN hlt Λ hΛ ρ hvρ ha hcl
  rwa [show uL "gradBits" = 32 from rfl] at h

#verify_clean lane_layout_satisfiable
#verify_clean uL_inst
#verify_clean lane_requires_at_top_fuel
#verify_clean serial_requires_at_top_fuel
#verify_clean lane_rec_mass
#verify_clean lane_point_success_fault

end FormalRV.Audit.Gidney2025Fixed.LanePointSuccess
