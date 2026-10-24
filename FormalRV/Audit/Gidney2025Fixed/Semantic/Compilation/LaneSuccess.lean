import FormalRV.Audit.Gidney2025Fixed.Semantic.Compilation.LaneArtifact
import FormalRV.Audit.Gidney2025.Semantic.Compilation.RecoverSuccess

/-!
# `Gidney2025FixedLanes.qppm` under independent stochastic faults, judged by single-shot recovery

Gidney2025's success chain (`RecoverSuccess.rec_success_fault_in`) at the lane artifact: its pins
(`LaneArtifact.lane_pins`), the source's lowering (`Lanes.top_lowerL`), the source meeting the
recoverable row (`Lanes.top_semanticL`, `Lanes.rec_top_outcomes_iffL`) and the artifact's
`gradBits` synthesis requests (`lane_requests`). The hypotheses are the lane program's own parsed
`requires` (`Lanes.trowL`), the paper's Assumption 2 for the recoverable event and the margin of
`b`, the admission and footprint checks (computations), and the realisation's fault budget.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Gidney2025Fixed.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Descent.Passes.CliffordT (ctPolicy)
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.HoareDlogTables (Tables)
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.TopFramed
open FormalRV.Audit.Gidney2025.Compilation (rec_success_fault_in)
open FormalRV.Audit.Gidney2025Fixed.Lanes (lGadgets lProgC trowL)
open FormalRV.Shor.EkeraHastad.Recover (ehTail)

section point
variable (F : Nat) (c : Ctx) (T : Tables) (u : String → Nat) (aenv : ArrEnv) (env : VarEnv)
  (tb : Nat → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top")
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hTab : T.At c)
  (hPmA : ∀ n, c.lookupArr "Pmod" n = (arrAt aenv "Pmod" n : ℂ))
  (hPm1A : ∀ n, c.lookupArr "Pm1" n = (arrAt aenv "Pm1" n : ℂ))
  (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
  (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
  (hr : SProp'.holds gDefs (topFuel F u) c trowL.requires)
include hu hrb ht hb hTab hPmA hPm1A hT hv hr

/-- ★★★★★★★ **`Gidney2025FixedLanes.qppm` under independent stochastic faults, judged by
single-shot recovery.** Every realisation `N` of the lane artifact with stochastic faults at rates
`qs` below one and budget `Σ q/(1 − q) ≤ Λ` recovers the logarithm with probability at least
`exp(−Λ)·(b − 2·10⁻⁹·gradBits)`, from every admitted input, under the lane program's `requires`,
the paper's Assumption 2 for the recoverable event and the margin of `b`. -/
theorem lane_rec_success_fault (A r₀ : Nat) (h5 : 5 ≤ u "mx") (hA : 0 < A) (hr0 : 0 < r₀)
    (hr' : r₀ ≤ 2 ^ (u "mx" - u "my")) (htail : ehTail (u "my") (u "mx" - u "my") A r₀ ≤ 1)
    (hA2 : Assumption2On (recEv A r₀ u) u) (b : SExpr) (bv : ℝ)
    (hbv : (SExpr.evalF gDefs (topFuel F u) c b).re = bv) (hmargin : RecMargin A r₀ u bv)
    (D Bmax Rmax ab mb ma n : Nat) (hdata : u "recTop" ≤ D)
    (hD : D ≤ ab) (hA' : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < u "dim")
    (hadm : (dict lProgC).map (fun R ↦ admitLB D aenv
      (admitCallB lGadgets D aenv (synthOKB D aenv) n) (synthOKB D aenv) env 0 R) = some true)
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) lArtifact.gadgets f F' aenv ab mb ma env lArtifact.prog =
      some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (u "dim") → Square (u "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenv) lArtifact.gadgets f F' aenv (u "dim") ab mb ma env
      lArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (u "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds gDefs (topFuel F u) c (u "dim") trowL.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (u "dim") (pool ma mb (mb + r)) ρ) :
    Real.exp (-Λ) * (bv - 2 / 10 ^ 9 * u "gradBits") ≤
      (eventProb gDefs (topFuel F u) c (u "dim") (N ρ) (recPred A r₀)).re := by
  have hs := Lanes.top_req_ofL (topFuel F u) (by have := topFuel_three F u; omega) c u hu hr
  have hmass : bv ≤ progMassOn (wordEv (recEv A r₀ u) u) T u :=
    progMassOn_recEv_ge (topFuel F u) c T u hu hrb hTab hs A r₀ h5 hA hr0 hr' htail
      (residue_fuel_le (F + 1) u) hA2 bv hmargin
  exact rec_success_fault_in lane_pins F c u aenv env hu hrb hs _ 73
    (fun G ↦ Lanes.top_lowerL F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr G)
    A r₀ b bv hbv
    (Lanes.top_semanticL F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr _
      ((Lanes.rec_top_outcomes_iffL F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr A r₀
        b bv hbv).mpr hmass))
    (fun f _ h ↦ lane_requests aenv f env u hv h) D Bmax Rmax ab mb ma n hdata hD hA' hR hM
    hadm f F' sites r hfit hsites hrec N qs hN hlt Λ hΛ ρ hvρ
    (by rw [← Lanes.trowL_assumes]; exact ha) hcl

end point

#verify_clean lane_rec_success_fault

end FormalRV.Audit.Gidney2025Fixed.Compilation
