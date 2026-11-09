import FormalRV.Audit.Gidney2025.Semantic.Compilation.StochasticSuccess
import FormalRV.Audit.Gidney2025.Semantic.Composition.Success.TopRecoverRow

/-!
# `Gidney2025.qppm` judged by single-shot recovery, under independent stochastic faults

The parsed row judges a run by the good-pair event, one sample of the paper's multi-sample
recovery. At Ekerå–Håstad `s = 1` a run is judged by recovery itself: the row `trowRec`
(`Composition/Success/TopRecoverRow`) has the recoverable test on the same two record words as its
`outcomes` column. This module carries that row to the compiled artifact and adds faults:

* `rec_artifact_meets`: under the paper's Assumption 2 for the recoverable event and the margin
  `RecMargin` for a bound `b`, the artifact meets `trowRec` within the Clifford+T synthesis budget
  of its instantiation (`artifact_meets_spec_ct_of`, the transport every row of `gidney2025`
  shares);
* `rec_success_fault`: every realisation of the artifact with stochastic faults at rates below one
  and budget `Σ q/(1 − q) ≤ Λ` recovers with probability at least `exp(−Λ)·(b − 2·10⁻⁹·gradBits)`
  (`fault_event_ge`). `rec_success_fault_of_mass` is the same from any proved mass of the event, so
  a sharper mass (`progMassOn_recEv_sharp`) carries over too.

Nothing here is specific to a parameter point; `Gidney2025Fixed` instantiates it.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Gidney2025.Compilation

open HoareDlogTables (Tables)
open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Descent.Passes.CliffordT (ctPolicy)
open ResourceProof (gDefs)
open ApproxFramed (aCmd)
open FormalRV.Audit.Gidney2025.TopFramed
open FormalRV.Shor.EkeraHastad.Recover (ehTail)

/-- The recoverable test reads records below the data bound. -/
theorem rec_outcomes_on_data (fuel : Nat) (c : Ctx) (u : String → Nat) (D : Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top")
    (hx : 1 ≤ u "mx") (hg : 1 ≤ u "gradBits")
    (hdata : u "top" + (u "cb" + u "mx" + (u "mx" - 1) * (u "gradBits" - 1) + u "my") ≤ D)
    (A r₀ : Nat) (b : SExpr) :
    OutcomesOnData gDefs fuel c D (trowRec A r₀ b).outcomes := by
  show c.recBase + eventWidth gDefs fuel c (recPred A r₀) ≤ D
  rw [rec_source_event_width fuel c u hu hx hg A r₀, hrb]
  exact hdata

/-- **An artifact with pins under independent stochastic faults, judged by single-shot
recovery**, for any source lowering `C` that meets the recoverable row (`hsem`) and any
instantiation with `gradBits` synthesis requests (`hcount`): every realisation `N` with
stochastic faults at rates `qs` below one and budget `Σ q/(1 − q) ≤ Λ` recovers the logarithm
with probability at least `exp(−Λ)·(b − 2·10⁻⁹·gradBits)`, from every admitted input. -/
theorem rec_success_fault_in {SG : GadgetEnv} {SP : Circ} {Ar : QppmFile}
    (hP : ArtifactPins SG SP Ar) (F : Nat) (c : Ctx) (u : String → Nat) (aenv : ArrEnv)
    (env : VarEnv) (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top")
    (hr : SProp'.holds gDefs (topFuel F u) c trow.requires)
    (C : BaseCom (u "dim")) (k : Nat)
    (hlow : ∀ G, (elabAt SG aenv (G + k) env SP).toBaseCom aenv (u "dim") env 0 = some C)
    (A r₀ : Nat) (b : SExpr) (bv : ℝ) (hbv : (SExpr.evalF gDefs (topFuel F u) c b).re = bv)
    (hsem : TracePres C → SemanticAt (trowRec A r₀ b) gDefs (topFuel F u) c (u "dim") C)
    (hcount : ∀ f Gp, inst Ar.gadgets aenv f env Ar.prog = some Gp → countAll Gp = u "gradBits")
    (D Bmax Rmax ab mb ma n : Nat) (hdata : u "recTop" ≤ D)
    (hD : D ≤ ab) (hA' : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < u "dim")
    (hadm : (dict SP).map (fun R ↦ admitLB D aenv
      (admitCallB SG D aenv (synthOKB D aenv) n) (synthOKB D aenv) env 0 R) = some true)
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) Ar.gadgets f F' aenv ab mb ma env Ar.prog = some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (u "dim") → Square (u "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenv) Ar.gadgets f F' aenv (u "dim") ab mb ma env Ar.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (u "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds gDefs (topFuel F u) c (u "dim") trow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (u "dim") (pool ma mb (mb + r)) ρ) :
    Real.exp (-Λ) * (bv - 2 / 10 ^ 9 * u "gradBits") ≤
      (eventProb gDefs (topFuel F u) c (u "dim") (N ρ) (recPred A r₀)).re := by
  obtain ⟨actual, ε, Gp, hden, hinst, hε, happ⟩ :=
    artifact_meets_row_ct_in hP (trowRec A r₀ b) gDefs (topFuel F u) c aenv env (u "dim") C k
      hlow hsem D Bmax Rmax ab mb ma n hD hA' hR hM hadm f F' sites r hfit hsites hrec
  have hcnt : countAll Gp = u "gradBits" := hcount f Gp hinst
  rw [hcnt] at hε
  have N0 := top_num _ c u hu hr
  have hd := rec_outcomes_on_data (topFuel F u) c u D hu hrb (by have := N0.mx1; omega)
    (by have := N0.g2; omega) (by have := N0.recs; have := N0.recTop; omega) A r₀ b
  have hw := happ.outcomes (by omega) hd ρ hvρ ha hcl
  obtain ⟨p, hp, hpe⟩ := hw
  simp only [CmpOp.relR, hbv] at hp
  have hs : bv - 2 / 10 ^ 9 * u "gradBits" ≤
      (eventProb gDefs (topFuel F u) c (u "dim") (c_eval actual ρ) (recPred A r₀)).re := by
    have := (abs_le.mp hpe).1
    linarith
  have hwd : c.recBase + eventWidth gDefs (topFuel F u) c (recPred A r₀) ≤ u "dim" := by
    have : c.recBase + eventWidth gDefs (topFuel F u) c (recPred A r₀) ≤ D := hd
    omega
  exact fault_event_ge hden hN hlt Λ hΛ gDefs (topFuel F u) c (recPred A r₀) hwd ρ hvρ.1 _ hs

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
  (hr : SProp'.holds gDefs (topFuel F u) c trow.requires)
include hu hrb ht hb hTab hPmA hPm1A hT hv hr

/-- **`Gidney2025.qppm` meets `gidney2025` judged by single-shot recovery**, within the
Clifford+T synthesis budget of its instantiation, under the paper's Assumption 2 for the recoverable
event and the margin of `b`. -/
theorem rec_artifact_meets (A r₀ : Nat) (h5 : 5 ≤ u "mx") (hA : 0 < A) (hr0 : 0 < r₀)
    (hr' : r₀ ≤ 2 ^ (u "mx" - u "my")) (htail : ehTail (u "my") (u "mx" - u "my") A r₀ ≤ 1)
    (hA2 : Assumption2On (recEv A r₀ u) u) (b : SExpr) (bv : ℝ)
    (hbv : (SExpr.evalF gDefs (topFuel F u) c b).re = bv) (hmargin : RecMargin A r₀ u bv)
    (D Bmax Rmax ab mb ma n : Nat)
    (hD : D ≤ ab) (hA' : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < u "dim")
    (hadm : (dict g25SourceProgram).map (fun R ↦ admitLB D aenv
      (admitCallB g25SourceGadgets D aenv (synthOKB D aenv) n) (synthOKB D aenv) env 0 R) =
        some true)
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) g25Artifact.gadgets f F' aenv ab mb ma env
      g25Artifact.prog = some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax) :
    ∃ (actual : BaseCom (u "dim")) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote (ctPolicy aenv) g25Artifact.gadgets f F' aenv (u "dim") ab mb ma env
        g25Artifact.prog = some actual ∧
      inst g25Artifact.gadgets aenv f env g25Artifact.prog = some Gp ∧
      ε ≤ 2 / 10 ^ 9 * countAll Gp ∧
      ApproxSemanticAt (trowRec A r₀ b) gDefs (topFuel F u) c (u "dim") D
        (pool ma mb (mb + r)) ε actual := by
  have hmass : bv ≤ progMassOn (wordEv (recEv A r₀ u) u) T u :=
    progMassOn_recEv_ge (topFuel F u) c T u hu hrb hTab hr A r₀ h5 hA hr0 hr' htail
      (residue_fuel_le (F + 1) u) hA2 bv hmargin
  exact artifact_meets_spec_ct_of F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr
    (.prPred (recPred A r₀) .ge b)
    (top_semantic_of_outcomes F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr _
      ((rec_top_outcomes_iff F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr A r₀ b bv
        hbv).mpr hmass))
    D Bmax Rmax ab mb ma n hD hA' hR hM hadm f F' sites r hfit hsites hrec

/-- **`Gidney2025.qppm` under independent stochastic faults, from a recoverable mass.**  Every
realisation `N` of the artifact with stochastic faults at rates `qs` below one and budget
`Σ q/(1 − q) ≤ Λ` meets the recoverable event with probability at least
`exp(−Λ)·(b − 2·10⁻⁹·gradBits)`, from every admitted input, whenever the program's mass of that
event is at least `b` (`hmass`, from `progMassOn_recEv_ge` or `progMassOn_recEv_sharp`). -/
theorem rec_success_fault_of_mass (A r₀ : Nat) (b : SExpr) (bv : ℝ)
    (hbv : (SExpr.evalF gDefs (topFuel F u) c b).re = bv)
    (hmass : bv ≤ progMassOn (wordEv (recEv A r₀ u) u) T u)
    (D Bmax Rmax ab mb ma n : Nat) (hdata : u "recTop" ≤ D)
    (hD : D ≤ ab) (hA' : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < u "dim")
    (hadm : (dict g25SourceProgram).map (fun R ↦ admitLB D aenv
      (admitCallB g25SourceGadgets D aenv (synthOKB D aenv) n) (synthOKB D aenv) env 0 R) =
        some true)
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) g25Artifact.gadgets f F' aenv ab mb ma env
      g25Artifact.prog = some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (u "dim") → Square (u "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenv) g25Artifact.gadgets f F' aenv (u "dim") ab mb ma env
      g25Artifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (u "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds gDefs (topFuel F u) c (u "dim") trow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (u "dim") (pool ma mb (mb + r)) ρ) :
    Real.exp (-Λ) * (bv - 2 / 10 ^ 9 * u "gradBits") ≤
      (eventProb gDefs (topFuel F u) c (u "dim") (N ρ) (recPred A r₀)).re :=
  rec_success_fault_in g25_pins F c u aenv env hu hrb hr _ 72
    (fun G ↦ by
      rw [← gadgets_are_the_rows, ← program_is_the_row]
      exact top_lowering F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr G)
    A r₀ b bv hbv
    (top_semantic_of_outcomes F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr _
      ((rec_top_outcomes_iff F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr A r₀ b bv
        hbv).mpr hmass))
    (fun f _ h ↦ program_requests aenv f env u hv h) D Bmax Rmax ab mb ma n hdata hD hA' hR hM
    hadm f F' sites r hfit hsites hrec N qs hN hlt Λ hΛ ρ hvρ ha hcl

/-- **`Gidney2025.qppm` under independent stochastic faults, judged by single-shot
recovery.**  Every realisation `N` of the artifact with stochastic faults at rates `qs` below one
and budget `Σ q/(1 − q) ≤ Λ` recovers the logarithm with probability at least
`exp(−Λ)·(b − 2·10⁻⁹·gradBits)`, from every admitted input, under the paper's Assumption 2 for the
recoverable event and the margin of `b`. -/
theorem rec_success_fault (A r₀ : Nat) (h5 : 5 ≤ u "mx") (hA : 0 < A) (hr0 : 0 < r₀)
    (hr' : r₀ ≤ 2 ^ (u "mx" - u "my")) (htail : ehTail (u "my") (u "mx" - u "my") A r₀ ≤ 1)
    (hA2 : Assumption2On (recEv A r₀ u) u) (b : SExpr) (bv : ℝ)
    (hbv : (SExpr.evalF gDefs (topFuel F u) c b).re = bv) (hmargin : RecMargin A r₀ u bv)
    (D Bmax Rmax ab mb ma n : Nat) (hdata : u "recTop" ≤ D)
    (hD : D ≤ ab) (hA' : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < u "dim")
    (hadm : (dict g25SourceProgram).map (fun R ↦ admitLB D aenv
      (admitCallB g25SourceGadgets D aenv (synthOKB D aenv) n) (synthOKB D aenv) env 0 R) =
        some true)
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) g25Artifact.gadgets f F' aenv ab mb ma env
      g25Artifact.prog = some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (u "dim") → Square (u "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenv) g25Artifact.gadgets f F' aenv (u "dim") ab mb ma env
      g25Artifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (u "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds gDefs (topFuel F u) c (u "dim") trow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (u "dim") (pool ma mb (mb + r)) ρ) :
    Real.exp (-Λ) * (bv - 2 / 10 ^ 9 * u "gradBits") ≤
      (eventProb gDefs (topFuel F u) c (u "dim") (N ρ) (recPred A r₀)).re := by
  have hmass : bv ≤ progMassOn (wordEv (recEv A r₀ u) u) T u :=
    progMassOn_recEv_ge (topFuel F u) c T u hu hrb hTab hr A r₀ h5 hA hr0 hr' htail
      (residue_fuel_le (F + 1) u) hA2 bv hmargin
  exact rec_success_fault_of_mass F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr A r₀ b
    bv hbv hmass D Bmax Rmax ab mb ma n hdata hD hA' hR hM hadm f F' sites r hfit hsites hrec N qs hN
    hlt Λ hΛ ρ hvρ ha hcl

end point

#verify_clean rec_success_fault_in
#verify_clean rec_artifact_meets
#verify_clean rec_success_fault_of_mass
#verify_clean rec_success_fault

end FormalRV.Audit.Gidney2025.Compilation
