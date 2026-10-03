import FormalRV.Audit.Gidney2025.Semantic.Compilation.Admission.Adders
import FormalRV.Audit.Gidney2025.Semantic.Compilation.Admission.Leaves
import FormalRV.Audit.Gidney2025.Semantic.Compilation.Admission.Loops
import FormalRV.Audit.Gidney2025.Semantic.Compilation.Admission.Loop3
import FormalRV.Audit.Gidney2025.Semantic.Compilation.Admission.Primes
import FormalRV.Audit.Gidney2025.Semantic.Compilation.Admission.TopReqX

/-!
# Gidney2025 admission: the library and the program

`libK`: every gadget of `Gidney2025.prog` meets its contract.  `main_admitted`: the program
body is admitted against the contracts at every parameter point whose layout meets the row's
`requires` (`TopNum`, `TopNumX`, decoded from the parsed source), with the quantum width `top`
and a data width covering the record register (`recTop ≤ D`).  `main_admitCall` is the same
with the chain's call rule, at call depth `12`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace FormalRV.Audit.Gidney2025.Compilation.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Audit.Gidney2025.Compilation
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)

variable (Q D : Nat) (ae : ArrEnv) (hQD : Q ≤ D)

/-- A gadget the program never calls meets its `False` contract. -/
theorem ok_unused (g : String) (h : ∀ e o, ¬ (K Q D g).pre e o) : GadgetOK Q D ae g :=
  fun _ _ _ _ env off hp ↦ absurd hp (h env off)

include hQD in
theorem all_ok : ∀ g ∈ g25SourceGadgets.map (·.name), GadgetOK Q D ae g := by
  rw [show g25SourceGadgets.map (·.name) = ["gPrimes", "gApproxModexp", "gOnePrime", "gLoop1",
    "gLoop2Step", "gLoop2", "gUnloop2Step", "gUnloop2", "gLoop3Step", "gLoop3", "gLoop4Step",
    "gLoop4", "gUnloop3Step", "gUnloop3HalfA", "gUnloop3HalfB", "gUnloop3Round",
    "gUnloop3Rounds", "gUnloop3", "mxDescending", "mzDescending", "lookupPP",
    "maskedPhaseFlips", "ventCorrectAt", "gidneyModAddSub", "gidneyModAddBack",
    "gidneyModAddBackRec", "gidneyAddNoCarry", "gidneyAddMeasured", "gidneyForward",
    "gidneyForwardProp", "gidneyFirst", "gidneyInterior", "gidneyLast", "finalCxCascade",
    "gidneyMeasReverse", "gidneyMeasLastRev", "gidneyMeasInteriorRev", "gidneyMeasFirstRev",
    "prepMaskedP", "prepConst", "conditionalAddPNC", "addConstMeasured", "addConstNoCarry",
    "gidneyCompare", "cxCascade", "tailAfterPrimes", "scatterBand", "gGradientPrep",
    "gQftStage", "gQftMeasure", "powerProduct", "powerProductRelease", "accYSwapG"] from rfl]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨ok_primes Q D ae, ok_approx Q D ae, ok_onePrime Q D ae, ok_loop1 Q D ae hQD,
    ok_loop2Step Q D ae, ok_loop2 Q D ae, ok_unloop2Step Q D ae, ok_unloop2 Q D ae,
    ok_loop3Step Q D ae hQD, ok_loop3 Q D ae, ok_loop4Step Q D ae hQD, ok_loop4 Q D ae,
    ok_unloop3Step Q D ae hQD, ok_halfA Q D ae, ok_halfB Q D ae, ok_round Q D ae,
    ok_rounds Q D ae, ok_unloop3 Q D ae hQD, ok_mx Q D ae hQD, ok_mz Q D ae hQD,
    ok_lookupPP Q D ae hQD, ok_flips Q D ae hQD, ok_vent Q D ae hQD, ok_modAddSub Q D ae,
    ok_unused Q D ae _ (fun _ _ h ↦ h), ok_modAddBackRec Q D ae hQD, ok_addNoCarry Q D ae,
    ok_unused Q D ae _ (fun _ _ h ↦ h), ok_forward Q D ae, ok_forwardProp Q D ae,
    ok_first Q D ae hQD, ok_interior Q D ae hQD, ok_last Q D ae hQD, ok_finalCx Q D ae hQD,
    ok_unused Q D ae _ (fun _ _ h ↦ h), ok_unused Q D ae _ (fun _ _ h ↦ h),
    ok_measInteriorRev Q D ae hQD, ok_measFirstRev Q D ae hQD, ok_prepMaskedP Q D ae hQD,
    ok_prepConst Q D ae hQD, ok_condAdd Q D ae, ok_unused Q D ae _ (fun _ _ h ↦ h),
    ok_addConstNoCarry Q D ae, ok_compare Q D ae hQD, ok_cxCascade Q D ae hQD,
    ok_tail Q D ae hQD, ok_scatter Q D ae hQD, ok_gradient Q D ae hQD, ok_qftStage Q D ae hQD,
    ok_qftMeasure Q D ae hQD, ok_powerProduct Q D ae hQD, ok_powerProductRelease Q D ae hQD,
    ok_accYSwapG Q D ae⟩

include hQD in
/-- ★★★ **The Gidney2025 library meets its admission contracts**, both placements. -/
theorem libK : LibKP g25SourceGadgets (SynthOK D ae) D ae (K Q D) := by
  intro g d hd R hR env off hpre
  have hmem : d ∈ g25SourceGadgets := List.mem_of_find?_eq_some hd
  have hname : d.name = g := by simpa using List.find?_some hd
  exact all_ok Q D ae hQD g (hname ▸ List.mem_map_of_mem hmem) d hd R hR env off hpre

open FormalRV.Audit.Gidney2025 in
set_option maxHeartbeats 4000000 in
/-- ★★★ **The program body is admitted against the contracts**, at every parameter point meeting
the row's layout (`TopNum`, `TopNumX`), with quantum width `top` and data width `D ≥ recTop`. -/
theorem main_admitted (u : String → Nat) (env : VarEnv)
    (hv : ∀ s, (GExpr.var s).eval env ae = u s) (N : TopFramed.TopNum u) (X : TopNumX u)
    (hD : u "recTop" ≤ D) :
    ∀ R, dict g25SourceProgram = some R →
      AdmitL (CallKP g25SourceGadgets ae (K (u "top") D) 12) (SynthOK D ae) D ae env 0 R := by
  intro R hR
  have e : ∀ s, (Option.map (fun x => x.2) (List.find? (fun p => p.1 == s) env)).getD 0 = u s :=
    fun s ↦ by simpa [nexpr_eval] using hv s
  obtain ⟨cl2, clD, mW, W3a2, mb0, mbf, mxy, mx1, my1, g2, w1, w3, f1, P0, gb, topDim, gradExp,
    expDlog, dlogAcc, accRes, resHelp, helpAddr, addrPP, ppTop, cbv, recs, recTop, recDim,
    dlogDim, accDim⟩ := N
  obtain ⟨W3aD, resHelp3, w4, ell, addrPP3, addrPP4, ppTop3, ppTop4, resAddr4⟩ := X
  rw [cbv] at recs
  simp only [OnePrimeFramed.pW, OnePrimeFramed.l2W, OnePrimeFramed.l3W, OnePrimeFramed.l4W,
    OnePrimeFramed.u3W, HoareTailRow.tailWidth, HoareLoop1LookupContract.recordStride,
    HoareTailRow.relStride] at recs
  clear cbv
  generalize hQ : u "top" = Q at *
  simp only [g25SourceProgram] at hR
  simp [dict, fuse, MapExpr.idM, idxVar] at hR
  subst hR
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  repeat' apply And.intro
  all_goals (try callk)
  all_goals (try simp only [e])
  all_goals obl'

/-- The quantum width lies below the data width. -/
theorem top_le_D (u : String → Nat) (N : FormalRV.Audit.Gidney2025.TopFramed.TopNum u)
    (hD : u "recTop" ≤ D) : u "top" ≤ D := by
  have h1 := N.recs
  have h2 := N.recTop
  omega

open FormalRV.Audit.Gidney2025 in
/-- ★★★★ **The program body is admitted, with the chain's call rule**, at call depth `12`: what
the channel endpoint asks of the source, now proved at every parameter point meeting the row's
layout instead of checked at one. -/
theorem main_admitCall (u : String → Nat) (env : VarEnv)
    (hv : ∀ s, (GExpr.var s).eval env ae = u s) (N : TopFramed.TopNum u) (X : TopNumX u)
    (hD : u "recTop" ≤ D) :
    ∀ R, dict g25SourceProgram = some R →
      AdmitL (AdmitCall g25SourceGadgets (SynthOK D ae) D ae 12) (SynthOK D ae) D ae env 0 R :=
  fun R hR ↦ admit_of_contractsP (libK (u "top") D ae (top_le_D D u N hD)) 12 env 0 R
    (main_admitted D ae u env hv N X hD R hR)

open FormalRV.QParamSpec.QParamSpec FormalRV.Audit.Gidney2025 in
/-- ★★★★ **From the parsed `requires`**: at every context whose values `u` satisfy the
`gidney2025` row's `requires` (as the audit's decoder reads the source), with the environment
reading the same values and the data width covering `recTop`, the program body is admitted. -/
theorem main_admitCall_of_requires (FL : Nat) (c : Ctx) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (hr : SProp'.holds ResourceProof.gDefs FL c TopFramed.trow.requires) (env : VarEnv)
    (hv : ∀ s, (GExpr.var s).eval env ae = u s) (hD : u "recTop" ≤ D) :
    ∀ R, dict g25SourceProgram = some R →
      AdmitL (AdmitCall g25SourceGadgets (SynthOK D ae) D ae 12) (SynthOK D ae) D ae env 0 R :=
  main_admitCall D ae u env hv (TopFramed.top_num FL c u hu hr) (top_numX FL c u hu hr) hD

#verify_clean all_ok
#verify_clean libK
#verify_clean main_admitted
#verify_clean main_admitCall
#verify_clean main_admitCall_of_requires

end FormalRV.Audit.Gidney2025.Compilation.Admission
