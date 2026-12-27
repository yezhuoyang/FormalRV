import FormalRV.Audit.IonQ.Semantic.Compilation.Admission.Affine
import FormalRV.Audit.IonQ.Semantic.Compilation.Admission.TopReq

/-!
# IonQ admission: the library and the program

`libK`: every gadget of the inlined source meets its contract (`Contracts.K`); the twenty-one
gadgets no call reaches (the measured adder's cells and the arithmetic written at fixed
registers, inlined into their callers) have the contract `False`.

`main_admitted`: the program body is admitted against the contracts at every parameter point
whose values meet the clauses of the row's `requires` (`TopReq.IqAdm`), with the quantum width
`iqQ` and a data width covering the records (`iqR0 + iqNE ≤ D`).  `main_admitCall` is the same
with the chain's call rule, at call depth `w0 + wWin + 21` (the lookups call themselves once a
bit of the address).  `main_admitCall_of_requires` reads the clauses off the parsed `requires`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace FormalRV.Audit.IonQ.Compilation.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)
open FormalRV.Audit.IonQ.Compilation
open FormalRV.Audit.IonQ.Driver (iqQ iqR0 iqNE iqRb)

variable (Q D : Nat) (ae : ArrEnv) (hQD : Q ≤ D)

include hQD in
theorem all_ok : ∀ g ∈ iqInlinedLit.map (·.name), GadgetOK Q D ae g := by
  rw [show iqInlinedLit.map (·.name) =
    ["gidneyAddNoCarry", "gidneyForward", "gidneyForwardProp", "gidneyFirst", "gidneyInterior",
      "gidneyLast", "finalCxCascade", "gidneyMeasInteriorRev", "gidneyMeasFirstRev",
      "iqXorConst", "iqCxConst", "iqAddCarry", "iqAndRelease", "iqCmpReverse", "iqMbuLT",
      "iqModAdd", "iqModCompl", "iqModSub", "iqTopEqLow", "iqAndLadder", "iqAndLadderRelease",
      "iqModNeg", "iqSquareStep", "iqSquareUnstep", "iqSquare", "iqSquareInv", "iqComplC",
      "iqLocalAdd", "iqWrapAdd", "iqModAddAt", "iqModComplAt", "iqModSubAt", "iqTopEqLowAt",
      "iqAndLadderAt", "iqAndLadderReleaseAt", "iqModNegAt", "iqLocalSub", "iqWrapSub",
      "iqAddBDigit", "iqAddBPlus", "iqAddBMinus", "iqAddCDigit", "iqHsDigit", "iqGDigit",
      "iqHsCompute", "iqHsUncompute", "iqGCompute", "iqGUncompute", "iqAddCMinus", "iqSqLow",
      "iqSqHigh", "iqSqCross", "iqSquareSub", "iqCswap", "iqCmpAnd", "iqCompress6",
      "iqDecompress6", "iqGcdStep", "iqGcdUnstep", "iqGcdStore", "iqGcdFetch", "iqGcdGroup",
      "iqGcdUngroup", "iqGcdRecord", "iqGcdUnrecord", "iqHalveMod", "iqDoubleMod", "iqZeroPSwap",
      "iqGcdDivAdd", "iqGcdDivStep", "iqGcdMulStep", "iqGcdDiv", "iqGcdMul", "iqQrom2",
      "iqQrom1", "iqXClear", "iqPfStep", "iqPfFinish", "iqAddMask", "iqAffineAdd"]
      from inlined_names]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨gadgetKP_unused _ (fun _ _ h ↦ h), gadgetKP_unused _ (fun _ _ h ↦ h),
    gadgetKP_unused _ (fun _ _ h ↦ h), gadgetKP_unused _ (fun _ _ h ↦ h),
    gadgetKP_unused _ (fun _ _ h ↦ h), gadgetKP_unused _ (fun _ _ h ↦ h),
    gadgetKP_unused _ (fun _ _ h ↦ h), gadgetKP_unused _ (fun _ _ h ↦ h),
    gadgetKP_unused _ (fun _ _ h ↦ h), ok_xorConst Q D ae hQD, ok_cxConst Q D ae hQD,
    gadgetKP_unused _ (fun _ _ h ↦ h), gadgetKP_unused _ (fun _ _ h ↦ h),
    gadgetKP_unused _ (fun _ _ h ↦ h), gadgetKP_unused _ (fun _ _ h ↦ h),
    gadgetKP_unused _ (fun _ _ h ↦ h), gadgetKP_unused _ (fun _ _ h ↦ h),
    gadgetKP_unused _ (fun _ _ h ↦ h), gadgetKP_unused _ (fun _ _ h ↦ h),
    gadgetKP_unused _ (fun _ _ h ↦ h), gadgetKP_unused _ (fun _ _ h ↦ h),
    gadgetKP_unused _ (fun _ _ h ↦ h), ok_squareStep Q D ae hQD, ok_squareUnstep Q D ae hQD,
    ok_square Q D ae hQD, ok_squareInv Q D ae hQD, ok_complC Q D ae hQD, ok_localAdd Q D ae hQD,
    ok_wrapAdd Q D ae hQD, ok_modAddAt Q D ae hQD, ok_modComplAt Q D ae hQD, ok_modSubAt Q D ae hQD,
    ok_topEqLowAt Q D ae hQD, ok_andLadderAt Q D ae hQD, ok_andLadderReleaseAt Q D ae hQD,
    ok_modNegAt Q D ae hQD, ok_localSub Q D ae hQD, ok_wrapSub Q D ae hQD, ok_addBDigit Q D ae hQD,
    ok_addBPlus Q D ae hQD, ok_addBMinus Q D ae hQD, ok_addCDigit Q D ae hQD, ok_hsDigit Q D ae hQD,
    ok_gDigit Q D ae hQD, ok_hsCompute Q D ae hQD, ok_hsUncompute Q D ae hQD,
    ok_gCompute Q D ae hQD, ok_gUncompute Q D ae hQD, ok_addCMinus Q D ae hQD, ok_sqLow Q D ae hQD,
    ok_sqHigh Q D ae hQD, ok_sqCross Q D ae hQD, ok_squareSub Q D ae hQD, ok_cswap Q D ae hQD,
    gadgetKP_unused _ (fun _ _ h ↦ h), ok_compress6 Q D ae hQD, ok_decompress6 Q D ae hQD,
    ok_gcdStep Q D ae hQD, ok_gcdUnstep Q D ae hQD, ok_gcdStore Q D ae hQD, ok_gcdFetch Q D ae hQD,
    ok_gcdGroup Q D ae hQD, ok_gcdUngroup Q D ae hQD, ok_gcdRecord Q D ae hQD,
    ok_gcdUnrecord Q D ae hQD, ok_halveMod Q D ae hQD, ok_doubleMod Q D ae hQD,
    ok_zeroPSwap Q D ae hQD, ok_gcdDivAdd Q D ae hQD, ok_gcdDivStep Q D ae hQD,
    ok_gcdMulStep Q D ae hQD, ok_gcdDiv Q D ae hQD, ok_gcdMul Q D ae hQD, ok_qrom2 Q D ae hQD,
    ok_qrom1 Q D ae hQD, ok_xClear Q D ae, ok_pfStep Q D ae hQD, ok_pfFinish Q D ae hQD,
    ok_addMask Q D ae hQD, ok_affineAdd Q D ae hQD⟩

include hQD in
/-- **The inlined IonQ library meets its admission contracts.** -/
theorem libK : LibKP iqInlinedLit (SynthOK D ae) D ae (K Q D) :=
  libKP_of_names (all_ok Q D ae hQD)

open FormalRV.Audit.IonQ.Semantic.Bindings (iqProgram) in
set_option maxHeartbeats 16000000 in
/-- **The program body is admitted against the contracts**, at every parameter point whose values
meet the clauses of the row's `requires`, with quantum width `iqQ` and data width
`D ≥ iqR0 + iqNE`. -/
theorem main_admitted (u : String → Nat) (env : VarEnv)
    (hu : ∀ s, (GExpr.var s).eval env ae = u s) (A : IqAdm u) (hD : iqR0 u + iqNE u ≤ D) :
    ∀ R, dict iqInlinedProgram = some R →
      AdmitL (CallKP iqInlinedLit ae (K (iqQ u) D) (u "w0" + u "wWin" + 21)) (SynthOK D ae) D ae
        env 0 R := by
  intro R hR
  rw [inlined_program] at hR
  simp only [iqProgram] at hR
  simp [dict, fuse, MapExpr.idM, idxVar] at hR
  subst hR
  have hu : ∀ s, (Option.map (fun x => x.2) (List.find? (fun p => p.1 == s) env)).getD 0 = u s :=
    fun s ↦ by simpa [nexpr_eval] using! hu s
  obtain ⟨nb4, even, kap1, kapHalf, del1, delHalf, tau3, tauFit, d1, d2, d3, d4, dFit, hw2, gw,
    gwFit, gG2, tr1, trFit, mKap, mRho, mGw, mG, shrink, tape, w2, ww, hb1, hb2, bSq, bAff⟩ := A
  -- the four budgets, in the forms the point addition's contract states them
  have hb3 := sq_budget _ _ _ _ _ _ _ even bSq
  have hb4 := aff_budget _ _ _ _ _ _ _ _ _ bAff
  simp only [lenSqLow, lenSqHigh, lenSqCross, lenAffine] at hb3 hb4
  clear bSq bAff
  have hp := Nat.one_le_two_pow (n := u "wWin")
  have hp0 := Nat.one_le_two_pow (n := u "w0")
  have hR : Rcd (3 * u "nb" + 10 + 2 * u "gM" + 2 * u "w0" +
      (2 ^ u "w0" - 1 + u "nWin" * u "bAff") + (u "w0" + u "nWin" * u "wWin") ≤ D) := ⟨hD⟩
  obtain ⟨Q, hL⟩ : ∃ Q, Q = 3 * u "nb" + 10 + 2 * u "gM" + 2 * u "w0" := ⟨_, rfl⟩
  have hQD : Q ≤ D := by
    have := hR.out
    omega
  rw [show iqQ u = Q from hL.symm]
  clear hD
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  try simp only [hu]
  repeat' (first
    | (refine Or.inl ⟨?_, by decide⟩)
    | apply And.intro
    | intro)
  all_goals (try (callk <;> (try simp only [hu]) <;> (repeat' (first | apply And.intro | intro))))
  -- each goal with the hypotheses it needs: a budget by its own clause alone, the sizes, a wire
  -- below `Q`, a record below `D` by the data width, the layout, the first lookup's last record,
  -- a readout rotation by synthesis; then the windows' offsets
  all_goals (first
    | (show _ ≤ u "bRec"; clear * - hb1; omega)
    | (show _ ≤ u "bRpl"; clear * - hb2; omega)
    | (show _ ≤ u "bSq"; clear * - hb3; omega)
    | (show _ ≤ u "bAff"; clear * - hb4; omega)
    | (clear hL hb1 hb2 hb3 hb4; omega)
    | (clear hb1 hb2 hb3 hb4; refine Nat.lt_of_lt_of_le ?_ hQD; omega)
    | (clear hb1 hb2 hb3 hb4; refine Nat.le_trans ?_ hR.out; omega)
    | (clear hb1 hb2 hb3 hb4; refine Nat.lt_of_lt_of_le ?_ hR.out; omega)
    | (clear hb1 hb2 hb3 hb4; omega)
    | (clear hb1 hb2 hb3 hb4
       refine Nat.le_trans ?_ (Nat.add_le_add_right hR.out 1)
       omega)
    | (clear hb1 hb2 hb3 hb4
       refine Or.inr (synthOK_of_b ?_)
       simp only [synthOKB, Bool.and_eq_true]
       refine ⟨?_, by decide⟩
       simp [check, nexpr_eval, hu]
       refine Nat.lt_of_lt_of_le ?_ hQD
       omega)
    | (clear hb1 hb2 hb3 hb4
       have F1 := mul_succ_le _ (u "nWin") (u "bAff") ‹_ < u "nWin"›
       have F2 := mul_succ_le _ (u "nWin") (u "wWin") ‹_ < u "nWin"›
       first
         | (refine Nat.le_trans ?_ hR.out; omega)
         | (refine Nat.lt_of_lt_of_le ?_ hR.out; omega)
         | omega))

/-- The quantum width lies below the data width. -/
theorem iqQ_le_D (u : String → Nat) (hD : iqR0 u + iqNE u ≤ D) : iqQ u ≤ D := by
  have h : iqQ u + iqRb u + iqNE u ≤ D := hD
  omega

/-- **The program body is admitted, with the chain's call rule**, at call depth
`w0 + wWin + 21`: what the channel endpoint asks of the inlined source, at every parameter point
whose values meet the clauses of the row's `requires`. -/
theorem main_admitCall (v : String → Nat) (env : VarEnv)
    (hv : ∀ s, s ≠ "dim" → (GExpr.var s).eval env ae = v s) (A : IqAdm v)
    (hD : iqR0 v + iqNE v ≤ D) :
    ∀ R, dict iqInlinedProgram = some R →
      AdmitL (AdmitCall iqInlinedGadgets (SynthOK D ae) D ae (v "w0" + v "wWin" + 21))
        (SynthOK D ae) D ae env 0 R := by
  intro R hR
  rw [inlined_lit]
  have hu : ∀ s, (GExpr.var s).eval env ae =
      (fun s ↦ if s = "dim" then (GExpr.var "dim").eval env ae else v s) s := by
    intro s
    by_cases hs : s = "dim"
    · subst hs
      simp
    · simp only [hs, ite_false]
      exact hv s hs
  have A' : IqAdm (fun s ↦ if s = "dim" then (GExpr.var "dim").eval env ae else v s) :=
    ⟨A.nb4, A.even, A.kap1, A.kapHalf, A.del1, A.delHalf, A.tau3, A.tauFit, A.d1, A.d2, A.d3, A.d4,
      A.dFit, A.hw2, A.gw, A.gwFit, A.gG2, A.tr1, A.trFit, A.mKap, A.mRho, A.mGw, A.mG, A.shrink,
      A.tape, A.w2, A.ww, A.bRec, A.bRpl, A.bSq, A.bAff, A.cc1, A.cck⟩
  exact admit_of_contractsP (libK (iqQ v) D ae (iqQ_le_D D v hD)) _ env 0 R
    (main_admitted D ae _ env hu A' hD R hR)

open FormalRV.QParamSpec.QParamSpec FormalRV.Audit.IonQ.Semantic.Bindings in
/-- **From the parsed `requires`**: at every context whose values `v` satisfy the `ionq` row's
`requires`, with the environment reading the same values and the data width covering the
records, the program body is admitted. -/
theorem main_admitCall_of_requires (F : Nat) (c : Ctx) (v : String → Nat)
    (hc : ∀ s, c.lookupVar s = (v s : ℂ))
    (hreq : SProp'.holds iqDefs F c iqTop.requires) (env : VarEnv)
    (hv : ∀ s, s ≠ "dim" → (GExpr.var s).eval env ae = v s) (hD : iqR0 v + iqNE v ≤ D) :
    ∀ R, dict iqInlinedProgram = some R →
      AdmitL (AdmitCall iqInlinedGadgets (SynthOK D ae) D ae (v "w0" + v "wWin" + 21))
        (SynthOK D ae) D ae env 0 R :=
  main_admitCall D ae v env hv (iq_adm_of_requires F c v hc hreq) hD

#verify_clean all_ok
#verify_clean libK
#verify_clean main_admitted
#verify_clean main_admitCall
#verify_clean main_admitCall_of_requires

end FormalRV.Audit.IonQ.Compilation.Admission
