import FormalRV.Audit.AliceBob.Semantic.Admission.Library
import FormalRV.Audit.AliceBob.Semantic.Success.TopClauses

/-!
# AliceBob admission: the program

The body of the program `alicebob` is admitted at every parameter point meeting the row's
`requires`, following Gidney2025's `Compilation/Admission/Top` and `TopReqX`.

* `ab_top_numX`: the loop-fit facts of Gidney2025's `TopNumX`, read off this row's `requires`.
  They are clauses 7, 8, 21, 22, 41, 42, 44, 45 and 54, which the two rows share
  (`Success/TopClauses.ab_clause`).
* `ab_main_admitted`: the program body is admitted against the contracts `ABK`, with the quantum
  width `top` and a data width covering the record register (`recTop ≤ D`), from the numeric
  layout `TopNum` (`Success/TopClauses.ab_top_num`) and `TopNumX`.
* `ab_main_admitCall`: the same with the chain's call rule, at call depth `12`
  (`admit_of_contractsP` on `Library.ab_libKP`).
* `ab_main_admitCall_of_requires`: from the parsed `requires` of `abtrow`.

The two clauses in which this row's `requires` is weaker than Gidney2025's, `W3a*w3 ≤ cl + 1`
(clause 6) and `ell ≤ W4*w4` (clause 9), are not read: admission is a statement about the layout
of wires and records, and no contract mentions either bound.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace FormalRV.Audit.AliceBob.Semantic.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Audit.Gidney2025.Compilation.Admission
open FormalRV.Audit.AliceBob.Semantic (abGadgets)
open FormalRV.Audit.AliceBob.Semantic.Top (abProgC abtrow)
open FormalRV.Audit.AliceBob.Semantic.Success (ab_top_num ab_clause)
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)

section requires

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs)

set_option maxHeartbeats 8000000 in
/-- **The loop-fit facts, from the `requires` of `alicebob`**: each is a clause this row shares
with Gidney2025's. -/
theorem ab_top_numX (FL : Nat) (c : Ctx) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (hr : SProp'.holds gDefs FL c abtrow.requires) : TopNumX u := by
  have VC (s : String) := valN_var gDefs FL c s (u s) (hu s)
  have L (n : Nat) := evalF_lit_any gDefs FL c n
  exact
  { W3aD := le_of_holds _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (VC "W3a") (VC "w3")) (VC "D")
      (ab_clause FL c hr 7)
    resHelp3 := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "resBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (L 3) (evalF_mul_nat _ _ _ _ _ _ _ (VC "W3b") (VC "w3"))))
      (VC "helpBase") (ab_clause FL c hr 8)
    w4 := le_of_holds _ _ _ _ _ _ _ (L 2) (VC "w4") (ab_clause FL c hr 21)
    ell := le_of_holds _ _ _ _ _ _ _ (L 2) (VC "ell") (ab_clause FL c hr 22)
    addrPP3 := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "addrBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (L 2) (VC "w3"))) (VC "ppBase") (ab_clause FL c hr 41)
    addrPP4 := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "addrBase") (VC "w4"))
      (VC "ppBase") (ab_clause FL c hr 42)
    ppTop3 := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "ppBase")
      (valN_pow _ _ _ _ _ _ _ (L 2) (evalF_mul_nat _ _ _ _ _ _ _ (L 2) (VC "w3")))) (VC "top")
      (ab_clause FL c hr 44)
    ppTop4 := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "ppBase")
      (valN_pow _ _ _ _ _ _ _ (L 2) (VC "w4"))) (VC "top") (ab_clause FL c hr 45)
    resAddr4 := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "resBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (L 3) (evalF_mul_nat _ _ _ _ _ _ _ (VC "W4") (VC "w4"))))
      (VC "addrBase") (ab_clause FL c hr 54) }

end requires

variable (D : Nat) (ae : ArrEnv)

open FormalRV.Audit.Gidney2025 in
set_option maxHeartbeats 4000000 in
/-- **The program body is admitted against the contracts**, at every parameter point meeting
the row's layout (`TopNum`, `TopNumX`), with quantum width `top` and data width `D ≥ recTop`. -/
theorem ab_main_admitted (u : String → Nat) (env : VarEnv)
    (hv : ∀ s, (GExpr.var s).eval env ae = u s) (N : TopFramed.TopNum u) (X : TopNumX u)
    (hD : u "recTop" ≤ D) :
    ∀ R, dict abProgC = some R →
      AdmitL (CallKP abGadgets ae (ABK (u "top") D) 12) (SynthOK D ae) D ae env 0 R := by
  intro R hR
  have e : ∀ s, (Option.map (fun x => x.2) (List.find? (fun p => p.1 == s) env)).getD 0 = u s :=
    fun s ↦ by simpa [nexpr_eval] using! hv s
  obtain ⟨cl2, clD, mW, W3a2, mb0, mbf, mxy, mx1, my1, g2, w1, w3, f1, P0, gb, gD, topDim,
    expDlog, dlogAcc, accRes, resHelp, helpAddr, addrPP, ppTop, cbv, recs, recTop, recDim,
    dlogDim, accDim⟩ := N
  obtain ⟨W3aD, resHelp3, w4, ell, addrPP3, addrPP4, ppTop3, ppTop4, resAddr4⟩ := X
  rw [cbv] at recs
  simp only [OnePrimeFramed.pW, OnePrimeFramed.l2W, HoareLoop3Coherent.spanN,
    HoareUnloop3RecordSource.fourthWidth, OnePrimeFramed.u3W, HoareTailRow.tailWidth,
    HoareLoop1LookupContract.recordStride, HoareTailRow.relStride] at recs
  clear cbv
  generalize hQ : u "top" = Q at *
  simp only [abProgC] at hR
  simp [dict, fuse, MapExpr.idM, idxVar] at hR
  subst hR
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  repeat' apply And.intro
  all_goals (try ab_call)
  all_goals (try simp only [e])
  all_goals obl'

open FormalRV.Audit.Gidney2025 in
/-- **The program body is admitted, with the chain's call rule**, at call depth `12`: what
the source's execution and its trace preservation ask, at every parameter point meeting the row's
layout. -/
theorem ab_main_admitCall (u : String → Nat) (env : VarEnv)
    (hv : ∀ s, (GExpr.var s).eval env ae = u s) (N : TopFramed.TopNum u) (X : TopNumX u)
    (hD : u "recTop" ≤ D) :
    ∀ R, dict abProgC = some R →
      AdmitL (AdmitCall abGadgets (SynthOK D ae) D ae 12) (SynthOK D ae) D ae env 0 R :=
  fun R hR ↦ admit_of_contractsP (ab_libKP (u "top") D ae (top_le_D D u N hD)) 12 env 0 R
    (ab_main_admitted D ae u env hv N X hD R hR)

open FormalRV.QParamSpec.QParamSpec FormalRV.Audit.Gidney2025 in
/-- **From the parsed `requires`**: at every context whose values `u` satisfy the `alicebob`
row's `requires`, with the environment reading the same values and the data width covering
`recTop`, the program body is admitted. -/
theorem ab_main_admitCall_of_requires (FL : Nat) (c : Ctx) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (hr : SProp'.holds ResourceProof.gDefs FL c abtrow.requires) (env : VarEnv)
    (hv : ∀ s, (GExpr.var s).eval env ae = u s) (hD : u "recTop" ≤ D) :
    ∀ R, dict abProgC = some R →
      AdmitL (AdmitCall abGadgets (SynthOK D ae) D ae 12) (SynthOK D ae) D ae env 0 R :=
  ab_main_admitCall D ae u env hv (ab_top_num FL c u hu hr) (ab_top_numX FL c u hu hr) hD

#verify_clean ab_top_numX
#verify_clean ab_main_admitted
#verify_clean ab_main_admitCall
#verify_clean ab_main_admitCall_of_requires

end FormalRV.Audit.AliceBob.Semantic.Admission
