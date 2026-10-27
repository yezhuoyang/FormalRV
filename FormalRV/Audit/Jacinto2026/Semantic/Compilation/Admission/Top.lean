import FormalRV.Audit.Jacinto2026.Semantic.Compilation.Admission.Coset
import FormalRV.Audit.Jacinto2026.Semantic.Compilation.Admission.Arithmetic
import FormalRV.Audit.Jacinto2026.Semantic.Compilation.Admission.Lookup
import FormalRV.Audit.Jacinto2026.Semantic.Compilation.Admission.Driver
import FormalRV.Audit.Jacinto2026.Semantic.Composition.Requires
import FormalRV.Audit.Jacinto2026.Semantic.Composition.Lower

/-!
# Jacinto2026 admission: the library and the program

`libKP`: every gadget of the inlined source meets its contract — the 18 called gadgets by their
proofs, the measured adder's 10 members (inlined into `jcAdder`, called by no one) by `False`.
`main_admitted`: the program body, one call of the driver with its records after the quantum
register, is admitted at every parameter point meeting the row's `requires` (`JcReq`), with the
quantum width `tBase + bits` and a data width covering the record register.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Jacinto2026.Compilation.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Audit.Jacinto2026.Compilation
open FormalRV.Audit.Jacinto2026.Driver (JcReq program_is_call)

variable (Q D : Nat) (ae : ArrEnv)

/-- The inlined source's gadget names, in order. -/
theorem inlined_names : jcInlinedLit.map (·.name) =
    ["hadamards", "gidneyForward", "gidneyForwardProp", "gidneyFirst", "gidneyInterior",
      "gidneyLast", "finalCxCascade", "gidneyMeasReverse", "gidneyMeasLastRev",
      "gidneyMeasInteriorRev", "gidneyMeasFirstRev", "jcRecycled", "jcMultiplication",
      "jcMultiplyAdd", "jcMultiplyAddFull", "jcLookupAdd", "jcLookup", "jcQROM", "jcAdder",
      "jcCarryTail", "jcUnlookup", "jcMeasureX", "jcUnaryInit", "jcUnaryDeinit", "jcCosetInit",
      "jcScCtrlAddConst", "jcScUncompute", "jcScComparePhase"] := by
  qppm_kernel_rfl

set_option maxHeartbeats 1000000 in
/-- ★★★ **The inlined library meets its admission contracts.** -/
theorem libKP (hQD : Q ≤ D) : LibKP jcInlinedLit (SynthOK D ae) D ae (K Q D) := by
  refine libKP_of_names (fun g hg ↦ ?_)
  rw [inlined_names] at hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_hadamards Q D ae hQD
  all_goals first
    | exact ok_recycled Q D ae hQD
    | exact ok_multiplication Q D ae
    | exact ok_multiplyAdd Q D ae
    | exact ok_multiplyAddFull Q D ae
    | exact ok_lookupAdd Q D ae
    | exact ok_lookup Q D ae hQD
    | exact ok_qrom Q D ae hQD
    | exact ok_adder Q D ae
    | exact ok_carryTail Q D ae
    | exact ok_unlookup Q D ae hQD
    | exact ok_measureX Q D ae
    | exact ok_unaryInit Q D ae hQD
    | exact ok_unaryDeinit Q D ae hQD
    | exact ok_cosetInit Q D ae
    | exact ok_scCtrlAddConst Q D ae
    | exact ok_scUncompute Q D ae
    | exact ok_scComparePhase Q D ae
    | exact gadgetKP_unused _ (by simp [K])

/-- ★★★ **The program body is admitted against the contracts**, at every parameter point meeting
the row's `requires`, with the quantum width `tBase + bits` and a data width covering the
records. -/
theorem main_admitted (v : String → Nat) (T : Nat → Nat) (env : VarEnv)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env ae = v name)
    (Rq : JcReq v T) (hQ : Q = v "tBase" + v "bits")
    (hD : v "tBase" + v "bits" + v "recSlots" ≤ D) :
    ∀ C, dict jcInlinedProgram = some C →
      AdmitL (CallKP jcInlinedLit ae (K Q D) (v "wExp" + v "wMul" + 6)) (SynthOK D ae) D ae
        env 0 C := by
  intro C hC
  rw [inlined_program, program_is_call] at hC
  simp [dict] at hC
  subst hC
  have e : ∀ s, s ≠ "dim" →
      (Option.map (fun x => x.2) (List.find? (fun p => p.1 == s) env)).getD 0 = v s :=
    fun s hs ↦ by simpa [nexpr_eval] using hargs s hs
  simp [AdmitL, AdmitI]
  refine callKP_id (K := K Q D) _ (params_of_find rfl) ⟨_, rfl⟩ (by decide) rfl rfl ?_ ?_
  · simp (disch := decide) only [K, val, rk, FormalRV.Symbolic.ScalarEnv.get_varEnv, nexpr_eval,
      List.map, List.zip, List.zipWith, List.cons_append, List.nil_append, List.find?]
    simp [preDriver, Lay, e "expWire" (by decide), e "wExp" (by decide), e "wMul" (by decide),
      e "aBase" (by decide), e "bBase" (by decide), e "cBase" (by decide), e "tBase" (by decide),
      e "jL" (by decide), e "bits" (by decide), e "numWinMul" (by decide),
      e "numFullMul" (by decide), e "stepRec" (by decide), e "cm" (by decide),
      e "initRec" (by decide), e "windowRecords" (by decide), e "readBase" (by decide),
      e "numFullExp" (by decide), e "nA" (by decide), e "ehL" (by decide)]
    have wr := Rq.wr
    rw [Nat.mul_assoc] at wr
    have rb := Rq.rb
    rw [← Rq.nFE] at rb
    have nM := Rq.nM
    have nW := Rq.nWc
    have nF := Rq.nFM
    have st := Rq.stepRec
    have iR := Rq.initRec
    have cm0 := Rq.cm0
    have jL := Rq.jL
    have xa := Rq.xa
    have ab := Rq.ab
    have bc := Rq.bc
    have tc := Rq.tc
    have recS := Rq.recS
    have nFE := Rq.nFE
    have nA := Rq.nA
    simp only [Rq.wExp, Rq.wMul, Rq.ehL, Rq.ehM, Rq.bits] at *
    norm_num at st ⊢
    omega
  · simp (disch := decide) only [K, val, rk, FormalRV.Symbolic.ScalarEnv.get_varEnv, nexpr_eval,
      List.map, List.zip, List.zipWith, List.cons_append, List.nil_append, List.find?]
    simp [e "wExp" (by decide), e "wMul" (by decide)]

#verify_clean libKP
#verify_clean main_admitted

end FormalRV.Audit.Jacinto2026.Compilation.Admission
