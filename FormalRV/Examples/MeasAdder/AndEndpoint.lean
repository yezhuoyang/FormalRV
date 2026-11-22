import FormalRV.Descent.Passes.CczLeaf.AndEndpoint
import FormalRV.Descent.Passes.Ground.GroundAdmit
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpecPPM.Surface.KernelSyntax

/-!
# The measured adder under the AND form, at two bits

The pass chain's endpoint for the Toffoli form `.andOpen` (`CliffordT.ground_endpoint_ct_and`),
instantiated on the gadget library of `MeasAdder.prog` and the call `gidneyAddMeasured(n, 3·n)` at
`n = 2`: the adder on the qubits `q[0, 6)` with its two measurement records at `c[6, 8)`, the
physical record base the shipped artifact passes (`measAdd_call_carries_the_physical_record_base`).
Every hypothesis is discharged by kernel evaluation:

- the body and the gadget library compile under `.andOpen` (`body_compiles`, `lib_compiles`), and
  S-AND takes the Toffoli of `gidneyFirst` (`gidneyFirst_takes_and`);
- the source library is well formed, and no source body uses a raw shift;
- the body is admitted to call depth 5 on 8 data wires;
- the artifact's footprint is 58 ancilla sites and 174 records;
- the instantiated artifact makes no synthesis request.

The conclusion, `measAdder_and_endpoint`: the compiled artifact denotes, under `groundDenote`, a
channel that no observable on the 8 data wires distinguishes, on every input clean on the used
records, from the channel of `Ci`, where the source executes to `Cs` and `Ci` is `Cs` with the
measured reset of the target in front of the Toffolis S-AND took (`AndRef`).  The error is zero.
That `Ci` acts as `Cs` on inputs whose carries are `|0⟩` at those Toffolis is not proved here.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Examples.MeasAdder.AndEndpoint

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom

prog_env maGadgets from "FormalRV/Examples/MeasAdder/MeasAdder.prog"

/-- The parameter point. -/
def env : VarEnv := [("n", 2)]

/-- No array parameters. -/
def ae : ArrEnv := []

/-- The measured adder, its records after its `3·n` qubits. -/
def source : Circ := .call "gidneyAddMeasured" [.var "n", .mul (.lit 3) (.var "n")] MapExpr.idM

/-- The body the chain compiles under `.andOpen`. -/
def andBody : QParamPPMAST := (compileKW false .andOpen source).getD .nop

/-- The library the chain compiles under `.andOpen`. -/
def andLib : PPMGadgetEnv := (compileGadgetsRawW false .andOpen maGadgets).getD []

/-- The first template of a program's first block. -/
def firstTmpl : TmplIR → Option Tmpl
  | .leaf (t :: _) :: _ => some t
  | _ => none

/-! ## The hypotheses, by evaluation -/

theorem body_compiles : compileKW false .andOpen source = some andBody := by
  qppm_kernel_rfl

theorem lib_compiles : compileGadgetsRawW false .andOpen maGadgets = some andLib := by
  qppm_kernel_rfl

theorem gidneyFirst_takes_and :
    ((maGadgets.find? (·.name == "gidneyFirst")).bind (fun d ↦ dict d.body)).map
      (fun R ↦ firstTmpl (selectIRWith false .andOpen (merge R))) =
      some (some (.andTel (.lit 0) (.lit 1) (.lit 2))) := by
  qppm_kernel_rfl

theorem gadgets_ok : gadgetsOKB maGadgets = true := by
  qppm_kernel_rfl

theorem shift_free :
    rawShiftFree source = true ∧ maGadgets.all (fun d ↦ rawShiftFree d.body) = true := by
  decide +kernel

/-- Eight data wires, call depth 5. -/
theorem admitted :
    (dict source).map (fun R ↦ admitLB 8 ae (admitCallB maGadgets 8 ae (synthOKB 8 ae) 5)
      (synthOKB 8 ae) env 0 R) = some true := by
  qppm_kernel_rfl

/-- 58 ancilla sites from 8, 174 records from 66, the parity workspace at 240. -/
theorem fits :
    groundFit (CliffordT.ctPolicy ae) (printedLib andLib) 100 100 ae 8 66 240 env
      (printed andBody) = some (58, 174) := by
  qppm_kernel_rfl

theorem request_free :
    (inst (printedLib andLib) ae 100 env (printed andBody)).map (fun G ↦ G.all ReqFree) =
      some true := by
  qppm_kernel_rfl

/-! ## The endpoint -/

/-- **The measured adder compiled under `.andOpen` is an observable capsule, with error zero, for
an AND refinement of its source at `n = 2`.** -/
theorem measAdder_and_endpoint :
    ∃ (actual Cs Ci : BaseCom 241),
      groundDenote (CliffordT.ctPolicy ae) (printedLib andLib) 100 100 ae 241 8 66 240 env
        (printed andBody) = some actual ∧
      GAt maGadgets ae 241 env 0 source Cs ∧ AndRef Cs Ci ∧
      OCapsule 241 8 240 66 (66 + 174) actual (c_eval Ci) 0 := by
  have hlib : LibCompiledW false .andOpen maGadgets andLib :=
    libCompiledW_raw false .andOpen maGadgets andLib lib_compiles
      (fun d hd ↦ List.all_eq_true.mp shift_free.2 d hd)
  have hadm : ∀ R, dict source = some R →
      AdmitL (AdmitCall maGadgets (SynthOK 8 ae) 8 ae 5) (SynthOK 8 ae) 8 ae env 0 R := by
    intro R hR
    have h := admitted
    rw [hR, Option.map_some, Option.some.injEq] at h
    exact admit_of_b maGadgets 5 env 0 R h
  have hend := CliffordT.ground_endpoint_ct_and false maGadgets andLib ae 241 8 58 174 8 66 240 env
    source andBody (gadgetsOK_of_b gadgets_ok) hlib body_compiles shift_free.1 le_rfl le_rfl le_rfl
    (by norm_num) 5 hadm
  obtain ⟨-, hall⟩ := hend
  obtain ⟨actual, Ci, ε, Gp, hden, hinst, hε, ⟨Cs, hsrc, href⟩, hcap⟩ :=
    hall 100 100 58 174 fits le_rfl le_rfl
  have hfree := request_free
  rw [hinst, Option.map_some, Option.some.injEq, List.all_eq_true] at hfree
  rw [budget_free _ Gp hfree] at hε
  have h0 : ε = 0 := le_antisymm hε hcap.error_nonneg
  subst h0
  exact ⟨actual, Cs, Ci, hden, hsrc, href, hcap⟩

#verify_clean gidneyFirst_takes_and
#verify_clean measAdder_and_endpoint

end FormalRV.Examples.MeasAdder.AndEndpoint
