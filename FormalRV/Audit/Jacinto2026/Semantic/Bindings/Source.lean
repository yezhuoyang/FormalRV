import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings.Bindings
import FormalRV.Examples.MeasAdder.Proof
import FormalRV.QParamSpec.GenvCongr

/-!
# Parsed source of the Jacinto, Gouzien and Sangouard 2026 logical program

`Jacinto2026.prog` is the windowed modular exponentiation of Gouzien and Sangouard 2021
(arXiv:2103.06159, Apps. A–D), which Jacinto, Gouzien and Sangouard (arXiv:2504.08891v2, App. K)
cost on networked surface-code processors. It reuses two existing implementations unchanged, by
member file: the measured Gidney adder of `FormalRV/Examples/MeasAdder` (placed on separate
addend, target and carry registers) and GE2021's `hadamards`. These declarations bind the parsed
file and show that each reused closure is the existing parse, so the existing theorems about it
apply. The new gadgets (`jc*`) are outside both closures.

This binds the logical program only. The paper's distributed execution (Bell-pair seams, per-link
rates) has no FormalRV representation and is not certified here.
No `sorry`, no `axiom`, no `native_decide`.
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Jacinto2026.Semantic

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open CxGenvCongr

prog_env jcGadgets from "FormalRV/Audit/Jacinto2026/Jacinto2026.prog"
prog_def jcProgram from "FormalRV/Audit/Jacinto2026/Jacinto2026.prog"
qparmspec_defs jcDefs from "FormalRV/Audit/Jacinto2026/Jacinto2026.prog"
qparmspec_def jcTop from "FormalRV/Audit/Jacinto2026/Jacinto2026.prog" for "jacinto2026"

/-- Jacinto's top row reads in GE2021's parsed definition environment (`ceilDiv`,
`geTableValue`, `ehRecoverable`, `ehTail`, …). -/
theorem jacinto_definitions :
    jcDefs = FormalRV.Audit.GidneyEkera2021.SemanticProof.geDefs := rfl

/-- The measured Gidney adder's closure, reused from `FormalRV/Examples/MeasAdder`. -/
def measuredAdderNames : List String :=
  ["gidneyForward", "gidneyForwardProp", "gidneyFirst", "gidneyInterior", "gidneyLast",
    "finalCxCascade", "gidneyMeasReverse", "gidneyMeasLastRev", "gidneyMeasInteriorRev",
    "gidneyMeasFirstRev"]

/-- Every reused member and every new gadget resolves to a parsed implementation. -/
theorem jacinto_gadgets_present :
    (measuredAdderNames ++ ["hadamards", "jcRecycled", "jcMultiplication", "jcMultiplyAdd", "jcMultiplyAddFull",
      "jcLookupAdd", "jcLookup", "jcQROM", "jcAdder", "jcCarryTail", "jcUnlookup", "jcMeasureX",
      "jcUnaryInit", "jcUnaryDeinit", "jcCosetInit", "jcScCtrlAddConst", "jcScUncompute",
      "jcScComparePhase"]).all
      (fun name => (jcGadgets.find? (fun d => d.name == name)).isSome) = true := rfl

/-- The adder closure is MeasAdder's parse, recursively. -/
theorem jacinto_measured_adder_environment :
    GenvAgree jcGadgets FormalRV.Examples.MeasAdder.maGadgets measuredAdderNames where
  find n hn := by
    simp only [measuredAdderNames, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  closed n hn d hd x hx := by
    simp only [measuredAdderNames, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      <;> (conv at hd => lhs; whnf) <;> cases hd <;>
      simp_all [callNames, measuredAdderNames, resolved, isRev, dropRev] <;> tauto
  resolve n hn := by
    simp only [measuredAdderNames, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Any body that calls only the adder closure elaborates as in MeasAdder. -/
theorem jacinto_measured_adder_elab (aenv : ArrEnv) (fuel : Nat) (env : VarEnv) (body : Circ)
    (hbody : ∀ name ∈ callNames body, name ∈ measuredAdderNames) :
    elabAt jcGadgets aenv fuel env body
      = elabAt FormalRV.Examples.MeasAdder.maGadgets aenv fuel env body := by
  simp only [elabAt_eq_instantiate]
  exact instantiate_genv_congr jacinto_measured_adder_environment aenv fuel env body hbody

/-- `hadamards` is GE2021's. -/
theorem jacinto_hadamards_reused :
    jcGadgets.find? (fun d => d.name == "hadamards")
      = FormalRV.Audit.GidneyEkera2021.SemanticProof.geGadgets.find?
          (fun d => d.name == "hadamards") := rfl

/-- The new gadgets are Jacinto's own: none is in GE2021's or MeasAdder's table. -/
theorem jacinto_new_gadgets :
    ["jcLookup", "jcQROM", "jcAdder", "jcCarryTail", "jcUnlookup", "jcCosetInit"].all
      (fun name => (FormalRV.Audit.GidneyEkera2021.SemanticProof.geGadgets.find?
          (fun d => d.name == name)).isNone
        && (FormalRV.Examples.MeasAdder.maGadgets.find? (fun d => d.name == name)).isNone) = true :=
  rfl

#verify_clean jacinto_definitions
#verify_clean jacinto_gadgets_present
#verify_clean jacinto_measured_adder_environment
#verify_clean jacinto_measured_adder_elab
#verify_clean jacinto_hadamards_reused
#verify_clean jacinto_new_gadgets

end FormalRV.Audit.Jacinto2026.Semantic
