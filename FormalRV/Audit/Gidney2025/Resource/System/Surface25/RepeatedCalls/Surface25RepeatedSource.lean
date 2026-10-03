import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Source.Surface25PrimitiveTemplate
import FormalRV.QParamSpecSys.MaterializeCompleteness
import FormalRV.QParamSpecSys.SharedSource

/-! Exact expansion of the actual parsed repetition fixture, retaining its arithmetic syntax.
The loop family is proved for arbitrary counts, while the file selects 21 trips. These source
operations still need the normalization/identity bridge to the saved physical resource family. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25RepeatedSource
open FormalRV.System.SysProg FormalRV.QEC.Parametric FormalRV.QParamSpecSys Materialize
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

sys_def_shared file from
  "FormalRV/Audit/Resource/PaperInputs/components/Gidney2025Surface25Fast/repeat21.sysprog"

def loopBody : SysProg := match file.body with
  | .forRange _ _ _ _ body => body
  | _ => .skip

def decoder : SysOp := match loopBody with
  | .seq _ (.op op) => op
  | _ => {kind := .decodeSyndrome (.lit 1), qubits := [], startAt := ⟨.lit 0, .ns⟩}

def args : List IdxExpr := [.lit 0, .mul (.lit 624) (.var "i"), .mul (.lit 624) (.var "i")]
def callTime : Time := ⟨.lit 0, .ns⟩
def period : Time := ⟨.lit 212175, .ns⟩
def program (n : Nat) : SysProg := .forRange "i" (.lit 0) (.lit n) period loopBody

theorem same_gadgets : file.gadgets = Surface25Completion.program.gadgets := by rfl
theorem same_globals : file.witness = Surface25Completion.program.witness := by rfl
theorem body_shape : loopBody = .seq (.call "surfaceRound" args callTime) (.op decoder) := by rfl
theorem file_shape : file.body = program 21 := by rfl

def localOps (i : Nat) :=
  Surface25PrimitiveTemplate.ops 0 (624 * i) (624 * i) (212175 * i)
def decodeOp (i : Nat) := instantiateOp [("i", i)] (212175 * i) decoder
def bodyOps (i : Nat) := localOps i ++ [decodeOp i]
def ops (n : Nat) := (List.range n).flatMap bodyOps

theorem body_source (i : Nat) : Expands file.gadgets file.witness [("i", i)] [] (212175 * i)
    loopBody (bodyOps i) := by
  rw [body_shape]
  apply Expands.seq
  · apply Expands.call (gadget := Surface25LocalSource.gadget)
    · rfl
    · rw [same_gadgets]
      exact Surface25LocalSource.found
    · rfl
    · have source := Surface25PrimitiveTemplate.source 0 (624 * i) (624 * i) (212175 * i)
        ["surfaceRound"]
      rw [same_gadgets, same_globals]
      simpa only [args, callTime, Time.toNs, nexpr_eval, envOf, List.map_cons,
        List.map_nil, List.zip_cons_cons, List.zip_nil_left, List.find?_cons,
        List.find?_nil, Bool.true_eq, if_true, Option.map_some, Option.getD_some,
        Nat.add_zero] using source
  · apply Expands.op
    rfl

theorem trips (indices : List Nat) : Trips file.gadgets file.witness [] [] 0 "i" 0 212175
    loopBody indices (indices.flatMap bodyOps) := by
  induction indices with
  | nil => exact .nil
  | cons i rest ih =>
    apply Trips.cons _ ih
    simpa only [Nat.zero_add, Nat.mul_comm] using body_source i

theorem source (n : Nat) : Expands file.gadgets file.witness [] [] 0 (program n) (ops n) := by
  apply Expands.loop
  · rfl
  · exact trips (List.range n)

theorem parsed_source : Expands file.gadgets file.witness [] [] 0 file.body (ops 21) := by
  rw [file_shape]
  exact source 21

theorem operation_count (n : Nat) : (ops n).length = 5209 * n := by
  have one (i : Nat) : (bodyOps i).length = 5209 := by
    simp only [bodyOps, List.length_append, localOps, Surface25PrimitiveTemplate.operation_count]
    rfl
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold ops at ih ⊢
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, ih, one, Nat.mul_succ]

theorem executable : ∃ fuel, Materialize.materialize fuel file.witness file.gadgets file.body =
    some (ops 21) := MaterializeCompleteness.executable parsed_source (by decide +kernel)

#verify_clean same_gadgets
#verify_clean same_globals
#verify_clean body_shape
#verify_clean file_shape
#verify_clean body_source
#verify_clean trips
#verify_clean source
#verify_clean parsed_source
#verify_clean operation_count
#verify_clean executable
end FormalRV.Audit.SystemPaperInputs.Surface25RepeatedSource
