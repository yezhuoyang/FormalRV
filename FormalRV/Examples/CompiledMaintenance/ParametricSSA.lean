import FormalRV.Examples.CompiledMaintenance.Proofs
import FormalRV.QParamSpecSys.SSA.SSAFrames

/-! All-round-count address proofs for the parsed compiler output, rather than its one witness.
The two check sites below are selected from actual gadget/program instructions. The shape pins
ensure that no additional syntactic writer or allocator is silently ignored by that selection.
-/
namespace FormalRV.Examples.CompiledMaintenance.ParametricSSA
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys
open Materialize SSAFrames
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

/-- Syntactic leaves only; this projection does not claim to inline calls or execute loops. -/
def leaves : SysProg → List SysOp
  | .skip | .call _ _ _ => []
  | .op op => [op]
  | .seq a b => leaves a ++ leaves b
  | .guard _ body | .forRange _ _ _ _ body => leaves body

def gadget : SysGadget := rounds_1.program.gadgets[0]'(by decide +kernel)
def calls : SysProg → List (String × List IdxExpr × Time)
  | .skip | .op _ => []
  | .call name args time => [(name, args, time)]
  | .seq a b => calls a ++ calls b
  | .guard _ body | .forRange _ _ _ _ body => calls body

def requestedCall := (calls rounds_1.program.body)[0]'(by decide +kernel)
def requestedBindings (j : Nat) :=
  SourceCompletion.arguments [] [("rv_r", j)] gadget requestedCall.2.1

theorem exact_call_shape : (calls rounds_1.program.body).length = 1 ∧
    requestedCall.1 = gadget.name ∧ gadget.formals = ["dbase", "abase", "cbase"] ∧
    requestedCall.2.1 = [.lit 0, .mul (.var "rv_r") (.lit 2),
      .mul (.var "rv_r") (.lit 2)] := by decide +kernel

def requestedWrites := (leaves gadget.body).flatMap SysOp.writes
def idleWrites := (leaves rounds_1.program.body).flatMap SysOp.writes
def allocations (body : SysProg) := (leaves body).filter fun op ↦ match op.kind with
  | .requestAncilla _ => true
  | _ => false
def requestedAllocations := (allocations gadget.body).flatMap SysOp.qubits
def idleAllocations := (allocations rounds_1.program.body).flatMap SysOp.qubits

theorem exact_writer_shapes :
    requestedWrites = [{reg := .syndrome, base := .var "cbase", hi := .var "cbase"},
      {reg := .syndrome, base := .add (.var "cbase") (.lit 1),
        hi := .add (.var "cbase") (.lit 1)}] ∧
    idleWrites.length = 2 ∧ requestedAllocations.length = 2 ∧ idleAllocations.length = 2 := by
  decide +kernel

theorem actual_writers_are_singletons :
    (requestedWrites ++ idleWrites).all (fun band ↦
      band.reg == .syndrome && decide (band.hi = band.base)) = true ∧
    (requestedAllocations ++ idleAllocations).all (fun site ↦
      site.reg == .anc && site.hi.isNone) = true ∧
    (allocations gadget.body ++ allocations rounds_1.program.body).all (fun op ↦
      decide (op.kind = .requestAncilla (.lit 1)) && op.work.isEmpty) = true := by
  decide +kernel

theorem actual_header_bounds (rounds : Nat) :
    (rounds_1.program.totals.getD {}).syndrome.eval (envOf [("rounds", rounds)]) = 6*rounds ∧
    (rounds_1.program.totals.getD {}).ancilla.eval (envOf [("rounds", rounds)]) = 6*rounds := by
  simp [rounds_1.program, envOf, nexpr_eval]
  omega

def requestedRecord (j : Nat) (k : Fin 2) : Nat :=
  (requestedWrites[k.val]'(by rw [exact_writer_shapes.1]; exact k.isLt)).base.eval
    (envOf (requestedBindings j))

def idleRecord (rounds j : Nat) (k : Fin 2) : Nat :=
  (idleWrites[k.val]'(by rw [exact_writer_shapes.2.1]; exact k.isLt)).base.eval
    (envOf [("rounds", rounds), ("rv_maint_patch", 1), ("rv_maint_round", j)])

def requestedAncilla (j : Nat) (k : Fin 2) : Nat :=
  (requestedAllocations[k.val]'(by rw [exact_writer_shapes.2.2.1]; exact k.isLt)).idx.eval
    (envOf (requestedBindings j))

def idleAncilla (rounds j : Nat) (k : Fin 2) : Nat :=
  (idleAllocations[k.val]'(by rw [exact_writer_shapes.2.2.2]; exact k.isLt)).idx.eval
    (envOf [("rounds", rounds), ("rv_maint_patch", 1), ("rv_maint_round", j)])

theorem actual_addresses (rounds j : Nat) (k : Fin 2) :
    requestedRecord j k = 2*j + k.val ∧ idleRecord rounds j k = 4*rounds + 2*j + k.val ∧
    requestedAncilla j k = requestedRecord j k ∧ idleAncilla rounds j k = idleRecord rounds j k := by
  fin_cases k <;>
    simp [requestedRecord, idleRecord, requestedAncilla, idleAncilla, requestedWrites,
      idleWrites, requestedAllocations, idleAllocations, allocations, leaves, gadget,
      rounds_1.program, envOf, nexpr_eval, requestedBindings, SourceCompletion.arguments,
      requestedCall, calls] <;> omega

/-- The middle frame is conservative reserved slack in the current compiler output. -/
def placement (rounds : Nat) : Shape := .iterations 3 (.iterations rounds (.slots 2))
abbrev Occurrence (rounds : Nat) := Bool × Fin rounds × Fin 2

def position (rounds : Nat) (p : Occurrence rounds) : Position (placement rounds) :=
  (if p.1 then ⟨2, by decide⟩ else ⟨0, by decide⟩, p.2)

def record (rounds : Nat) (p : Occurrence rounds) : Nat :=
  if p.1 then idleRecord rounds p.2.1.val p.2.2 else requestedRecord p.2.1.val p.2.2

theorem record_is_frame (rounds : Nat) (p : Occurrence rounds) :
    record rounds p = address 0 (placement rounds) (position rounds p) := by
  obtain ⟨side, j, k⟩ := p
  have h := actual_addresses rounds j.val k
  cases side <;> simp [record, position, placement, address, offset, Shape.width, h.1, h.2.1]
    <;> omega

theorem position_injective (rounds : Nat) : Function.Injective (position rounds) := by
  rintro ⟨side, j, k⟩ ⟨other, l, m⟩ same
  have values := congrArg (fun p : Position (placement rounds) ↦ (p.1.val, p.2)) same
  clear same
  cases side <;> cases other <;> simp_all [position, Prod.mk.injEq]

/-- Every natural round count, with both repeated calls and the inserted idle loop, has SSA. -/
theorem all_round_counts_ssa (rounds : Nat) : Function.Injective (record rounds) := by
  intro p q same
  rw [record_is_frame, record_is_frame] at same
  exact position_injective rounds (address_injective 0 (placement rounds) same)

theorem all_round_counts_in_bounds (rounds : Nat) (p : Occurrence rounds) :
    record rounds p < 6*rounds := by
  have h := (address_bounds 0 (placement rounds) (position rounds p)).2
  rw [← record_is_frame] at h
  simpa [placement, Shape.width, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h

theorem all_round_counts_declared (rounds : Nat) (p : Occurrence rounds) :
    record rounds p <
      (rounds_1.program.totals.getD {}).syndrome.eval (envOf [("rounds", rounds)]) := by
  rw [(actual_header_bounds rounds).1]
  exact all_round_counts_in_bounds rounds p

/-- Both namespaces use the same injective coordinates, while remaining distinct registers. -/
theorem all_round_counts_ancilla_ssa (rounds : Nat) :
    Function.Injective (fun p : Occurrence rounds ↦
      if p.1 then idleAncilla rounds p.2.1.val p.2.2 else requestedAncilla p.2.1.val p.2.2) := by
  have equal : (fun p : Occurrence rounds ↦
      if p.1 then idleAncilla rounds p.2.1.val p.2.2 else requestedAncilla p.2.1.val p.2.2) =
      record rounds := by
    funext p
    have h := actual_addresses rounds p.2.1.val p.2.2
    simp only [record, h.2.2.1, h.2.2.2]
  rw [equal]
  exact all_round_counts_ssa rounds

#verify_clean exact_writer_shapes
#verify_clean exact_call_shape
#verify_clean actual_writers_are_singletons
#verify_clean actual_header_bounds
#verify_clean actual_addresses
#verify_clean record_is_frame
#verify_clean position_injective
#verify_clean all_round_counts_ssa
#verify_clean all_round_counts_in_bounds
#verify_clean all_round_counts_declared
#verify_clean all_round_counts_ancilla_ssa
end FormalRV.Examples.CompiledMaintenance.ParametricSSA
