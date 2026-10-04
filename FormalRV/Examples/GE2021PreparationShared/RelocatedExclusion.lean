import FormalRV.Examples.GE2021PreparationShared.RelocatedOperations
import FormalRV.Examples.GE2021PreparationShared.WholeOwnership
import FormalRV.Examples.GE2021PreparationShared.OwnershipSourceInputs
import FormalRV.QParamSpecSys.SourceAssembly.BoundedOwnershipCall

/-! Whole-call exclusion for the parameterized returning preparation. Only interval
arithmetic is repeated at an index; the extraction body uses its saved source proof.
The result is universal in qubit/record bases and enclosing global bindings. -/
namespace FormalRV.Examples.GE2021PreparationShared.RelocatedExclusion
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize
open RelocatedSource
open PreparationLoop (epoch)
set_option autoImplicit false
set_option Elab.async false

abbrev Box (globals locals : Bindings) (active : List String) (offset : Nat)
    (body : SysProg) (lower upper : Nat) :=
  BoundedOwnership.Block Input.timing RelocationInput.program.gadgets globals locals active
    offset body lower upper

theorem body_sequence (a b : SysProg) : RelocationInput.body (.seq a b) =
    .seq (RelocationInput.body a) (RelocationInput.body b) := rfl

theorem body_loop (binder : String) (lo hi : IdxExpr) (period : Time) (body : SysProg) :
    RelocationInput.body (.forRange binder lo hi period body) =
      .forRange binder lo hi period (RelocationInput.body body) := rfl

theorem body_op (op : SysOp) : RelocationInput.body (.op op) =
    .op (RelocationInput.operation op) := rfl

theorem same_end (globals locals : Bindings) (abase sbase offset : Nat) (op : SysOp)
    (closed : opClosed locals op = true) :
    SourceCompletion.opEnd Input.timing globals (locals ++ bindings abase sbase) offset
      (RelocationInput.operation op) = SourceCompletion.opEnd Input.timing [] locals offset op := by
  change SourceCompletion.opEnd Input.timing globals (locals ++ bindings abase sbase) offset op = _
  exact (SourceCompletionExtension.op_end_equal
    (globals := []) (locals := locals) (targetGlobals := globals)
    (targetLocals := locals ++ bindings abase sbase)
    (by simpa only [List.append_nil, List.append_assoc] using
      BindingExtension.append locals (bindings abase sbase ++ globals))
    (by simpa only [List.append_nil] using closed)).symm

theorem same_start (globals locals : Bindings) (abase sbase : Nat) (op : SysOp)
    (closed : opClosed locals op = true) :
    (RelocationInput.operation op).startAt.toNs
      (envOf ((locals ++ bindings abase sbase) ++ globals)) =
      op.startAt.toNs (envOf locals) := by
  have timeClosed : exprClosed locals op.startAt.value = true := by
    exact List.all_eq_true.mp closed _ (by simp only [opExprs, List.mem_append,
      List.mem_cons, true_or])
  simpa only [SourceCompletion.start, List.append_nil, Nat.zero_add] using
    (SourceCompletionExtension.start_equal (offset := 0)
    (globals := []) (locals := locals) (targetGlobals := globals)
    (targetLocals := locals ++ bindings abase sbase)
    (by simpa only [List.append_nil, List.append_assoc] using
      BindingExtension.append locals (bindings abase sbase ++ globals))
    (by simpa only [List.append_nil] using timeClosed)).symm

noncomputable def allocation (globals : Bindings) (abase sbase : Nat) (active : List String) :
    Box globals (bindings abase sbase) active 0
      (RelocationInput.body EncoderInput.allocation) 0 36800 := by
  rw [AllocationLoop.structure_eq, body_loop, body_op]
  apply BoundedOwnership.loop 0 92 400 _ _ (fun i ↦ i*400) (fun i ↦ i*400+400)
    rfl rfl rfl
  · intro i _
    simp only [Nat.zero_add]
    rw [OwnershipSourceInputs.allocation_eq]
    simpa only [OwnershipSourceInputs.allocation_start, OwnershipSourceInputs.allocation_end] using
      (BoundedOwnership.operation (timing := Input.timing)
        (gadgets := RelocationInput.program.gadgets) (globals := globals)
        (locals := ("rv_prepare_batch", i) :: bindings abase sbase) (active := active)
        (offset := i*400) (RelocationInput.operation OwnershipSourceInputs.allocation))
  · intro i j earlier _; omega
  · intro i inside; constructor <;> omega

noncomputable def rounds (globals : Bindings) (abase sbase batch : Nat) (active : List String)
    (legal : batch < 9) (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    Box globals ([("rv_maint_decode", batch)] ++ bindings abase sbase) active (1073400*batch)
      (.forRange "rv_maint_round" (.lit 0) PreparationLoop.rounds ⟨.lit 353800, .ns⟩
        (RelocationInput.body PreparationLoop.callSite)) (epoch batch 0) (epoch batch 3) := by
  apply BoundedOwnership.loop 0 3 353800 _ _
    (fun i ↦ epoch batch i) (fun i ↦ epoch batch i + 353800) rfl
    (by simpa only [nexpr_eval, Nat.sub_zero] using (PreparationLoop.trip_count
      (envOf (([("rv_maint_decode", batch)] ++ bindings abase sbase) ++ globals)) legal)) rfl
  · intro i _
    simp only [Nat.zero_add, Nat.mul_comm i 353800]
    have raw := GadgetTableExtension.expands lookups
      (round_source abase sbase batch i active fresh)
    have source := MaterializeScopeExtension.expands raw (BindingExtension.empty globals)
      (PreparationLoop.locals batch i ++ bindings abase sbase)
      (by simpa only [List.append_nil] using (BindingExtension.append
        (PreparationLoop.locals batch i ++ bindings abase sbase) globals))
    rw [PreparationLoop.call_structure] at source ⊢
    exact BoundedOwnership.primitiveCall OwnershipSourceInputs.extraction_found source
      (PrimitiveOwnershipPrefix.no_calls_of_flatten Input.source_flat)
  · intro i j earlier _; dsimp [epoch]; omega
  · intro i inside; dsimp [epoch]; constructor <;> omega

noncomputable def batch (globals : Bindings) (abase sbase i : Nat) (active : List String)
    (legal : i < 9) (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    Box globals ([("rv_maint_decode", i)] ++ bindings abase sbase) active (1073400*i)
      (RelocationInput.body PreparationLoop.batch) (epoch i 0) (epoch (i+1) 0) := by
  have start : 1073400*i + (RelocationInput.operation PreparationLoop.decoder).startAt.toNs
      (envOf (([("rv_maint_decode", i)] ++ bindings abase sbase) ++ globals)) = epoch i 3 := by
    rw [same_start globals [("rv_maint_decode", i)] abase sbase _
      (OwnershipSourceInputs.decoder_eq.symm ▸ OwnershipSourceInputs.decoder_closed i)]
    exact PreparationProtocol.decoder_start [] i legal
  have finish : SourceCompletion.opEnd Input.timing globals
      ([("rv_maint_decode", i)] ++ bindings abase sbase) (1073400*i)
      (RelocationInput.operation PreparationLoop.decoder) = epoch (i+1) 0 := by
    rw [same_end globals [("rv_maint_decode", i)] abase sbase _ _
      (OwnershipSourceInputs.decoder_eq.symm ▸ OwnershipSourceInputs.decoder_closed i)]
    have saved := PreparationProtocol.decoder_start [] i legal
    change (instantiateOp [("rv_maint_decode", i)] (1073400*i)
      PreparationLoop.decoder).startAt.toNs EncoderInput.env = _ at saved
    rw [OwnershipSourceInputs.decoder_eq] at saved ⊢
    change (instantiateOp [("rv_maint_decode", i)] (1073400*i)
      OwnershipSourceInputs.decoder).startAt.toNs EncoderInput.env + 12000 = _
    rw [saved]
    dsimp [epoch]; omega
  have dec : Box globals ([("rv_maint_decode", i)] ++ bindings abase sbase) active
      (1073400*i) (.op (RelocationInput.operation PreparationLoop.decoder))
      (epoch i 3) (epoch (i+1) 0) := by
    simpa only [start, finish] using
      (BoundedOwnership.operation (timing := Input.timing)
        (gadgets := RelocationInput.program.gadgets) (globals := globals)
        (locals := [("rv_maint_decode", i)] ++ bindings abase sbase) (active := active)
        (offset := 1073400*i) (RelocationInput.operation PreparationLoop.decoder))
  rw [OwnershipSourceInputs.batch_structure, body_sequence, body_loop, body_op]
  exact BoundedOwnership.widen
    (BoundedOwnership.sequence (rounds globals abase sbase i active legal fresh) dec
      (Nat.le_refl _)) _ _ (by dsimp [epoch]; omega) (by dsimp [epoch]; omega)

noncomputable def maintenance (globals : Bindings) (abase sbase : Nat) (active : List String)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    Box globals (bindings abase sbase) active 0 (RelocationInput.body PreparationLoop.loop)
      1735720 11396320 := by
  rw [OwnershipSourceInputs.loop_structure, body_loop]
  apply BoundedOwnership.loop 0 9 1073400 _ _
    (fun i ↦ epoch i 0) (fun i ↦ epoch (i+1) 0) rfl rfl rfl
  · intro i legal
    simp only [Nat.zero_add, Nat.mul_comm i 1073400]
    exact batch globals abase sbase i active legal fresh
  · intro i j earlier _; dsimp [epoch]; omega
  · intro i inside; dsimp [epoch]; constructor <;> omega

theorem encoder_windows (globals : Bindings) (abase sbase : Nat) (op : SysOp)
    (member : op ∈ EncoderInput.operations) :
    36800 ≤ 0 + (RelocationInput.operation op).startAt.toNs
      (envOf (bindings abase sbase ++ globals)) ∧
    SourceCompletion.opEnd Input.timing globals (bindings abase sbase) 0
      (RelocationInput.operation op) ≤ 1735720 := by
  have closed := (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp EncoderInput.normalized op member)).1
  have starts := same_start globals [] abase sbase op closed
  have ends := same_end globals [] abase sbase 0 op closed
  simp only [List.nil_append] at starts ends
  rw [starts, ends]
  exact WholeOwnership.encoder_windows [] op member

noncomputable def body (globals : Bindings) (abase sbase : Nat) (active : List String)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    Box globals (bindings abase sbase) active 0 RelocationInput.gadget.body 0 11396320 := by
  rw [RelocationInput.exact_body, RetainedInput.exact_body]
  change Box _ _ _ _ (.seq _ (RelocationInput.body
    (PrimitiveSourcePrefix.attach EncoderInput.operations PreparationLoop.loop))) _ _
  rw [body_attach]
  let tail := PrimitiveOwnershipPrefix.block (EncoderInput.operations.map RelocationInput.operation)
    (by
      intro op member
      obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
      exact encoder_windows globals abase sbase original present)
    (maintenance globals abase sbase active fresh)
  exact BoundedOwnership.widen (BoundedOwnership.sequence
    (allocation globals abase sbase active) tail (by decide)) _ _ (by decide) (by decide)

#verify_clean same_end
#verify_clean body_sequence
#verify_clean body_loop
#verify_clean body_op
#verify_clean same_start
#verify_clean allocation
#verify_clean rounds
#verify_clean batch
#verify_clean maintenance
#verify_clean encoder_windows
#verify_clean body
end FormalRV.Examples.GE2021PreparationShared.RelocatedExclusion
