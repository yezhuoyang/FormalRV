import FormalRV.QParamSpecSys.Normalization.NormalizedExecution
import FormalRV.QParamSpecSys.Materialize.ParameterScope

/-! Normalize a closed source instruction in its actual lexical environment. This bridge
removes substitution syntax once, before proving a caller's address arithmetic. Every
operand, workspace, consumed qubit, record endpoint and opcode payload is included. -/
namespace FormalRV.QParamSpecSys.InstantiationNormalization
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize
set_option autoImplicit false

def operation (env : String → Nat) (op : SysOp) :=
  PayloadNormalization.operation env (OperandNormalization.operation env op)

theorem site (bindings : Bindings) (env : String → Nat) (value : Site)
    (closed : ∀ e ∈ siteExprs value, exprClosed bindings e = true) :
    RegisterOffset.site env (fun _ ↦ 0)
      ⟨value.reg, substIdx (literalBindings bindings) value.idx,
        value.hi.map (substIdx (literalBindings bindings)), value.pauli⟩ =
      RegisterOffset.site (envOf bindings) (fun _ ↦ 0) value := by
  have low := substIdx_closed_eval (closed value.idx (by simp [siteExprs])) env
  cases endpoint : value.hi with
  | none => simp only [RegisterOffset.site, endpoint, Option.map_none, low]
  | some hi =>
    have high := substIdx_closed_eval (closed hi (by simp [siteExprs, endpoint])) env
    simp only [RegisterOffset.site, endpoint, Option.map_some, low, high]

theorem band (bindings : Bindings) (env : String → Nat) (value : RecordBand)
    (closed : ∀ e ∈ recordExprs value, exprClosed bindings e = true) :
    RegisterOffset.band env (fun _ ↦ 0)
      ⟨substIdx (literalBindings bindings) value.base,
        substIdx (literalBindings bindings) value.hi, value.reg⟩ =
      RegisterOffset.band (envOf bindings) (fun _ ↦ 0) value := by
  have low := substIdx_closed_eval (closed value.base (by simp [recordExprs])) env
  have high := substIdx_closed_eval (closed value.hi (by simp [recordExprs])) env
  simp only [RegisterOffset.band, low, high]

theorem kind (bindings : Bindings) (env : String → Nat) (op : SysOp)
    (closed : ∀ e ∈ kindExprs op.kind, exprClosed bindings e = true) :
    PayloadNormalization.kind env (substOp (literalBindings bindings) op).kind =
      PayloadNormalization.kind (envOf bindings) op.kind := by
  have same : ∀ e ∈ kindExprs op.kind,
      (substIdx (literalBindings bindings) e).eval env = e.eval (envOf bindings) :=
    fun e member ↦ substIdx_closed_eval (closed e member) env
  cases tag : op.kind <;> simp_all [substOp, kindExprs, PayloadNormalization.kind]

theorem instantiated (bindings : Bindings) (env : String → Nat) (epoch : Nat) (op : SysOp)
    (closed : opClosed bindings op = true) :
    operation env (instantiateOp bindings epoch op) =
      ClockTranslation.operation (envOf bindings) epoch (operation (envOf bindings) op) := by
  have known := List.all_eq_true.mp closed
  have sites (items : List Site) (included : items ⊆ op.qubits ++ op.work ++ op.consumes) :
      (items.map (fun value ↦ (⟨value.reg, substIdx (literalBindings bindings) value.idx,
        value.hi.map (substIdx (literalBindings bindings)), value.pauli⟩ : Site))).map
        (RegisterOffset.site env (fun _ ↦ 0)) =
      items.map (RegisterOffset.site (envOf bindings) (fun _ ↦ 0)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro value member
    apply site
    intro e inside
    exact known e (by
      have present := List.mem_flatMap.mpr ⟨value, included member, inside⟩
      simp only [opExprs, List.mem_cons, List.mem_append]
      tauto)
  have bands (items : List RecordBand) (included : items ⊆ op.writes ++ op.reads) :
      (items.map (fun value ↦ (⟨substIdx (literalBindings bindings) value.base,
        substIdx (literalBindings bindings) value.hi, value.reg⟩ : RecordBand))).map
        (RegisterOffset.band env (fun _ ↦ 0)) =
      items.map (RegisterOffset.band (envOf bindings) (fun _ ↦ 0)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro value member
    apply band
    intro e inside
    exact known e (by
      have present := List.mem_flatMap.mpr ⟨value, included member, inside⟩
      simp only [opExprs, List.mem_cons, List.mem_append]
      tauto)
  have q := sites op.qubits (by intro x h; simp [h])
  have w := sites op.work (by intro x h; simp [h])
  have c := sites op.consumes (by intro x h; simp [h])
  have r := bands op.reads (by intro x h; simp [h])
  have out := bands op.writes (by intro x h; simp [h])
  have tag := kind bindings env op (fun e member ↦ known e (by simp [opExprs, member]))
  unfold operation instantiateOp OperandNormalization.operation RegisterOffset.operation
    PayloadNormalization.operation ClockTranslation.operation
  simp only [substOp] at tag q w c r out ⊢
  simp only [tag, q, w, c, r, out, Time.toNs, nexpr_eval, Nat.add_comm]

#verify_clean site
#verify_clean band
#verify_clean kind
#verify_clean instantiated
end FormalRV.QParamSpecSys.InstantiationNormalization
