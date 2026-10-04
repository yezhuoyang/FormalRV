import FormalRV.QParamSpecSys.Materialize.ParameterScope
import FormalRV.QParamSpecSys.Normalization.OperandNormalization

/-! Reuse of a saved primitive gadget at explicit named register bases. The syntactic check
recognizes a base followed by closed additive offsets; it does not infer a base from a register
name. Scalar payloads and relative times are closed. Every operand field is checked, including
range endpoints, workspace, consumption and classical records. Natural subtraction involving
the base is deliberately excluded because it need not commute with relocation. -/
namespace FormalRV.QParamSpecSys.NamedOperandTemplate
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize
set_option autoImplicit false
set_option maxHeartbeats 2400000

def address (name : String) : IdxExpr → Bool
  | .var value => value == name
  | .add base offset => address name base && exprClosed [] offset
  | _ => false

theorem static_subst {expr : IdxExpr} (closed : exprClosed [] expr = true)
    (substitution : List (String × IdxExpr)) : substIdx substitution expr = expr := by
  induction expr with
  | lit n => rfl
  | var name => simp [exprClosed, bound] at closed
  | idx name index ih | tableMax name index ih => simp [exprClosed] at closed
  | ifLt _ _ _ _ _ _ _ _ | recBand _ _ _ _ _ _ => simp [exprClosed] at closed
  | add a b ia ib | sub a b ia ib | mul a b ia ib | pow a b ia ib
  | div a b ia ib | mod a b ia ib =>
    simp only [exprClosed, Bool.and_eq_true] at closed
    simp only [substIdx, ia closed.1, ib closed.2]

theorem static_eval {expr : IdxExpr} (closed : exprClosed [] expr = true)
    (left right : String → Nat) : expr.eval left = expr.eval right := by
  have leftValue := substIdx_closed_eval closed left
  have rightValue := substIdx_closed_eval closed right
  rw [static_subst closed] at leftValue rightValue
  exact leftValue.trans rightValue.symm

theorem static_closed {expr : IdxExpr} (closed : exprClosed [] expr = true)
    (bindings : Bindings) : exprClosed bindings expr = true :=
  ParameterScope.closure_transfer (fun name impossible ↦ by simp [bound] at impossible) closed

theorem address_closed {name : String} {expr : IdxExpr}
    (accepted : address name expr = true) {bindings : Bindings}
    (present : bound bindings name = true) : exprClosed bindings expr = true := by
  induction expr with
  | var value =>
    have equal : value = name := by simpa only [address, beq_iff_eq] using accepted
    subst value
    exact present
  | add a b ia ib =>
    simp only [address, Bool.and_eq_true] at accepted
    simp only [exprClosed, Bool.and_eq_true]
    exact ⟨ia accepted.1, static_closed accepted.2 bindings⟩
  | lit n | sub a b ia ib | mul a b ia ib | pow a b ia ib | idx n a ia
  | div a b ia ib | mod a b ia ib | tableMax n a ia
  | ifLt _ _ _ _ _ _ _ _ | recBand _ _ _ _ _ _ => simp [address] at accepted

theorem address_shift {name : String} {expr : IdxExpr}
    (accepted : address name expr = true) (left right : String → Nat) (delta : Nat)
    (base : right name = left name + delta) : expr.eval right = expr.eval left + delta := by
  induction expr with
  | var value =>
    have equal : value = name := by simpa only [address, beq_iff_eq] using accepted
    subst value
    exact base
  | add a b ia ib =>
    simp only [address, Bool.and_eq_true] at accepted
    simp only [nexpr_eval, ia accepted.1, static_eval accepted.2 right left]
    omega
  | lit n | sub a b ia ib | mul a b ia ib | pow a b ia ib | idx n a ia
  | div a b ia ib | mod a b ia ib | tableMax n a ia
  | ifLt _ _ _ _ _ _ _ _ | recBand _ _ _ _ _ _ => simp [address] at accepted

theorem instantiated_address {name : String} {expr : IdxExpr}
    (accepted : address name expr = true) (old new : Bindings) (env : String → Nat)
    (delta : Nat) (oldBound : bound old name = true) (newBound : bound new name = true)
    (base : envOf new name = envOf old name + delta) :
    (substIdx (literalBindings new) expr).eval env =
      (substIdx (literalBindings old) expr).eval env + delta := by
  rw [substIdx_closed_eval (address_closed accepted newBound),
    substIdx_closed_eval (address_closed accepted oldBound)]
  exact address_shift accepted (envOf old) (envOf new) delta base

def site (names : Reg → String) (value : Site) : Bool :=
  address (names value.reg) value.idx && value.hi.toList.all (address (names value.reg))

def band (names : CReg → String) (value : RecordBand) : Bool :=
  address (names value.reg) value.base && address (names value.reg) value.hi

def operation (quantum : Reg → String) (classical : CReg → String) (op : SysOp) : Bool :=
  (op.startAt.value :: kindExprs op.kind).all (exprClosed []) &&
    (op.qubits ++ op.work ++ op.consumes).all (site quantum) &&
    (op.reads ++ op.writes).all (band classical)

theorem site_normalized (names : Reg → String) (old new : Bindings) (env : String → Nat)
    (delta : Reg → Nat) (oldBound : ∀ reg, bound old (names reg) = true)
    (newBound : ∀ reg, bound new (names reg) = true)
    (bases : ∀ reg, envOf new (names reg) = envOf old (names reg) + delta reg)
    (value : Site) (accepted : site names value = true) :
    RegisterOffset.site env (fun _ ↦ 0)
      ⟨value.reg, substIdx (literalBindings new) value.idx,
        value.hi.map (substIdx (literalBindings new)), value.pauli⟩ =
    RegisterOffset.site env delta
      ⟨value.reg, substIdx (literalBindings old) value.idx,
        value.hi.map (substIdx (literalBindings old)), value.pauli⟩ := by
  simp only [site, Bool.and_eq_true] at accepted
  have low := instantiated_address accepted.1 old new env (delta value.reg)
    (oldBound value.reg) (newBound value.reg) (bases value.reg)
  cases endpoint : value.hi with
  | none => simp only [RegisterOffset.site, Option.map_none, Nat.add_zero, low]
  | some high =>
    have good : address (names value.reg) high = true := by
      simpa only [endpoint, Option.toList_some, List.all_cons, List.all_nil, Bool.and_true]
        using accepted.2
    have upper := instantiated_address good old new env (delta value.reg)
      (oldBound value.reg) (newBound value.reg) (bases value.reg)
    simp only [RegisterOffset.site, Option.map_some, Nat.add_zero, low, upper]

theorem band_normalized (names : CReg → String) (old new : Bindings) (env : String → Nat)
    (delta : CReg → Nat) (oldBound : ∀ reg, bound old (names reg) = true)
    (newBound : ∀ reg, bound new (names reg) = true)
    (bases : ∀ reg, envOf new (names reg) = envOf old (names reg) + delta reg)
    (value : RecordBand) (accepted : band names value = true) :
    RegisterOffset.band env (fun _ ↦ 0)
      ⟨substIdx (literalBindings new) value.base, substIdx (literalBindings new) value.hi, value.reg⟩ =
    RegisterOffset.band env delta
      ⟨substIdx (literalBindings old) value.base, substIdx (literalBindings old) value.hi, value.reg⟩ := by
  simp only [band, Bool.and_eq_true] at accepted
  have low := instantiated_address accepted.1 old new env (delta value.reg)
    (oldBound value.reg) (newBound value.reg) (bases value.reg)
  have upper := instantiated_address accepted.2 old new env (delta value.reg)
    (oldBound value.reg) (newBound value.reg) (bases value.reg)
  simp only [RegisterOffset.band, Nat.add_zero, low, upper]

theorem kind_fixed (op : SysOp) (closed : (kindExprs op.kind).all (exprClosed []) = true)
    (substitution : List (String × IdxExpr)) : (substOp substitution op).kind = op.kind := by
  have fixed : ∀ expr ∈ kindExprs op.kind, substIdx substitution expr = expr :=
    fun expr member ↦ static_subst (List.all_eq_true.mp closed expr member) substitution
  cases kind : op.kind <;> simp_all [substOp, kindExprs]

theorem operation_normalized (quantum : Reg → String) (classical : CReg → String)
    (old new : Bindings) (env : String → Nat) (qDelta : Reg → Nat) (cDelta : CReg → Nat)
    (qOld : ∀ reg, bound old (quantum reg) = true)
    (qNew : ∀ reg, bound new (quantum reg) = true)
    (qBases : ∀ reg, envOf new (quantum reg) = envOf old (quantum reg) + qDelta reg)
    (cOld : ∀ reg, bound old (classical reg) = true)
    (cNew : ∀ reg, bound new (classical reg) = true)
    (cBases : ∀ reg, envOf new (classical reg) = envOf old (classical reg) + cDelta reg)
    (epoch : Nat) (op : SysOp) (accepted : operation quantum classical op = true) :
    OperandNormalization.operation env (instantiateOp new epoch op) =
      ClockTranslation.operation env epoch
        (RegisterOffset.operation env qDelta cDelta (instantiateOp old 0 op)) := by
  simp only [operation, Bool.and_eq_true, List.all_cons, List.all_append] at accepted
  have siteList (values : List Site) (ok : values.all (site quantum) = true) :
      (values.map (fun value ↦ (⟨value.reg, substIdx (literalBindings new) value.idx,
        value.hi.map (substIdx (literalBindings new)), value.pauli⟩ : Site))).map
          (RegisterOffset.site env (fun _ ↦ 0)) =
      (values.map (fun value ↦ (⟨value.reg, substIdx (literalBindings old) value.idx,
        value.hi.map (substIdx (literalBindings old)), value.pauli⟩ : Site))).map
          (RegisterOffset.site env qDelta) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro value member
    exact site_normalized quantum old new env qDelta qOld qNew qBases value
      (List.all_eq_true.mp ok value member)
  have bandList (values : List RecordBand) (ok : values.all (band classical) = true) :
      (values.map (fun value ↦ (⟨substIdx (literalBindings new) value.base,
        substIdx (literalBindings new) value.hi, value.reg⟩ : RecordBand))).map
          (RegisterOffset.band env (fun _ ↦ 0)) =
      (values.map (fun value ↦ (⟨substIdx (literalBindings old) value.base,
        substIdx (literalBindings old) value.hi, value.reg⟩ : RecordBand))).map
          (RegisterOffset.band env cDelta) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro value member
    exact band_normalized classical old new env cDelta cOld cNew cBases value
      (List.all_eq_true.mp ok value member)
  have time : Time.toNs (envOf new) op.startAt = Time.toNs (envOf old) op.startAt := by
    unfold Time.toNs
    rw [static_eval accepted.1.1.1 (envOf new) (envOf old)]
  have kind : (substOp (literalBindings new) op).kind =
      (substOp (literalBindings old) op).kind :=
    (kind_fixed op accepted.1.1.2 _).trans (kind_fixed op accepted.1.1.2 _).symm
  have qubits := siteList op.qubits accepted.1.2.1.1
  have work := siteList op.work accepted.1.2.1.2
  have consumes := siteList op.consumes accepted.1.2.2
  have reads := bandList op.reads accepted.2.1
  have writes := bandList op.writes accepted.2.2
  unfold instantiateOp OperandNormalization.operation RegisterOffset.operation ClockTranslation.operation
  simp only [substOp] at kind qubits work consumes reads writes ⊢
  simp only [kind, qubits, work, consumes, reads, writes, time]
  simp only [Time.toNs, nexpr_eval, Nat.zero_add, Nat.add_comm]

#verify_clean static_subst
#verify_clean static_eval
#verify_clean static_closed
#verify_clean address_closed
#verify_clean address_shift
#verify_clean instantiated_address
#verify_clean site_normalized
#verify_clean band_normalized
#verify_clean kind_fixed
#verify_clean operation_normalized
end FormalRV.QParamSpecSys.NamedOperandTemplate
