import FormalRV.QParamSpecSys.Materialize.BindingExtension
import FormalRV.QParamSpecSys.Normalization.OperandNormalization

/-! Add named register bases outside complete operand expressions. In particular,
natural subtraction is evaluated before the base is added. Counts and timestamps
retain their original scope. This rule covers every site and record field and does
not inspect or execute an instruction's resource semantics. -/
namespace FormalRV.QParamSpecSys.OperandSuffix
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize
set_option autoImplicit false

def address (name : Option String) (expr : IdxExpr) : IdxExpr :=
  match name with | none => expr | some name => .add expr (.var name)

def site (names : Reg → Option String) (value : Site) : Site :=
  { value with idx := address (names value.reg) value.idx
               hi := value.hi.map (address (names value.reg)) }

def band (names : CReg → Option String) (value : RecordBand) : RecordBand :=
  { value with base := address (names value.reg) value.base
               hi := address (names value.reg) value.hi }

theorem site_reg (names : Reg → Option String) (value : Site) :
    (site names value).reg = value.reg := rfl
theorem site_pauli (names : Reg → Option String) (value : Site) :
    (site names value).pauli = value.pauli := rfl
theorem band_reg (names : CReg → Option String) (value : RecordBand) :
    (band names value).reg = value.reg := rfl

def operation (quantum : Reg → Option String) (classical : CReg → Option String)
    (op : SysOp) : SysOp :=
  { op with qubits := op.qubits.map (site quantum)
            work := op.work.map (site quantum)
            consumes := op.consumes.map (site quantum)
            reads := op.reads.map (band classical)
            writes := op.writes.map (band classical) }

def Bound (bindings : Bindings) (name : Option String) : Prop :=
  ∀ value, name = some value → bound bindings value = true

def delta (bindings : Bindings) (name : Option String) : Nat :=
  match name with | none => 0 | some value => envOf bindings value

theorem address_closed {bindings : Bindings} {expr : IdxExpr} {name : Option String}
    (original : exprClosed bindings expr = true) (present : Bound bindings name) :
    exprClosed bindings (address name expr) = true := by
  cases name with
  | none => exact original
  | some name => simp only [address, exprClosed, original, present name rfl, Bool.and_self]

theorem address_value {bindings : Bindings} {expr : IdxExpr} {name : Option String}
    (present : Bound bindings name) (env : String → Nat) :
    (substIdx (literalBindings bindings) (address name expr)).eval env =
      (substIdx (literalBindings bindings) expr).eval env + delta bindings name := by
  cases name with
  | none => simp [address, delta]
  | some name =>
    have base := substIdx_closed_eval (expr := .var name) (present name rfl) env
    simpa only [address, substIdx, nexpr_eval, delta] using
      congrArg (fun n ↦ (substIdx (literalBindings bindings) expr).eval env + n) base

theorem site_closed (names : Reg → Option String) {bindings : Bindings} (value : Site)
    (present : ∀ reg, Bound bindings (names reg))
    (original : (siteExprs value).all (exprClosed bindings) = true) :
    (siteExprs (site names value)).all (exprClosed bindings) = true := by
  cases endpoint : value.hi with
  | none =>
    simp only [siteExprs, endpoint, Option.toList_none, List.all_cons, List.all_nil,
      Bool.and_true] at original
    simpa only [siteExprs, site, endpoint, Option.map_none, Option.toList_none,
      List.all_cons, List.all_nil, Bool.and_true] using address_closed original (present value.reg)
  | some upper =>
    simp only [siteExprs, endpoint, Option.toList_some, List.all_cons, List.all_nil,
      Bool.and_true, Bool.and_eq_true] at original
    simp only [siteExprs, site, endpoint, Option.map_some, Option.toList_some,
      List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨address_closed original.1 (present value.reg), address_closed original.2 (present value.reg)⟩

theorem band_closed (names : CReg → Option String) {bindings : Bindings} (value : RecordBand)
    (present : ∀ reg, Bound bindings (names reg))
    (original : (recordExprs value).all (exprClosed bindings) = true) :
    (recordExprs (band names value)).all (exprClosed bindings) = true := by
  simp only [recordExprs, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at original
  simp only [recordExprs, band, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨address_closed original.1 (present value.reg), address_closed original.2 (present value.reg)⟩

theorem operation_closed (quantum : Reg → Option String) (classical : CReg → Option String)
    {bindings : Bindings} {op : SysOp}
    (qBound : ∀ reg, Bound bindings (quantum reg))
    (cBound : ∀ reg, Bound bindings (classical reg))
    (original : opClosed bindings op = true) :
    opClosed bindings (operation quantum classical op) = true := by
  simp only [opClosed, opExprs, List.all_cons, List.all_append, List.all_flatMap,
    Bool.and_eq_true] at original
  simp only [opClosed, opExprs, operation, List.all_cons, List.all_append, List.all_flatMap,
    List.all_map, Function.comp_def, Bool.and_eq_true]
  refine ⟨⟨original.1.1, ?_⟩, ?_⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩ <;> apply List.all_eq_true.mpr <;> intro value member
    · exact site_closed quantum value qBound (List.all_eq_true.mp original.1.2.1.1 value member)
    · exact site_closed quantum value qBound (List.all_eq_true.mp original.1.2.1.2 value member)
    · exact site_closed quantum value qBound (List.all_eq_true.mp original.1.2.2 value member)
  · constructor <;> apply List.all_eq_true.mpr <;> intro value member
    · exact band_closed classical value cBound (List.all_eq_true.mp original.2.1 value member)
    · exact band_closed classical value cBound (List.all_eq_true.mp original.2.2 value member)

theorem site_normalized (names : Reg → Option String) (bindings : Bindings) (env : String → Nat)
    (present : ∀ reg, Bound bindings (names reg)) (value : Site) :
    RegisterOffset.site env (fun _ ↦ 0)
      ⟨value.reg, substIdx (literalBindings bindings) (site names value).idx,
        (site names value).hi.map (substIdx (literalBindings bindings)), value.pauli⟩ =
    RegisterOffset.site env (fun reg ↦ delta bindings (names reg))
      ⟨value.reg, substIdx (literalBindings bindings) value.idx,
        value.hi.map (substIdx (literalBindings bindings)), value.pauli⟩ := by
  cases endpoint : value.hi <;>
    simp only [site, RegisterOffset.site, endpoint, Option.map_none, Option.map_some,
      Nat.add_zero, address_value (present value.reg) env]

theorem band_normalized (names : CReg → Option String) (bindings : Bindings) (env : String → Nat)
    (present : ∀ reg, Bound bindings (names reg)) (value : RecordBand) :
    RegisterOffset.band env (fun _ ↦ 0)
      ⟨substIdx (literalBindings bindings) (band names value).base,
        substIdx (literalBindings bindings) (band names value).hi, value.reg⟩ =
    RegisterOffset.band env (fun reg ↦ delta bindings (names reg))
      ⟨substIdx (literalBindings bindings) value.base,
        substIdx (literalBindings bindings) value.hi, value.reg⟩ := by
  simp only [band, RegisterOffset.band, Nat.add_zero, address_value (present value.reg) env]

theorem normalized (quantum : Reg → Option String) (classical : CReg → Option String)
    (bindings : Bindings) (env : String → Nat) (offset : Nat) (op : SysOp)
    (qBound : ∀ reg, Bound bindings (quantum reg))
    (cBound : ∀ reg, Bound bindings (classical reg)) :
    OperandNormalization.operation env (instantiateOp bindings offset (operation quantum classical op)) =
      RegisterOffset.operation env (fun reg ↦ delta bindings (quantum reg))
        (fun reg ↦ delta bindings (classical reg)) (instantiateOp bindings offset op) := by
  have sites (values : List Site) := List.map_congr_left (l := values)
    (fun value _ ↦ site_normalized quantum bindings env qBound value)
  have bands (values : List RecordBand) := List.map_congr_left (l := values)
    (fun value _ ↦ band_normalized classical bindings env cBound value)
  unfold OperandNormalization.operation RegisterOffset.operation instantiateOp operation
  cases kind : op.kind <;>
    simp only [substOp, kind, List.map_map, Function.comp_def,
      site_reg, site_pauli, band_reg] at sites bands ⊢ <;>
    (try simp only [sites, bands]) <;> rfl

/-- Old scalar payloads are closed before extending the scope; new base names
cannot silently change a count, a duration, or a loop index. -/
theorem extended (quantum : Reg → Option String) (classical : CReg → Option String)
    {old new : Bindings} (same : BindingExtension.Extends old new)
    {op : SysOp} (closed : opClosed old op = true) (env : String → Nat) (offset : Nat)
    (qBound : ∀ reg, Bound new (quantum reg))
    (cBound : ∀ reg, Bound new (classical reg)) :
    OperandNormalization.operation env (instantiateOp new offset (operation quantum classical op)) =
      RegisterOffset.operation env (fun reg ↦ delta new (quantum reg))
        (fun reg ↦ delta new (classical reg)) (instantiateOp old offset op) := by
  rw [normalized quantum classical new env offset op qBound cBound,
    BindingExtension.instantiate same closed offset]

#verify_clean address_closed
#verify_clean address_value
#verify_clean site_closed
#verify_clean band_closed
#verify_clean operation_closed
#verify_clean site_normalized
#verify_clean band_normalized
#verify_clean normalized
#verify_clean extended
end FormalRV.QParamSpecSys.OperandSuffix
