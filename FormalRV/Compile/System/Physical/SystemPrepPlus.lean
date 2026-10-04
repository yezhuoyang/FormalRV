import FormalRV.Compile.Admission.QecScalarScope
import FormalRV.Compile.System.Physical.SystemPhysicalSuccess

/-! Source-linked physical plus preparation. The allocation capability supplies the physical
base; initialization and resource admission remain separate. The emitted H loop is checked
against the source band and machine gate latency. Its fresh binder cannot capture an address
or inherited clock. The execution theorem retains the actual physical reader and all failures.
This is physical ancilla preparation, not an assumption that transversal H is a logical gate. -/
namespace FormalRV.Compile.SystemPrepPlus

open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QEC.Parametric
open FormalRV.QParamPPM.Instrument SystemInstrument
set_option autoImplicit false

def hOp (index start : IdxExpr) : SysOp :=
  { kind := .gate1q 0, qubits := [⟨.anc, index, none, none⟩], startAt := ⟨start, .ns⟩ }

def lower (binder : String) (band : FormalRV.QParamQEC.Syntax.Band)
    (base start : IdxExpr) (latency : Nat) : SysProg :=
  .forRange binder (.lit 0) (.sub band.hi band.lo) ⟨.lit latency, .ns⟩
    (.op (hOp (.add base (.var binder)) start))

def check (scope : List String) (source : FormalRV.QParamQEC.Syntax.Stmt)
    (base start : IdxExpr) (latency : Nat) (target : SysProg) : Bool :=
  match source, target with
  | .prepPlus band, .forRange binder _ _ _ _ =>
      !scope.contains binder && QecScalarScope.expressions scope
        [base, start, band.lo, band.hi] && decide (target = lower binder band base start latency)
  | _, _ => false

theorem bind_eval {scope : List String} {binder : String} {expr : IdxExpr}
    (fresh : binder ∉ scope) (closed : QecScalarScope.closed scope expr = true)
    (env : Environment) (value : Nat) : expr.eval (bind env binder value) = expr.eval env := by
  apply QecScalarScope.eval_congr closed _ _ []
  intro name member
  have distinct : name ≠ binder := by intro h; subst name; exact fresh member
  simp [SystemInstrument.bind, distinct]

theorem checked_shape {scope : List String} {source : FormalRV.QParamQEC.Syntax.Stmt}
    {base start : IdxExpr} {latency : Nat} {target : SysProg}
    (accepted : check scope source base start latency target = true) :
    ∃ band binder, source = .prepPlus band ∧ target = lower binder band base start latency ∧
      binder ∉ scope ∧ QecScalarScope.expressions scope [base, start, band.lo, band.hi] = true := by
  cases source <;> cases target <;> try contradiction
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at accepted
  exact ⟨_, _, rfl, accepted.2, by simpa using accepted.1.1, accepted.1.2⟩

/-- The actual physical operand, including its namespace, is the allocated base plus the trip. -/
theorem addressed {scope : List String} {binder : String} {base start : IdxExpr}
    (fresh : binder ∉ scope) (closed : QecScalarScope.closed scope base = true)
    (env : Environment) (i : Nat) :
    Lifetimes.keysOf (bind env binder i) 1 (hOp (.add base (.var binder)) start).qubits =
      [(.anc, base.eval env + i)] := by
  simp [hOp, Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt, nexpr_eval,
    bind_eval fresh closed, SystemInstrument.bind]

/-- An inherited start is evaluated outside the generated binder, even when it is symbolic. -/
theorem timestamp {scope : List String} {binder : String} {base start : IdxExpr}
    (fresh : binder ∉ scope) (closed : QecScalarScope.closed scope start = true)
    (env : Environment) (offset latency i : Nat) :
    offset + i * latency + (hOp (.add base (.var binder)) start).startAt.toNs
      (bind env binder i) = offset + i * latency + start.eval env := by
  simp [hOp, Time.toNs, bind_eval fresh closed]

theorem read_h {n : Nat} (arena : SystemEncoder.Block n) (env other : Environment)
    (index start : IdxExpr) :
    SystemPhysicalInstrument.read env arena (hOp index start) =
      SystemPhysicalInstrument.read other arena (hOp (.lit (index.eval env)) (.lit 0)) := by
  simp [SystemPhysicalInstrument.read, hOp, Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt,
    Lifetimes.validSites, SystemEncoder.tokenOf, nexpr_eval,
    SystemSurgery.annotationsValid, Protocol.bandsValid, Protocol.recordKeys]

/-- Exact execution of the compiler-shaped loop as one H per source physical ancilla.
No caller quantum state, record state, or iteration count is specialized by the proof. -/
theorem execution {n : Nat} {scope : List String} {binder : String}
    (arena : SystemEncoder.Block n) (band : FormalRV.QParamQEC.Syntax.Band)
    (base start : IdxExpr) (latency : Nat) (fresh : binder ∉ scope)
    (closed : QecScalarScope.closed scope base = true)
    (env : Environment) (offset : Nat)
    (calls : Calls (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ)) :
    run (SystemPhysicalInstrument.leaf arena) calls env offset
      (lower binder band base start latency) =
      runIndices (fun i ↦ SystemPhysicalInstrument.leaf arena env
        (offset + i * latency) (hOp (.lit (base.eval env + i)) (.lit (start.eval env))))
        (List.range (band.hi.eval env - band.lo.eval env)) := by
  simp only [lower, run, nexpr_eval, Nat.zero_add, Nat.sub_zero, Time.toNs]
  apply runIndices_congr
  intro i
  unfold SystemPhysicalInstrument.leaf
  conv_rhs => rw [read_h arena env env]
  rw [read_h arena (bind env binder i) env]
  simp [nexpr_eval, bind_eval fresh closed, SystemInstrument.bind]

theorem distinct_addresses (base : Nat) :
    Function.Injective (fun i : Nat ↦ (Reg.anc, base + i)) := by
  intro a b same
  have := congrArg Prod.snd same
  simpa using this

theorem no_capture_counterexample :
    (.add (.var "rv_plus") (.var "rv_plus") : IdxExpr).eval
      (bind (fun _ ↦ 3) "rv_plus" 1) = 2 ∧ 3 + 1 ≠ 2 := by decide +kernel

/-- Admit value-preserving simplification of the source width without replacing the actual
body, namespace, gate, timestamp, or machine period. Acceptance is explicit at the given env. -/
def checkAt (scope : List String) (env : Environment)
    (band : FormalRV.QParamQEC.Syntax.Band) (base start : IdxExpr) (latency : Nat) :
    SysProg → Bool
  | target@(.forRange binder _ count _ _) =>
      !scope.contains binder &&
        QecScalarScope.expressions scope [base, start, band.lo, band.hi, count] &&
        decide (target = .forRange binder (.lit 0) count ⟨.lit latency, .ns⟩
          (.op (hOp (.add base (.var binder)) start))) &&
        decide (count.eval env = band.hi.eval env - band.lo.eval env)
  | _ => false

theorem checked_execution {n : Nat} (scope : List String) (env : Environment)
    (arena : SystemEncoder.Block n) (band : FormalRV.QParamQEC.Syntax.Band)
    (base start : IdxExpr) (latency : Nat) (target : SysProg)
    (accepted : checkAt scope env band base start latency target = true)
    (offset : Nat) (calls : Calls (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ)) :
    run (SystemPhysicalInstrument.leaf arena) calls env offset target =
      runIndices (fun i ↦ SystemPhysicalInstrument.leaf arena env
        (offset + i * latency) (hOp (.lit (base.eval env + i)) (.lit (start.eval env))))
        (List.range (band.hi.eval env - band.lo.eval env)) := by
  cases target <;> try contradiction
  rename_i binder lo count period body
  simp only [checkAt, Bool.and_eq_true, decide_eq_true_eq] at accepted
  have fresh : binder ∉ scope := by simpa using accepted.1.1.1
  rw [accepted.1.2]
  change run _ _ _ _ (lower binder ⟨.lit 0, count⟩ base start latency) = _
  rw [execution arena _ base start latency fresh
    (List.all_eq_true.mp accepted.1.1.2 base (by simp))]
  simp only [nexpr_eval, Nat.sub_zero, accepted.2]

/-- The strict physical reader recognizes the real addressed H, not an assumed leaf oracle. -/
theorem read_at {n : Nat} (arena : SystemEncoder.Block n) (physical : arena.reg = .anc)
    (env : Environment) (q : Fin (n + 2)) (start : IdxExpr) :
    SystemPhysicalInstrument.read env arena (hOp (.lit (arena.base + q.val)) start) =
      some (.gate ⟨q, SystemEncoder.partner q, SystemEncoder.partner_distinct q, .control .h⟩) := by
  have wire : SystemEncoder.wire arena (.anc, arena.base + q.val) = some q := by
    simp [SystemEncoder.wire, physical, q.isLt]
  simp [SystemPhysicalInstrument.read, hOp, Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt,
    Lifetimes.validSites, SystemEncoder.tokenOf, nexpr_eval, wire, physical,
    SystemSurgery.annotationsValid, Protocol.bandsValid, Protocol.recordKeys,
    SystemEncoder.singleCode]

theorem h_succeeds {n : Nat} (arena : SystemEncoder.Block n) (physical : arena.reg = .anc)
    (env : Environment) (q : Fin (n + 2)) (start : IdxExpr) (offset : Nat) :
    SystemInstrumentSequence.Succeeds (SystemPhysicalInstrument.leaf arena env offset
      (hOp (.lit (arena.base + q.val)) start)) :=
  SystemPhysicalSuccess.leaf_succeeds arena env offset _ (by rw [read_at arena physical]; rfl)

#verify_clean bind_eval
#verify_clean checked_shape
#verify_clean addressed
#verify_clean timestamp
#verify_clean read_h
#verify_clean execution
#verify_clean distinct_addresses
#verify_clean no_capture_counterexample
#verify_clean checked_execution
#verify_clean read_at
#verify_clean h_succeeds

end FormalRV.Compile.SystemPrepPlus
