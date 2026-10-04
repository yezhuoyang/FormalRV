import FormalRV.Compile.System.Physical.EncoderExecution
import FormalRV.Compile.System.Protocol.SystemSurgery

/-! Strict recognition of a physical encoder segment. Every input operation must be a supported
unconditional gate or a named route within the declared block. No unknown operation is filtered
away. Allocation, reset, maintenance and retirement belong to the surrounding protocol proof;
routes have identity ideal quantum action but retain their separate resource obligations. -/
namespace FormalRV.Compile.SystemEncoder

open Matrix FormalRV.System.SysProg FormalRV.QParamSpecSys
open FormalRV.Framework FormalRV.PauliRotation FormalRV.PPM.Prog
open SignedEncoderPrimitives SignedEncoderTableau

structure Block (n : Nat) where
  reg : Reg
  base : Nat

def wire {n : Nat} (b : Block n) (key : Lifetimes.Key) : Option (Fin (n + 2)) :=
  if key.1 = b.reg then
    if h : b.base ≤ key.2 ∧ key.2 < b.base + (n + 2) then
      some ⟨key.2 - b.base, by omega⟩
    else none
  else none

theorem wire_sound {n : Nat} (b : Block n) (key : Lifetimes.Key) (q : Fin (n + 2))
    (h : wire b key = some q) : key = (b.reg, b.base + q.val) := by
  unfold wire at h
  split at h
  next hr =>
    split at h
    next hb =>
      have hv := congrArg Fin.val (Option.some.inj h)
      apply Prod.ext
      · exact hr
      · dsimp at hv ⊢; omega
    · cases h
  · cases h

theorem wire_injective {n : Nat} (b : Block n) (a c : Lifetimes.Key) (q : Fin (n + 2))
    (ha : wire b a = some q) (hc : wire b c = some q) : a = c :=
  (wire_sound b a q ha).trans (wire_sound b c q hc).symm

inductive Token (n : Nat) where
  | single (q : Fin (n + 2)) (g : Single)
  | cnot (c t : Fin (n + 2)) (distinct : c ≠ t)
  | route (qs : List (Fin (n + 2)))

def singleCode : Nat → Option Single
  | 0 => some .h
  | 1 => some .s
  | 2 => some .x
  | 4 => some .sdg
  | _ => none

def tokenOf {n : Nat} (env : String → Nat) (b : Block n) (op : SysOp) :
    Option (Token n) := do
  if op.adaptive || !op.work.isEmpty || !op.consumes.isEmpty ||
      !op.reads.isEmpty || !op.writes.isEmpty || !SystemSurgery.annotationsValid op ||
      !Lifetimes.validSites env 1 op.qubits || decide (b.reg = .patch) then none
  else
    let qs ← (Lifetimes.keysOf env 1 op.qubits).mapM (wire b)
    match op.kind, qs with
    | .gate1q id, [q] => return .single q (← singleCode id)
    | .gate2q 0, [c, t] => if h : c ≠ t then some (.cnot c t h) else none
    | .route, qs => if qs.isEmpty || !decide qs.Nodup then none else some (.route qs)
    | _, _ => none

def tokenize {n : Nat} (env : String → Nat) (b : Block n) :
    List SysOp → Option (List (Token n))
  | [] => some []
  | op :: ops => do return (← tokenOf env b op) :: (← tokenize env b ops)

theorem tokenize_reject {n : Nat} (env : String → Nat) (b : Block n) (bad : SysOp)
    (h : tokenOf env b bad = none) (before after : List SysOp) :
    tokenize env b (before ++ bad :: after) = none := by
  induction before with
  | nil => simp [tokenize, h]
  | cons op before ih => simp [tokenize, ih]

def partner {n : Nat} (q : Fin (n + 2)) : Fin (n + 2) := if q = 0 then 1 else 0

theorem partner_distinct {n : Nat} (q : Fin (n + 2)) : q ≠ partner q := by
  unfold partner
  split
  · subst q
    intro h
    have := congrArg Fin.val h
    simp at this
  · assumption

def Token.instructions {n : Nat} : Token n → List (Instruction n)
  | .single q g => [⟨q, partner q, partner_distinct q, .control g⟩]
  | .cnot c t h => [⟨c, t, h, .cnot⟩]
  | .route _ => []

noncomputable def Token.operator {n : Nat} : Token n →
    Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ
  | .single q g => pad_u (n + 2) (n + 2 - q.val - 1) (gate g)
  | .cnot c t _ => applyMat (n + 2) (.CX c.val t.val)
  | .route _ => 1

theorem token_operator {n : Nat} (t : Token n) :
    SystemControlled.chronologicalProduct (t.instructions.map EncoderExecution.operator) =
      t.operator := by
  cases t <;> simp [Token.instructions, Token.operator, EncoderExecution.operator,
    SystemControlled.chronologicalProduct]

theorem word_operator {n : Nat} (ts : List (Token n)) :
    SystemControlled.chronologicalProduct
        ((ts.flatMap Token.instructions).map EncoderExecution.operator) =
      SystemControlled.chronologicalProduct (ts.map Token.operator) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons, List.map_append, SystemControlled.chronologicalProduct_append,
      token_operator, ih, List.map_cons, EncoderConjugation.product_cons]

theorem tokenize_exact {n : Nat} (env : String → Nat) (b : Block n)
    (ops : List SysOp) (ts : List (Token n)) (h : tokenize env b ops = some ts) :
    List.Forall₂ (fun op t ↦ tokenOf env b op = some t) ops ts := by
  induction ops generalizing ts with
  | nil => simp [tokenize] at h; subst ts; exact .nil
  | cons op ops ih =>
    obtain ⟨t, ht, hs⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail, htail, he⟩ := Option.bind_eq_some_iff.mp hs
    cases Option.some.inj he
    exact .cons ht (ih tail htail)

theorem check_sound {n : Nat} (code : FormalRV.QParamQEC.Syntax.CodeBlock)
    (ts : List (Token n))
    (h : EncoderCodeContract.check code (ts.flatMap Token.instructions) = true) :
    let v := SystemControlled.chronologicalProduct (ts.map Token.operator) *ᵥ
      EncoderZeroState.state (n + 2)
    star v ⬝ᵥ v = 1 ∧ ∃ ps, EncoderCodeContract.requested n code = some ps ∧
      ∀ p ∈ ps, SignedPauliMatrix.signedMatrix (n + 2) p *ᵥ v = v := by
  have hc := EncoderExecution.check_sound code (ts.flatMap Token.instructions) h
  unfold EncoderExecution.Conclusion at hc
  rwa [word_operator] at hc

def validate {n : Nat} (env : String → Nat) (b : Block n)
    (code : FormalRV.QParamQEC.Syntax.CodeBlock) (ops : List SysOp) : Bool :=
  match tokenize env b ops with
  | none => false
  | some ts => EncoderCodeContract.check code (ts.flatMap Token.instructions)

def Certified {n : Nat} (env : String → Nat) (b : Block n)
    (code : FormalRV.QParamQEC.Syntax.CodeBlock) (ops : List SysOp) : Prop :=
  ∃ ts, tokenize env b ops = some ts ∧
    List.Forall₂ (fun op t ↦ tokenOf env b op = some t) ops ts ∧
    (let v := SystemControlled.chronologicalProduct (ts.map Token.operator) *ᵥ
      EncoderZeroState.state (n + 2)
    star v ⬝ᵥ v = 1 ∧ ∃ ps, EncoderCodeContract.requested n code = some ps ∧
      ∀ p ∈ ps, SignedPauliMatrix.signedMatrix (n + 2) p *ᵥ v = v)

/-- Recognition and quantum checking share the entire supplied segment; every instruction has
an explicit recognized token and the resulting physical circuit satisfies its declared code. -/
theorem validate_sound {n : Nat} (env : String → Nat) (b : Block n)
    (code : FormalRV.QParamQEC.Syntax.CodeBlock) (ops : List SysOp)
    (h : validate env b code ops = true) :
    ∃ ts, tokenize env b ops = some ts ∧
      List.Forall₂ (fun op t ↦ tokenOf env b op = some t) ops ts ∧
      (let v := SystemControlled.chronologicalProduct (ts.map Token.operator) *ᵥ
        EncoderZeroState.state (n + 2)
      star v ⬝ᵥ v = 1 ∧ ∃ ps, EncoderCodeContract.requested n code = some ps ∧
        ∀ p ∈ ps, SignedPauliMatrix.signedMatrix (n + 2) p *ᵥ v = v) := by
  cases ht : tokenize env b ops with
  | none => simp [validate, ht] at h
  | some ts =>
    simp only [validate, ht] at h
    exact ⟨ts, rfl, tokenize_exact env b ops ts ht, check_sound code ts h⟩

#verify_clean wire_sound
#verify_clean wire_injective
#verify_clean tokenize_reject
#verify_clean partner_distinct
#verify_clean token_operator
#verify_clean word_operator
#verify_clean tokenize_exact
#verify_clean check_sound
#verify_clean validate_sound

end FormalRV.Compile.SystemEncoder
