/-
  FormalRV.Core.ControlCompile — the control-compiler SURFACE for `BaseUCom`.

  THE CLAIM BEING ORGANISED (not re-proved): the base alphabet {R, CNOT} is
  CLOSED under adding one control.  The compiler itself has been in the tree
  since the QPE port — REUSED here, never re-derived:

    `BaseUCom.control q : BaseUCom dim → BaseUCom dim`   (Core/UnitaryOps.lean:991)
       seq  c₁ c₂        ↦ seq (control q c₁) (control q c₂)
       app1 (R θ φ λ) t  ↦ controlled_R q t θ φ λ        (Core/UnitaryOps.lean:968 —
                            the Barenco/Nielsen–Chuang ABC decomposition WITH the
                            control-wire phase `Rz ((φ+λ)/2) q`; validated
                            numerically in .recycle_design/validate_control_abc.py,
                            including the negative control showing the phase arm
                            is load-bearing: dropping it fails exactly on the
                            cases with e^{i(φ+λ)/2} ≠ 1)
       app2 CNOT a b     ↦ CCX q a b                      (the proved 15-gate tree)
       app3 _            ↦ SKIP                            (vacuous: `BaseUnitary 3`
                                                            is uninhabited)

    TOTAL, structural, no fuel, no ancilla.

  ADEQUACY is already proved in `QPE/ControlledGates.lean:907`
  (`FormalRV.SQIRPort.uc_eval_control_eq_proj_decomp`):

      uc_eval (control q c) = pad_u dim q proj0 + pad_u dim q proj1 * uc_eval c

  under `q < dim`, `is_fresh q c`, `WellTyped dim c`.  Its support-list phrasing
  (`q ∉ u.support`) lives in `QPE/ControlCompileAdequacy.lean` — it cannot live
  here because layering rule R5 keeps `Core.*` imports inside `Core.*`, and the
  adequacy proof sits in `QPE/`.

  THIS file adds the pieces that were genuinely missing:
    §1  `UCom.support` — the wire footprint as a `List Nat`, plus the bridge
        `not_mem_support_iff_is_fresh` connecting `q ∉ u.support` to the
        `is_fresh` hypothesis the shipped adequacy theorem consumes.
    §2  Anti-vacuity: the compiled term is never the input term (constructor-
        level witness; the count-level version is `Resource/ControlCount.lean`).
    §3  THE FALSIFICATION WITNESS: with the control placed ON a support wire
        (`control 0 (Z 0)` at dim 1 — the `ctrl q (X q)` shape with a diagonal
        body, which keeps every non-CNOT step of the walk scalar) the projector
        formula is FALSE.  The freshness hypothesis is load-bearing, not decor.
-/
import FormalRV.Core.UnitaryOps
import FormalRV.Core.PadAction

namespace FormalRV.Framework

open BaseUCom

/-! ## §1 — the wire footprint `support`, and its bridge to `is_fresh` -/

/-- Wire footprint of a `UCom`, as a `List Nat` (with multiplicity; only
    membership is ever used).  `q ∉ u.support` is the hypothesis shape the
    control compiler's adequacy statement uses; the bridge to the repo's
    existing `is_fresh` predicate is `not_mem_support_iff_is_fresh`. -/
def UCom.support {U : Nat → Type} {dim : Nat} : UCom U dim → List Nat
  | UCom.seq a b      => a.support ++ b.support
  | UCom.app1 _ n     => [n]
  | UCom.app2 _ m n   => [m, n]
  | UCom.app3 _ a b c => [a, b, c]

@[simp] theorem UCom.support_seq {U : Nat → Type} {dim : Nat} (a b : UCom U dim) :
    (UCom.seq a b).support = a.support ++ b.support := rfl

@[simp] theorem UCom.support_app1 {U : Nat → Type} {dim : Nat} (u : U 1) (n : Nat) :
    (UCom.app1 u n : UCom U dim).support = [n] := rfl

@[simp] theorem UCom.support_app2 {U : Nat → Type} {dim : Nat} (u : U 2) (m n : Nat) :
    (UCom.app2 u m n : UCom U dim).support = [m, n] := rfl

/-- `q ∉ support u` is EXACTLY the freshness (`is_fresh q u`) that the shipped
    adequacy theorem `SQIRPort.uc_eval_control_eq_proj_decomp` consumes. -/
theorem not_mem_support_iff_is_fresh {dim : Nat} (q : Nat) (u : BaseUCom dim) :
    q ∉ u.support ↔ is_fresh q u := by
  induction u with
  | seq a b iha ihb =>
      show ¬(q ∈ a.support ++ b.support) ↔ is_fresh q a ∧ is_fresh q b
      rw [List.mem_append, not_or]
      exact and_congr iha ihb
  | app1 u n => simp [UCom.support, is_fresh]
  | app2 u m n => simp [UCom.support, is_fresh, not_or]
  | app3 u a b c => simp [UCom.support, is_fresh, not_or]

/-! ## §2 — anti-vacuity: the compiler is not the identity map -/

/-- The compiled term is a different term: controlling an `X` produces the
    6-gate `controlled_R` sequence, not the input gate.  (The generic count
    inequality `gateCountU u < gateCountU (control q u)` — every compile
    strictly grows the term, so `control q u ≠ u` for EVERY `u` — lives in
    `Resource/ControlCount.lean`, where the counters are allowed to live.) -/
theorem control_X_ne_X : (control 0 (X 1) : BaseUCom 2) ≠ X 1 := by
  intro h
  rw [show (X 1 : BaseUCom 2) = UCom.app1 (BaseUnitary.R Real.pi 0 Real.pi) 1 from rfl,
      control_app1_R] at h
  unfold controlled_R BaseUCom.Rz at h
  cases h

/-- The compiled CNOT arm IS the shipped named Toffoli tree (definitional; the
    named-gate content of the compiled term is then e.g. its 6 CNOTs — counted
    in `Resource/ControlCount.lean`). -/
theorem control_CNOT_eq_CCX (q m n : Nat) :
    (control q (CNOT m n) : BaseUCom 8) = CCX q m n := control_CNOT q m n

/-! ## §3 — the falsification witness: control ON a support wire

The adequacy formula
`uc_eval (control q u) = pad_u q proj0 + pad_u q proj1 * uc_eval u`
FAILS when `q ∈ u.support`.  Witness: `q = 0`, `u = Z 0`, `dim = 1` (the
`ctrl q (X q)` shape; the body is the diagonal `Z` so that every non-CNOT step
of the basis walk is a scalar).  Applied to |0⟩:

  the compiled circuit sends   |0⟩ ↦ |0⟩ + |1⟩   (the degenerate `CNOT 0 0`
  factor `pad_ctrl 1 0 0 σx = proj0 + proj1·σx` is the non-unitary matrix
  [[1,0],[1,0]], which the self-controlled walk exposes), while

  the projector formula sends  |0⟩ ↦ |0⟩.

Amplitude of |1⟩: 1 ≠ 0.  Hence the two matrices differ. -/

section FalsificationWitness

/-- |0⟩ on one qubit, as `f_to_vec`. -/
private noncomputable abbrev v0 : Matrix (Fin (2^1)) (Fin 1) ℂ :=
  f_to_vec 1 (fun _ => false)

/-- |1⟩ on one qubit, as `f_to_vec`. -/
private noncomputable abbrev v1 : Matrix (Fin (2^1)) (Fin 1) ℂ :=
  f_to_vec 1 (update (fun _ => false) 0 true)

private theorem h01 : (0 : Nat) < 1 := Nat.zero_lt_one

/-- The degenerate self-target CNOT sends |0⟩ to |0⟩ + |1⟩. -/
private theorem cnot00_v0 :
    uc_eval (CNOT 0 0 : BaseUCom 1) * v0 = v0 + v1 := by
  show pad_ctrl 1 0 0 σx * v0 = v0 + v1
  unfold pad_ctrl
  rw [Matrix.add_mul, Matrix.mul_assoc,
      pad_u_σx_on_f_to_vec 1 0 h01 (fun _ => false),
      pad_u_proj0_on_f_to_vec 1 0 h01 (fun _ => false),
      pad_u_proj1_on_f_to_vec 1 0 h01 (update (fun _ => false) 0 (!(fun _ => false) 0))]
  simp

/-- The degenerate self-target CNOT annihilates |1⟩. -/
private theorem cnot00_v1 :
    uc_eval (CNOT 0 0 : BaseUCom 1) * v1 = 0 := by
  show pad_ctrl 1 0 0 σx * v1 = 0
  unfold pad_ctrl
  rw [Matrix.add_mul, Matrix.mul_assoc,
      pad_u_σx_on_f_to_vec 1 0 h01 (update (fun _ => false) 0 true),
      pad_u_proj0_on_f_to_vec 1 0 h01 (update (fun _ => false) 0 true),
      pad_u_proj1_on_f_to_vec 1 0 h01
        (update (update (fun _ => false) 0 true) 0 (!(update (fun _ => false) 0 true) 0))]
  simp

/-- A diagonal `Rz θ` fixes |0⟩. -/
private theorem rz_v0 (θ : ℝ) :
    pad_u 1 0 (rotation 0 0 θ) * v0 = v0 := by
  rw [f_to_vec_Rz_proved 1 0 h01 θ (fun _ => false)]
  simp

/-- A diagonal `Rz θ` scales |1⟩ by `e^{iθ}`. -/
private theorem rz_v1 (θ : ℝ) :
    pad_u 1 0 (rotation 0 0 θ) * v1
      = Complex.exp ((θ : ℂ) * Complex.I) • v1 := by
  rw [f_to_vec_Rz_proved 1 0 h01 θ (update (fun _ => false) 0 true)]
  simp

/-- **The compiled self-controlled circuit's action on |0⟩** is |0⟩ + |1⟩. -/
private theorem lhs_action :
    uc_eval (control 0 (Z 0) : BaseUCom 1) * v0 = v0 + v1 := by
  rw [show (Z 0 : BaseUCom 1) = UCom.app1 (BaseUnitary.R 0 0 Real.pi) 0 from rfl,
      control_app1_R]
  unfold controlled_R BaseUCom.Rz BaseUCom.U_Rz
  simp only [uc_eval, ueval_r]
  -- normalize the two non-`Rz`-shaped rotation angles: -0/2 = 0 and 0/2 = 0
  rw [show ((-0 : ℝ)/2) = (0 : ℝ) by norm_num, show ((0 : ℝ)/2) = (0 : ℝ) by norm_num]
  -- right-associate onto the state and walk gate by gate
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc]
  rw [rz_v0 ((0 + Real.pi)/2), rz_v0 ((Real.pi - 0)/2), cnot00_v0,
      Matrix.mul_add, rz_v0 (-(0 + Real.pi)/2), rz_v1 (-(0 + Real.pi)/2),
      Matrix.mul_add, cnot00_v0, Matrix.mul_smul, cnot00_v1]
  simp only [smul_zero, add_zero, Matrix.mul_add]
  rw [rz_v0 0, rz_v1 0]
  simp

/-- **The projector formula's action on |0⟩** is |0⟩. -/
private theorem rhs_action :
    (pad_u 1 0 proj0 + pad_u 1 0 proj1 * uc_eval (Z 0 : BaseUCom 1)) * v0 = v0 := by
  have hz : uc_eval (Z 0 : BaseUCom 1) * v0 = v0 := by
    show pad_u 1 0 (rotation 0 0 Real.pi) * v0 = v0
    exact rz_v0 Real.pi
  rw [Matrix.add_mul, Matrix.mul_assoc, hz,
      pad_u_proj0_on_f_to_vec 1 0 h01 (fun _ => false),
      pad_u_proj1_on_f_to_vec 1 0 h01 (fun _ => false)]
  simp

/-- **THE FALSIFICATION WITNESS.**  At `q ∈ u.support` (here `q = 0`,
    `u = Z 0`) the projector-decomposition formula for the compiled control is
    FALSE.  So the `q ∉ u.support` (= `is_fresh q u`) hypothesis of the
    adequacy theorem is load-bearing. -/
theorem control_formula_fails_on_support_wire :
    uc_eval (control 0 (Z 0) : BaseUCom 1)
      ≠ pad_u 1 0 proj0 + pad_u 1 0 proj1 * uc_eval (Z 0 : BaseUCom 1) := by
  intro hEq
  have hact : v0 + v1 = v0 := by
    rw [← lhs_action, hEq, rhs_action]
  have hentry : (v0 + v1) ⟨1, by norm_num⟩ ⟨0, by norm_num⟩
      = v0 ⟨1, by norm_num⟩ ⟨0, by norm_num⟩ := by rw [hact]
  rw [Matrix.add_apply] at hentry
  simp only [v0, v1, f_to_vec_apply, funbool_to_nat_succ, funbool_to_nat_zero,
             update_eq] at hentry
  norm_num at hentry

/-- The wire of the witness IS in the body's support (the hypothesis the
    witness violates, checked syntactically). -/
theorem witness_wire_mem_support : 0 ∈ (Z 0 : BaseUCom 1).support := by
  simp [BaseUCom.Z]

end FalsificationWitness

/-! ## §4 — the `Com`-level control compile `Com.control?` (the `.ctrl`-arm engine)

`Circ.toBaseCom` lowers into `BaseCom = Com BaseUnitary`, whose measurement-free part
is trees of `cskip` / `embedU` / `useq`.  The general `.ctrl` arm therefore needs a
control compile at the `Com` level.  ⚠ It is deliberately NOT "extract the composite
unitary, control it, re-embed": the shipped extractor maps `Com.cskip` to `SKIP = ID 0`
— a GATE AT WIRE 0 (QuantumGate.lean:138) — and every unrolled loop lowers with a
`cskip` seed, so the whole-body route puts a phantom wire-0 into every loop's support
and `control 0 SKIP` contains the degenerate `CNOT 0 0` (the §3 witness's non-unitary
matrix).  Validated numerically: `.recycle_design/validate_ctrl_arm_rewire.py` (N1a/N1b:
the whole-body route is NON-UNITARY at control wire 0 over any `cskip`-carrying body and
agrees with the per-leaf compile everywhere else).

So the compile is HOMOMORPHIC: `cskip ↦ cskip` (controlled nothing is nothing), each
`embedU` payload goes through `BaseUCom.control` GUARDED by the adequacy hypothesis
`c ∉ u.support` made syntactic (§3 exhibits the formula's failure on a support wire, so
the guard is load-bearing, not defensive), `useq` maps through, and `meas` is REFUSED —
a controlled measurement is not a controlled unitary.

⚠⚠ ADEQUACY IS OPEN, AND THE FILE THIS USED TO CITE DOES NOT EXIST.  The sentence here read
"Adequacy (the projector formula for the compiled term) lives downstream where the extractor
is visible (`FormalRV/QParam/CtrlRewire.lean`)".  Checked 2026-08-14: **`FormalRV/QParam/CtrlRewire.lean`
has never existed**, and neither does the regression `FormalRV.QParam.ExD.ctrl_rewire_regression`
that `GateLangLower.lean:134-135` cited beside it — the two strings occurred nowhere but in the
two comments, each pointing at the other's subject.  This section is the compiler and its
syntax-level lemmas, and that is ALL that is proved HERE.

✅★★★★★ **ADEQUACY LANDED LATER — AMENDED 2026-08-29.**  The paragraph above ended *"no theorem
anywhere says the term `Com.control? c C` MEANS the controlled channel of `C`.  Do not cite this
compile as adequate."*  That was true when written and is now FALSE:
`FormalRV/QParamSpec/Corpus/Shor/ControlMatrixLift.lean` proves it —

    Com.control? q C = some C'  →  ∀ ρ, c_eval C' ρ = M ρ Mᴴ,
      M = pad_u dim q proj0 + pad_u dim q proj1 * comMat C

(`comMat_control?`, `channelDecomp_control?`, `c_eval_control?_eq`), by induction over `BaseCom`
bottoming out in `SQIRPort.control_compile_adequate` at the leaves.  Freshness (`q ∉ support`) and
measurement-freeness are DERIVED from the compile, not assumed — the only hypotheses are `q < dim`,
the compile itself, and `Com.LeafWT C`.

⚠ It is stated on `comMat`, NOT on `SignedCircBridge.comUnitary`, and that is load-bearing:
`comUnitary Com.cskip = BaseUCom.SKIP = ID 0` is a gate AT WIRE 0, so freshness would be
UNSATISFIABLE at `q = 0` over any `cskip`-carrying body — i.e. over every unrolled loop.
`comMat Com.cskip = 1` names no wire.  (This is the trap §4's own note records at :228.)
⚠ The layering rule that keeps the proof out of `Core.*` is unchanged; only this claim is. -/

/-- Wire footprint of the `embedU` LEAVES of a `Com` (the wires a control compile must
    avoid).  ⚠ Unlike the extracted unitary's support, a `cskip` contributes NOTHING —
    that is the whole point (no phantom wire 0 from the extractor's `cskip ↦ SKIP`). -/
def Com.leafWires {dim : Nat} : BaseCom dim → List Nat
  | Com.cskip => []
  | Com.embedU u => u.support
  | Com.useq a b => a.leafWires ++ b.leafWires
  | Com.meas _ a b => a.leafWires ++ b.leafWires

@[simp] theorem Com.leafWires_cskip {dim : Nat} :
    (Com.cskip : BaseCom dim).leafWires = [] := rfl

@[simp] theorem Com.leafWires_embedU {dim : Nat} (u : BaseUCom dim) :
    (Com.embedU u).leafWires = u.support := rfl

@[simp] theorem Com.leafWires_useq {dim : Nat} (a b : BaseCom dim) :
    (Com.useq a b).leafWires = a.leafWires ++ b.leafWires := rfl

/-- Every `embedU` payload is well-typed.  The per-leaf hypothesis the compiled term's
    adequacy consumes (`UCom.WellTyped` per leaf; `cskip` demands nothing). -/
def Com.LeafWT {dim : Nat} : BaseCom dim → Prop
  | Com.cskip => True
  | Com.embedU u => UCom.WellTyped dim u
  | Com.useq a b => a.LeafWT ∧ b.LeafWT
  | Com.meas _ a b => a.LeafWT ∧ b.LeafWT

/-- **THE `Com`-LEVEL CONTROL COMPILE.**  Per-leaf `BaseUCom.control`, guarded per leaf
    by the adequacy hypothesis `c ∉ u.support`; `cskip ↦ cskip`; `meas ↦ none`
    (controlled measurement is not a controlled unitary — refusing is the semantics). -/
noncomputable def Com.control? {dim : Nat} (c : Nat) : BaseCom dim → Option (BaseCom dim)
  | Com.cskip => some Com.cskip
  | Com.embedU u =>
      if c ∈ u.support then none else some (Com.embedU (control c u))
  | Com.useq a b =>
      match Com.control? c a, Com.control? c b with
      | some a', some b' => some (Com.useq a' b')
      | _, _ => none
  | Com.meas _ _ _ => none

@[simp] theorem Com.control?_cskip {dim : Nat} (c : Nat) :
    Com.control? c (Com.cskip : BaseCom dim) = some Com.cskip := rfl

@[simp] theorem Com.control?_meas {dim : Nat} (c n : Nat) (a b : BaseCom dim) :
    Com.control? c (Com.meas n a b) = none := rfl

theorem Com.control?_embedU_of_not_mem {dim : Nat} (c : Nat) (u : BaseUCom dim)
    (h : c ∉ u.support) :
    Com.control? c (Com.embedU u) = some (Com.embedU (control c u)) := by
  simp [Com.control?, h]

theorem Com.control?_embedU_of_mem {dim : Nat} (c : Nat) (u : BaseUCom dim)
    (h : c ∈ u.support) : Com.control? c (Com.embedU u) = none := by
  simp [Com.control?, h]

theorem Com.control?_useq {dim : Nat} (c : Nat) {a b a' b' : BaseCom dim}
    (ha : Com.control? c a = some a') (hb : Com.control? c b = some b') :
    Com.control? c (Com.useq a b) = some (Com.useq a' b') := by
  show (match Com.control? c a, Com.control? c b with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) = _
  rw [ha, hb]

theorem Com.control?_useq_inv {dim : Nat} (c : Nat) {a b : BaseCom dim} {C : BaseCom dim}
    (h : Com.control? c (Com.useq a b) = some C) :
    ∃ a' b', Com.control? c a = some a' ∧ Com.control? c b = some b'
      ∧ C = Com.useq a' b' := by
  have h' : (match Com.control? c a, Com.control? c b with
             | some x, some y => some (Com.useq x y)
             | _, _ => none) = some C := h
  cases ha : Com.control? c a with
  | none => rw [ha] at h'; exact absurd h' (by simp)
  | some a' =>
    cases hb : Com.control? c b with
    | none => rw [ha, hb] at h'; exact absurd h' (by simp)
    | some b' =>
      rw [ha, hb] at h'
      exact ⟨a', b', rfl, rfl, (Option.some.inj h').symm⟩

/-! ### §4.1 The support algebra of the compiled term -/

/-- A `UCom`'s support is never empty — every constructor names a wire.  (This is why a
    compiled leaf that contributes `c` to the footprint certifies the SOURCE had a leaf.) -/
theorem UCom.support_ne_nil {U : Nat → Type} {dim : Nat} :
    ∀ u : UCom U dim, u.support ≠ [] := by
  intro u
  induction u with
  | seq a b iha _ =>
      intro h
      rcases List.append_eq_nil_iff.mp h with ⟨h1, _⟩
      exact iha h1
  | app1 _ _ => intro h; cases h
  | app2 _ _ _ => intro h; cases h
  | app3 _ _ _ _ => intro h; cases h

/-- The shipped 15-gate `CCX` tree touches only its three named wires. -/
theorem mem_support_CCX {dim : Nat} (a b c w : Nat)
    (hw : w ∈ (CCX a b c : BaseUCom dim).support) : w = a ∨ w = b ∨ w = c := by
  simp only [BaseUCom.CCX, BaseUCom.H, BaseUCom.CNOT, BaseUCom.T, BaseUCom.TDAG,
    UCom.support, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  tauto

/-- **The compiler adds only the control wire**: the support of `control c u` is inside
    `c :: u.support`.  (R-arm: `controlled_R c t …` touches `{c, t}`; CNOT-arm: the CCX
    tree touches `{c, m, n}`; `seq` distributes.) -/
theorem support_control_subset {dim : Nat} (c : Nat) :
    ∀ (u : BaseUCom dim) (w : Nat), w ∈ (control c u).support → w = c ∨ w ∈ u.support := by
  intro u
  induction u with
  | seq a b iha ihb =>
      intro w hw
      rw [control_seq] at hw
      rcases List.mem_append.mp hw with h | h
      · rcases iha w h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (List.mem_append_left _ h')
      · rcases ihb w h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (List.mem_append_right _ h')
  | app1 u t =>
      cases u with
      | R θ φ lam =>
        intro w hw
        rw [control_app1_R] at hw
        simp only [controlled_R, BaseUCom.Rz, BaseUCom.U_Rz, BaseUCom.CNOT, UCom.support,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
        simp only [UCom.support_app1, List.mem_singleton]
        tauto
  | app2 u m n =>
      cases u
      intro w hw
      have hw' : w ∈ (CCX c m n : BaseUCom dim).support := hw
      rcases mem_support_CCX c m n w hw' with h | h | h
      · exact Or.inl h
      · exact Or.inr (by simp [BaseUCom.CNOT, UCom.support, h])
      · exact Or.inr (by simp [BaseUCom.CNOT, UCom.support, h])
  | app3 u _ _ _ => intro w hw; cases u

/-- **The compiled term's leaf footprint** is inside `c ::` the input's — and a compiled
    leaf carrying `c` certifies the INPUT had a leaf (so `c` cannot appear out of thin
    air over a leafless, i.e. gate-free, body). -/
theorem Com.leafWires_control? {dim : Nat} (c : Nat) :
    ∀ (C C' : BaseCom dim), Com.control? c C = some C' →
      ∀ w ∈ C'.leafWires, (w = c ∧ C.leafWires ≠ []) ∨ w ∈ C.leafWires := by
  intro C
  induction C with
  | cskip =>
      intro C' h w hw
      have : C' = Com.cskip := (Option.some.inj h).symm
      subst this
      exact absurd hw (by simp)
  | embedU u =>
      intro C' h w hw
      by_cases hm : c ∈ u.support
      · rw [Com.control?_embedU_of_mem c u hm] at h; exact absurd h (by simp)
      · rw [Com.control?_embedU_of_not_mem c u hm] at h
        have : C' = Com.embedU (control c u) := (Option.some.inj h).symm
        subst this
        rcases support_control_subset c u w hw with h' | h'
        · exact Or.inl ⟨h', by simpa using UCom.support_ne_nil u⟩
        · exact Or.inr (by simpa using h')
  | useq a b iha ihb =>
      intro C' h w hw
      obtain ⟨a', b', ha, hb, rfl⟩ := Com.control?_useq_inv c h
      rcases List.mem_append.mp (by simpa using hw) with h' | h'
      · rcases iha a' ha w h' with ⟨rfl, hne⟩ | hmem
        · refine Or.inl ⟨rfl, ?_⟩
          intro hnil
          exact hne (List.append_eq_nil_iff.mp (by simpa using hnil)).1
        · exact Or.inr (by simp [hmem])
      · rcases ihb b' hb w h' with ⟨rfl, hne⟩ | hmem
        · refine Or.inl ⟨rfl, ?_⟩
          intro hnil
          exact hne (List.append_eq_nil_iff.mp (by simpa using hnil)).2
        · exact Or.inr (by simp [hmem])
  | meas n a b _ _ => intro C' h; exact absurd h (by simp)

end FormalRV.Framework
