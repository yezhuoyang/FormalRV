import FormalRV.Core.Gate
import FormalRV.Core.PadAction
import FormalRV.Arithmetic.GateToUCom
import FormalRV.Verifier.ProofGate  -- for `#verify_clean` (Lean-only; no FormalRV deps, no cycle)

/-!
# Basis-state correctness primitives for Gate-IR circuits

This module bridges the `Gate` IR to classical basis-state semantics in the `f_to_vec` infrastructure,
so that an arithmetic circuit's correctness can be stated as: on classical input `f : Nat → Bool`, the
circuit produces the basis state of the expected output. It proves the per-gate actions
`gate_ccx_acts_on_basis`, `gate_cx_acts_on_basis` and `gate_x_acts_on_basis`, their involutions, and
`gate_seq_acts_on_basis`, and defines the Boolean-function semantics `Gate.applyNat`. The adapter
`uc_eval_toUCom_acts_on_basis` shows that for a well-typed `g` the matrix `uc_eval (Gate.toUCom dim g)`
sends `f_to_vec dim f` to `f_to_vec dim (Gate.applyNat g f)`, and `Gate.applyNat_oob` shows that positions
at or above `dim` are untouched. It also holds the generic lemmas `f_to_vec_congr` and
`funbool_to_nat_agree`.
-/

namespace FormalRV.Arithmetic

open FormalRV.Framework
open FormalRV.Framework.Gate

/-! ## CCX (Toffoli) classical-state action

    Bridges `Gate.CCX a b c`'s `uc_eval`-derived matrix to the
    Toffoli-on-basis-state semantics. Foundational: every Gate-IR
    circuit using CCX as a primitive can reduce its classical-input
    behavior to this lemma + sequential composition. -/

/-- A `Gate.CCX a b c` applied to a classical basis state `f_to_vec
    dim f` XORs the AND of bits `a` and `b` into bit `c`. This is the
    Gate-IR-level statement of the Toffoli's classical action,
    derived from `Framework.PadAction.f_to_vec_CCX_proved` via
    `Gate.toUCom_CCX`. -/
theorem gate_ccx_acts_on_basis (dim a b c : Nat)
    (ha : a < dim) (hb : b < dim) (hc : c < dim)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : Nat → Bool) :
    uc_eval (Gate.toUCom dim (Gate.CCX a b c)) * f_to_vec dim f
      = f_to_vec dim (update f c (xor (f c) (f a && f b))) := by
  rw [Gate.toUCom_CCX]
  exact f_to_vec_CCX_proved dim a b c ha hb hc hab hac hbc f

/-- Symmetric variant: CCX is unchanged by swapping controls. Just a
    notational convenience using `Bool.and_comm`. -/
theorem gate_ccx_acts_on_basis_symm (dim a b c : Nat)
    (ha : a < dim) (hb : b < dim) (hc : c < dim)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : Nat → Bool) :
    uc_eval (Gate.toUCom dim (Gate.CCX a b c)) * f_to_vec dim f
      = f_to_vec dim (update f c (xor (f c) (f b && f a))) := by
  rw [gate_ccx_acts_on_basis dim a b c ha hb hc hab hac hbc f]
  rw [Bool.and_comm]

/-! ## CX (CNOT) classical-state action -/

/-- A `Gate.CX c t` applied to a classical basis state XORs bit `c`
    into bit `t`. Derived from `Framework.PadAction.f_to_vec_CNOT_proved`. -/
theorem gate_cx_acts_on_basis (dim c t : Nat)
    (hc : c < dim) (ht : t < dim) (hct : c ≠ t) (f : Nat → Bool) :
    uc_eval (Gate.toUCom dim (Gate.CX c t)) * f_to_vec dim f
      = f_to_vec dim (update f t (xor (f t) (f c))) := by
  rw [Gate.toUCom_CX]
  -- `f_to_vec_CNOT_proved` has signature (n i j : Nat) so dim corresponds
  -- to its `n` parameter (the total number of qubits).
  exact f_to_vec_CNOT_proved dim c t f hc ht hct

/-! ## X (bit-flip) classical-state action

    A 2-line lift of `f_to_vec_X_uc_eval` via `Gate.toUCom_X`. Useful
    for bit-step proofs where X gates pre-XOR carry bits into next-bit
    operands. -/

/-- A `Gate.X n` applied to a classical basis state flips bit `n`.
    Derived from `Framework.PadAction.f_to_vec_X_uc_eval`. -/
theorem gate_x_acts_on_basis (dim n : Nat) (h : n < dim) (f : Nat → Bool) :
    uc_eval (Gate.toUCom dim (Gate.X n)) * f_to_vec dim f
      = f_to_vec dim (update f n (!f n)) := by
  rw [Gate.toUCom_X]
  exact f_to_vec_X_uc_eval dim n h f

/-! ## CX involution on basis states

    A pair of identical CX gates is the identity on classical basis
    states. Useful for proving that the explicit reverse-cascade in
    `prefix_and_uncompute` undoes the forward cascade. -/

/-- Applying `Gate.CX c t` twice to a classical basis state restores
    the original state. SQIR/SQIR/Equivalences.v line 109 analog
    (CNOT involution) lifted to the Gate IR / basis-action level.
    Direct lift of `f_to_vec_CNOT_CNOT` from
    `FormalRV/Core/PadAction/PadActionGateEntry/CompositionalInverseIdentities.lean`. -/
theorem gate_cx_cx_id_on_basis (dim c t : Nat)
    (hc : c < dim) (ht : t < dim) (hct : c ≠ t) (f : Nat → Bool) :
    uc_eval (Gate.toUCom dim (Gate.seq (Gate.CX c t) (Gate.CX c t)))
      * f_to_vec dim f
      = f_to_vec dim f := by
  rw [Gate.toUCom_seq, Gate.toUCom_CX]
  exact f_to_vec_CNOT_CNOT dim c t hc ht hct f

/-- Applying `Gate.CCX a b c` twice to a classical basis state restores
    the original state. SQIR analog: CCX is self-inverse (Toffoli is
    an involution). Direct lift of `f_to_vec_CCX_involutive` via
    `Matrix.mul_assoc` (the SQIR form takes nested multiplication;
    our Gate.seq form takes a single composed CCX-CCX product). -/
theorem gate_ccx_ccx_id_on_basis (dim a b c : Nat)
    (ha : a < dim) (hb : b < dim) (hc : c < dim)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : Nat → Bool) :
    uc_eval (Gate.toUCom dim (Gate.seq (Gate.CCX a b c) (Gate.CCX a b c)))
      * f_to_vec dim f
      = f_to_vec dim f := by
  rw [Gate.toUCom_seq, Gate.toUCom_CCX]
  -- uc_eval (seq c₁ c₂) = uc_eval c₂ * uc_eval c₁; for matched gates
  -- this is uc_eval CCX * uc_eval CCX. Re-associate to match
  -- f_to_vec_CCX_involutive's nested-mul form.
  show uc_eval (BaseUCom.CCX a b c : BaseUCom dim) *
         uc_eval (BaseUCom.CCX a b c)
       * f_to_vec dim f = f_to_vec dim f
  rw [Matrix.mul_assoc]
  exact f_to_vec_CCX_involutive dim a b c ha hb hc hab hac hbc f

/-- Applying `Gate.X n` twice to a classical basis state restores the
    original state. SQIR/SQIR/Equivalences.v line 68 analog (X_X_id)
    lifted to the Gate IR / basis-action level. Direct lift of
    `f_to_vec_X_X` from
    `FormalRV/Core/PadAction/PadActionGateEntry/CompositionalInverseIdentities.lean`. Completes the
    three-gate involution family (X, CX, CCX). -/
theorem gate_x_x_id_on_basis (dim n : Nat) (h : n < dim) (f : Nat → Bool) :
    uc_eval (Gate.toUCom dim (Gate.seq (Gate.X n) (Gate.X n)))
      * f_to_vec dim f
      = f_to_vec dim f := by
  rw [Gate.toUCom_seq, Gate.toUCom_X]
  exact f_to_vec_X_X dim n h f

/-! ## Sequential composition propagation

    The core compositional lemma: if `g₁` takes `f` to `f'` on basis
    states and `g₂` takes `f'` to `f''`, then `Gate.seq g₁ g₂` takes
    `f` to `f''`. Enables inductive correctness proofs over `Gate.seq`
    chains. -/

/-- Sequential composition acts on basis states by composing the per-
    gate basis-state functions. Derived from `uc_eval_seq` (right-to-
    left matrix multiplication on `seq`). -/
theorem gate_seq_acts_on_basis (dim : Nat) (g₁ g₂ : Gate)
    (f g h : Nat → Bool)
    (h₁ : uc_eval (Gate.toUCom dim g₁) * f_to_vec dim f = f_to_vec dim g)
    (h₂ : uc_eval (Gate.toUCom dim g₂) * f_to_vec dim g = f_to_vec dim h) :
    uc_eval (Gate.toUCom dim (Gate.seq g₁ g₂)) * f_to_vec dim f
      = f_to_vec dim h := by
  rw [Gate.toUCom_seq]
  show uc_eval (Gate.toUCom dim g₂) * uc_eval (Gate.toUCom dim g₁)
        * f_to_vec dim f = f_to_vec dim h
  rw [Matrix.mul_assoc, h₁, h₂]

/-! ## Structural Gate → BaseUCom → basis-state adapter

The single reusable bridge from the Gate IR's Boolean-function
semantics (a transformation `Nat → Bool → Nat → Bool`) to the
matrix-level `uc_eval (Gate.toUCom dim g) * f_to_vec dim f` form
required by `MultiplyCircuitProperty` (SQIR's modular-multiplier
axiom `f_modmult_circuit_MMI`).

Without this adapter, every arithmetic-circuit correctness proof must
hand-roll the structural induction (X, CX, CCX, seq) when lifting from
the Boolean update-based per-gate lemmas to the basis-state action.
With this adapter, any Gate IR circuit `g` whose Boolean-function
behaviour `Gate.applyNat g` is known can be promoted directly to the
`uc_eval`/`basis_vector` form `MultiplyCircuitProperty` demands. -/

/-- Boolean-function semantics of a `Gate` IR term as a transformation
on `Nat → Bool` (the function-form parallel of
`Framework.Semantics.apply` on `Fin n → Bool`). Uses the project's
local `Framework.update`, matching `gate_*_acts_on_basis` exactly. -/
def Gate.applyNat : Gate → (Nat → Bool) → (Nat → Bool)
  | Gate.I,         f => f
  | Gate.X q,       f => update f q (!f q)
  | Gate.CX c t,    f => update f t (xor (f t) (f c))
  | Gate.CCX a b c, f => update f c (xor (f c) (f a && f b))
  | Gate.seq g₁ g₂, f => Gate.applyNat g₂ (Gate.applyNat g₁ f)

@[simp] theorem Gate.applyNat_I (f : Nat → Bool) :
    Gate.applyNat Gate.I f = f := rfl

@[simp] theorem Gate.applyNat_X (q : Nat) (f : Nat → Bool) :
    Gate.applyNat (Gate.X q) f = update f q (!f q) := rfl

@[simp] theorem Gate.applyNat_CX (c t : Nat) (f : Nat → Bool) :
    Gate.applyNat (Gate.CX c t) f
      = update f t (xor (f t) (f c)) := rfl

@[simp] theorem Gate.applyNat_CCX (a b c : Nat) (f : Nat → Bool) :
    Gate.applyNat (Gate.CCX a b c) f
      = update f c (xor (f c) (f a && f b)) := rfl

@[simp] theorem Gate.applyNat_seq (g₁ g₂ : Gate) (f : Nat → Bool) :
    Gate.applyNat (Gate.seq g₁ g₂) f
      = Gate.applyNat g₂ (Gate.applyNat g₁ f) := rfl

/-- **The Gate → BaseUCom → basis-state adapter.** For any well-typed
`Gate` IR term `g`, the matrix action of `uc_eval (Gate.toUCom dim g)`
on the classical basis state `f_to_vec dim f` equals the basis state
of `Gate.applyNat g f`. Proved by structural induction on `g`, using
the per-gate basis action lemmas plus
`gate_seq_acts_on_basis` for composition.

**Usage path to `f_modmult_circuit_MMI`**: given a modular
multiplier `g_modmult : Gate` with a Boolean-function correctness
theorem `Gate.applyNat g_modmult (encode_pair x 0) = encode_pair (a*x%N) 0`,
combine with this adapter and `f_to_vec_eq_basis_padEquiv` (in
`FormalRV/Core/PadAction/PadActionGateEntry/EntryFormulaAndBasisAction.lean`) to obtain the
`uc_eval ... * basis_vector ... = basis_vector ...` shape that
`MultiplyCircuitProperty` requires. -/
theorem uc_eval_toUCom_acts_on_basis (dim : Nat) (g : Gate)
    (h_wt : Gate.WellTyped dim g) (f : Nat → Bool) :
    uc_eval (Gate.toUCom dim g) * f_to_vec dim f
      = f_to_vec dim (Gate.applyNat g f) := by
  induction g generalizing f with
  | I =>
      show uc_eval (BaseUCom.ID 0 : BaseUCom dim) * f_to_vec dim f
        = f_to_vec dim f
      rw [uc_eval_ID_eq_one h_wt, Matrix.one_mul]
  | X q =>
      exact gate_x_acts_on_basis dim q h_wt f
  | CX c t =>
      obtain ⟨hc, ht, hct⟩ := h_wt
      exact gate_cx_acts_on_basis dim c t hc ht hct f
  | CCX a b c =>
      obtain ⟨ha, hb, hc, hab, hac, hbc⟩ := h_wt
      exact gate_ccx_acts_on_basis dim a b c ha hb hc hab hac hbc f
  | seq g₁ g₂ ih₁ ih₂ =>
      obtain ⟨hwt₁, hwt₂⟩ := h_wt
      exact gate_seq_acts_on_basis dim g₁ g₂
        f (Gate.applyNat g₁ f) (Gate.applyNat g₂ (Gate.applyNat g₁ f))
        (ih₁ hwt₁ f) (ih₂ hwt₂ (Gate.applyNat g₁ f))

/-- **Index-form Gate → BaseUCom → basis_vector adapter** (the
`MultiplyCircuitProperty`-shaped specialisation).  Given:
* a well-typed `Gate` term `g`,
* a Boolean bit-function `f` that encodes some input as the basis
  state at `inputIndex`, and
* the fact that `Gate.applyNat g f` re-encodes the output as the
  basis state at `outputIndex`,

the matrix action of `uc_eval (Gate.toUCom dim g)` on
`basis_vector (2^dim) inputIndex` yields exactly
`basis_vector (2^dim) outputIndex`.  This is precisely the shape of
`MultiplyCircuitProperty`'s `uc_eval c (basis_vector …) =
basis_vector …` clause; downstream, supply
`inputIndex := x * 2^anc`, `outputIndex := (a * x % N) * 2^anc`, and a
Boolean encoding `f` of `x` in the data register with the ancilla
zeroed. -/
theorem toUCom_acts_on_basis_of_applyNat_index
    {dim : Nat} {g : Gate}
    (h_wt : Gate.WellTyped dim g)
    (inputIndex outputIndex : Nat) (f : Nat → Bool)
    (h_input : f_to_vec dim f = basis_vector (2^dim) inputIndex)
    (h_output : f_to_vec dim (Gate.applyNat g f)
                  = basis_vector (2^dim) outputIndex) :
    uc_eval (Gate.toUCom dim g) * basis_vector (2^dim) inputIndex
      = basis_vector (2^dim) outputIndex := by
  rw [← h_input, uc_eval_toUCom_acts_on_basis dim g h_wt f, h_output]

/-- **Out-of-range preservation of `Gate.applyNat`.** For a `Gate`
that is well-typed at `dim` qubits, `Gate.applyNat g f i = f i` for
every position `i ≥ dim`.  In other words, the gate's Boolean
semantics only touches positions `< dim`; any position beyond the
declared dimension is fixed.

Proved by induction on `g`:
* `I`: identity, trivial.
* `X q`, `CX c t`, `CCX a b c`: `update f _ _ i = f i` whenever `i`
  differs from the updated index, which follows from `i ≥ dim` and
  the corresponding bound from `Gate.WellTyped`.
* `seq g₁ g₂`: chain the two inductive hypotheses.

This is the bit-level analogue of "the gate matrix is padded with
identity on the OOB qubits"; used downstream to satisfy the
out-of-range branch of `eq_encodeDataZeroAnc_of_data_anc_oob` for
modular-multiplier circuits. -/
theorem Gate.applyNat_oob
    {dim : Nat} {g : Gate}
    (h_wt : Gate.WellTyped dim g)
    (f : Nat → Bool)
    {i : Nat} (hi : dim ≤ i) :
    Gate.applyNat g f i = f i := by
  induction g generalizing f with
  | I => rfl
  | X q =>
      have hq : q < dim := h_wt
      have h_neq : i ≠ q := by omega
      rw [Gate.applyNat_X]
      exact update_neq f q i (!f q) h_neq
  | CX c t =>
      obtain ⟨_, ht, _⟩ := h_wt
      have h_neq : i ≠ t := by omega
      rw [Gate.applyNat_CX]
      exact update_neq f t i (xor (f t) (f c)) h_neq
  | CCX a b c =>
      obtain ⟨_, _, hc, _, _, _⟩ := h_wt
      have h_neq : i ≠ c := by omega
      rw [Gate.applyNat_CCX]
      exact update_neq f c i (xor (f c) (f a && f b)) h_neq
  | seq g₁ g₂ ih₁ ih₂ =>
      obtain ⟨hwt₁, hwt₂⟩ := h_wt
      show Gate.applyNat g₂ (Gate.applyNat g₁ f) i = f i
      rw [ih₂ hwt₂ (Gate.applyNat g₁ f)]
      exact ih₁ hwt₁ f

/-- **Input locality.**  A `dim`-well-typed gate's action on every qubit `< dim` depends ONLY on the
    input restricted to `[0, dim)` — it never reads or writes outside its declared register. -/
theorem applyNat_congr_lt (dim : Nat) :
    ∀ (g : Gate), Gate.WellTyped dim g → ∀ (f f' : Nat → Bool),
      (∀ p, p < dim → f p = f' p) → ∀ q, q < dim → Gate.applyNat g f q = Gate.applyNat g f' q := by
  intro g h_wt f f' hagree
  induction g generalizing f f' with
  | I => intro p hp; exact hagree p hp
  | X q =>
      have hq : q < dim := h_wt
      intro p hp
      show update f q (!f q) p = update f' q (!f' q) p
      by_cases hpq : p = q
      · rw [hpq, update_eq, update_eq, hagree q hq]
      · rw [update_neq f q p _ hpq, update_neq f' q p _ hpq]
        exact hagree p hp
  | CX c t =>
      obtain ⟨hc, ht, _⟩ := h_wt
      intro p hp
      show update f t (xor (f t) (f c)) p = update f' t (xor (f' t) (f' c)) p
      by_cases hpt : p = t
      · rw [hpt, update_eq, update_eq, hagree t ht, hagree c hc]
      · rw [update_neq f t p _ hpt, update_neq f' t p _ hpt]
        exact hagree p hp
  | CCX a b c =>
      obtain ⟨ha, hb, hc, _, _, _⟩ := h_wt
      intro p hp
      show update f c (xor (f c) (f a && f b)) p
        = update f' c (xor (f' c) (f' a && f' b)) p
      by_cases hpc : p = c
      · rw [hpc, update_eq, update_eq, hagree a ha, hagree b hb, hagree c hc]
      · rw [update_neq f c p _ hpc, update_neq f' c p _ hpc]
        exact hagree p hp
  | seq g₁ g₂ ih₁ ih₂ =>
      obtain ⟨hwt₁, hwt₂⟩ := h_wt
      intro p hp
      show Gate.applyNat g₂ (Gate.applyNat g₁ f) p
         = Gate.applyNat g₂ (Gate.applyNat g₁ f') p
      exact ih₂ hwt₂ (Gate.applyNat g₁ f) (Gate.applyNat g₁ f')
              (fun i hi => ih₁ hwt₁ f f' hagree i hi) p hp

/-- `CX` is self-inverse (under `c ≠ t`): the control is preserved, so the target
    is XOR-ed with the same control bit twice. -/
theorem applyNat_CX_involution (c t : Nat) (h : c ≠ t) (f : Nat → Bool) :
    Gate.applyNat (Gate.CX c t) (Gate.applyNat (Gate.CX c t) f) = f := by
  show update (update f t (xor (f t) (f c))) t
      (xor ((update f t (xor (f t) (f c))) t) ((update f t (xor (f t) (f c))) c)) = f
  rw [update_eq, update_neq f t c (xor (f t) (f c)) h,
      Bool.xor_assoc, Bool.xor_self, Bool.xor_false, update_idem, update_self]

end FormalRV.Arithmetic


#verify_clean FormalRV.Framework.funbool_to_nat_agree
