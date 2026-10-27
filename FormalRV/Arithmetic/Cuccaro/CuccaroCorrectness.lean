import FormalRV.Core.Gate
import FormalRV.Core.Boolean
import FormalRV.Arithmetic.Cuccaro.Cuccaro
import FormalRV.Arithmetic.Correctness
import FormalRV.Arithmetic.GateToUCom

/-!
# Bit-level semantics of the Cuccaro MAJ and UMA gadgets

This module proves the semantics of `cuccaro_MAJ` and `cuccaro_UMA` against `Gate.applyNat`, the
basis-state semantics of the `Gate` IR, parametrically in distinct wires `a b c : Nat` and a state
`f : Nat → Bool` (the analogue of `MAJ_correct` in SQIR's `RCIR.v`). MAJ maps bit `a` to `a ⊕ c`,
bit `b` to `b ⊕ c` and writes the majority of the three into `c` (`cuccaro_MAJ_at_a`,
`cuccaro_MAJ_at_b`, `cuccaro_MAJ_at_c`, `cuccaro_MAJ_at_other`), with the matching UMA lemmas and
well-typedness of both gadgets. It also defines the register layout `cuccaro_input_F` of the
`2n + 1`-qubit adder (carry-in, then interleaved `b_i` and `a_i`) and the specification
`cuccaroAdderSpec`.
-/

namespace FormalRV.Arithmetic

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.Framework.Boolean

/-! LANE REAP 2026-08-13 — SIX THEOREMS AND A WHOLE SEMANTICS DELETED FROM HERE.

`FormalRV/Core/Semantics.lean` defined a SECOND basis-state semantics on the `Gate` IR —
`State n := Fin n → Bool` with `Gate.apply`, `State.getBit`, `State.flipBit`, `mkState3`,
`implements` — alongside the one everybody actually uses, `Gate.applyNat : Gate → (Nat → Bool) →
(Nat → Bool)`.  Two basis-state semantics on one IR is exactly the disease: "the gadget is
correct" becomes unfalsifiable because there is always a rail on which it is.

That whole module had EXACTLY six consumers, all of them here, all closed 3-bit statements at the
fixed qubits (0,1,2) discharged by `decide`:

  cuccaro_MAJ_writes_xor_a / _xor_b / _majority,  MAJ_then_UMA_restores_a / _writes_sum / _restores_c

Every one is a CONSTANT INSTANCE of a parametric theorem that already exists and is the one the
rest of the repo cites:

  cuccaro_MAJ_writes_xor_a   ⊑ `cuccaro_MAJ_at_a`      (below, 15 external sites)
  cuccaro_MAJ_writes_xor_b   ⊑ `cuccaro_MAJ_at_b`      (below, 14 external sites)
  cuccaro_MAJ_writes_majority⊑ `cuccaro_MAJ_at_c`      (below, 13 external sites)
  MAJ_then_UMA_restores_a    ⊑ `cuccaro_UMA_undo_MAJ_a` (`CuccaroFull.lean`)
  MAJ_then_UMA_writes_sum    ⊑ `cuccaro_UMA_undo_MAJ_b` (`CuccaroFull.lean`)
  MAJ_then_UMA_restores_c    ⊑ `cuccaro_UMA_undo_MAJ_c` (`CuccaroFull.lean`)

The survivors are strictly stronger: arbitrary distinct wires `a b c : Nat`, arbitrary state
`f : Nat → Bool`, proved by rewriting rather than by enumerating 8 bit patterns.  So the deletion
loses no fact — it removes a duplicate rail plus six `decide` proofs.  Do NOT reintroduce a
`Fin n → Bool` gate semantics: state new gadget facts against `Gate.applyNat`, parametrically.
Original module saved at `.autoresearch/ge2021/salvage/lane-reap/Semantics.lean`. -/

/-! ## Tick 41 — Gate.applyNat-level local semantics for Cuccaro MAJ/UMA.

The above lemmas use `apply`/`State 3` (3-bit explicit state).  For
chain-level reasoning we need `Gate.applyNat`-level lemmas on
`Nat → Bool` state functions, with explicit qubit-index hypotheses.

### Local formulas (derived by direct trace through `Gate.applyNat`)

For `cuccaro_MAJ a b c = CX c b ; CX c a ; CCX a b c`:
- at `a`: `f a ⊕ f c`.
- at `b`: `f b ⊕ f c`.
- at `c`: `f c ⊕ ((f a ⊕ f c) AND (f b ⊕ f c)) = majority (f a) (f b) (f c)`.
- at other `q`: `f q` (identity).

For `cuccaro_UMA a b c = CCX a b c ; CX c a ; CX a b`:
- at `a`: `f a ⊕ f c ⊕ (f a AND f b)`.
- at `b`: `f b ⊕ f a ⊕ f c ⊕ (f a AND f b)`.
- at `c`: `f c ⊕ (f a AND f b)`.
- at other `q`: `f q`.

These give the SYMBOLIC formulas needed to compose into chain-level
invariants. -/

/-- **MAJ local semantics at the `a` wire.**  Applied to `f`, the
gate writes `f a ⊕ f c` at position `a`. -/
theorem cuccaro_MAJ_at_a
    (a b c : Nat) (h_ab : a ≠ b) (h_ac : a ≠ c) (h_bc : b ≠ c) (f : Nat → Bool) :
    Gate.applyNat (cuccaro_MAJ a b c) f a = xor (f a) (f c) := by
  unfold cuccaro_MAJ
  simp only [Gate.applyNat_seq, Gate.applyNat_CX, Gate.applyNat_CCX, update]
  simp [h_ac, h_ab, Ne.symm h_bc]

/-- **MAJ local semantics at the `b` wire.**  Applied to `f`, the
gate writes `f b ⊕ f c` at position `b`. -/
theorem cuccaro_MAJ_at_b
    (a b c : Nat) (h_ab : a ≠ b) (h_ac : a ≠ c) (h_bc : b ≠ c) (f : Nat → Bool) :
    Gate.applyNat (cuccaro_MAJ a b c) f b = xor (f b) (f c) := by
  unfold cuccaro_MAJ
  simp only [Gate.applyNat_seq, Gate.applyNat_CX, Gate.applyNat_CCX, update]
  simp [h_bc, Ne.symm h_ab]

/-- **MAJ local semantics at the `c` wire.**  Applied to `f`, the
gate writes the boolean majority of `(f a, f b, f c)` at position `c`. -/
theorem cuccaro_MAJ_at_c
    (a b c : Nat) (h_ab : a ≠ b) (h_ac : a ≠ c) (h_bc : b ≠ c) (f : Nat → Bool) :
    Gate.applyNat (cuccaro_MAJ a b c) f c
      = majority (f a) (f b) (f c) := by
  unfold cuccaro_MAJ
  simp only [Gate.applyNat_seq, Gate.applyNat_CX, Gate.applyNat_CCX, update]
  simp [h_ab, h_ac, h_bc, Ne.symm h_ac, Ne.symm h_bc, Ne.symm h_ab]
  -- Boolean identity: f c ⊕ ((f a ⊕ f c) ∧ (f b ⊕ f c)) = majority f a f b f c.
  unfold majority
  cases f a <;> cases f b <;> cases f c <;> rfl

/-- **MAJ local semantics at any unrelated wire.**  Applied to `f`,
the gate is identity at positions outside `{a, b, c}`. -/
theorem cuccaro_MAJ_at_other
    (a b c q : Nat) (h_qa : q ≠ a) (h_qb : q ≠ b) (h_qc : q ≠ c) (f : Nat → Bool) :
    Gate.applyNat (cuccaro_MAJ a b c) f q = f q := by
  unfold cuccaro_MAJ
  simp only [Gate.applyNat_seq, Gate.applyNat_CX, Gate.applyNat_CCX, update]
  simp [h_qc, h_qa, h_qb]

/-- **UMA local semantics at the `c` wire.**  Applied to `f`, the
gate writes `f c ⊕ (f a AND f b)` at position `c` (the CCX action). -/
theorem cuccaro_UMA_at_c
    (a b c : Nat) (h_ab : a ≠ b) (h_ac : a ≠ c) (h_bc : b ≠ c) (f : Nat → Bool) :
    Gate.applyNat (cuccaro_UMA a b c) f c
      = xor (f c) (f a && f b) := by
  unfold cuccaro_UMA
  simp only [Gate.applyNat_seq, Gate.applyNat_CX, Gate.applyNat_CCX, update]
  simp [Ne.symm h_bc, Ne.symm h_ac]

/-- **UMA local semantics at the `a` wire.**  After UMA, position
`a` holds `f a ⊕ f c ⊕ (f a AND f b)`. -/
theorem cuccaro_UMA_at_a
    (a b c : Nat) (h_ab : a ≠ b) (h_ac : a ≠ c) (h_bc : b ≠ c) (f : Nat → Bool) :
    Gate.applyNat (cuccaro_UMA a b c) f a
      = xor (f a) (xor (f c) (f a && f b)) := by
  unfold cuccaro_UMA
  simp only [Gate.applyNat_seq, Gate.applyNat_CX, Gate.applyNat_CCX, update]
  simp [Ne.symm h_ab, h_ac, h_ab]

/-- **UMA local semantics at the `b` wire.**  After UMA, position
`b` holds `f b ⊕ f a ⊕ f c ⊕ (f a AND f b)`. -/
theorem cuccaro_UMA_at_b
    (a b c : Nat) (h_ab : a ≠ b) (h_ac : a ≠ c) (h_bc : b ≠ c) (f : Nat → Bool) :
    Gate.applyNat (cuccaro_UMA a b c) f b
      = xor (f b) (xor (f a) (xor (f c) (f a && f b))) := by
  unfold cuccaro_UMA
  simp only [Gate.applyNat_seq, Gate.applyNat_CX, Gate.applyNat_CCX, update]
  simp [h_ab, h_ac, h_bc, Ne.symm h_ab]

/-- **UMA local semantics at any unrelated wire.** -/
theorem cuccaro_UMA_at_other
    (a b c q : Nat) (h_qa : q ≠ a) (h_qb : q ≠ b) (h_qc : q ≠ c) (f : Nat → Bool) :
    Gate.applyNat (cuccaro_UMA a b c) f q = f q := by
  unfold cuccaro_UMA
  simp only [Gate.applyNat_seq, Gate.applyNat_CX, Gate.applyNat_CCX, update]
  simp [h_qb, h_qa, h_qc]

/-! ## Deliverable E: WellTyped for MAJ and UMA. -/

/-- **WellTyped for `cuccaro_MAJ`.** -/
theorem cuccaro_MAJ_wellTyped
    (dim a b c : Nat) (ha : a < dim) (hb : b < dim) (hc : c < dim)
    (h_ab : a ≠ b) (h_ac : a ≠ c) (h_bc : b ≠ c) :
    Gate.WellTyped dim (cuccaro_MAJ a b c) := by
  refine ⟨⟨hc, hb, ?_⟩, ⟨hc, ha, ?_⟩, ⟨ha, hb, hc, h_ab, h_ac, h_bc⟩⟩
  · exact fun h => h_bc h.symm
  · exact fun h => h_ac h.symm

/-- **WellTyped for `cuccaro_UMA`.** -/
theorem cuccaro_UMA_wellTyped
    (dim a b c : Nat) (ha : a < dim) (hb : b < dim) (hc : c < dim)
    (h_ab : a ≠ b) (h_ac : a ≠ c) (h_bc : b ≠ c) :
    Gate.WellTyped dim (cuccaro_UMA a b c) := by
  refine ⟨⟨ha, hb, hc, h_ab, h_ac, h_bc⟩, ⟨hc, ha, ?_⟩, ⟨ha, hb, h_ab⟩⟩
  · exact fun h => h_ac h.symm

/-! ## Deliverable A — Cuccaro register-level input encoding.

The standard Cuccaro layout for an n-bit adder uses `2n + 1` qubits:
- pos 0: `c_0` — carry-in.
- pos 1: `b_0`.
- pos 2: `a_0`.
- pos 3: `b_1`.
- pos 4: `a_1`.
- ...
- pos `2i + 1`: `b_i`.
- pos `2i + 2`: `a_i`.
- ...
- pos `2n - 1`: `b_{n-1}`.
- pos `2n`: `a_{n-1}`.

This is EXACTLY the index pattern used by the existing `cuccaro_maj_chain`
recursion (MAJ_i acts on positions `q_start + 2i, q_start + 2i + 1,
q_start + 2i + 2`).

Total qubit count `2n + 1` matches SQIR's `modmult_rev_anc n = 2n + 1`
EXACTLY, making this the natural exact-budget layout. -/

/-- **Cuccaro register-level input encoding.**  Given `a`, `b : Nat`
(the two inputs as binary numbers) and `c_in : Bool` (the carry-in),
produces the initial bit-function over `Nat → Bool` per the layout
above. -/
def cuccaro_input_F (q_start : Nat) (c_in : Bool) (a b : Nat) (q : Nat) : Bool :=
  if q < q_start then false
  else
    let i := q - q_start
    if i = 0 then c_in
    else if i % 2 = 1 then b.testBit ((i - 1) / 2)
    else a.testBit ((i - 2) / 2)

/-- **Cuccaro spec: integer-level sum-modulo-2^bits.**  The Boolean
specification of an n-bit addition. -/
def cuccaroAdderSpec (bits a b : Nat) : Nat :=
  (a + b) % 2^bits

/-- **Sanity: decoder at the carry-in position.** -/
theorem cuccaro_input_F_at_c_in (q_start : Nat) (c_in : Bool) (a b : Nat) :
    cuccaro_input_F q_start c_in a b q_start = c_in := by
  unfold cuccaro_input_F
  simp

/-- **Sanity: decoder at the i-th `b` position (q_start + 2i + 1). -/
theorem cuccaro_input_F_at_b
    (q_start i : Nat) (c_in : Bool) (a b : Nat) :
    cuccaro_input_F q_start c_in a b (q_start + 2 * i + 1) = b.testBit i := by
  unfold cuccaro_input_F
  have h1 : ¬ (q_start + 2 * i + 1 < q_start) := by omega
  rw [if_neg h1]
  have h2 : q_start + 2 * i + 1 - q_start = 2 * i + 1 := by omega
  rw [h2]
  have h3 : ¬ (2 * i + 1 = 0) := by omega
  rw [if_neg h3]
  have h4 : (2 * i + 1) % 2 = 1 := by omega
  rw [if_pos h4]
  have h5 : (2 * i + 1 - 1) / 2 = i := by omega
  rw [h5]

/-- **Sanity: decoder at the i-th `a` position (q_start + 2i + 2). -/
theorem cuccaro_input_F_at_a
    (q_start i : Nat) (c_in : Bool) (a b : Nat) :
    cuccaro_input_F q_start c_in a b (q_start + 2 * i + 2) = a.testBit i := by
  unfold cuccaro_input_F
  have h1 : ¬ (q_start + 2 * i + 2 < q_start) := by omega
  rw [if_neg h1]
  have h2 : q_start + 2 * i + 2 - q_start = 2 * i + 2 := by omega
  rw [h2]
  have h3 : ¬ (2 * i + 2 = 0) := by omega
  rw [if_neg h3]
  have h4 : ¬ ((2 * i + 2) % 2 = 1) := by omega
  rw [if_neg h4]
  have h5 : (2 * i + 2 - 2) / 2 = i := by omega
  rw [h5]

end FormalRV.Arithmetic
