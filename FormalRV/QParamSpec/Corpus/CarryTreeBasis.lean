/-
  FormalRV.QParamSpec.Corpus.CarryTreeBasis — ★★★★★★ **THE (PROPAGATE, GENERATE) MONOID.**

  A carry-lookahead adder is one algebraic law applied `log n` times.  For a block of bit positions
  `[a, a+m)` there are two summary bits,

      pSpan p a m    the block PROPAGATES — every `p` bit in it is set;
      gSpan p g a m  the block GENERATES — the carry OUT of the block, with carry IN `0`,

  and the law is that blocks COMPOSE:

      pSpan p a (m + k)   = pSpan p a m        &&  pSpan p (a+m) k
      gSpan p g a (m + k) = gSpan p g (a+m) k  ⊕  (pSpan p (a+m) k  &&  gSpan p g a m)

  ⭐⭐ **`gSpan_split` IS THE WHOLE BRENT–KUNG TREE.**  In `80_CainXu2026.prog`'s `qclaCarry` the
  G-round step and the C-round step look like different circuits at different indices, and they are
  the SAME instance of this one lemma:

    - a G level merges `[j−2^s, j−2^(s−1))` with `[j−2^(s−1), j)`  — `m = k = 2^(s−1)`;
    - a C level merges `[0, 2^(s+1)r)` with `[2^(s+1)r, 2^s(2r+1))` — `m = 2^(s+1)r`, `k = 2^s`.

  §3 states both at the indices the artifact actually writes, so a round induction cites them
  instead of re-deriving `2^s(r+1) − 2^(s−1) = 2^(s−1)(2r+1)` inline.  Recognising that the two
  levels are one lemma is what keeps the row from needing two separate inductions.

  ⚠ **`⊕`, NOT `∨`.**  `gSpan`'s step is `g ⊕ (p && c)`, transcribed from the artifact's
  `define cFromPG(k+1, p, g) = bit(g, k) ⊕ (bit(p, k) * cFromPG(k, p, g))`.  A textbook writes
  `g ∨ (p ∧ c)`, and the two agree only when `p·g = 0` — the representability side condition an
  adder's caller supplies.  Transcribing the textbook here would have made the model disagree with
  the CIRCUIT, which is a `CCX` and therefore an `⊕`, on exactly the inputs that side condition
  excludes.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Corpus.Rail

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.CorpusCarryTree

/-! ## §1 THE TWO BLOCK SUMMARIES -/

/-- `p[a, a+m)` — the block PROPAGATE.  ⚠ The empty block propagates (`true`): it is the unit of
`&&`, and that is what makes `pSpan_split` hold at `k = 0`. -/
def pSpan (p a : Nat) : Nat → Bool
  | 0     => true
  | m + 1 => pSpan p a m && Nat.testBit p (a + m)

/-- `g[a, a+m)` — the block GENERATE: the carry OUT of `[a, a+m)` when the carry IN is `0`.
⚠ The empty block generates `false`, which is that carry-in itself. -/
def gSpan (p g a : Nat) : Nat → Bool
  | 0     => false
  | m + 1 => xor (Nat.testBit g (a + m)) (Nat.testBit p (a + m) && gSpan p g a m)

@[simp] theorem pSpan_zero (p a : Nat) : pSpan p a 0 = true := rfl

theorem pSpan_succ (p a m : Nat) :
    pSpan p a (m + 1) = (pSpan p a m && Nat.testBit p (a + m)) := rfl

@[simp] theorem gSpan_zero (p g a : Nat) : gSpan p g a 0 = false := rfl

theorem gSpan_succ (p g a m : Nat) :
    gSpan p g a (m + 1)
      = xor (Nat.testBit g (a + m)) (Nat.testBit p (a + m) && gSpan p g a m) := rfl

/-- ★ the one-bit block: `p[a, a+1)` is just `p_a`. -/
theorem pSpan_one (p a : Nat) : pSpan p a 1 = Nat.testBit p a := by
  rw [pSpan_succ, pSpan_zero, Nat.add_zero, Bool.true_and]

/-- ★ …and `g[a, a+1)` is just `g_a`.

⚠ THIS IS THE G ROUNDS' STARTING STATE.  `qclaCarry`'s `assumes` puts `|2*g⟩` on the `qz` band, so
wire `j` holds bit `j` of `2g`, which is `g_(j−1)` — i.e. `gSpan p g (j−1) 1`, the `ν(j) = 0` case
of the round invariant.  The circuit needs no gate to establish it. -/
theorem gSpan_one (p g a : Nat) : gSpan p g a 1 = Nat.testBit g a := by
  rw [gSpan_succ, gSpan_zero, Nat.add_zero, Bool.and_false, Bool.xor_false]

/-! ## §2 THE COMPOSITION LAW -/

/-- ★★★★ blocks compose under `&&`. -/
theorem pSpan_split (p a m : Nat) :
    ∀ k, pSpan p a (m + k) = (pSpan p a m && pSpan p (a + m) k) := by
  intro k
  induction k with
  | zero => simp
  | succ K ih =>
      rw [show m + (K + 1) = (m + K) + 1 from by omega, pSpan_succ, ih, pSpan_succ,
        show a + m + K = a + (m + K) from by omega]
      exact Bool.and_assoc _ _ _

/-- ★★★★★★ **THE BRENT–KUNG LAW.**  The carry out of `[a, a+m+k)` is the upper block's own
generate, unless the upper block PROPAGATES, in which case the lower block's carry comes through.

⚠ Read the operator order against the circuit: a `CCX` writes `target ⊕= control₁ && control₂`,
with `target` the upper block's generate and the two controls the upper block's propagate and the
lower block's generate.  That is this equation, right to left. -/
theorem gSpan_split (p g a m : Nat) :
    ∀ k, gSpan p g a (m + k)
      = xor (gSpan p g (a + m) k) (pSpan p (a + m) k && gSpan p g a m) := by
  intro k
  induction k with
  | zero => simp
  | succ K ih =>
      rw [show m + (K + 1) = (m + K) + 1 from by omega, gSpan_succ, ih, gSpan_succ, pSpan_succ,
        show a + m + K = a + (m + K) from by omega]
      cases Nat.testBit g (a + (m + K)) <;> cases Nat.testBit p (a + (m + K)) <;>
        cases gSpan p g (a + m) K <;> cases pSpan p (a + m) K <;>
        cases gSpan p g a m <;> rfl

/-! ## §3 THE THREE STEPS THE CIRCUIT TAKES — each is §2, and the POINT is that each is

★ Stated at `80_CainXu2026.prog`'s own indices.  `t` is the CHILD level (the artifact's `s − 1` in
the G rounds), written as `t` so that no `Nat` subtraction appears in an exponent. -/

/-- ★★★★★ **A P LEVEL** merges two adjacent child blocks of width `2^t` into a parent of width
`2^(t+1)` — `qclaPLevel`'s `CCX(X[t][2r], X[t][2r+1], X[t+1][r])` on a target known to be `0`. -/
theorem pSpan_P_step (p t r : Nat) :
    (pSpan p (2 ^ t * (2 * r)) (2 ^ t) && pSpan p (2 ^ t * (2 * r + 1)) (2 ^ t))
      = pSpan p (2 ^ (t + 1) * r) (2 ^ (t + 1)) := by
  have hb : 2 ^ (t + 1) * r = 2 ^ t * (2 * r) := by ring
  set A : Nat := 2 ^ (t + 1) * r with hA
  have ha : A + 2 ^ t = 2 ^ t * (2 * r + 1) := by rw [hA]; ring
  have hk : (2 : Nat) ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
  rw [hk, pSpan_split p A (2 ^ t) (2 ^ t), ha, hb]

/-- ★★★★★ **A G LEVEL.**  Wire `j = 2^(t+1)(r+1)` merges the two halves of `[j − 2^(t+1), j)`; its
own pre-value is the UPPER half's generate and the ancilla holds that half's propagate. -/
theorem gSpan_G_step (p g t r : Nat) :
    xor (gSpan p g (2 ^ t * (2 * r + 1)) (2 ^ t))
        (pSpan p (2 ^ t * (2 * r + 1)) (2 ^ t) && gSpan p g (2 ^ (t + 1) * r) (2 ^ t))
      = gSpan p g (2 ^ (t + 1) * r) (2 ^ (t + 1)) := by
  set A : Nat := 2 ^ (t + 1) * r with hA
  have ha : A + 2 ^ t = 2 ^ t * (2 * r + 1) := by rw [hA]; ring
  have hk : (2 : Nat) ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
  rw [hk, gSpan_split p g A (2 ^ t) (2 ^ t), ha]

/-- ★★★★★ **A C LEVEL.**  Wire `j = 2^s(2r+1)` merges the FULL prefix `[0, 2^(s+1)r)` — already a
finished carry — with its own block `[2^(s+1)r, j)`. -/
theorem gSpan_C_step (p g s r : Nat) :
    xor (gSpan p g (2 ^ (s + 1) * r) (2 ^ s))
        (pSpan p (2 ^ (s + 1) * r) (2 ^ s) && gSpan p g 0 (2 ^ (s + 1) * r))
      = gSpan p g 0 (2 ^ s * (2 * r + 1)) := by
  have ha : 2 ^ (s + 1) * r + 2 ^ s = 2 ^ s * (2 * r + 1) := by ring
  rw [← ha, gSpan_split p g 0 (2 ^ (s + 1) * r) (2 ^ s), Nat.zero_add]

/-! ## §4 THE CARRY WORD — the artifact's `cFromPG`, which is the prefix generate -/

/-- `cFromPG(j, p, g)`.  ⚠ Not a new recursion: it IS `gSpan` on the prefix `[0, j)`, and stating
it that way is what lets a C level (which merges a prefix with a block) be an instance of §2. -/
def cPG (p g j : Nat) : Bool := gSpan p g 0 j

theorem cPG_zero (p g : Nat) : cPG p g 0 = false := rfl

/-- ⚠ THE PIN AGAINST THE ARTIFACT.  `80_CainXu2026.prog:61-62` declares

    define cFromPG(0, p, g)   = 0
    define cFromPG(k+1, p, g) = bit(g, k) ⊕ (bit(p, k) * cFromPG(k, p, g))

and this is that recursion, operator for operator. -/
theorem cPG_succ (p g k : Nat) :
    cPG p g (k + 1) = xor (Nat.testBit g k) (Nat.testBit p k && cPG p g k) := by
  rw [cPG, gSpan_succ, Nat.zero_add, cPG]

/-! ## §5 ⚠ ANTI-VACUITY — the model really PROPAGATES, and really BLOCKS -/

/-- ⚠⚠ **THE MODEL IS NOT CONSTANT, AND THE PROPAGATE BIT IS WHAT DECIDES IT.**  Same generate
(`g = 1`, a carry born at position 0), same width: with `p = 0b101` the carry dies at position 1
where `p₁ = 0`, and with `p = 0b111` it reaches position 3.  A model that ignored `p` — or one that
read `∨` for `⊕` at a place where they differ — would give the same answer to both. -/
theorem cPG_propagates_and_blocks :
    cPG 7 1 3 = true ∧ cPG 5 1 3 = false ∧ cPG 5 1 1 = true := by decide

/-- ⚠ …and §2 COMPUTES: `[0,3)` split as `[0,1) ++ [1,3)` agrees with the direct fold. -/
theorem gSpan_split_is_satisfiable :
    gSpan 7 1 0 3 = xor (gSpan 7 1 1 2) (pSpan 7 1 2 && gSpan 7 1 0 1)
      ∧ gSpan 7 1 0 3 = true := by
  refine ⟨?_, by decide⟩
  exact gSpan_split 7 1 0 1 2

end FormalRV.QParamSpec.CorpusCarryTree
