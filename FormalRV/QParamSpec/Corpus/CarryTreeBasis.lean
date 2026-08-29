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

/-! ## §6 ★★★★★★ THE (p,g) CARRY **IS** THE RIPPLE CARRY

⭐ `80_CainXu2026.prog`'s `qclaCompute` builds `g = u AND v` and `p = u XOR v` and then runs the
tree, but its `ensures` is written with `carryWord` — the MAJ3 ripple carry — not with `cWordPG`.
This section is the identity that joins them, and it is the whole mathematical content of that
composite.

⚠⚠ **`p₀` IS EXEMPT, AND THAT IS NOT A CONVENIENCE.**  `qclaInitP` is called at width `n − 1` from
index 1, so bit `0` of the `qb` band keeps its INPUT value `v₀` rather than `u₀ ⊕ v₀` — the
artifact says so outright (`:560-564`), and it is the `+1` by which its Clifford column used to
exceed Draper's `3n − 1`.  The identity survives because `cFromPG(1,p,g) = g₀ ⊕ (p₀ · 0)` never
reads `p₀` at all.  ★ `hp` below is therefore stated from `i ≥ 1`, and a version demanding `∀ i`
would be unmeetable by the circuit it is for. -/

/-- the majority, transcribed from `define maj3(u, v, z) = z ⊕ ((u ⊕ z) * (v ⊕ z))`. -/
def maj3B (a b z : Bool) : Bool := xor z (xor a z && xor b z)

/-- the ripple carry, transcribed from `define carryAt`. -/
def carryAtB (u v : Nat) : Nat → Bool
  | 0     => false
  | k + 1 => maj3B (carryAtB u v k) (Nat.testBit v k) (Nat.testBit u k)

@[simp] theorem carryAtB_zero (u v : Nat) : carryAtB u v 0 = false := rfl

theorem carryAtB_succ (u v k : Nat) :
    carryAtB u v (k + 1) = maj3B (carryAtB u v k) (Nat.testBit v k) (Nat.testBit u k) := rfl

/-- ★★★★★★ **THE JOIN, BELOW A WIDTH.**  With `g = u AND v` and `p = u XOR v` ABOVE BIT 0 AND
BELOW `m`, the prefix generate is the ripple carry up to `m`.

⚠⚠ THE BOUND IS NOT DECORATION.  `qclaInPlace` runs its carry tree at width `n - 1` over words
the circuit MASKS to `n - 1` bits, so `g`'s bit `n - 1` is `false` while `u` and `v` may both
have it set.  A `∀ i` hypothesis is FALSE of the words that actually occur; a `∀ i < m` one is
true, and `cPG p g k` reads nothing at or above `k` anyway. -/
theorem cPG_eq_carryAtB_below (u v p g m : Nat)
    (hg : ∀ i, i < m → Nat.testBit g i = (Nat.testBit u i && Nat.testBit v i))
    (hp : ∀ i, 1 ≤ i → i < m → Nat.testBit p i = xor (Nat.testBit u i) (Nat.testBit v i)) :
    ∀ k, k ≤ m → cPG p g k = carryAtB u v k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ M ih =>
      intro hM
      rw [cPG_succ, ih (by omega), hg M (by omega), carryAtB_succ]
      cases M with
      | zero =>
          -- ⚠ `p₀` IS NEVER READ: the carry into position 0 is `false`, so the `&&` collapses.
          rw [show carryAtB u v 0 = false from rfl]
          cases Nat.testBit u 0 <;> cases Nat.testBit v 0 <;> cases Nat.testBit p 0 <;> rfl
      | succ j =>
          rw [hp (j + 1) (by omega) (by omega)]
          cases Nat.testBit u (j + 1) <;> cases Nat.testBit v (j + 1) <;>
            cases carryAtB u v (j + 1) <;> rfl

/-- ★ the unbounded form, for callers whose words are honest at every index. -/
theorem cPG_eq_carryAtB (u v p g : Nat)
    (hg : ∀ i, Nat.testBit g i = (Nat.testBit u i && Nat.testBit v i))
    (hp : ∀ i, 1 ≤ i → Nat.testBit p i = xor (Nat.testBit u i) (Nat.testBit v i)) :
    ∀ k, cPG p g k = carryAtB u v k :=
  fun k => cPG_eq_carryAtB_below u v p g k (fun i _ => hg i) (fun i h1 _ => hp i h1) k le_rfl

/-- ⚠⚠ **ANTI-VACUITY, AND IT CHECKS THE `p₀` EXEMPTION IS REAL.**  At `u = 3`, `v = 1` the honest
propagate word is `u ⊕ v = 2` while the CIRCUIT leaves bit 0 alone and produces `3`.  Both give the
same carry — `true`, so this is a real carry and not a shared `false` — because bit 0 of `p` is
never read.  A statement demanding `∀ i` would exclude the word that actually occurs.

⚠ THE FIRST VALUES I WROTE HERE WERE WRONG AND `decide` SAID SO: at `u = v = 1` both sides are
`false`, so the witness would have distinguished nothing even had the arithmetic been right. -/
theorem cPG_eq_carryAtB_ignores_p0 :
    cPG 2 1 2 = carryAtB 3 1 2 ∧ cPG 3 1 2 = carryAtB 3 1 2 ∧ carryAtB 3 1 2 = true := by
  refine ⟨by decide, by decide, by decide⟩

/-- ⚠ …and the identity is not vacuous: at `u = 3`, `v = 1` the carry really PROPAGATES out of
    position 1, which a model that dropped the `maj3` middle term would miss. -/
theorem carryAtB_propagates : carryAtB 3 1 2 = true ∧ carryAtB 2 1 2 = false := by decide


/-! ## §7 **THE CARRY IS BLIND TO THE COMPLEMENTED SUM** — Draper's in-place trick, as arithmetic

⚠⚠ THIS IS THE ONE PIECE OF REAL CONTENT IN THE IN-PLACE ADDER.  Draper's `qclaInPlace` computes
the sum into `B`, and then has to CLEAR the carry ancillas — but the operand `v` that produced
them is gone, overwritten by the sum.  The trick is that running the carry tree BACKWARDS against
`¬s` (the complemented sum) clears them anyway, because:

    carry(u, w)_j = carry(u, v)_j     whenever    w_i = ¬(c_i ⊕ u_i ⊕ v_i)   for all i < j

and `c_i ⊕ u_i ⊕ v_i` IS `s_i`.  ★ The proof is an induction whose step is an eight-case `decide`
on `(c_j, u_j, v_j)` — the majority of `(c, u, ¬(c ⊕ u ⊕ v))` equals the majority of `(c, u, v)`,
which is not obvious and is exactly why this is stated once, here, rather than inlined.

★ STATED WITHOUT `n`, WITHOUT A MASK AND WITHOUT A `%`: the hypothesis is about BITS, so the
caller supplies whatever `w` its circuit actually leaves and does the width bookkeeping itself. -/

/-- ★ the step, as a truth table: complementing the SUM bit leaves the majority alone. -/
theorem maj3B_compl_sum (c a b : Bool) :
    maj3B c (!(xor (xor c a) b)) a = maj3B c b a := by
  cases c <;> cases a <;> cases b <;> rfl

/-- ★ the carry at `j` reads its operands only BELOW `j`, so agreeing there is enough.  ⚠ Needed
because a circuit running at width `m` inside a width-`n` band presents MASKED operands. -/
theorem carryAtB_congr_below (u v u2 v2 m : Nat)
    (hu : ∀ i, i < m → Nat.testBit u2 i = Nat.testBit u i)
    (hv : ∀ i, i < m → Nat.testBit v2 i = Nat.testBit v i) :
    ∀ j, j ≤ m → carryAtB u2 v2 j = carryAtB u v j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ J ih =>
      intro hJ
      show maj3B (carryAtB u2 v2 J) (Nat.testBit v2 J) (Nat.testBit u2 J) = _
      rw [ih (by omega), hu J (by omega), hv J (by omega)]
      rfl

/-- ★★★★★★ **THE CARRY CANNOT TELL `v` FROM `¬s`.** -/
theorem carryAtB_congr_of_compl_sum (u v w : Nat) (m : Nat)
    (h : ∀ i, i < m → Nat.testBit w i
      = !(xor (xor (carryAtB u v i) (Nat.testBit u i)) (Nat.testBit v i))) :
    ∀ j, j ≤ m → carryAtB u w j = carryAtB u v j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ J ih =>
      intro hJ
      show maj3B (carryAtB u w J) (Nat.testBit w J) (Nat.testBit u J) = _
      rw [ih (by omega), h J (by omega), maj3B_compl_sum]
      rfl

/-- ⚠⚠ ANTI-VACUITY: the hypothesis is INHABITED and the conclusion is not trivial — at
`u = 0b011`, `v = 0b001` the carry reaches position 2, and `w` (the complemented sum) is a
DIFFERENT number from `v`. -/
theorem carryAtB_congr_of_compl_sum_is_not_vacuous :
    (∀ i, i < 3 → Nat.testBit 3 i
        = !(xor (xor (carryAtB 3 1 i) (Nat.testBit 3 i)) (Nat.testBit 1 i)))
      ∧ carryAtB 3 3 2 = carryAtB 3 1 2 ∧ carryAtB 3 1 2 = true := by
  refine ⟨by decide, by decide, by decide⟩

end FormalRV.QParamSpec.CorpusCarryTree

-- reparse-2026-08-29
