/-
  FormalRV.QParamSpec.Core.Disjoint — THE AFFINE-STRIDED DECISION PROCEDURE.
  ══════════════════════════════════════════════════════════════
  LANE DECIDE.  `LANGUAGE.md` §3 concedes that wire disjointness "is not decidable by inspection"
  and that the checker must "emit the rest as proof obligations".  This file tests the hypothesis
  that would make that concession unnecessary for real circuits:

    ★ EVERY WIRE INDEX IN A REAL CIRCUIT IS AN AFFINE FUNCTION OF THE LOOP VARIABLES WITH
      LITERAL STRIDES.  A register is then an ARITHMETIC PROGRESSION, and disjointness of
      arithmetic progressions is DECIDABLE — no obligation need be emitted.

  §0 records the census that motivates it: a mechanical walk of the five programs and their
  1 / 3 / 11 / 2 / 25 gadget closures.  266 wire expressions; ONE is not affine.

  WHAT IS PROVED HERE
  ───────────────────
  §3  `AP.boxDisjoint`   — separated bounding intervals.        SOUND.
  §4  `AP.congDisjoint`  — `gcd(s₁,s₂) ∤ (b₂ - b₁)`.            SOUND, and LENGTH-FREE — this is
                           what makes the interleaved layouts decidable for EVERY width at once.
  §5  `AP.disjoint`      — their disjunction.                    SOUND (`AP.disjoint_sound`),
                           and demonstrably NOT complete (`AP.incomplete_witness`).
  §6  `AP.aliasAt`       — the INTRA-CELL check that `ctrl q (X q)` needs.
                           SOUND **AND COMPLETE** (`AP.aliasAt_iff`) — an exact linear solve.
  §7  `AP.nonNegOn`      — the ℕ-TRUNCATION guard.               SOUND.
  §8  the real layouts, as `theorem`s where they hold for every width and `#guard`s otherwise.

  ⚠ WHY THE DESCRIPTOR IS OVER `Int`.  `Nat` subtraction TRUNCATES, so a ℕ-valued wire expression
  is NOT the ℕ-restriction of its ℤ meaning.  Modelling in ℤ and carrying `nonNegOn` as an explicit
  side condition is what CATCHES the truncation instead of silently agreeing with it — §8.3 exhibits
  a shipped gadget where the difference is a live aliasing defect.
-/
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Order.MinMax
import Mathlib.Algebra.Order.Ring.Defs

namespace FormalRV.QParamSpec.Core

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## §0. THE CENSUS THIS PROCEDURE IS BUILT FOR

Mechanical walk of every wire-position `GExpr` in `FormalRV.QParamSpec.Programs.{dj,grover,measAdder,lookup,
shor}` together with the transitive gadget closure of each (1, 3, 11, 2, 25 gadgets — the counts
the `.qprog` listings report).  A wire position is `X.q`, `H.q`, `Rz.q`, `CX.{a,b}`,
`CCX.{a,b,c}`, `measure.q`, `ctrl.c`, `embed.off`, and every CALL ARGUMENT that lands in a wire
position of the callee — computed by a fixpoint over the call graph, so `bits` in
`cAddModN(bits,q,N,c,ctrl,flag)` is correctly classified as a VALUE and `ctrl` as a WIRE.

Each expression is classified jointly in the enclosing loop binders AND the owning gadget's
parameters.  The second is what makes the classification survive inlining: affine ∘ affine is
affine exactly when both links are.

| class | count | meaning |
|---|---|---|
| `AFFINE-UNIT`    | 161 | every stride is ±1 |
| `AFFINE-STRIDED` |  55 | some stride is a literal with absolute value ≥ 2 (only 3 and 2 occur) |
| `CONST-LITERAL`  |  49 | no loop/parameter variable occurs affinely |
| `NON-AFFINE`     | **1** | see below |
| total | 266 | |

Per program (closure size, wire expressions):

    DJ         1 gadget  —  11 :  8 unit,  3 const
    Grover     3 gadgets —  29 : 21 unit,  8 const
    MeasAdder 11 gadgets —  63 : 38 STRIDED (stride 3),  6 unit, 19 const
    Lookup     2 gadgets —  46 : 36 unit,  9 const,  **1 NON-AFFINE**
    Shor      25 gadgets — 117 : 17 STRIDED (stride 2), 90 unit, 10 const

★ THE SINGLE NON-AFFINE WIRE EXPRESSION — `FormalRV/Shor/Program/GidneyPrograms.lean:208-213`,
gadget `unaryQROMSeg`, the leaf `CX` target:

    posBase + segStride·((W-1-j)/segLen) + posStride·((W-1-j) mod segLen)

`j` is the loop variable and occurs under BOTH `/` and `mod`.  It is also the only wire expression
in the whole corpus that leaves Presburger arithmetic at all: no other wire mentions `div`, `mod`,
`pow`, or an array parameter.

⚠ It does NOT fully collapse at its call site.  `unaryQROM` instantiates `segLen := W`,
`segStride := 0`, which together with the range fact `j < W` reduces it to
`posBase + posStride·(W-1-j)` — affine in `j`, but with the SYMBOLIC stride `posStride`, which
`FormalRV.QParamSpec.Programs.lookup` leaves as a free program parameter.  The exception therefore survives as
an affine-with-symbolic-stride register rather than a literal-strided one.  §8.6 records exactly
what the procedure can and cannot say about it.

★ TRUNCATED `Nat` SUBTRACTION appears in 20 distinct wire expressions.  All but one family are
guarded by a loop bound or a compile-time `ite`.  §8.3 was the ONE exception; it is now guarded
too (`ite (nonzero i)` in `gidneyLast`/`gidneyMeasLastRev`), so the corpus has no unguarded
truncation left — see §8.3 for what that changes about the claim, and what it does not.
-/

/-! ## §1. The descriptor and its meaning -/

/-- An **affine strided register**: the index set `{ base + stride·i | i < len }`.

    `base` and `stride` are `Int` deliberately (see the header).  `stride` may be negative —
    `qftInv`'s bit reversal walks `base+n-1-i` downwards — and may be `0`, a single wire touched at
    every trip, which is how Deutsch–Jozsa's target `n` appears in `CX(i, n)`. -/
structure AP where
  base   : Int
  stride : Int
  len    : Nat
deriving Repr, DecidableEq, Inhabited

namespace AP

/-- The `i`-th wire of the register. -/
def wire (r : AP) (i : Nat) : Int := r.base + r.stride * (i : Int)

/-- Membership of the index SET the register denotes. -/
def Mem (r : AP) (z : Int) : Prop := ∃ i : Nat, i < r.len ∧ r.wire i = z

/-- Two registers are disjoint when no wire belongs to both. -/
def Disj (r s : AP) : Prop := ∀ z : Int, r.Mem z → s.Mem z → False

/-! ## §2. Bounding interval

The endpoints of an arithmetic progression are its extremes; which endpoint is the minimum depends
on the sign of the stride, so the definitions take a `min`/`max` and the case split happens once. -/

/-- Index of the last element, as an `Int`.  (`len = 0` gives `-1`; `mem_bounds` is vacuous there.) -/
def lastIdx (r : AP) : Int := (r.len : Int) - 1

/-- Lower endpoint of the bounding interval. -/
def loB (r : AP) : Int := min r.base (r.base + r.stride * r.lastIdx)

/-- Upper endpoint of the bounding interval. -/
def hiB (r : AP) : Int := max r.base (r.base + r.stride * r.lastIdx)

/-- **Every element lies in the bounding interval.**  Vacuous when `len = 0`. -/
theorem mem_bounds {r : AP} {z : Int} (h : r.Mem z) : r.loB ≤ z ∧ z ≤ r.hiB := by
  obtain ⟨i, hi, rfl⟩ := h
  have hi0 : (0 : Int) ≤ (i : Int) := Int.natCast_nonneg i
  have hiL : (i : Int) ≤ r.lastIdx := by
    have hc : (i : Int) + 1 ≤ (r.len : Int) := by exact_mod_cast hi
    simp only [lastIdx]; linarith
  simp only [wire, loB, hiB]
  rcases le_or_gt 0 r.stride with hs | hs
  · have h1 : 0 ≤ r.stride * (i : Int) := mul_nonneg hs hi0
    have h2 : r.stride * (i : Int) ≤ r.stride * r.lastIdx :=
      mul_le_mul_of_nonneg_left hiL hs
    exact ⟨le_trans (min_le_left _ _) (by linarith), le_trans (by linarith) (le_max_right _ _)⟩
  · have hs' : (0 : Int) ≤ -r.stride := by linarith
    have h1 : 0 ≤ (-r.stride) * (i : Int) := mul_nonneg hs' hi0
    have h2 : (-r.stride) * (i : Int) ≤ (-r.stride) * r.lastIdx :=
      mul_le_mul_of_nonneg_left hiL hs'
    exact ⟨le_trans (min_le_right _ _) (by linarith), le_trans (by linarith) (le_max_left _ _)⟩

/-! ## §3. Arm 1 — separated bounding intervals -/

/-- Do the bounding intervals fail to meet? -/
def boxDisjoint (r s : AP) : Bool :=
  decide (r.hiB < s.loB) || decide (s.hiB < r.loB)

/-- **SOUND.** -/
theorem boxDisjoint_sound {r s : AP} (h : boxDisjoint r s = true) : Disj r s := by
  intro z hr hs
  obtain ⟨hr1, hr2⟩ := mem_bounds hr
  obtain ⟨hs1, hs2⟩ := mem_bounds hs
  simp only [boxDisjoint, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h <;> linarith

/-- **The symbolic form of the same arm**, for parametric layouts where `len` is a variable.
    Everything the box test does is capture "all of `r` lies strictly below all of `s`"; stated
    this way it is a linear inequality over the placement parameters, which `omega` discharges. -/
theorem disj_of_below {r s : AP}
    (h : ∀ i j : Nat, i < r.len → j < s.len → r.wire i < s.wire j) : Disj r s := by
  rintro z ⟨i, hi, rfl⟩ ⟨j, hj, hz⟩
  exact absurd hz.symm (ne_of_lt (h i j hi hj))

/-! ## §4. Arm 2 — the congruence test

★ THIS ARM NEVER LOOKS AT `len`.  That is the property the whole design rests on.  For an
INTERLEAVED layout — MeasAdder's `3i`, `3i+1`, `3i+2`; the Cuccaro adder's `q+2k`, `q+2k+1` — the
strides are equal and the base offsets differ by less than the stride, so the test succeeds for
EVERY width simultaneously.  No parameter needs to be known and no obligation is emitted. -/

/-- **Prop form**, used by the parametric layout theorems in §8. -/
theorem disj_of_not_dvd {r s : AP}
    (h : ¬ ((Int.gcd r.stride s.stride : Int) ∣ (s.base - r.base))) : Disj r s := by
  intro z hr hs
  obtain ⟨i, _, hi⟩ := hr
  obtain ⟨j, _, hj⟩ := hs
  have hgr : (Int.gcd r.stride s.stride : Int) ∣ r.stride := Int.gcd_dvd_left _ _
  have hgs : (Int.gcd r.stride s.stride : Int) ∣ s.stride := Int.gcd_dvd_right _ _
  have e1 : z - r.base = r.stride * (i : Int) := by simp only [wire] at hi; linarith
  have e2 : z - s.base = s.stride * (j : Int) := by simp only [wire] at hj; linarith
  have d1 : (Int.gcd r.stride s.stride : Int) ∣ (z - r.base) := e1 ▸ hgr.mul_right _
  have d2 : (Int.gcd r.stride s.stride : Int) ∣ (z - s.base) := e2 ▸ hgs.mul_right _
  obtain ⟨k1, hk1⟩ := d1
  obtain ⟨k2, hk2⟩ := d2
  refine h ⟨k1 - k2, ?_⟩
  have hring : (Int.gcd r.stride s.stride : Int) * (k1 - k2)
      = (Int.gcd r.stride s.stride : Int) * k1 - (Int.gcd r.stride s.stride : Int) * k2 := by ring
  rw [hring, ← hk1, ← hk2]; ring

/-- `gcd(s₁, s₂) ∤ (b₂ - b₁)` ⟹ the progressions cannot meet.

    Written with `%` rather than a `Dvd` decision instance so that it evaluates cheaply.  The
    degenerate stride-`0` case needs no special code: `Int.gcd 0 0 = 0` and `c % 0 = c`, so two
    single-wire registers are reported disjoint exactly when their bases differ. -/
def congDisjoint (r s : AP) : Bool :=
  !((s.base - r.base) % (Int.gcd r.stride s.stride : Int) == 0)

/-- **SOUND.** -/
theorem congDisjoint_sound {r s : AP} (h : congDisjoint r s = true) : Disj r s := by
  refine disj_of_not_dvd ?_
  intro hdvd
  have h0 : (s.base - r.base) % (Int.gcd r.stride s.stride : Int) = 0 :=
    Int.emod_eq_zero_of_dvd hdvd
  rw [congDisjoint, h0] at h
  simp at h

/-! ## §5. The procedure -/

/-- **THE DECISION PROCEDURE.**  Three arms, each sound: an empty register is disjoint from
    everything, then the bounding-box test, then the congruence test. -/
def disjoint (r s : AP) : Bool :=
  (r.len == 0) || (s.len == 0) || boxDisjoint r s || congDisjoint r s

/-- **SOUNDNESS — the theorem that makes this usable as a typing rule.**
    If the checker says DISJOINT, the index sets really are disjoint. -/
theorem disjoint_sound {r s : AP} (h : disjoint r s = true) : Disj r s := by
  simp only [disjoint, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((h | h) | h) | h
  · intro _ hr _; obtain ⟨i, hi, _⟩ := hr; omega
  · intro _ _ hs; obtain ⟨i, hi, _⟩ := hs; omega
  · exact boxDisjoint_sound h
  · exact congDisjoint_sound h

/-- The exact test, for the case where both lengths are concrete.  Complete by construction; it is
    the oracle the two arms are checked against in §8. -/
def disjointExact (r s : AP) : Bool :=
  (List.range r.len).all fun i => (List.range s.len).all fun j => decide (r.wire i ≠ s.wire j)

/-- ⚠ **`disjoint` IS NOT COMPLETE**, and the counterexample is small: `{0, 4}` and `{2, 8}` are
    disjoint, but their bounding boxes overlap and `gcd(4, 6) = 2` divides `2 - 0`.  This is the
    honest residue of the design; §8.8 records that no pair in the five programs lands in it. -/
theorem incomplete_witness :
    disjoint ⟨0, 4, 2⟩ ⟨2, 6, 2⟩ = false ∧ disjointExact ⟨0, 4, 2⟩ ⟨2, 6, 2⟩ = true := by
  constructor <;> rfl

/-! ## §6. The INTRA-CELL check — what `ctrl q (X q)` needs

`LANGUAGE.md` §3 records the refutation that "map injectivity IS the wire-disjointness condition"
is FALSE: `ctrl q (X q)` aliases a control with its own target INSIDE a gadget, before any
placement, and no wire map can prevent it.  That refutation is right about MAPS and wrong about
DECIDABILITY.  Once both wires are affine in the same loop variable, "do these two wires collide at
some trip?" is the linear equation

    (s₁ - s₂)·i = b₂ - b₁,        0 ≤ i < n

which has an exact solution test.  So the check below is not merely sound: it is COMPLETE, and the
aliasing question is DECIDED rather than deferred to a proof obligation. -/

/-- Wire `r.wire i` collides with wire `s.wire i` for some trip `i < n`.

    Three cases, and every one of them is an exact test rather than a sufficient condition:
    an empty loop never collides; equal strides collide iff the bases agree; otherwise the unique
    real solution of `(s₁-s₂)·i = b₂-b₁` must be an integer inside `[0, n)`. -/
def aliasAt (r s : AP) (n : Nat) : Bool :=
  if n = 0 then false
  else if r.stride = s.stride then decide (r.base = s.base)
  else decide ((s.base - r.base) % (r.stride - s.stride) = 0)
       && decide (0 ≤ (s.base - r.base) / (r.stride - s.stride))
       && decide ((s.base - r.base) / (r.stride - s.stride) < (n : Int))

/-- Pointwise distinctness of two wires of the same cell. -/
def distinctOn (r s : AP) (n : Nat) : Bool := !aliasAt r s n

theorem wire_eq_iff (r s : AP) (i : Nat) :
    r.wire i = s.wire i ↔ (r.stride - s.stride) * (i : Int) = s.base - r.base := by
  have hx : (r.stride - s.stride) * (i : Int) = r.stride * (i : Int) - s.stride * (i : Int) := by
    ring
  simp only [wire]
  constructor
  · intro hh; rw [hx]; linarith
  · intro hh; rw [hx] at hh; linarith

/-- **SOUND AND COMPLETE.** -/
theorem aliasAt_iff (r s : AP) (n : Nat) :
    aliasAt r s n = true ↔ ∃ i : Nat, i < n ∧ r.wire i = s.wire i := by
  rw [aliasAt]
  split_ifs with hn hst
  · subst hn; simp
  · -- EQUAL STRIDES: collision iff the bases agree, and then it happens at every trip.
    simp only [decide_eq_true_eq]
    constructor
    · intro hb
      refine ⟨0, Nat.pos_of_ne_zero hn, ?_⟩
      rw [wire_eq_iff, hst, sub_self, zero_mul]
      omega
    · rintro ⟨i, _, hi⟩
      rw [wire_eq_iff, hst, sub_self, zero_mul] at hi
      omega
  · -- DIFFERENT STRIDES: the linear equation has one real root; test it exactly.
    have hd0 : r.stride - s.stride ≠ 0 := sub_ne_zero_of_ne hst
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hmod, hnn⟩, hlt⟩
      refine ⟨((s.base - r.base) / (r.stride - s.stride)).toNat, ?_, ?_⟩
      · have hcast : (((s.base - r.base) / (r.stride - s.stride)).toNat : Int) < (n : Int) := by
          rwa [Int.toNat_of_nonneg hnn]
        exact_mod_cast hcast
      · rw [wire_eq_iff, Int.toNat_of_nonneg hnn]
        exact Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hmod)
    · rintro ⟨i, hin, hi⟩
      rw [wire_eq_iff] at hi
      have hdvd : (r.stride - s.stride) ∣ (s.base - r.base) := ⟨(i : Int), hi.symm⟩
      have hq : (s.base - r.base) / (r.stride - s.stride) = (i : Int) := by
        rw [← hi]; exact Int.mul_ediv_cancel_left _ hd0
      refine ⟨⟨Int.emod_eq_zero_of_dvd hdvd, ?_⟩, ?_⟩
      · rw [hq]; exact Int.natCast_nonneg i
      · rw [hq]; exact_mod_cast hin

/-- The usable direction, stated positively. -/
theorem distinctOn_sound {r s : AP} {n : Nat} (h : distinctOn r s n = true) :
    ∀ i : Nat, i < n → r.wire i ≠ s.wire i := by
  intro i hi hEq
  simp only [distinctOn, Bool.not_eq_true'] at h
  have hA : aliasAt r s n = true := (aliasAt_iff r s n).2 ⟨i, hi, hEq⟩
  rw [h] at hA; exact Bool.noConfusion hA

/-- The parametric shortcut used by §8: EQUAL strides and DIFFERENT bases never alias, at any trip
    count and at any placement.  This is the entire content of an interleaved layout. -/
theorem distinct_of_eq_stride {r s : AP} (hs : r.stride = s.stride) (hb : r.base ≠ s.base)
    (n : Nat) : ∀ i : Nat, i < n → r.wire i ≠ s.wire i := by
  intro i _ h
  rw [wire_eq_iff, hs] at h
  simp only [sub_self, zero_mul] at h
  exact hb (by omega)

/-! ## §7. The ℕ-TRUNCATION guard

⚠ A wire expression is written over `Nat`, where `a - b` TRUNCATES at `0`.  Its `Int` affine form
therefore describes it only where that form is non-negative.  A procedure that skips this check is
wrong exactly at the boundaries — and §8.3 exhibits a shipped gadget where the boundary is a live
aliasing defect. -/

/-- Every wire of the register is a genuine (non-truncated) index. -/
def nonNegOn (r : AP) : Bool := decide (0 ≤ r.loB)

/-- **SOUND.** -/
theorem nonNegOn_sound {r : AP} (h : nonNegOn r = true) : ∀ z : Int, r.Mem z → 0 ≤ z := by
  intro z hz
  simp only [nonNegOn, decide_eq_true_eq] at h
  exact le_trans h (mem_bounds hz).1

end AP

/-! ## §8. THE REAL LAYOUTS

Every register below is transcribed from the census in §0.  A `theorem` means the procedure decides
the case for EVERY width; a `#guard` means it decides it at the stated parameter point. -/

open AP

/-! ### §8.1 MeasAdder — `a_i, b_i, and_i` at `3i, 3i+1, 3i+2`

`FormalRV/Shor/Program/GidneyPrograms.lean`, gadgets `gidneyInterior` / `gidneyLast` /
`finalCxCascade` / `gidneyMeasLastRev` / `gidneyMeasInteriorRev`; 38 of MeasAdder's 63 wire
expressions have stride 3.

★ DECIDED FOR EVERY `n` AND EVERY PLACEMENT `q` BY THE CONGRUENCE ARM ALONE.  `congDisjoint`
ignores `len`, so one proof covers the whole family — the affine-strided hypothesis paying off
exactly as predicted. -/

/-- The whole content of an interleaved layout: equal literal stride `k`, base offsets differing by
    `δ` with `0 < δ < k`.  Length never enters, so this is one proof for the whole family. -/
theorem interleaved_disj {k δ : Int} (hk : 0 < δ) (hδ : δ < k) (q : Int) (n m : Nat) :
    Disj ⟨q, k, n⟩ ⟨q + δ, k, m⟩ := by
  refine disj_of_not_dvd ?_
  have hb : (q + δ) - q = δ := by ring
  have hg : (Int.gcd k k : Int) = |k| := by simp [Int.gcd_self]
  simp only [hb, hg]
  intro hcon
  have hpos : (0 : Int) < |k| := by rw [abs_pos]; intro hz; rw [hz] at hδ; omega
  have hle : |k| ≤ δ := Int.le_of_dvd hk hcon
  have : |k| = k := abs_of_pos (by omega)
  omega

theorem measAdder_a_b (q : Int) (n : Nat) : Disj ⟨q, 3, n⟩ ⟨q + 1, 3, n⟩ :=
  interleaved_disj (by norm_num) (by norm_num) q n n

theorem measAdder_b_and (q : Int) (n : Nat) : Disj ⟨q + 1, 3, n⟩ ⟨q + 1 + 1, 3, n⟩ :=
  interleaved_disj (by norm_num) (by norm_num) (q + 1) n n

theorem measAdder_a_and (q : Int) (n : Nat) : Disj ⟨q, 3, n⟩ ⟨q + 2, 3, n⟩ :=
  interleaved_disj (by norm_num) (by norm_num) q n n

/-- Intra-cell: the three wires of one Gidney cell are pairwise distinct at every trip. -/
theorem measAdder_cell_ab (q : Int) (n : Nat) :
    ∀ i, i < n → (AP.wire ⟨q,3,n⟩ i) ≠ (AP.wire ⟨q+1,3,n⟩ i) :=
  @distinct_of_eq_stride ⟨q,3,n⟩ ⟨q+1,3,n⟩ rfl (by change (q:Int) ≠ q + 1; omega) n
theorem measAdder_cell_ac (q : Int) (n : Nat) :
    ∀ i, i < n → (AP.wire ⟨q,3,n⟩ i) ≠ (AP.wire ⟨q+2,3,n⟩ i) :=
  @distinct_of_eq_stride ⟨q,3,n⟩ ⟨q+2,3,n⟩ rfl (by change (q:Int) ≠ q + 2; omega) n
theorem measAdder_cell_bc (q : Int) (n : Nat) :
    ∀ i, i < n → (AP.wire ⟨q+1,3,n⟩ i) ≠ (AP.wire ⟨q+2,3,n⟩ i) :=
  @distinct_of_eq_stride ⟨q+1,3,n⟩ ⟨q+2,3,n⟩ rfl (by change (q:Int) + 1 ≠ q + 2; omega) n

/-! ### §8.2 Shor's Cuccaro chain — `q+2k`, `q+2k+1`, `q+2k+2`

`FormalRV/Shor/Program/Gadgets.lean`, `majChain` / `umaChainRev` / `majChainInv`; 17 of Shor's 117
wire expressions have stride 2.

⚠ **THE `a` AND `c` REGISTERS ARE NOT DISJOINT, AND MUST NOT BE.**  Offsets `0` and `2` are both
`≡ 0 (mod 2)`: cell `k`'s carry-out wire `q+2k+2` IS cell `k+1`'s carry-in wire `q+2(k+1)`.  That
is the ripple.  The procedure returns the TRUE answer, and the design lesson is that the obligation
for a chained gadget is INTRA-CELL distinctness (§8.2b), not inter-register disjointness of the
register decomposition. -/

theorem cuccaro_a_b (q : Int) (n : Nat) : Disj ⟨q, 2, n⟩ ⟨q + 1, 2, n⟩ :=
  interleaved_disj (by norm_num) (by norm_num) q n n

/-- `a` vs `c`: NOT disjoint — and the exact oracle agrees, so this is a true answer and not a
    checker gap. -/
theorem cuccaro_a_c_overlaps :
    AP.disjoint ⟨0, 2, 8⟩ ⟨2, 2, 8⟩ = false ∧ AP.disjointExact ⟨0, 2, 8⟩ ⟨2, 2, 8⟩ = false := by
  constructor <;> rfl

/-- §8.2b intra-cell — the three wires of one Cuccaro cell, every `k`, every base. -/
theorem cuccaro_cell_ab (q : Int) (n : Nat) :
    ∀ k, k < n → (AP.wire ⟨q,2,n⟩ k) ≠ (AP.wire ⟨q+1,2,n⟩ k) :=
  @distinct_of_eq_stride ⟨q,2,n⟩ ⟨q+1,2,n⟩ rfl (by change (q:Int) ≠ q + 1; omega) n
theorem cuccaro_cell_ac (q : Int) (n : Nat) :
    ∀ k, k < n → (AP.wire ⟨q,2,n⟩ k) ≠ (AP.wire ⟨q+2,2,n⟩ k) :=
  @distinct_of_eq_stride ⟨q,2,n⟩ ⟨q+2,2,n⟩ rfl (by change (q:Int) ≠ q + 2; omega) n
theorem cuccaro_cell_bc (q : Int) (n : Nat) :
    ∀ k, k < n → (AP.wire ⟨q+1,2,n⟩ k) ≠ (AP.wire ⟨q+2,2,n⟩ k) :=
  @distinct_of_eq_stride ⟨q+1,2,n⟩ ⟨q+2,2,n⟩ rfl (by change (q:Int) + 1 ≠ q + 2; omega) n

/-! ### §8.3 ⚠ THE TRUNCATION DEFECT — `3·(i-1)+2` — **FOUND HERE, FIXED IN THE PROGRAM 2026-08-14**

`GidneyPrograms.lean`, gadgets `gidneyLast` and `gidneyMeasLastRev`.  Over `Int` this register is
`⟨-1, 3, n⟩`.  `nonNegOn` REFUSES it, and it was right to: at `i = 0` the `Nat` expression
truncates to `2`, the SAME wire as `3·i+2`, so the gadget emitted `CX(2, 2)`.

WHAT THIS SECTION MEASURED, BEFORE THE FIX (shipped term,
`Circ.instantiate gidneyGadgets [] 256 [("n",1),("cb",100)] (call "gidneyAddMeasured" [n, cb])`):

    gidneyAddMeasured n=1  aliasing gates: [CX(2, 2), CX(2, 2)]
    gidneyAddMeasured n=2  aliasing gates: []
    gidneyLast (n-1) at n=1 : CCX(0, 1, 2) ; CX(2, 2)

`CX(q, q)` is exactly the term `LANGUAGE.md` §3 records as accepted by all five shipped guards and
proved not reversible.  It was reached by a SHIPPED gadget at `n = 1`, and the ℤ-model guard below
is what caught it.

★ THE PROGRAM WAS THEN CORRECTED, not the check.  Both carriers now wrap the chained-carry `CX` in
`ite (nonzero i)`; at `i = 0` there is genuinely no incoming carry (`c₀ = 0`), so `gidneyForward 1`
is the bare `CCX(0,1,2)`, and for `i ≥ 1` the emitted list is byte-identical to before.
`FormalRV/QParamSpec/Core/WireCensus.lean` §7 now measures

    gidneyAddMeasured n=1  aliasing gates: []            (n = 2, 3, 8 likewise, as before)

and — because `== []` is exactly the pin a BLIND detector would also pass — carries two negative
controls: `aliases` FIRES on the superseded unguarded term at `i = 0` and is SILENT on it at
`i = 1`, plus a `callCount = 0` pin so the emptiness is not a fuel-starved instantiation.

⚠ NOTHING BELOW WEAKENS.  The two theorems are statements about `AP` descriptors, not about the
shipped term: `⟨-1,3,1⟩` is still refused and still must be, because the descriptor is still what
the UNGUARDED branch denotes.  What changed is that the program no longer takes that branch at
`i = 0`.  This section is therefore the record of a check that did its job — the ℤ-model guard
found a live defect in a shipped gadget, and the gadget was repaired. -/

/-- The `n = 1` instance is REFUSED; the untruncated sibling register is accepted. -/
theorem gidneyLast_truncation_caught :
    AP.nonNegOn ⟨-1, 3, 1⟩ = false ∧ AP.nonNegOn ⟨2, 3, 8⟩ = true := by
  constructor <;> rfl

/-- ★ THE GUARD IS LOAD-BEARING, not decorative.  Over `Int` the two wires `3·(i-1)+2` and `3·i+2`
    are DISTINCT, so the ℤ model alone reports no alias.  It is the `Nat` truncation that makes
    them the same wire, which is why `nonNegOn` must be checked BEFORE `distinctOn` is trusted. -/
theorem truncation_creates_the_alias :
    AP.distinctOn ⟨-1, 3, 1⟩ ⟨2, 3, 1⟩ 1 = true      -- ℤ model: no alias …
  ∧ AP.aliasAt ⟨2, 3, 1⟩ ⟨2, 3, 1⟩ 1 = true          -- … ℕ reality after truncation: alias
  ∧ AP.nonNegOn ⟨-1, 3, 1⟩ = false := by             -- … and this is what refuses it
  refine ⟨rfl, rfl, rfl⟩

/-! ### §8.4 Grover — inputs `[0,n)` vs AND-chain ancillas `[anc, anc+n-2)`

`FormalRV/QParamSpec/Oracles.lean:47-53` (`andChain`).  Both strides are `1`, so `gcd = 1` divides everything
and the congruence arm is USELESS here.  The box arm decides it — GIVEN the placement precondition
`anc ≥ n`, which is a linear inequality over the parameters, not an injectivity obligation. -/

theorem grover_inputs_anc (n anc : Nat) (h : n ≤ anc) :
    Disj ⟨0, 1, n⟩ ⟨(anc : Int), 1, n - 2⟩ := by
  refine disj_of_below ?_
  intro i j hi _
  simp only [wire]
  have h1 : (i : Int) < (n : Int) := by exact_mod_cast hi
  have h2 : (n : Int) ≤ (anc : Int) := by exact_mod_cast h
  have h3 : (0 : Int) ≤ (j : Int) := Int.natCast_nonneg j
  linarith

/-- With a BAD placement the procedure declines — and the circuit really is broken.
    `Circ.instantiate exerciseGadgets [] 256 [("n",4),("anc",anc)] (call "mcz" [n, anc])` emits
    `CCX(0,1,0)` at `anc = 0`, `CCX(0,1,1)` and `CCX(2,1,2)` at `anc = 1`, and `CCX(2,2,3)` plus
    `ctrl 3 (·3)` at `anc = 2`.  Checked against the shipped gadget, not asserted. -/
theorem grover_bad_placement_declined :
    AP.disjoint ⟨0, 1, 4⟩ ⟨1, 1, 2⟩ = false ∧ AP.disjoint ⟨0, 1, 4⟩ ⟨4, 1, 2⟩ = true := by
  constructor <;> rfl

/-! ### §8.5 Shor's phase / arithmetic split, and the register swaps -/

/-- The phase register `[0, m)` and the arithmetic register placed at offset `m`
    (`FormalRV/QParamSpec/Programs.lean:101`, `Circ.embed (v "m") …`). -/
theorem shor_phase_arith (m bits : Nat) : Disj ⟨0, 1, m⟩ ⟨(m : Int), 1, bits⟩ := by
  refine disj_of_below ?_
  intro i j hi _
  simp only [wire]
  have h1 : (i : Int) < (m : Int) := by exact_mod_cast hi
  have h3 : (0 : Int) ≤ (j : Int) := Int.natCast_nonneg j
  linarith

/-- `swapAccMult` (`Gadgets.lean`): the stride-2 register `2+2s+1` against the stride-1 register
    `2+(2·bits+1)+s`, for `s < bits`.  DIFFERENT strides, so the congruence arm cannot help
    (`gcd(2,1) = 1`); the box arm decides it because `3 + 2(bits-1) = 2·bits+1 < 2·bits+3`.
    ★ Proved for EVERY `bits`, so this needs no instantiation either. -/
theorem shor_swapAccMult (bits : Nat) :
    Disj ⟨3, 2, bits⟩ ⟨2 * (bits : Int) + 3, 1, bits⟩ := by
  refine disj_of_below ?_
  intro i j hi _
  simp only [wire]
  have h1 : (i : Int) + 1 ≤ (bits : Int) := by exact_mod_cast hi
  have h3 : (0 : Int) ≤ (j : Int) := Int.natCast_nonneg j
  linarith

/-- `qftInv`'s bit reversal: `swapW(base+i, base+n-1-i)` for `i < n/2` — strides `+1` and `−1`.
    `LANGUAGE.md` §3 names this the case that "is injective only when `i < n/2`, which is the loop
    bound", and concedes it as a residual obligation.

    ★ IT IS NOT AN OBLIGATION.  `aliasAt` solves `2i = n-1` exactly; the solution is `(n-1)/2`,
    which for odd `n` equals the loop bound `n/2` (hence is excluded) and for even `n` does not
    exist at all.  Proved here for every `n` and every `base`. -/
theorem qftInv_reversal (base : Int) (n : Nat) :
    ∀ i, i < n / 2 →
      (AP.wire ⟨base, 1, n/2⟩ i) ≠ (AP.wire ⟨base + (n : Int) - 1, -1, n/2⟩ i) := by
  intro i hi h
  simp only [wire] at h
  have h2 : 2 * (i : Int) = (n : Int) - 1 := by linarith
  have hn : 2 * i + 1 = n := by omega
  omega

/-! ### §8.6 THE ONE EXCEPTION — Lookup's segment-major output register

`GidneyPrograms.lean:208-213`.  The wire is

    posBase + segStride·((W-1-j)/segLen) + posStride·((W-1-j) mod segLen)

and `j` occurs under both `/` and `mod`.  At the only call site in the corpus (`unaryQROM`, which
fixes `segLen := W` and `segStride := 0`) plus the range fact `j < W`, it reduces to
`posBase + posStride·(W-1-j)`: an arithmetic progression whose STRIDE IS THE SYMBOLIC PARAMETER
`posStride`.

So the exception is real but narrow.  Instantiating `posStride` restores full decidability, and
`posStride` is a placement parameter — exactly the kind an elaborator knows. -/

theorem lookup_output_decided_once_posStride_is_known :
    -- W = 8, address register [0,4); posStride = 1, posBase = 100 ⟹ ⟨100+7, -1, 8⟩
    AP.disjoint ⟨0, 1, 4⟩ ⟨107, -1, 8⟩ = true
    -- posStride = 3 (segment-major), posBase = 100 ⟹ ⟨100+3·7, -3, 8⟩
  ∧ AP.disjoint ⟨0, 1, 4⟩ ⟨121, -3, 8⟩ = true
    -- posStride = 1, posBase = 2: the output register really does overlap the address register
  ∧ AP.disjoint ⟨0, 1, 4⟩ ⟨9, -1, 8⟩ = false
  ∧ AP.disjointExact ⟨0, 1, 4⟩ ⟨9, -1, 8⟩ = false := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- Lookup's OTHER registers are all unit-stride and decided by the box arm, for every width:
    address `[addrBase, addrBase+d)` against ancillas `[ancBase, ancBase+d)`. -/
theorem lookup_addr_anc (addrBase ancBase d : Nat) (h : addrBase + d ≤ ancBase) :
    Disj ⟨(addrBase : Int), 1, d⟩ ⟨(ancBase : Int), 1, d⟩ := by
  refine disj_of_below ?_
  intro i j hi _
  simp only [wire]
  have h1 : (i : Int) + 1 ≤ (d : Int) := by exact_mod_cast hi
  have h2 : (addrBase : Int) + (d : Int) ≤ (ancBase : Int) := by exact_mod_cast h
  have h3 : (0 : Int) ≤ (j : Int) := Int.natCast_nonneg j
  linarith

/-! ### §8.7 DJ — inputs `[0,n)`, target `n`, records `[rec+n, rec+2n)`

    ⚠ THE BAND MOVED (2026-08-18) and this heading said `[rec, rec+n)`.  Under the 0-based
    private-record convention a program's slot `c[j]` is record wire `qubits + j`, and `dj`
    declares `q: rec + n`.  `dj_records` below is PARAMETRIC in the base, so instantiating it
    at `rec := rec + n` is the right statement and the LEMMA does not move -- only this
    heading and the ledger row were wrong.

The target is a stride-`0` register: `X(n)`, `H(n)`, `CX(i, n)`.  Stride `0` needs no special code
in either arm. -/

theorem dj_inputs_target (n : Nat) : Disj ⟨0, 1, n⟩ ⟨(n : Int), 0, 1⟩ := by
  refine disj_of_below ?_
  intro i j hi _
  simp only [wire]
  have h1 : (i : Int) < (n : Int) := by exact_mod_cast hi
  linarith

theorem dj_records (n rec : Nat) (h : n < rec) :
    Disj ⟨(n : Int), 0, 1⟩ ⟨(rec : Int), 1, n⟩ := by
  refine disj_of_below ?_
  intro i j _ _
  simp only [wire]
  have h1 : (n : Int) < (rec : Int) := by exact_mod_cast h
  have h3 : (0 : Int) ≤ (j : Int) := Int.natCast_nonneg j
  linarith

/-- A target placed INSIDE the input register is refused. -/
theorem dj_bad_target : AP.disjoint ⟨0, 1, 8⟩ ⟨7, 0, 1⟩ = false := rfl

/-! ### §8.8 THE ARM-BY-ARM LEDGER — which arm decides which real layout

| layout | theorem | arm | ∀ width? | side condition |
|---|---|---|---|---|
| MeasAdder `3i / 3i+1 / 3i+2` | `measAdder_a_b` … `_a_and` | congruence | **yes** | none |
| MeasAdder intra-cell | `measAdder_cell_*` | equal-stride | **yes** | none |
| Cuccaro `q+2k / q+2k+1` | `cuccaro_a_b` | congruence | **yes** | none |
| Cuccaro `q+2k / q+2k+2` | `cuccaro_a_c_overlaps` | — they OVERLAP; correct answer | at `n = 8` | — |
| Cuccaro intra-cell | `cuccaro_cell_*` | equal-stride | **yes** | none |
| Shor `swapAccMult` | `shor_swapAccMult` | box | **yes** | none |
| Shor phase vs arithmetic | `shor_phase_arith` | box | **yes** | none |
| Shor `qftInv` reversal | `qftInv_reversal` | `aliasAt` | **yes** | none |
| Grover inputs vs ancillas | `grover_inputs_anc` | box | **yes** | `anc ≥ n` |
| Lookup addr vs anc | `lookup_addr_anc` | box | **yes** | `addrBase+d ≤ ancBase` |
| Lookup output register | `lookup_output_decided_…` | box | **NO** | `posStride` concrete |
| DJ inputs vs target | `dj_inputs_target` | box | **yes** | none |
| DJ target vs records | `dj_records` | box | **yes** | `rec > n`, at base `rec+n` |

Three things are worth reading off this table.

1.  EVERY LAYOUT IN THE CORPUS EXCEPT ONE is decided for every width — not checked at a parameter
    point.  That is stronger than the hypothesis claimed.  The reason is structural: the congruence
    arm ignores `len` entirely, and the box arm reduces to a linear inequality over the placement
    parameters, which `omega` discharges symbolically because the strides are literals.
2.  The one exception is Lookup's output register, and it is exceptional for a NAMED reason — its
    stride is the symbolic parameter `posStride`, not a literal.  Give `posStride` a value and the
    row joins the others.
3.  Nothing in the corpus lands in the incomplete region of §5 (`incomplete_witness`).  The two
    arms are complete ON THIS CORPUS even though they are not complete in general; §9's
    `arms_agree_with_oracle` checks that against the exact oracle.

The residual side conditions (`anc ≥ n`, `addrBase+d ≤ ancBase`, `rec > n`) are PLACEMENT
preconditions — linear inequalities on parameters the caller supplies — not injectivity
obligations about an unknown function.  That is the difference the design buys, and §8.4's
`grover_bad_placement_declined` shows the condition is not decorative: below it the shipped `mcz`
really does emit `CCX(0,1,1)`. -/

/-! ## §9. NON-VACUITY

`Disj` is a `∀`, so it is true of two EMPTY registers, and every theorem in §8 would hold with
`Mem` uninhabited.  These witnesses show the statements have content: the registers are populated,
the checker returns `false` on real overlaps, and `aliasAt` really does fire. -/

/-- `Mem` is inhabited: wire 2 of the stride-3 `and` register at width 5 is index 8. -/
theorem mem_witness : AP.Mem ⟨2, 3, 5⟩ 8 := ⟨2, by show 2 < 5; omega, by rfl⟩

/-- All three registers §8.1 separates are populated at width 5. -/
theorem measAdder_registers_populated :
    AP.Mem ⟨0, 3, 5⟩ 12 ∧ AP.Mem ⟨1, 3, 5⟩ 13 ∧ AP.Mem ⟨2, 3, 5⟩ 14 :=
  ⟨⟨4, by show 4 < 5; omega, by rfl⟩,
   ⟨4, by show 4 < 5; omega, by rfl⟩,
   ⟨4, by show 4 < 5; omega, by rfl⟩⟩

/-- …and `measAdder_a_b` therefore says something: 13 is in the `b` register and not in `a`. -/
theorem measAdder_a_b_has_content : ¬ AP.Mem ⟨0, 3, 5⟩ 13 := by
  intro h
  exact measAdder_a_b 0 5 13 h ⟨4, by show 4 < 5; omega, by rfl⟩

/-- `AP.disjoint` is not constantly `true`: it refuses three real overlaps. -/
theorem disjoint_not_constant :
    AP.disjoint ⟨0, 1, 4⟩ ⟨1, 1, 2⟩ = false        -- Grover with `anc < n`
  ∧ AP.disjoint ⟨0, 2, 8⟩ ⟨2, 2, 8⟩ = false        -- the Cuccaro ripple, genuinely shared
  ∧ AP.disjoint ⟨0, 1, 8⟩ ⟨7, 0, 1⟩ = false := by  -- a DJ target inside the input register
  refine ⟨rfl, rfl, rfl⟩

/-- `AP.aliasAt` is not constantly `false`: it fires on the truncated Gidney wire, on a repeated
    wire, and on the crossing point of two opposite-stride registers. -/
theorem aliasAt_not_constant :
    AP.aliasAt ⟨2, 3, 4⟩ ⟨2, 3, 4⟩ 4 = true         -- `ctrl q (X q)` — the same wire twice
  ∧ AP.aliasAt ⟨0, 1, 8⟩ ⟨6, -1, 8⟩ 8 = true        -- an EVEN gap: the reversal crosses at i = 3
  ∧ AP.aliasAt ⟨0, 1, 8⟩ ⟨6, -1, 8⟩ 3 = false       -- …excluded once the loop bound is 3
  ∧ AP.aliasAt ⟨0, 1, 8⟩ ⟨7, -1, 8⟩ 8 = false := by -- an ODD gap never crosses at an integer
  refine ⟨rfl, rfl, rfl, rfl⟩

/-! The two arms are checked against the exact oracle on every register shape §8 mentions, at a
concrete width.  Soundness says `disjoint → disjointExact`; the reverse arrow failing on some pair
would be an incompleteness, and this corpus does not exhibit one. -/
set_option maxRecDepth 100000 in
theorem arms_agree_with_oracle :
    (List.flatMap
      (fun r => (([(⟨0,3,8⟩ : AP), ⟨1,3,8⟩, ⟨2,3,8⟩, ⟨0,2,8⟩, ⟨1,2,8⟩, ⟨2,2,8⟩,
                   ⟨0,1,8⟩, ⟨8,1,8⟩, ⟨8,0,1⟩, ⟨3,2,8⟩, ⟨19,1,8⟩, ⟨107,-1,8⟩] : List AP).map
                  (fun s => AP.disjoint r s == AP.disjointExact r s)))
      [(⟨0,3,8⟩ : AP), ⟨1,3,8⟩, ⟨2,3,8⟩, ⟨0,2,8⟩, ⟨1,2,8⟩, ⟨2,2,8⟩,
       ⟨0,1,8⟩, ⟨8,1,8⟩, ⟨8,0,1⟩, ⟨3,2,8⟩, ⟨19,1,8⟩, ⟨107,-1,8⟩]).all id = true := by
  rfl

end FormalRV.QParamSpec.Core
