/-
  FormalRV.Shor.ProgramAdapters.GE2021.Runway.ValueGate
  ────────────────────────────────────────────────────
  OBLIGATION DISCHARGED: the **VALUE** half of FUNCTIONAL correctness for GE2021's `k`-piece
  carry-runway adder in the paper's CONTIGUOUS register layout — stated entirely in repo `Gate`
  vocabulary.

  ★ There is NO program in this file: no `Circ`, no `GateLang`, no `GE2021Paper`.  It is a pure
  induction over the repo's verified `relocatedAdderCircuit`, which is why it is separable at all.
  `Runway/Value.lean` and `Runway/ValueFold.lean` are the two-line modules that carry it onto the
  shipped program.

  ## THE LAYOUT — `anc/estimate_costs.py:164-166`, in Lean

  Write `L := pieceLen`, `k := pieceCount`, `q := qStart`, `A := q + k·L`.

  * piece `p`'s ACCUMULATOR is `[q + p·L, q + p·L + L)`; the `k` accumulator bands TILE
    `[q, q + k·L) = [q, A)` FLUSH, and `k·L` is exactly `estimate_costs.py:166`'s `reg_len`;
  * piece `p`'s ADDEND is `[A + p·(L+1), A + p·(L+1) + L)` and its carry-in ancilla is the one
    extra slot at `A + p·(L+1) + L`; those bands tile `[A, A + k·(L+1))` flush;
  * so the whole footprint is `[q, q + k·(2L+1))` — the SAME width the pre-repair interleaved
    layout had, which is why `Runway/Layout.lean`'s bound survives verbatim.

  ⚠ TERMINOLOGY TRAP.  The repo's `RunwayAdderContiguous` means contiguous PLACE VALUE (each
  piece's runway carry lands at the next piece's low place).  The repair here is about the
  contiguous WIRE LAYOUT.  They are different axes; this file needs both, and they are kept
  visibly separate: `relocContigDecode` is the place-value fold, `rwAccBase`/`rwAddBase` are
  the wire map.

  ⚠ HONEST READING.  A piece has NO spare accumulator bit: the "runway" IS the top bit of the
  `L`-wide accumulator, so the PAYLOAD is only `L - 1` bits.  Under `relocKCleanAt` (carry-in,
  runway and addend-top pre-cleared) the `L`-bit register holds `a_p + b_p` EXACTLY, carry
  included, with no truncation.  Without the runway precondition the honest statement is
  `(a + b) mod 2^L`, which is what `relocated_sumCorrect` gives; there is no third reading.

  ## What this module DELIBERATELY does not import

  * `FormalRV.Shor.Program.*` — nothing here mentions the program.
  * `FormalRV.Contract.*` — no obligation vocabulary.
  * `GE2021/Runway/Base.lean` and every other runway module.
  * `FormalRV.Shor.RunwayWindowed.RunwayLayout` — the INTERLEAVED `runwayAddKAt` and the
    `KSegment` `segBase`/`segStride` vocabulary are dead here: they cannot express the
    two-band layout at any `(gSep, base)`.
-/
import FormalRV.Arithmetic.Adder.RelocatedTransport
import FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional.TwoSegment
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

open FormalRV.Framework (Gate)
open FormalRV.BQAlgo
open FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional
  (decodeReg_succ_of_top_false decodeReg_lt)

set_option autoImplicit false
set_option maxRecDepth 40000

/-! ## §0. THE WIRE MAP

★ `A` (the addend band's origin) is a FREE parameter of every definition below, and that is
structural rather than stylistic: the `k`-piece chain must be PREFIX-CLOSED for the induction on
`k` to close, and `relocRunwayAddAt L q A (k+1) = seq (relocRunwayAddAt L q A k) (piece k)` holds
only with `A` HELD FIXED.  If `A` were computed from the recursion index (`A := q + k·L`) the
family would not be prefix-closed.  `A` is instantiated to `q + pieceCount·pieceLen` exactly once,
at the program boundary in `Runway/Functional.lean`. -/

/-- Piece `p`'s ACCUMULATOR base, `q + p·L`. -/
def rwAccBase (L q p : Nat) : Nat := q + p * L

/-- Piece `p`'s ADDEND base, `A + p·(L+1)`; its carry-in ancilla is the extra slot at `+L`. -/
def rwAddBase (L A p : Nat) : Nat := A + p * (L + 1)

/-- Piece `p`'s relocated Cuccaro adder. -/
def relocSegAddAt (L q A p : Nat) : Gate :=
  relocatedAdderCircuit (rwAccBase L q p) (rwAddBase L A p) L

/-- **The `k`-piece CONTIGUOUS carry-runway adder.**  Left-associated, seeded at `Gate.I` — the
same accumulate shape `Circ.applyNat`'s `forRange` left fold emits. -/
def relocRunwayAddAt (L q A : Nat) : Nat → Gate
  | 0     => Gate.I
  | k + 1 => Gate.seq (relocRunwayAddAt L q A k) (relocSegAddAt L q A k)

theorem relocRunwayAddAt_zero (L q A : Nat) : relocRunwayAddAt L q A 0 = Gate.I := rfl

theorem relocRunwayAddAt_succ (L q A k : Nat) :
    relocRunwayAddAt L q A (k + 1)
      = Gate.seq (relocRunwayAddAt L q A k) (relocSegAddAt L q A k) := rfl

/-- Piece `m`'s full `L`-bit register (payload + runway). -/
def relocSegRegAt (L q m : Nat) (f : Nat → Bool) : Nat :=
  decodeReg (fun i => rwAccBase L q m + i) L f

/-- Piece `m`'s `(L-1)`-bit augend PAYLOAD. -/
def relocSegAugAt (L q m : Nat) (f : Nat → Bool) : Nat :=
  decodeReg (fun i => rwAccBase L q m + i) (L - 1) f

/-- Piece `m`'s `(L-1)`-bit addend PAYLOAD. -/
def relocSegAddendAt (L A m : Nat) (f : Nat → Bool) : Nat :=
  decodeReg (fun i => rwAddBase L A m + i) (L - 1) f

/-- The INPUT condition: every piece's carry-in ancilla, accumulator runway and addend top bit
are pre-cleared.  Clause order is ⟨carry-in, runway, addend-top⟩. -/
def relocKCleanAt (L q A k : Nat) (f : Nat → Bool) : Prop :=
  ∀ j, j < k →
    f (rwAddBase L A j + L) = false
    ∧ f (rwAccBase L q j + (L - 1)) = false
    ∧ f (rwAddBase L A j + (L - 1)) = false

/-- The re-establishable INVARIANT: only the carry-in ancilla and the addend top bit.  The
accumulator RUNWAYS may be dirty — they are what absorbs the deferred carries, which is the
entire point of an oblivious carry runway.  Clause order matches `relocKCleanAt`'s first and
third. -/
def relocIterReadyAt (L q A k : Nat) (f : Nat → Bool) : Prop :=
  ∀ j, j < k →
    f (rwAddBase L A j + L) = false
    ∧ f (rwAddBase L A j + (L - 1)) = false

/-- The support of the first `m` pieces: `[q, q+m·L) ∪ [A, A+m·(L+1))`. -/
def relocTouched (L q A m p : Nat) : Prop :=
  (q ≤ p ∧ p < q + m * L) ∨ (A ≤ p ∧ p < A + m * (L + 1))

/-! ## §1. VALIDITY IS FREE

Every `relocated_*` obligation is gated on `accBase + n ≤ addBase`.  For piece `p < k` under
`q + k·L ≤ A` that reduces to `L ≤ k·L + p`, which needs no new hypothesis anywhere. -/

theorem relocSeg_valid (L q A k p : Nat) (hA : q + k * L ≤ A) (hp : p < k) :
    rwAccBase L q p + L ≤ rwAddBase L A p := by
  unfold rwAccBase rwAddBase
  have h1 : p * L + L ≤ k * L := by
    have h2 : (p + 1) * L ≤ k * L := Nat.mul_le_mul_right L (by omega)
    have h3 : (p + 1) * L = p * L + L := by ring
    omega
  omega

/-! ## §2. LEAF EXACTNESS — the `% 2^L` disappears under `relocKCleanAt`

`relocated_sumCorrect` (`RelocatedTransport.lean:111`) delivers `(a + b) % 2^n` at the FULL width
`n`.  Pre-clearing the runway and the addend top bit makes both operands `< 2^(L-1)`, so the sum is
`< 2^L` and `Nat.mod_eq_of_lt` erases the modulus.  This is the relocated twin of KSegment's
`segReg_segAdd_exact_base`, which was already exact because it was stated in `g+1` form. -/

theorem relocated_exact (g accBase addBase : Nat) (f : Nat → Bool)
    (hv : accBase + (g + 1) ≤ addBase)
    (hanc : f (addBase + (g + 1)) = false)
    (hrun : f (accBase + g) = false)
    (haddtop : f (addBase + g) = false) :
    decodeReg (fun i => accBase + i) (g + 1)
        (Gate.applyNat (relocatedAdderCircuit accBase addBase (g + 1)) f)
      = decodeReg (fun i => accBase + i) g f + decodeReg (fun i => addBase + i) g f := by
  rw [relocated_sumCorrect (g + 1) accBase addBase f hv hanc]
  rw [decodeReg_succ_of_top_false (fun i => accBase + i) g f hrun,
      decodeReg_succ_of_top_false (fun i => addBase + i) g f haddtop]
  have ha : decodeReg (fun i => accBase + i) g f < 2 ^ g := decodeReg_lt _ g f
  have hb : decodeReg (fun i => addBase + i) g f < 2 ^ g := decodeReg_lt _ g f
  have hpow : (2 : Nat) ^ g + 2 ^ g = 2 ^ (g + 1) := by rw [pow_succ]; ring
  exact Nat.mod_eq_of_lt (by omega)

/-! ## §3. FRAMES — assembled from `relocated_frame` and `relocated_gap_frame`

The three cases below are exhaustive and are what makes the pieces INDEPENDENT: a higher piece's
accumulator sits inside a lower piece's GAP `[accBase+L, addBase)`, and a lower piece's addend band
also sits in a higher piece's gap.  `relocated_gap_frame` (`RelocatedTransport.lean:205`) is the
load-bearing one — the coarse frame alone would NOT give this. -/

/-- One piece leaves every wire outside its own two bands alone. -/
theorem relocSegAddAt_frame (L q A k p m : Nat) (f : Nat → Bool)
    (hA : q + k * L ≤ A) (hm : m < k)
    (hp : p < rwAccBase L q m
          ∨ (rwAccBase L q m + L ≤ p ∧ p < rwAddBase L A m)
          ∨ rwAddBase L A m + L < p) :
    Gate.applyNat (relocSegAddAt L q A m) f p = f p := by
  have hv := relocSeg_valid L q A k m hA hm
  rcases hp with h | h | h
  · exact relocated_frame L (rwAccBase L q m) (rwAddBase L A m) f p hv
      (by unfold inBlock; omega)
  · exact relocated_gap_frame L (rwAccBase L q m) (rwAddBase L A m) f p hv h.1 h.2
  · exact relocated_frame L (rwAccBase L q m) (rwAddBase L A m) f p hv
      (by unfold inBlock; omega)

/-- **★ THE FRAME OF THE WHOLE CHAIN.**  Every wire outside `[q, q+m·L) ∪ [A, A+m·(L+1))` reads
exactly what it read on entry, from ANY state. -/
theorem relocRunwayAddAt_frame (L q A : Nat) :
    ∀ (m : Nat), q + m * L ≤ A → ∀ (f : Nat → Bool) (p : Nat), ¬ relocTouched L q A m p →
      Gate.applyNat (relocRunwayAddAt L q A m) f p = f p := by
  intro m
  induction m with
  | zero => intro _ f p _; rfl
  | succ n ih =>
      intro hA f p hp
      have hsL : (n + 1) * L = n * L + L := by ring
      have hsA : (n + 1) * (L + 1) = n * (L + 1) + L + 1 := by ring
      have hAn : q + n * L ≤ A := by omega
      have hnot : ¬ relocTouched L q A n p := by
        unfold relocTouched at hp ⊢
        omega
      have hstep : Gate.applyNat (relocSegAddAt L q A n) (Gate.applyNat
          (relocRunwayAddAt L q A n) f) p
          = Gate.applyNat (relocRunwayAddAt L q A n) f p := by
        refine relocSegAddAt_frame L q A (n + 1) p n _ hA (by omega) ?_
        unfold relocTouched at hp
        unfold rwAccBase rwAddBase
        omega
      show Gate.applyNat (relocSegAddAt L q A n) (Gate.applyNat
        (relocRunwayAddAt L q A n) f) p = f p
      rw [hstep]
      exact ih hAn f p hnot

/-- The whole chain leaves everything strictly below `q` untouched. -/
theorem relocRunwayAddAt_fixes_below (L q A k : Nat) (hA : q + k * L ≤ A)
    (f : Nat → Bool) (p : Nat) (hp : p < q) :
    Gate.applyNat (relocRunwayAddAt L q A k) f p = f p :=
  relocRunwayAddAt_frame L q A k hA f p (by unfold relocTouched; omega)

/-- **★ THE FOOTPRINT, AS A FRAME.**  With `A = q + k·L` the two bands tile
`[q, q + k·(2L+1))` exactly, so this is the tight statement. -/
theorem relocRunwayAddAt_frame_flush (L q k : Nat) (f : Nat → Bool) (p : Nat)
    (hp : p < q ∨ q + k * (2 * L + 1) ≤ p) :
    Gate.applyNat (relocRunwayAddAt L q (q + k * L) k) f p = f p := by
  refine relocRunwayAddAt_frame L q (q + k * L) k (by omega) f p ?_
  unfold relocTouched
  have h : k * (2 * L + 1) = k * L + k * (L + 1) := by ring
  omega

/-- The prefix of `k` pieces does not touch piece `k`'s ACCUMULATOR band. -/
theorem relocRunwayAddAt_fixes_top_acc (L q A k i : Nat) (hA : q + (k + 1) * L ≤ A)
    (f : Nat → Bool) (hi : i < L) :
    Gate.applyNat (relocRunwayAddAt L q A k) f (rwAccBase L q k + i)
      = f (rwAccBase L q k + i) := by
  have hs : (k + 1) * L = k * L + L := by ring
  refine relocRunwayAddAt_frame L q A k (by omega) f _ ?_
  unfold relocTouched rwAccBase
  omega

/-- The prefix of `k` pieces does not touch piece `k`'s ADDEND band or its carry-in. -/
theorem relocRunwayAddAt_fixes_top_add (L q A k i : Nat) (hA : q + (k + 1) * L ≤ A)
    (f : Nat → Bool) (hi : i ≤ L) :
    Gate.applyNat (relocRunwayAddAt L q A k) f (rwAddBase L A k + i)
      = f (rwAddBase L A k + i) := by
  have hs : (k + 1) * L = k * L + L := by ring
  refine relocRunwayAddAt_frame L q A k (by omega) f _ ?_
  unfold relocTouched rwAddBase
  omega

/-! ## §4. ★★ THE `k`-PIECE VALUE THEOREM -/

/-- A LATER piece's add leaves an EARLIER piece's full register alone: the earlier accumulator
band sits strictly below the later piece's accumulator base. -/
theorem relocSegAddAt_fixes_segRegAt_below (L q A k m j : Nat) (g : Nat → Bool)
    (hA : q + k * L ≤ A) (hj : j < k) (hm : m < j) :
    relocSegRegAt L q m (Gate.applyNat (relocSegAddAt L q A j) g) = relocSegRegAt L q m g := by
  unfold relocSegRegAt
  apply decodeReg_ext
  intro i hi
  refine relocSegAddAt_frame L q A k _ j g hA hj (Or.inl ?_)
  unfold rwAccBase
  have h1 : (m + 1) * L ≤ j * L := Nat.mul_le_mul_right L (by omega)
  have h2 : (m + 1) * L = m * L + L := by ring
  omega

/-- **★★ MAIN.**  After the whole `k`-piece CONTIGUOUS carry-runway adder, EVERY piece `m < k`'s
width-`L` accumulator register holds EXACTLY `a_m + b_m` — the carry deposited in that piece's
runway, no truncation, no overflow precondition. -/
theorem relocSegRegAt_relocRunwayAddAt_eq (L q A : Nat) (hL : 0 < L) :
    ∀ (k : Nat), q + k * L ≤ A → ∀ (f : Nat → Bool), relocKCleanAt L q A k f →
      ∀ (m : Nat), m < k →
        relocSegRegAt L q m (Gate.applyNat (relocRunwayAddAt L q A k) f)
          = relocSegAugAt L q m f + relocSegAddendAt L A m f := by
  obtain ⟨g, rfl⟩ : ∃ g, L = g + 1 := ⟨L - 1, by omega⟩
  intro k
  induction k with
  | zero => intro _ f _ m hm; omega
  | succ k ih =>
      intro hA f hclean m hm
      have hAk : q + k * (g + 1) ≤ A := by
        have hs : (k + 1) * (g + 1) = k * (g + 1) + (g + 1) := by ring
        omega
      have hAk1 : q + (k + 1) * (g + 1) ≤ A := hA
      set st := Gate.applyNat (relocRunwayAddAt (g + 1) q A k) f with hst
      have happ : Gate.applyNat (relocRunwayAddAt (g + 1) q A (k + 1)) f
          = Gate.applyNat (relocSegAddAt (g + 1) q A k) st := rfl
      rcases Nat.lt_or_ge m k with hmk | hmk
      · rw [happ, relocSegAddAt_fixes_segRegAt_below (g + 1) q A (k + 1) m k st hA
              (by omega) hmk, hst]
        exact ih hAk f (fun j hj => hclean j (by omega)) m hmk
      · have hmeq : m = k := by omega
        subst hmeq
        rw [happ]
        obtain ⟨hAnc, hRun, hAddTop⟩ := hclean m hm
        have hv := relocSeg_valid (g + 1) q A (m + 1) m hA hm
        have hAnc' : st (rwAddBase (g + 1) A m + (g + 1)) = false := by
          rw [hst, relocRunwayAddAt_fixes_top_add (g + 1) q A m (g + 1) hAk1 f (le_refl _)]
          exact hAnc
        have hRun' : st (rwAccBase (g + 1) q m + g) = false := by
          rw [hst, relocRunwayAddAt_fixes_top_acc (g + 1) q A m g hAk1 f (by omega)]
          exact (by simpa using hRun)
        have hAddTop' : st (rwAddBase (g + 1) A m + g) = false := by
          rw [hst, relocRunwayAddAt_fixes_top_add (g + 1) q A m g hAk1 f (by omega)]
          exact (by simpa using hAddTop)
        have hexact := relocated_exact g (rwAccBase (g + 1) q m) (rwAddBase (g + 1) A m) st
          hv hAnc' hRun' hAddTop'
        have hlhs : relocSegRegAt (g + 1) q m
              (Gate.applyNat (relocSegAddAt (g + 1) q A m) st)
            = decodeReg (fun i => rwAccBase (g + 1) q m + i) (g + 1)
                (Gate.applyNat (relocatedAdderCircuit (rwAccBase (g + 1) q m)
                  (rwAddBase (g + 1) A m) (g + 1)) st) := rfl
        rw [hlhs, hexact]
        have hAread : decodeReg (fun i => rwAccBase (g + 1) q m + i) g st
            = relocSegAugAt (g + 1) q m f := by
          unfold relocSegAugAt
          simp only [Nat.add_sub_cancel]
          apply decodeReg_ext; intro i hi
          rw [hst]
          exact relocRunwayAddAt_fixes_top_acc (g + 1) q A m i hAk1 f (by omega)
        have hBread : decodeReg (fun i => rwAddBase (g + 1) A m + i) g st
            = relocSegAddendAt (g + 1) A m f := by
          unfold relocSegAddendAt
          simp only [Nat.add_sub_cancel]
          apply decodeReg_ext; intro i hi
          rw [hst]
          exact relocRunwayAddAt_fixes_top_add (g + 1) q A m i hAk1 f (by omega)
        rw [hAread, hBread]

/-! ## §5. CONTIGUOUS PLACE VALUE — the `k` pieces are ONE integer

Piece `m`'s runway sits at internal place `2^(L-1)`, so it lands at global place
`2^((m+1)·(L-1))` — piece `m+1`'s low place — and the inter-piece carry-fold is performed
implicitly by place value.  That argument is about PLACE VALUE and is completely orthogonal to
the wire layout, which is why the headline survives the relocation with only the index family
swapped. -/

def relocContigDecode (L q : Nat) : Nat → (Nat → Bool) → Nat
  | 0,     _ => 0
  | k + 1, f => relocContigDecode L q k f + relocSegRegAt L q k f * 2 ^ (k * (L - 1))

def relocContigAugend (L q : Nat) : Nat → (Nat → Bool) → Nat
  | 0,     _ => 0
  | k + 1, f => relocContigAugend L q k f + relocSegAugAt L q k f * 2 ^ (k * (L - 1))

def relocContigAddend (L A : Nat) : Nat → (Nat → Bool) → Nat
  | 0,     _ => 0
  | k + 1, f => relocContigAddend L A k f + relocSegAddendAt L A k f * 2 ^ (k * (L - 1))

/-- The place-value fold, from the per-piece equations.  Purely arithmetic: no circuit. -/
theorem relocContigDecode_of_pieces (L q A : Nat) :
    ∀ (k : Nat) (out f : Nat → Bool),
      (∀ m, m < k → relocSegRegAt L q m out
          = relocSegAugAt L q m f + relocSegAddendAt L A m f) →
      relocContigDecode L q k out = relocContigAugend L q k f + relocContigAddend L A k f := by
  intro k
  induction k with
  | zero => intro _ _ _; rfl
  | succ n ih =>
      intro out f h
      show relocContigDecode L q n out + relocSegRegAt L q n out * 2 ^ (n * (L - 1))
        = (relocContigAugend L q n f + relocSegAugAt L q n f * 2 ^ (n * (L - 1)))
          + (relocContigAddend L A n f + relocSegAddendAt L A n f * 2 ^ (n * (L - 1)))
      rw [h n (by omega), ih out f (fun m hm => h m (by omega))]
      ring

/-- The place-value fold of an ACCUMULATION step. -/
theorem relocContigDecode_of_pieces_add (L q A : Nat) :
    ∀ (k : Nat) (out f : Nat → Bool),
      (∀ m, m < k → relocSegRegAt L q m out
          = relocSegRegAt L q m f + relocSegAddendAt L A m f) →
      relocContigDecode L q k out = relocContigDecode L q k f + relocContigAddend L A k f := by
  intro k
  induction k with
  | zero => intro _ _ _; rfl
  | succ n ih =>
      intro out f h
      show relocContigDecode L q n out + relocSegRegAt L q n out * 2 ^ (n * (L - 1))
        = (relocContigDecode L q n f + relocSegRegAt L q n f * 2 ^ (n * (L - 1)))
          + (relocContigAddend L A n f + relocSegAddendAt L A n f * 2 ^ (n * (L - 1)))
      rw [h n (by omega), ih out f (fun m hm => h m (by omega))]
      ring

/-- **★★★ THE CONTIGUOUS HEADLINE.**  The `k` pieces together represent ONE integer, and after
the chain that integer is exactly `augend + addend`. -/
theorem relocRunwayAddAt_contiguous (L q A : Nat) (hL : 0 < L) (k : Nat)
    (hA : q + k * L ≤ A) (f : Nat → Bool) (hclean : relocKCleanAt L q A k f) :
    relocContigDecode L q k (Gate.applyNat (relocRunwayAddAt L q A k) f)
      = relocContigAugend L q k f + relocContigAddend L A k f :=
  relocContigDecode_of_pieces L q A k _ f
    (relocSegRegAt_relocRunwayAddAt_eq L q A hL k hA f hclean)

/-! ## §6. ★ WORKSPACE — the addend band is RESTORED and the invariant is RE-ESTABLISHED -/

/-- **★★ Every ADDEND-BLOCK wire comes back to its entry value**, from ANY state.

⚠ DELIBERATE STRENGTHENING over the pre-repair statement, and it is free: the bound is
`i < L` (payload AND pad), not `i < L - 1` (payload only), because `relocated_addendRestored`
is stated for every `i < n`.  `WindowInv.high_clean`'s addend leg wants the pad wire too, and
under the old bound it was not covered.  NOTE there is no `relocIterReadyAt` hypothesis either:
the restore is unconditional. -/
theorem relocRunwayAddAt_fixes_addend_bit (L q A : Nat) :
    ∀ (k : Nat), q + k * L ≤ A → ∀ (f : Nat → Bool) (j : Nat), j < k → ∀ (i : Nat), i < L →
      Gate.applyNat (relocRunwayAddAt L q A k) f (rwAddBase L A j + i)
        = f (rwAddBase L A j + i) := by
  intro k
  induction k with
  | zero => intro _ _ _ hj; omega
  | succ n ih =>
      intro hA f j hj i hi
      have hsL : (n + 1) * L = n * L + L := by ring
      have hAn : q + n * L ≤ A := by omega
      have hv := relocSeg_valid L q A (n + 1) n hA (by omega)
      show Gate.applyNat (relocSegAddAt L q A n) (Gate.applyNat (relocRunwayAddAt L q A n) f)
          (rwAddBase L A j + i) = _
      rcases Nat.lt_or_ge j n with hjn | hjn
      · have hframe : Gate.applyNat (relocSegAddAt L q A n)
              (Gate.applyNat (relocRunwayAddAt L q A n) f) (rwAddBase L A j + i)
            = Gate.applyNat (relocRunwayAddAt L q A n) f (rwAddBase L A j + i) := by
          refine relocSegAddAt_frame L q A (n + 1) _ n _ hA (by omega) (Or.inr (Or.inl ?_))
          unfold rwAccBase rwAddBase
          have h1 : (j + 1) * (L + 1) ≤ n * (L + 1) := Nat.mul_le_mul_right (L + 1) (by omega)
          have h2 : (j + 1) * (L + 1) = j * (L + 1) + L + 1 := by ring
          omega
        rw [hframe]
        exact ih hAn f j hjn i hi
      · have hjeq : j = n := by omega
        subst hjeq
        have hres : Gate.applyNat (relocSegAddAt L q A j)
              (Gate.applyNat (relocRunwayAddAt L q A j) f) (rwAddBase L A j + i)
            = Gate.applyNat (relocRunwayAddAt L q A j) f (rwAddBase L A j + i) :=
          relocated_addendRestored L (rwAccBase L q j) (rwAddBase L A j) _ hv i hi
        rw [hres]
        exact relocRunwayAddAt_fixes_top_add L q A j i (by omega) f (by omega)

/-- **★ The carry-in ancillas come back CLEAN.**  This is the half `relocated_addendRestored`
does not give: the carry slot is at `addBase + L`, outside the addend register. -/
theorem relocRunwayAddAt_ancRestored (L q A : Nat) :
    ∀ (k : Nat), q + k * L ≤ A → ∀ (f : Nat → Bool), relocIterReadyAt L q A k f →
      ∀ (j : Nat), j < k →
        Gate.applyNat (relocRunwayAddAt L q A k) f (rwAddBase L A j + L) = false := by
  intro k
  induction k with
  | zero => intro _ _ _ j hj; omega
  | succ n ih =>
      intro hA f hready j hj
      have hsL : (n + 1) * L = n * L + L := by ring
      have hAn : q + n * L ≤ A := by omega
      have hv := relocSeg_valid L q A (n + 1) n hA (by omega)
      show Gate.applyNat (relocSegAddAt L q A n) (Gate.applyNat (relocRunwayAddAt L q A n) f)
          (rwAddBase L A j + L) = false
      rcases Nat.lt_or_ge j n with hjn | hjn
      · have hframe : Gate.applyNat (relocSegAddAt L q A n)
              (Gate.applyNat (relocRunwayAddAt L q A n) f) (rwAddBase L A j + L)
            = Gate.applyNat (relocRunwayAddAt L q A n) f (rwAddBase L A j + L) := by
          refine relocSegAddAt_frame L q A (n + 1) _ n _ hA (by omega) (Or.inr (Or.inl ?_))
          unfold rwAccBase rwAddBase
          have h1 : (j + 1) * (L + 1) ≤ n * (L + 1) := Nat.mul_le_mul_right (L + 1) (by omega)
          have h2 : (j + 1) * (L + 1) = j * (L + 1) + L + 1 := by ring
          omega
        rw [hframe]
        exact ih hAn f (fun t ht => hready t (by omega)) j hjn
      · have hjeq : j = n := by omega
        subst hjeq
        refine relocated_ancRestored L (rwAccBase L q j) (rwAddBase L A j) _ hv ?_
        rw [relocRunwayAddAt_fixes_top_add L q A j L (by omega) f (le_refl _)]
        exact (hready j hj).1

/-- **★★ The chain RE-ESTABLISHES `relocIterReadyAt`, from ANY state satisfying it.**  The
∀-state quantification is the load-bearing part — it is what a loop rule needs. -/
theorem relocRunwayAddAt_preserves_IterReadyAt (L q A k : Nat) (hL : 0 < L)
    (hA : q + k * L ≤ A) (f : Nat → Bool) (h : relocIterReadyAt L q A k f) :
    relocIterReadyAt L q A k (Gate.applyNat (relocRunwayAddAt L q A k) f) := by
  intro j hj
  refine ⟨relocRunwayAddAt_ancRestored L q A k hA f h j hj, ?_⟩
  rw [relocRunwayAddAt_fixes_addend_bit L q A k hA f j hj (L - 1) (by omega)]
  exact (h j hj).2

/-- **⚠ `relocKCleanAt` is NOT the invariant** — the implication runs ONE WAY only.  Stated as a
projection so the direction is manifest in the proof term rather than hidden in an import. -/
theorem relocIterReadyAt_of_kCleanAt (L q A k : Nat) (f : Nat → Bool)
    (h : relocKCleanAt L q A k f) : relocIterReadyAt L q A k f :=
  fun j hj => ⟨(h j hj).1, (h j hj).2.2⟩

/-! ## §7. ★ THE ACCUMULATE version — from `relocIterReadyAt` plus no-overflow

Between windows the runways CARRY the deferred carries, so a fold's adds do not start from
`relocKCleanAt`.  Here the `% 2^L` is disposed of by an explicit no-overflow side condition
instead of by top-bits-clear — which puts the hypothesis ON THE PAGE rather than buried inside
the leaf lemma. -/

theorem relocSegRegAt_relocRunwayAddAt_add (L q A : Nat) (hL : 0 < L) :
    ∀ (k : Nat), q + k * L ≤ A → ∀ (f : Nat → Bool), relocIterReadyAt L q A k f →
      (∀ m, m < k → relocSegRegAt L q m f + relocSegAddendAt L A m f < 2 ^ L) →
      ∀ (m : Nat), m < k →
        relocSegRegAt L q m (Gate.applyNat (relocRunwayAddAt L q A k) f)
          = relocSegRegAt L q m f + relocSegAddendAt L A m f := by
  obtain ⟨g, rfl⟩ : ∃ g, L = g + 1 := ⟨L - 1, by omega⟩
  intro k
  induction k with
  | zero => intro _ f _ _ m hm; omega
  | succ k ih =>
      intro hA f hready hno m hm
      have hs : (k + 1) * (g + 1) = k * (g + 1) + (g + 1) := by ring
      have hAk : q + k * (g + 1) ≤ A := by omega
      set st := Gate.applyNat (relocRunwayAddAt (g + 1) q A k) f with hst
      have happ : Gate.applyNat (relocRunwayAddAt (g + 1) q A (k + 1)) f
          = Gate.applyNat (relocSegAddAt (g + 1) q A k) st := rfl
      rcases Nat.lt_or_ge m k with hmk | hmk
      · rw [happ, relocSegAddAt_fixes_segRegAt_below (g + 1) q A (k + 1) m k st hA
              (by omega) hmk, hst]
        exact ih hAk f (fun t ht => hready t (by omega))
          (fun t ht => hno t (by omega)) m hmk
      · have hmeq : m = k := by omega
        subst hmeq
        rw [happ]
        have hv := relocSeg_valid (g + 1) q A (m + 1) m hA hm
        have hAnc' : st (rwAddBase (g + 1) A m + (g + 1)) = false := by
          rw [hst, relocRunwayAddAt_fixes_top_add (g + 1) q A m (g + 1) hA f (le_refl _)]
          exact (hready m hm).1
        have hsum := relocated_sumCorrect (g + 1) (rwAccBase (g + 1) q m)
          (rwAddBase (g + 1) A m) st hv hAnc'
        have hlhs : relocSegRegAt (g + 1) q m
              (Gate.applyNat (relocSegAddAt (g + 1) q A m) st)
            = decodeReg (fun i => rwAccBase (g + 1) q m + i) (g + 1)
                (Gate.applyNat (relocatedAdderCircuit (rwAccBase (g + 1) q m)
                  (rwAddBase (g + 1) A m) (g + 1)) st) := rfl
        have hAread : decodeReg (fun i => rwAccBase (g + 1) q m + i) (g + 1) st
            = relocSegRegAt (g + 1) q m f := by
          unfold relocSegRegAt
          apply decodeReg_ext; intro i hi
          rw [hst]
          exact relocRunwayAddAt_fixes_top_acc (g + 1) q A m i hA f (by omega)
        have hBread : decodeReg (fun i => rwAddBase (g + 1) A m + i) (g + 1) st
            = decodeReg (fun i => rwAddBase (g + 1) A m + i) (g + 1) f := by
          apply decodeReg_ext; intro i hi
          rw [hst]
          exact relocRunwayAddAt_fixes_top_add (g + 1) q A m i hA f (by omega)
        have hBpad : decodeReg (fun i => rwAddBase (g + 1) A m + i) (g + 1) f
            = relocSegAddendAt (g + 1) A m f := by
          unfold relocSegAddendAt
          simp only [Nat.add_sub_cancel]
          exact decodeReg_succ_of_top_false _ g f (hready m hm).2
        rw [hlhs, hsum, hAread, hBread, hBpad]
        exact Nat.mod_eq_of_lt (hno m hm)

/-- **★ THE FOLD'S HEADLINE.**  From an `relocIterReadyAt` state with no per-piece overflow, the
contiguous decode goes UP BY THE ADDEND.  This is what a window fold consumes. -/
theorem relocRunwayAddAt_iter (L q A : Nat) (hL : 0 < L) (k : Nat) (hA : q + k * L ≤ A)
    (f : Nat → Bool) (hready : relocIterReadyAt L q A k f)
    (hno : ∀ m, m < k → relocSegRegAt L q m f + relocSegAddendAt L A m f < 2 ^ L) :
    relocContigDecode L q k (Gate.applyNat (relocRunwayAddAt L q A k) f)
      = relocContigDecode L q k f + relocContigAddend L A k f :=
  relocContigDecode_of_pieces_add L q A k _ f
    (relocSegRegAt_relocRunwayAddAt_add L q A hL k hA f hready hno)

/-- **The contiguous decoder only reads `[q, q + k·L)`.**

The relocated counterpart of `RunwayAdderContiguous.contiguousDecode_congr`, which is stated at the
INTERLEAVED support `p < segBase gSep k` and so cannot be cited for `relocContigDecode`.  Needed by
any frame argument over the accumulator band — `Fold/PassValueLoaded`'s load/unload wrapper is the
first consumer.

★ The hypothesis is phrased at `p + q` rather than `q + p` because that is the shape every frame
lemma on this rail produces (`(Circ.denote … x).1 (i + q) = x.1 (i + q)`). -/
theorem relocContigDecode_congr (L q : Nat) :
    ∀ (k : Nat) (f g : Nat → Bool),
      (∀ p, p < k * L → f (p + q) = g (p + q)) →
      relocContigDecode L q k f = relocContigDecode L q k g := by
  intro k
  induction k with
  | zero => intro f g _; rfl
  | succ m ih =>
      intro f g hagree
      have hsucc : (m + 1) * L = m * L + L := Nat.succ_mul m L
      show relocContigDecode L q m f + relocSegRegAt L q m f * 2 ^ (m * (L - 1))
        = relocContigDecode L q m g + relocSegRegAt L q m g * 2 ^ (m * (L - 1))
      have hm : relocContigDecode L q m f = relocContigDecode L q m g :=
        ih f g (fun p hp => hagree p (by omega))
      have hs : relocSegRegAt L q m f = relocSegRegAt L q m g := by
        show decodeReg (fun i => rwAccBase L q m + i) L f
          = decodeReg (fun i => rwAccBase L q m + i) L g
        refine FormalRV.BQAlgo.decodeReg_congr _ _ _ _ _ (fun i hi => ?_)
        have h := hagree (m * L + i) (by omega)
        show f (rwAccBase L q m + i) = g (rwAccBase L q m + i)
        have hw : rwAccBase L q m + i = m * L + i + q := by
          show q + m * L + i = m * L + i + q
          omega
        rw [hw]
        exact h
      rw [hm, hs]

end FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocRunwayAddAt_succ
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocSeg_valid
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocated_exact
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocSegAddAt_frame
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocRunwayAddAt_frame
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocRunwayAddAt_fixes_below
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocRunwayAddAt_frame_flush
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocRunwayAddAt_fixes_top_acc
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocRunwayAddAt_fixes_top_add
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocSegAddAt_fixes_segRegAt_below
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocSegRegAt_relocRunwayAddAt_eq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocContigDecode_of_pieces
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocContigDecode_of_pieces_add
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocRunwayAddAt_contiguous
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocRunwayAddAt_fixes_addend_bit
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocRunwayAddAt_ancRestored
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocRunwayAddAt_preserves_IterReadyAt
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocContigDecode_congr
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocIterReadyAt_of_kCleanAt
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocSegRegAt_relocRunwayAddAt_add
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocRunwayAddAt_iter
