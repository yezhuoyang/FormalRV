/-
  FormalRV.QParamSpec.Corpus.RunwayAddBasis — ★★★★★★ **THE RUNWAY LAYOUT, AND WHY THE PIECES
  DO NOT SEE EACH OTHER.**

  A *runway* add is one loop over `P` independent adders, piece `p` using
      acc band  `[runBase + p*pieceLen, runBase + (p+1)*pieceLen)`
      add band  `[runBase + P*pieceLen + p*(pieceLen+1), … + pieceLen)`
      carry     `runBase + P*pieceLen + p*(pieceLen+1) + pieceLen`.

  ⚠⚠ **THE SPEC QUANTIFIES ONE PIECE AND THE CIRCUIT RUNS ALL OF THEM.**  `gRunwayAdd`'s `ensures`
  names only piece `p`'s acc band and EVERY piece's carry, so the row is false unless the other
  `P-1` trips provably leave piece `p` alone.  That is what this module is: the layout, the
  disjointness, and the fold invariant — all of it arithmetic about `runBase/P/pieceLen`, none of it
  about a gadget table or a paper.

  ★ WHY SHARED: `60_GE2021.prog`'s `gRunwayAdd` and `80_CainXu2026.prog`'s `qclaRunwayAddC` use the
  SAME layout — only the per-piece adder differs (Cuccaro vs carry-lookahead).  §1–§2 below are
  stated about an ARBITRARY per-piece `Gate` family with a frame hypothesis, so the QCLA row can
  reuse them the day `qclaCarry` closes.  §3 instantiates at the relocated Cuccaro adder.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Corpus.RelocAdderBasis

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.CorpusRunwayAdd

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.CorpusRelocAdder

/-! ## §1 THE LAYOUT, AND ITS DISJOINTNESS

⚠ Every bound here is NONLINEAR (`p * pieceLen` against `j * pieceLen`), so `omega` cannot see any
of it on its own.  The shape of each proof is the same: turn the ONE product comparison into a
linear fact about two atoms with `Nat.mul_le_mul_right`, then hand `omega` the atoms. -/

/-- piece `p`'s accumulator base. -/
def raAcc (runBase pieceLen p : Nat) : Nat := runBase + p * pieceLen

/-- piece `p`'s addend base.  ⚠ stride `pieceLen + 1`, not `pieceLen`: each piece owns a carry
wire immediately above its addend band, and that is what makes the bands interleave-free. -/
def raAdd (runBase P pieceLen p : Nat) : Nat := runBase + P * pieceLen + p * (pieceLen + 1)

/-- ★ the acc bands ascend in blocks of `pieceLen`. -/
theorem raAcc_step (runBase pieceLen j p : Nat) (h : j < p) :
    raAcc runBase pieceLen j + pieceLen ≤ raAcc runBase pieceLen p := by
  have hm : (j + 1) * pieceLen ≤ p * pieceLen := Nat.mul_le_mul_right _ h
  rw [Nat.succ_mul] at hm
  simp only [raAcc]; omega

/-- ★ the add bands ascend in blocks of `pieceLen + 1`. -/
theorem raAdd_step (runBase P pieceLen j p : Nat) (h : j < p) :
    raAdd runBase P pieceLen j + (pieceLen + 1) ≤ raAdd runBase P pieceLen p := by
  have hm : (j + 1) * (pieceLen + 1) ≤ p * (pieceLen + 1) := Nat.mul_le_mul_right _ h
  rw [Nat.succ_mul] at hm
  simp only [raAdd]; omega

/-- ★ **THE WHOLE ACC ZONE SITS BELOW THE WHOLE ADD ZONE.**  This is the one fact that makes the
per-piece adder well-formed (`accBase + n ≤ addBase`) AND puts every other piece's bands in the
GAP `[accBase+n, addBase)` rather than inside the adder's support. -/
theorem raAcc_le_raAdd (runBase P pieceLen p j : Nat) (hp : p < P) :
    raAcc runBase pieceLen p + pieceLen ≤ raAdd runBase P pieceLen j := by
  have hm : (p + 1) * pieceLen ≤ P * pieceLen := Nat.mul_le_mul_right _ hp
  rw [Nat.succ_mul] at hm
  simp only [raAcc, raAdd]; omega

/-- the per-piece adder is well-formed at every piece. -/
theorem raValid (runBase P pieceLen p : Nat) (hp : p < P) :
    raAcc runBase pieceLen p + pieceLen ≤ raAdd runBase P pieceLen p :=
  raAcc_le_raAdd runBase P pieceLen p p hp

/-! ## §2 THE FRAME — a trip at piece `j` leaves every OTHER piece's wires alone

★ The two existing frame theorems of `RelocatedTransport` already cover every case, and between
them they need no new mathematics:
  `relocated_frame`      — `w` below the acc base, or above the carry;
  `relocated_gap_frame`  — `w` in the GAP `[accBase + n, addBase)`, which is where the OTHER
                           pieces' acc bands and the LOWER pieces' add bands live.
⚠ The gap case is the load-bearing one and it is easy to miss: the gap lies INSIDE the adder's
coarse bounding interval, so `relocated_frame` alone would leave every `j < p` case open. -/

/-- the per-piece adder, as the `Gate` the parse produces — `relocAdder` at piece `p`'s bases. -/
def raGt (runBase P pieceLen : Nat) (p : Nat) : Gate :=
  Gate.seq
    (ascGate (relocMajGt pieceLen (raAcc runBase pieceLen p) (raAdd runBase P pieceLen p)) pieceLen)
    (ascGate (relocUmaGt pieceLen (raAcc runBase pieceLen p) (raAdd runBase P pieceLen p)) pieceLen)

/-- `w` is outside trip `j`'s support, in the exact three-way shape the two frame theorems want. -/
def raOutside (runBase P pieceLen j w : Nat) : Prop :=
  w < raAcc runBase pieceLen j
  ∨ (raAcc runBase pieceLen j + pieceLen ≤ w ∧ w < raAdd runBase P pieceLen j)
  ∨ raAdd runBase P pieceLen j + pieceLen < w

/-- ★ piece `p`'s ACC band is outside every OTHER trip. -/
theorem raOutside_acc (runBase P pieceLen p j i : Nat) (hp : p < P) (hj : j ≠ p)
    (hi : i < pieceLen) :
    raOutside runBase P pieceLen j (raAcc runBase pieceLen p + i) := by
  rcases Nat.lt_or_ge j p with h | h
  · exact Or.inr (Or.inl ⟨by have := raAcc_step runBase pieceLen j p h; omega,
      by have := raAcc_le_raAdd runBase P pieceLen p j hp; omega⟩)
  · exact Or.inl (by
      have := raAcc_step runBase pieceLen p j (by omega); omega)

/-- ★ piece `p`'s ADD band AND its carry are outside every OTHER trip.  ⚠ `i ≤ pieceLen`, not
`<`: the carry wire is `raAdd p + pieceLen`, and it needs the SAME argument. -/
theorem raOutside_add (runBase P pieceLen p j i : Nat) (hj : j ≠ p) (hjP : j < P)
    (hi : i ≤ pieceLen) :
    raOutside runBase P pieceLen j (raAdd runBase P pieceLen p + i) := by
  rcases Nat.lt_or_ge j p with h | h
  · exact Or.inr (Or.inr (by have := raAdd_step runBase P pieceLen j p h; omega))
  · exact Or.inr (Or.inl ⟨by have := raAcc_le_raAdd runBase P pieceLen j p hjP; omega,
      by have := raAdd_step runBase P pieceLen p j (by omega); omega⟩)

/-- ★★★★★ **THE FRAME, AT THE `Gate` THE PARSE PRODUCES.** -/
theorem raGt_frame (runBase P pieceLen j : Nat) (hj : j < P) (f : BasisFn) (w : Nat)
    (hout : raOutside runBase P pieceLen j w) :
    FormalRV.BQAlgo.Gate.applyNat (raGt runBase P pieceLen j) f w = f w := by
  have hv := raValid runBase P pieceLen j hj
  simp only [raGt]
  rw [relocAdder_applyNat _ _ _ hv]
  rcases hout with h | ⟨h1, h2⟩ | h
  · exact FormalRV.BQAlgo.relocated_frame _ _ _ f w hv
      (by unfold FormalRV.BQAlgo.inBlock; omega)
  · exact FormalRV.BQAlgo.relocated_gap_frame _ _ _ f w hv h1 h2
  · exact FormalRV.BQAlgo.relocated_frame _ _ _ f w hv
      (by unfold FormalRV.BQAlgo.inBlock; omega)


/-! ## §3 THE FOLD — `P` trips, and piece `p` sees exactly one of them

★★★★★★ **THE INVARIANT IS THE ROW.**  `gRunwayAdd`'s `ensures` is a statement about the state
after ALL `P` trips, and the only reason it is true is that trips `≠ p` are framed away.  The
induction below carries the three facts that make the step go through — piece `p`'s acc, piece
`p`'s add, and EVERY piece's carry — because dropping any one of them breaks the next step:
the carry band is what `relocated_sumCorrect` and `relocated_ancRestored` both need as input. -/

theorem applyNat_ascGate_zero (gt : Nat → Gate) (f : BasisFn) :
    FormalRV.BQAlgo.Gate.applyNat (ascGate gt 0) f = f := rfl

theorem applyNat_ascGate_succ (gt : Nat → Gate) (m : Nat) (f : BasisFn) :
    FormalRV.BQAlgo.Gate.applyNat (ascGate gt (m + 1)) f
      = FormalRV.BQAlgo.Gate.applyNat (gt m)
          (FormalRV.BQAlgo.Gate.applyNat (ascGate gt m) f) := rfl

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **THE RUNWAY FOLD.**  After `m` trips: piece `p`'s accumulator holds `x` if the trip
at `p` has not run yet and `(x + y) % 2^pieceLen` once it has, piece `p`'s addend is untouched, and
every piece's carry is clean.

⚠ THE `if p < m` IS NOT COSMETIC.  It is the whole reason a single induction works for a spec that
quantifies ONE piece while the circuit runs all of them: before trip `p` the accumulator still
holds the `assumes` value, after it the `ensures` value, and the frame carries it across every
other trip in both directions. -/
theorem raFold (runBase P pieceLen p x y : Nat) (hp : p < P) (f : BasisFn)
    (hx : x < 2 ^ pieceLen) (hy : y < 2 ^ pieceLen)
    (hacc : ∀ i, i < pieceLen → f (raAcc runBase pieceLen p + i) = Nat.testBit x i)
    (hadd : ∀ i, i < pieceLen → f (raAdd runBase P pieceLen p + i) = Nat.testBit y i)
    (hcar : ∀ j, j < P → f (raAdd runBase P pieceLen j + pieceLen) = false) :
    ∀ m, m ≤ P →
      (∀ i, i < pieceLen →
          FormalRV.BQAlgo.Gate.applyNat (ascGate (raGt runBase P pieceLen) m) f
              (raAcc runBase pieceLen p + i)
            = Nat.testBit (if p < m then (x + y) % 2 ^ pieceLen else x) i)
      ∧ (∀ i, i < pieceLen →
          FormalRV.BQAlgo.Gate.applyNat (ascGate (raGt runBase P pieceLen) m) f
              (raAdd runBase P pieceLen p + i) = Nat.testBit y i)
      ∧ (∀ j, j < P →
          FormalRV.BQAlgo.Gate.applyNat (ascGate (raGt runBase P pieceLen) m) f
              (raAdd runBase P pieceLen j + pieceLen) = false) := by
  intro m
  induction m with
  | zero =>
      intro _
      exact ⟨fun i hi => by rw [applyNat_ascGate_zero, if_neg (by omega)]; exact hacc i hi,
             fun i hi => by rw [applyNat_ascGate_zero]; exact hadd i hi,
             fun j hj => by rw [applyNat_ascGate_zero]; exact hcar j hj⟩
  | succ k ih =>
      intro hk
      have hkP : k < P := by omega
      obtain ⟨iha, ihd, ihc⟩ := ih (by omega)
      have hv := raValid runBase P pieceLen k hkP
      refine ⟨?_, ?_, ?_⟩
      · -- (A) piece `p`'s ACCUMULATOR
        intro i hi
        rw [applyNat_ascGate_succ]
        by_cases hkp : k = p
        · -- ★ THE ONE TRIP THAT ACTS — `relocated_sumCorrect`, read per bit
          subst hkp
          have hgacc : FormalRV.BQAlgo.decodeReg (fun i => raAcc runBase pieceLen k + i) pieceLen
              (FormalRV.BQAlgo.Gate.applyNat (ascGate (raGt runBase P pieceLen) k) f) = x := by
            rw [FormalRV.BQAlgo.BabbushQROM.decodeReg_eq_mod_of_testBit _ pieceLen x _
              (fun i hi => by rw [iha i hi, if_neg (by omega)])]
            exact Nat.mod_eq_of_lt hx
          have hgadd : FormalRV.BQAlgo.decodeReg (fun i => raAdd runBase P pieceLen k + i) pieceLen
              (FormalRV.BQAlgo.Gate.applyNat (ascGate (raGt runBase P pieceLen) k) f) = y := by
            rw [FormalRV.BQAlgo.BabbushQROM.decodeReg_eq_mod_of_testBit _ pieceLen y _
              (fun i hi => ihd i hi)]
            exact Nat.mod_eq_of_lt hy
          have hsum := FormalRV.BQAlgo.relocated_sumCorrect pieceLen
            (raAcc runBase pieceLen k) (raAdd runBase P pieceLen k) _ hv (ihc k hkP)
          rw [hgacc, hgadd] at hsum
          rw [if_pos (by omega)]
          simp only [raGt]
          rw [relocAdder_applyNat _ _ _ hv, ← hsum,
            FormalRV.BQAlgo.BabbushQROM.decodeReg_testBit
              (fun i => raAcc runBase pieceLen k + i) pieceLen _ i hi]
        · -- ★ EVERY OTHER TRIP — framed away, and the `if` does not move
          rw [raGt_frame runBase P pieceLen k hkP _ _
            (raOutside_acc runBase P pieceLen p k i hp hkp hi), iha i hi]
          by_cases h : p < k
          · rw [if_pos h, if_pos (by omega)]
          · rw [if_neg h, if_neg (by omega)]
      · -- (B) piece `p`'s ADDEND — restored by its own trip, framed by every other
        intro i hi
        rw [applyNat_ascGate_succ]
        by_cases hkp : k = p
        · subst hkp
          simp only [raGt]
          rw [relocAdder_applyNat _ _ _ hv,
            FormalRV.BQAlgo.relocated_addendRestored pieceLen _ _ _ hv i hi]
          exact ihd i hi
        · rw [raGt_frame runBase P pieceLen k hkP _ _
            (raOutside_add runBase P pieceLen p k i hkp hkP (by omega))]
          exact ihd i hi
      · -- (C) EVERY carry, clean
        intro j hj
        rw [applyNat_ascGate_succ]
        by_cases hkj : k = j
        · subst hkj
          simp only [raGt]
          rw [relocAdder_applyNat _ _ _ hv]
          exact FormalRV.BQAlgo.relocated_ancRestored pieceLen _ _ _ hv (ihc k hkP)
        · rw [raGt_frame runBase P pieceLen k hkP _ _
            (raOutside_add runBase P pieceLen j k pieceLen hkj hkP (by omega))]
          exact ihc j hj


/-! ## §4 WELL-TYPEDNESS, AND THE `assumes` ASSIGNMENT

★ Both are read straight off the block's own `requires`: `runBase + regWidth ≤ dim` is what bounds
every piece, and the three read-off lemmas are what §3's induction takes as its base case. -/

/-- ★ the whole runway is well typed as soon as the block's own `requires` holds. -/
theorem raWellTyped (dim runBase P pieceLen : Nat) (h0 : 0 < dim)
    (hdim : runBase + P * (2 * pieceLen + 1) ≤ dim) :
    FormalRV.BQAlgo.Gate.WellTyped dim (ascGate (raGt runBase P pieceLen) P) := by
  refine ascGate_wellTyped _ h0 P (fun k hk => ?_)
  have hkd : raAdd runBase P pieceLen k + pieceLen + 1 ≤ dim := by
    have hm : (k + 1) * (pieceLen + 1) ≤ P * (pieceLen + 1) := Nat.mul_le_mul_right _ hk
    rw [Nat.succ_mul] at hm
    have hP : P * (2 * pieceLen + 1) = P * pieceLen + P * (pieceLen + 1) := by ring
    simp only [raAdd]; omega
  exact relocAdder_wellTyped dim pieceLen _ _ (raValid runBase P pieceLen k hk) hkd

/-- ★ the `assumes` assignment, named — the carries cleared, then piece `p`'s two bands written.
⚠ THE ORDER MIRRORS `basisOf` ON THE PARSED `⊗`, left to right: carries, then `x`, then `y`. -/
noncomputable def raEnc (runBase P pieceLen p x y : Nat) : BasisFn :=
  writeBits (strideWires (raAdd runBase P pieceLen p) 1 pieceLen) y
    (writeBits (strideWires (raAcc runBase pieceLen p) 1 pieceLen) x
      ((strideWires (runBase + P * pieceLen + pieceLen) (pieceLen + 1) P).foldl
        (fun g w => setAt g w false) (fun _ => false)))

/-- the carry wires, as the strided band names them. -/
theorem raCarry_mem (runBase P pieceLen j : Nat) (hj : j < P) :
    raAdd runBase P pieceLen j + pieceLen
      ∈ strideWires (runBase + P * pieceLen + pieceLen) (pieceLen + 1) P := by
  simp only [strideWires, List.mem_map, List.mem_range]
  exact ⟨j, hj, by simp only [raAdd]; ring⟩

theorem raEnc_add (runBase P pieceLen p x y i : Nat) (hi : i < pieceLen) :
    raEnc runBase P pieceLen p x y (raAdd runBase P pieceLen p + i) = Nat.testBit y i := by
  simp only [raEnc, show raAdd runBase P pieceLen p + i = raAdd runBase P pieceLen p + 1 * i from
    by omega]
  exact writeBits_stride_at _ 1 y (by omega) pieceLen _ i hi

theorem raEnc_acc (runBase P pieceLen p x y i : Nat) (hp : p < P) (hi : i < pieceLen) :
    raEnc runBase P pieceLen p x y (raAcc runBase pieceLen p + i) = Nat.testBit x i := by
  have hsep := raValid runBase P pieceLen p hp
  simp only [raEnc]
  rw [writeBits_stride_off _ 1 y pieceLen _ _ (fun k _ => by omega),
    show raAcc runBase pieceLen p + i = raAcc runBase pieceLen p + 1 * i from by omega]
  exact writeBits_stride_at _ 1 x (by omega) pieceLen _ i hi

theorem raEnc_carry (runBase P pieceLen p x y j : Nat) (hp : p < P) (hj : j < P) :
    raEnc runBase P pieceLen p x y (raAdd runBase P pieceLen j + pieceLen) = false := by
  have hsep := raValid runBase P pieceLen p hp
  have hnotAdd : ∀ k, k < pieceLen →
      raAdd runBase P pieceLen j + pieceLen ≠ raAdd runBase P pieceLen p + 1 * k := by
    intro k hk
    rcases Nat.lt_trichotomy j p with h | h | h
    · have := raAdd_step runBase P pieceLen j p h; omega
    · subst h; omega
    · have := raAdd_step runBase P pieceLen p j h; omega
  have hnotAcc : ∀ k, k < pieceLen →
      raAdd runBase P pieceLen j + pieceLen ≠ raAcc runBase pieceLen p + 1 * k := by
    intro k hk
    have := raAcc_le_raAdd runBase P pieceLen p j hp; omega
  simp only [raEnc]
  rw [writeBits_stride_off _ 1 y pieceLen _ _ hnotAdd,
    writeBits_stride_off _ 1 x pieceLen _ _ hnotAcc]
  exact foldl_setAtBit_mem false _ _ _ (raCarry_mem runBase P pieceLen j hj)

/-- ★★★★★★ **THE THREE FACTS THE ROW READS OFF THE FOLD**, at the `assumes` assignment: this is
§3 instantiated at `m = P`, and it is the entire content of `gRunwayAdd`'s `ensures`. -/
theorem raRun (runBase P pieceLen p x y : Nat) (hp : p < P)
    (hx : x < 2 ^ pieceLen) (hy : y < 2 ^ pieceLen) :
    (∀ i, i < pieceLen →
        FormalRV.BQAlgo.Gate.applyNat (ascGate (raGt runBase P pieceLen) P)
            (raEnc runBase P pieceLen p x y) (raAcc runBase pieceLen p + i)
          = Nat.testBit ((x + y) % 2 ^ pieceLen) i)
    ∧ (∀ j, j < P →
        FormalRV.BQAlgo.Gate.applyNat (ascGate (raGt runBase P pieceLen) P)
            (raEnc runBase P pieceLen p x y)
            (raAdd runBase P pieceLen j + pieceLen) = false) := by
  obtain ⟨ha, _, hc⟩ := raFold runBase P pieceLen p x y hp _ hx hy
    (fun i hi => raEnc_acc runBase P pieceLen p x y i hp hi)
    (fun i hi => raEnc_add runBase P pieceLen p x y i hi)
    (fun j hj => raEnc_carry runBase P pieceLen p x y j hp hj) P (le_refl P)
  exact ⟨fun i hi => by rw [ha i hi, if_pos hp], hc⟩


/-! ## §5 THE THREE FACTS A ROW READS OFF THE BAND SHAPES

⚠ `Band.wires` computes a strided band's CELL COUNT as `(hi - lo + st - 1) / st` and a row must not
re-derive it — but it does have to be SHOWN equal to `P`, and for the carry band that is a genuine
`Nat`-subtraction argument (`pieceLen ≤ P * pieceLen` needs `0 < P`). -/

/-- ★ the carry band `q[runBase + P*pieceLen + pieceLen, runBase + regWidth : pieceLen+1)` has
exactly `P` cells — one per piece. -/
theorem raCarryCount (runBase P pieceLen : Nat) (hP : 0 < P) :
    (runBase + P * (2 * pieceLen + 1) - (runBase + P * pieceLen + pieceLen) + (pieceLen + 1) - 1)
        / (pieceLen + 1) = P := by
  have hle : pieceLen ≤ P * pieceLen := Nat.le_mul_of_pos_left _ hP
  have hexp : P * (2 * pieceLen + 1) = P * pieceLen + P * pieceLen + P := by ring
  have hnum : runBase + P * (2 * pieceLen + 1) - (runBase + P * pieceLen + pieceLen)
      + (pieceLen + 1) - 1 = P * (pieceLen + 1) := by
    have : P * (pieceLen + 1) = P * pieceLen + P := by ring
    omega
  rw [hnum]
  exact Nat.mul_div_cancel _ (by omega)

/-- ★ every acc-band wire is inside the register. -/
theorem raAcc_lt_top (runBase P pieceLen i k : Nat) (hi : i < P) (hk : k < pieceLen) :
    raAcc runBase pieceLen i + k < runBase + P * (2 * pieceLen + 1) := by
  have hm : (i + 1) * pieceLen ≤ P * pieceLen := Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at hm
  have hexp : P * (2 * pieceLen + 1) = P * pieceLen + P * pieceLen + P := by ring
  simp only [raAcc]; omega

/-- ★ every carry wire is inside the register. -/
theorem raCar_lt_top (runBase P pieceLen j : Nat) (hj : j < P) :
    raAdd runBase P pieceLen j + pieceLen < runBase + P * (2 * pieceLen + 1) := by
  have hm : (j + 1) * (pieceLen + 1) ≤ P * (pieceLen + 1) := Nat.mul_le_mul_right _ hj
  rw [Nat.succ_mul] at hm
  have hexp : P * (2 * pieceLen + 1) = P * pieceLen + P * (pieceLen + 1) := by ring
  simp only [raAdd]; omega


end FormalRV.QParamSpec.CorpusRunwayAdd
