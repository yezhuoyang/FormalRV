/-
  FormalRV.Shor.ProgramAdapters.GE2021.Runway.ValueGate
  ────────────────────────────────────────────────────
  OBLIGATION DISCHARGED: the **VALUE** half of FUNCTIONAL correctness for the base-`q` k-segment
  carry-runway adder — stated entirely in repo `Gate` vocabulary.

  ★ There is NO program in this file: no `Circ`, no `GateLang`, no `GE2021Paper`.  It is a pure
  induction on the repo's `runwayAddKAt`, re-based from `0` to an arbitrary `base`, which is why it
  is separable at all.  `Runway/Value.lean` is the two-line module that carries it onto the shipped
  program.

  ## What this module DELIBERATELY does not import

  * `FormalRV.Shor.Program.*` — nothing here mentions the program.
  * `FormalRV.Contract.*` — no obligation vocabulary.
  * `GE2021/Runway/Base.lean` and every other runway module.

  Moved verbatim from `GE2021RunwayCertificate` §6.
-/
import FormalRV.Shor.RunwayWindowed.RunwayLayout
import FormalRV.Arithmetic.AdderContractBackends
import FormalRV.Arithmetic.Adder
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

open FormalRV.Framework (Gate)
open FormalRV.BQAlgo
open FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional
  (segStride segBase segReg_segAdd_exact_base)
open FormalRV.Shor.RunwayWindowed.RunwayLayout (segAddAt runwayAddKAt)

set_option autoImplicit false
set_option maxRecDepth 40000

/-! ## ★ THE VALUE COLUMN — every piece ends holding `a_p + b_p`

`KSegment`'s value theory is stated for the BASE-0 `runwayAddK`; GE2021's adder sits at an
arbitrary base `q`.  The base-shift transport (`RunwayShift.runwayAddKAt_eq_shiftBy`) is in a
module outside the build's import closure, so this section re-bases the induction directly.  The
per-piece exactness lemma `KSegment.segReg_segAdd_exact_base` is ALREADY stated at an arbitrary
base, so it is reused verbatim; only the two frame lemmas are re-derived, and both are `omega`.

⚠ HONEST READING.  GE2021's piece has NO spare bit: span `2·pieceLen+1` EQUALS the stride, so the
pieces are flush.  The "runway" is the TOP bit of the `pieceLen`-wide augend register, and the
PAYLOAD is only `pieceLen - 1` bits.  Under `kCleanAt` (carry-in, runway and addend-top pre-cleared,
which is exactly `KSegment.kClean` re-based) the `pieceLen`-bit register holds `a_p + b_p` EXACTLY,
carry included, with no truncation.  Without the runway precondition the honest statement would be
`(a + b) mod 2^pieceLen`; there is no third reading. -/

/-- Piece `m`'s full `(gSep+1)`-bit register (payload + runway), based at `base`. -/
def segRegAt (gSep base m : Nat) (f : Nat → Bool) : Nat :=
  decodeReg (cuccaroAdder.augendIdx (base + segBase gSep m)) (gSep + 1) f

/-- Piece `m`'s `gSep`-bit augend payload, based at `base`. -/
def segAugAt (gSep base m : Nat) (f : Nat → Bool) : Nat :=
  decodeReg (cuccaroAdder.augendIdx (base + segBase gSep m)) gSep f

/-- Piece `m`'s `gSep`-bit addend payload, based at `base`. -/
def segAddendAt (gSep base m : Nat) (f : Nat → Bool) : Nat :=
  decodeReg (cuccaroAdder.addendIdx (base + segBase gSep m)) gSep f

/-- `KSegment.kClean`, re-based to `base`: every piece's carry-in ancilla, runway bit and addend
top bit are pre-cleared. -/
def kCleanAt (gSep base k : Nat) (f : Nat → Bool) : Prop :=
  ∀ j, j < k →
    f (base + segBase gSep j) = false
    ∧ f (cuccaroAdder.augendIdx (base + segBase gSep j) gSep) = false
    ∧ f (cuccaroAdder.addendIdx (base + segBase gSep j) gSep) = false

theorem segAddAt_eq (gSep base j : Nat) :
    segAddAt gSep base j = cuccaroAdder.circuit (gSep + 1) (base + segBase gSep j) := rfl

theorem segBase_succ (gSep m : Nat) : segBase gSep (m + 1) = segBase gSep m + (2 * gSep + 3) := by
  unfold segBase segStride; ring

theorem segBase_mono (gSep m j : Nat) (h : m ≤ j) : segBase gSep m ≤ segBase gSep j := by
  unfold segBase segStride; exact Nat.mul_le_mul_right _ h

theorem segAddAt_fixes_below (gSep base j : Nat) (f : Nat → Bool) (p : Nat)
    (hp : p < base + segBase gSep j) :
    Gate.applyNat (segAddAt gSep base j) f p = f p := by
  rw [segAddAt_eq]
  apply cuccaroAdder.frame (gSep + 1) (base + segBase gSep j)
  show ¬ inBlock (base + segBase gSep j) (cuccaroAdder.span (gSep + 1)) p
  unfold inBlock
  show ¬ (base + segBase gSep j ≤ p ∧ p < base + segBase gSep j + (2 * (gSep + 1) + 1))
  omega

/-- The prefix `runwayAddKAt gSep base k` fixes every position at or above piece `k`'s base. -/
theorem runwayAddKAt_fixes_above (gSep base : Nat) :
    ∀ (k : Nat) (f : Nat → Bool) (p : Nat), base + segBase gSep k ≤ p →
      Gate.applyNat (runwayAddKAt gSep base k) f p = f p := by
  intro k
  induction k with
  | zero => intro f p _; rfl
  | succ m ih =>
      intro f p hp
      have hstep := segBase_succ gSep m
      show Gate.applyNat (segAddAt gSep base m)
            (Gate.applyNat (runwayAddKAt gSep base m) f) p = f p
      have hfix : Gate.applyNat (segAddAt gSep base m)
            (Gate.applyNat (runwayAddKAt gSep base m) f) p
          = Gate.applyNat (runwayAddKAt gSep base m) f p := by
        rw [segAddAt_eq]
        apply cuccaroAdder.frame (gSep + 1) (base + segBase gSep m)
        show ¬ inBlock (base + segBase gSep m) (cuccaroAdder.span (gSep + 1)) p
        unfold inBlock
        show ¬ (base + segBase gSep m ≤ p ∧ p < base + segBase gSep m + (2 * (gSep + 1) + 1))
        omega
      rw [hfix]
      exact ih f p (by omega)

/-- A higher piece's add leaves a lower piece's FULL register unchanged. -/
theorem segAddAt_fixes_segRegAt_below (gSep base j m : Nat) (g : Nat → Bool) (hm : m < j) :
    segRegAt gSep base m (Gate.applyNat (segAddAt gSep base j) g) = segRegAt gSep base m g := by
  unfold segRegAt
  apply decodeReg_ext
  intro i hi
  show Gate.applyNat (segAddAt gSep base j) g
        (cuccaroAdder.augendIdx (base + segBase gSep m) i)
      = g (cuccaroAdder.augendIdx (base + segBase gSep m) i)
  apply segAddAt_fixes_below
  show base + segBase gSep m + 2 * i + 1 < base + segBase gSep j
  have h1 := segBase_succ gSep m
  have h2 := segBase_mono gSep (m + 1) j (by omega)
  omega

/-- **MAIN (base-`q`).**  After the whole `k`-piece runway adder based at `base`, EVERY piece
`m < k`'s width-`(gSep+1)` register holds EXACTLY `a_m + b_m` — the carry deposited in that piece's
runway, no truncation, no overflow precondition.  Mirrors
`RunwayAdderContiguous.segReg_runwayAddK_eq` with the base offset; the per-piece exactness step is
`KSegment.segReg_segAdd_exact_base`, reused unchanged. -/
theorem segRegAt_runwayAddKAt_eq (gSep base : Nat) :
    ∀ (k : Nat) (f : Nat → Bool), kCleanAt gSep base k f → ∀ (m : Nat), m < k →
      segRegAt gSep base m (Gate.applyNat (runwayAddKAt gSep base k) f)
        = segAugAt gSep base m f + segAddendAt gSep base m f := by
  intro k
  induction k with
  | zero => intro f _ m hm; omega
  | succ k ih =>
      intro f hclean m hm
      set g := Gate.applyNat (runwayAddKAt gSep base k) f with hg
      have happ : Gate.applyNat (runwayAddKAt gSep base (k + 1)) f
          = Gate.applyNat (segAddAt gSep base k) g := rfl
      have hcleank : kCleanAt gSep base k f := fun j hj => hclean j (by omega)
      rcases Nat.lt_or_ge m k with hmk | hmk
      · rw [happ, segAddAt_fixes_segRegAt_below gSep base k m g hmk, hg]
        exact ih f hcleank m hmk
      · have hmeq : m = k := by omega
        subst hmeq
        rw [happ]
        have hfix : ∀ p, base + segBase gSep m ≤ p → g p = f p := by
          intro p hp; rw [hg]; exact runwayAddKAt_fixes_above gSep base m f p hp
        obtain ⟨hAnc, hRun, hAddTop⟩ := hclean m hm
        have hAnc' : g (base + segBase gSep m) = false := by
          rw [hfix _ (le_refl _)]; exact hAnc
        have hRun' : g (cuccaroAdder.augendIdx (base + segBase gSep m) gSep) = false := by
          rw [hfix _ (by
            show base + segBase gSep m ≤ base + segBase gSep m + 2 * gSep + 1; omega)]
          exact hRun
        have hAddTop' : g (cuccaroAdder.addendIdx (base + segBase gSep m) gSep) = false := by
          rw [hfix _ (by
            show base + segBase gSep m ≤ base + segBase gSep m + 2 * gSep + 2; omega)]
          exact hAddTop
        have hseg : segRegAt gSep base m (Gate.applyNat (segAddAt gSep base m) g)
            = decodeReg (cuccaroAdder.augendIdx (base + segBase gSep m)) gSep g
              + decodeReg (cuccaroAdder.addendIdx (base + segBase gSep m)) gSep g := by
          unfold segRegAt
          rw [segAddAt_eq]
          exact segReg_segAdd_exact_base gSep (base + segBase gSep m) g hAnc' hRun' hAddTop'
        rw [hseg]
        have hAread : decodeReg (cuccaroAdder.augendIdx (base + segBase gSep m)) gSep g
            = segAugAt gSep base m f := by
          unfold segAugAt
          apply decodeReg_ext; intro i hi
          exact hfix _ (by
            show base + segBase gSep m ≤ base + segBase gSep m + 2 * i + 1; omega)
        have hBread : decodeReg (cuccaroAdder.addendIdx (base + segBase gSep m)) gSep g
            = segAddendAt gSep base m f := by
          unfold segAddendAt
          apply decodeReg_ext; intro i hi
          exact hfix _ (by
            show base + segBase gSep m ≤ base + segBase gSep m + 2 * i + 2; omega)
        rw [hAread, hBread]

/-- GE2021's stride is KSegment's stride under `gSep_KSegment := pieceLen - 1`. -/
theorem segBase_reparam (pieceLen m : Nat) (hL : 0 < pieceLen) :
    segBase (pieceLen - 1) m = m * (2 * pieceLen + 1) := by
  unfold segBase; congr 1; unfold segStride; omega

end FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.segAddAt_eq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.segBase_succ
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.segBase_mono
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.segAddAt_fixes_below
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.runwayAddKAt_fixes_above
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.segAddAt_fixes_segRegAt_below
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.segRegAt_runwayAddKAt_eq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.segBase_reparam
