/-
  FormalRV.QParamSpec.Corpus.MxLCFold —
  ★★★★★★ **THE n-FOLD MIXTURE LEDGER — what every MEASURING `for` LOOP needs.**

  ## §0 THE GAP

  `MxLC_seq'` composes TWO adjacent mixture ledgers.  Every measuring loop in this corpus
  (`gLoop2`, `gUnloop2`, `gLoop3`, `gLoop4`, `gUnloop3`) needs the `n`-fold version, and there was
  none — measured 2026-08-29, `grep "MxLC.*foldl"` returns nothing.

  ⚠ WHY THE PURE FOLD DOES NOT SERVE.  `GroverMcz.c_eval_foldl_pureOf` already folds a chain of
  cells that map `pureOf ↦ pureOf`.  These loops' cells do NOT: their bodies contain
  `addNoCarryComAt`, which MEASURES, so each cell maps `pureOf ↦ bandMix`.  A mixture of mixtures
  is what the fold has to track, and that is exactly `MxLC`.

  ## §1 WHY THE RECORD BAND ADDS UP

  `MxLC dim base k C F` says `C` sends `pureOf f` to `bandMix dim base k (F f)` whenever the `k`
  record slots at `base` start clean.  Trips must therefore write ADJACENT record bands: trip `k`
  at `base + Σ_{j<k} w j`, width `w k`.  ★ That is exactly the layout the artifacts use — e.g.
  `gLoop2` places trip `u` at `cb + u*(2D-2-u)` with width `2(D-1-u)-1`, and

      (u-1)*(2D-2-(u-1)) + (2(D-1-(u-1))-1)  =  u*(2D-2-u)

  so the bands abut with no gap and no overlap.

  ## §2 WHAT THE SHAPE MATCHES

  The `Com` shape here is `(List.range n).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip`,
  which is DEFINITIONALLY `Elab.unrollAsc`'s — so a `.prog` `for` loop, elaborated by
  `Elab.elab_forRange` and lowered cell-by-cell, lands on it directly.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Corpus.MeasAdder.Proof
import FormalRV.QParam.ExE_Loops

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.CorpusMxLCFold

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.MeasAdder
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.CorpusMeasAdder
open FormalRV.QParam.ExE (comAsc)

/-- The record base of trip `n`: the widths of all earlier trips, summed. -/
def bandOffset (w : Nat → Nat) (n : Nat) : Nat := ∑ j ∈ Finset.range n, w j

@[simp] theorem bandOffset_zero (w : Nat → Nat) : bandOffset w 0 = 0 := rfl

theorem bandOffset_succ (w : Nat → Nat) (n : Nat) :
    bandOffset w (n + 1) = bandOffset w n + w n := Finset.sum_range_succ _ _

/-- The bit-action of the first `n` trips, composed in loop order. -/
def foldMap (Fc : Nat → BasisFn → BasisFn) (n : Nat) (f : BasisFn) : BasisFn :=
  (List.range n).foldl (fun g k => Fc k g) f

theorem foldMap_succ (Fc : Nat → BasisFn → BasisFn) (n : Nat) (f : BasisFn) :
    foldMap Fc (n + 1) f = Fc n (foldMap Fc n f) := by
  simp only [foldMap, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The composed action still fixes everything below `Bw`, by `Frames_comp`. -/
theorem Frames_foldMap (Bw : Nat) (Fc : Nat → BasisFn → BasisFn) :
    ∀ n, (∀ k, k < n → Frames Bw (Fc k)) → Frames Bw (foldMap Fc n) := by
  intro n
  induction n with
  | zero => intro _; exact Frames_id Bw
  | succ n ih =>
      intro hFc g s b hs
      rw [foldMap_succ, foldMap_succ]
      exact Frames_comp Bw (foldMap Fc n) (Fc n)
        (ih (fun k hk => hFc k (Nat.lt_succ_of_lt hk))) (hFc n (Nat.lt_succ_self n)) g s b hs

/-- ★★★★★★ **THE n-FOLD MIXTURE LEDGER.**

If trip `k` (for `k < n`) is a mixture ledger of width `w k` at the abutting base
`base + bandOffset w k`, and every such trip's bit-action fixes the wires below `Bw ≤ base`, then
the whole `unrollAsc`-shaped fold is a mixture ledger of the SUMMED width, with the composed action.

★ This is the loop rule the measuring `for` loops need: `MxLC_seq'` gives two trips, this gives `n`.
Induction on `n`, peeling the LAST trip (`unrollAsc`'s good end).

⚠ THE PER-TRIP HYPOTHESES ARE BOUNDED BY `n`, AND THAT IS NOT COSMETIC.  The first version asked
for them at EVERY `k`.  That is unusable: a real loop's widths are `Nat`-truncated past its trip
range — `gLoop2`'s trip `k` has width `2*(D-3-k)+3`, which stops shrinking at `k = D-3` and then
makes `bandOffset` grow without bound, so the unbounded form demands ledgers that overflow `dim`
and cannot be supplied.  Caught by trying to USE the lemma, not by reading it. -/
theorem MxLC_foldl {dim : Nat} (Bw base : Nat) (cell : Nat → BaseCom dim)
    (Fc : Nat → BasisFn → BasisFn) (w : Nat → Nat)
    (hBw : Bw ≤ base) :
    ∀ n, (∀ k, k < n → Frames Bw (Fc k)) →
      (∀ k, k < n → MxLC dim (base + bandOffset w k) (w k) (cell k) (Fc k)) →
      MxLC dim base (bandOffset w n)
        ((List.range n).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip)
        (foldMap Fc n) := by
  intro n
  induction n with
  | zero =>
      intro _ _ f _
      show c_eval Com.cskip (pureOf dim f) = _
      rw [bandOffset_zero, bandMix_zero]
      rfl
  | succ n ih =>
      intro hFc hcell
      have hcom : (List.range (n + 1)).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip
          = Com.useq ((List.range n).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip)
              (cell n) := by
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hmap : foldMap Fc (n + 1) = fun f => Fc n (foldMap Fc n f) := by
        funext f; exact foldMap_succ Fc n f
      rw [hcom, hmap, bandOffset_succ]
      exact MxLC_seq' Bw base (bandOffset w n) (w n) (bandOffset w n + w n)
        _ _ (foldMap Fc n) (Fc n) hBw rfl
        (ih (fun k hk => hFc k (Nat.lt_succ_of_lt hk))
            (fun k hk => hcell k (Nat.lt_succ_of_lt hk)))
        (hcell n (Nat.lt_succ_self n))
        (Frames_foldMap Bw Fc n (fun k hk => hFc k (Nat.lt_succ_of_lt hk)))
        (hFc n (Nat.lt_succ_self n))



/-! ## §2b ★★★★★ THE SHAPE A LOWERED `for` LOOP ACTUALLY LANDS ON

§2 states the ledger over `(List.range n).foldl …`.  But `ExE_Loops.toBaseCom_unrollAsc` — the
lemma that lowers a `.prog` `for` loop cell by cell — emits `comAsc`, a RECURSIVE definition.  The
two are equal, and the bridge belongs here rather than in any one lane's file: every measuring loop
row needs it. -/

/-- `comAsc` IS the left fold.  One induction, pure list algebra. -/
theorem comAsc_eq_foldl {dim : Nat} (cell : Nat → BaseCom dim) :
    ∀ n, comAsc cell n
      = (List.range n).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      show Com.useq (comAsc cell n) (cell n) = _
      rw [ih]
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- ★★★★★★ **THE n-FOLD LEDGER, AT THE LOWERING'S OWN SHAPE.**  `MxLC_foldl` restated over
`comAsc`, so a row can go straight from `toBaseCom_unrollAsc` to the ledger with no shape step. -/
theorem MxLC_comAsc {dim : Nat} (Bw base : Nat) (cell : Nat → BaseCom dim)
    (Fc : Nat → BasisFn → BasisFn) (w : Nat → Nat)
    (hBw : Bw ≤ base) (n : Nat)
    (hFc : ∀ k, k < n → Frames Bw (Fc k))
    (hcell : ∀ k, k < n → MxLC dim (base + bandOffset w k) (w k) (cell k) (Fc k)) :
    MxLC dim base (bandOffset w n) (comAsc cell n) (foldMap Fc n) := by
  rw [comAsc_eq_foldl]
  exact MxLC_foldl Bw base cell Fc w hBw n hFc hcell
/-! ## §3 CONTROLS -/

/-- **CONTROL (1) — THE ZERO-TRIP LOOP IS THE IDENTITY LEDGER.**  A loop with no trips writes no
record slots and leaves the state alone, so the fold's width is `0` and its action is `id`.  If the
base case were wrong every loop row would inherit the error. -/
theorem MxLC_foldl_zero {dim : Nat} (base : Nat) (cell : Nat → BaseCom dim)
    (Fc : Nat → BasisFn → BasisFn) (w : Nat → Nat) (f : BasisFn) :
    c_eval ((List.range 0).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip) (pureOf dim f)
      = bandMix dim base (bandOffset w 0) (foldMap Fc 0 f) := by
  rw [bandOffset_zero, bandMix_zero]
  rfl

/-- **CONTROL (2) — THE BANDS REALLY ABUT AT `gLoop2`'s LAYOUT.**  Trip `u` writes `2(D-1-u)-1`
slots at `u*(2D-2-u)`; the next trip's base is the previous base plus the previous width.  Checked
at a concrete `D` so the arithmetic in §1's header is not merely asserted. -/
theorem gLoop2_bands_abut (D u : Nat) (hu : u + 1 < D) :
    u * (2 * D - 2 - u) + (2 * (D - 1 - u) - 1) = (u + 1) * (2 * D - 2 - (u + 1)) := by
  -- ⚠ `omega` is linear and `ring_nf` cannot see through Nat subtraction, so CLEAR the
  -- subtractions first: with `u + 1 < D` write `D = u + s + 2` and every term is a sum.
  obtain ⟨s, rfl⟩ : ∃ s, D = u + s + 2 := ⟨D - u - 2, by omega⟩
  have e1 : 2 * (u + s + 2) - 2 - u = u + 2 * s + 2 := by omega
  have e2 : (u + s + 2) - 1 - u = s + 1 := by omega
  have e3 : 2 * (u + s + 2) - 2 - (u + 1) = u + 2 * s + 1 := by omega
  have e4 : 2 * (s + 1) - 1 = 2 * s + 1 := by omega
  rw [e1, e2, e3, e4]
  ring

end FormalRV.QParamSpec.CorpusMxLCFold
