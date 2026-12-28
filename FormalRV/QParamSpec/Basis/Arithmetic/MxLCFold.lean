import FormalRV.QParamSpec.Basis.MeasChainBasis
import FormalRV.QParam.ExE_Loops

/-!
# The n-fold mixture ledger for measuring loops

This module extends the two-step composition `MxLC_seq'` of mixture ledgers to `n` trips, as every
measuring `for` loop needs. `bandOffset` places each trip's record band after the previous ones,
`foldMap` composes the bit maps, and `MxLC_foldl` and `MxLC_comAsc` give the ledger of the folded
loop, the second in the shape a lowered loop lands on (`comAsc_eq_foldl`). `gLoop2_bands_abut`
checks the band layout on a corpus loop.

## §0 Why a fold of mixture ledgers

The measuring loops of the corpus (`gLoop2`, `gUnloop2`, `gLoop3`, `gLoop4`, `gUnloop3`) need the
`n`-fold ledger. The pure fold `FormalRV.Examples.Grover.Mcz.c_eval_foldl_pureOf` does not serve: it
folds cells mapping `pureOf ↦ pureOf`, but these loop bodies contain the measuring
`addNoCarryComAt`, so each cell maps `pureOf ↦ bandMix`. The fold must track a mixture of mixtures,
which is `MxLC`.

## §1 Why the record bands add up

`MxLC dim base k C F` says `C` sends `pureOf f` to `bandMix dim base k (F f)` whenever the `k`
record slots at `base` start clean. Trips must therefore write adjacent record bands: trip `k` at
`base + bandOffset w k`, width `w k`. That is the layout the artifacts use: `gLoop2` places trip `u`
at `cb + u*(2D-2-u)` with width `2(D-1-u)-1`, and

    u*(2D-2-u) + (2(D-1-u)-1) = (u+1)*(2D-2-(u+1))

so the bands abut with no gap and no overlap (`gLoop2_bands_abut`).

## §2 The loop shape

`MxLC_foldl` is stated over `(List.range n).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip`,
the target counterpart of the left fold `unrollAsc` that `elab_forRange` (`QParam/Elab.lean`) gives
a `.prog` `for` loop. The cell-by-cell lowering emits the recursive `comAsc` instead; §2b bridges
the two.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.BasisMxLCFold

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisMeasChain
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

/-- **The n-fold mixture ledger.**

If trip `k` (for `k < n`) is a mixture ledger of width `w k` at the abutting base
`base + bandOffset w k`, and every such trip's bit-action fixes the wires below `Bw ≤ base`, then
the whole `unrollAsc`-shaped fold is a mixture ledger of the summed width, with the composed action.

This is the loop rule the measuring `for` loops need: `MxLC_seq'` gives two trips, this gives `n`.
Induction on `n`, peeling the last trip (`unrollAsc`'s good end).

The per-trip hypotheses are bounded by `n`, and that is not cosmetic.  The first version asked
for them at every `k`.  That is unusable: a real loop's widths are `Nat`-truncated past its trip
range — `gLoop2`'s trip `k` has width `2*(D-3-k)+3`, which stops shrinking at `k = D-3` and then
makes `bandOffset` grow without bound, so the unbounded form demands ledgers that overflow `dim`
and cannot be supplied.  Caught by trying to use the lemma, not by reading it. -/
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



/-! ## §2b The shape a lowered `for` loop actually lands on

§2 states the ledger over `(List.range n).foldl …`.  But `ExE_Loops.toBaseCom_unrollAsc` — the
lemma that lowers a `.prog` `for` loop cell by cell — emits `comAsc`, a recursive definition.  The
two are equal, and the bridge belongs here rather than in any one lane's file: every measuring loop
row needs it. -/

/-- `comAsc` is the left fold.  One induction, pure list algebra. -/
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

/-- **The n-fold ledger, at the lowering's own shape.**  `MxLC_foldl` restated over
`comAsc`, so a row can go straight from `toBaseCom_unrollAsc` to the ledger with no shape step. -/
theorem MxLC_comAsc {dim : Nat} (Bw base : Nat) (cell : Nat → BaseCom dim)
    (Fc : Nat → BasisFn → BasisFn) (w : Nat → Nat)
    (hBw : Bw ≤ base) (n : Nat)
    (hFc : ∀ k, k < n → Frames Bw (Fc k))
    (hcell : ∀ k, k < n → MxLC dim (base + bandOffset w k) (w k) (cell k) (Fc k)) :
    MxLC dim base (bandOffset w n) (comAsc cell n) (foldMap Fc n) := by
  rw [comAsc_eq_foldl]
  exact MxLC_foldl Bw base cell Fc w hBw n hFc hcell
/-! ## §3 Controls -/

/-- **Control (1) — the zero-trip loop is the identity ledger.**  A loop with no trips writes no
record slots and leaves the state alone, so the fold's width is `0` and its action is `id`.  If the
base case were wrong every loop row would inherit the error. -/
theorem MxLC_foldl_zero {dim : Nat} (base : Nat) (cell : Nat → BaseCom dim)
    (Fc : Nat → BasisFn → BasisFn) (w : Nat → Nat) (f : BasisFn) :
    c_eval ((List.range 0).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip) (pureOf dim f)
      = bandMix dim base (bandOffset w 0) (foldMap Fc 0 f) := by
  rw [bandOffset_zero, bandMix_zero]
  rfl

/-- **Control (2) — the bands really abut at `gLoop2`'s layout.**  Trip `u` writes `2(D-1-u)-1`
slots at `u*(2D-2-u)`; the next trip's base is the previous base plus the previous width.  Checked
at a concrete `D` so the arithmetic in the module docstring's §1 is not merely asserted. -/
theorem gLoop2_bands_abut (D u : Nat) (hu : u + 1 < D) :
    u * (2 * D - 2 - u) + (2 * (D - 1 - u) - 1) = (u + 1) * (2 * D - 2 - (u + 1)) := by
  -- `omega` is linear and `ring_nf` cannot see through Nat subtraction, so clear the
  -- subtractions first: with `u + 1 < D` write `D = u + s + 2` and every term is a sum.
  obtain ⟨s, rfl⟩ : ∃ s, D = u + s + 2 := ⟨D - u - 2, by omega⟩
  have e1 : 2 * (u + s + 2) - 2 - u = u + 2 * s + 2 := by omega
  have e2 : (u + s + 2) - 1 - u = s + 1 := by omega
  have e3 : 2 * (u + s + 2) - 2 - (u + 1) = u + 2 * s + 1 := by omega
  have e4 : 2 * (s + 1) - 1 = 2 * s + 1 := by omega
  rw [e1, e2, e3, e4]
  ring

end FormalRV.QParamSpec.BasisMxLCFold
