/-
  FormalRV.Shor.CFS.CombineExpWeld — Milestone 7: toward closing GAP 1.

  Two weld steps on top of `combineExp_correct`:
    (1) `uncombineExp_clean` — `uncombineExp := Gate.reverse combineExp` uncomputes the `E` register
        (the exponential SELECT has no `E` register, so the coherent oracle must return it to 0);
    (2) `combineExp_seed_workspace` — the SEED WELD: `combineExp` on the physical seed (whose `|e⟩`
        region holds the raw exponent, but which carries accumulator/residue data BELOW the exponent
        register) agrees, on the accumulator workspace, with `combineExp` on the isolated clean input
        `combineRawInput` — so `combineExp_correct` transfers to the seed.  PROVEN, not assumed, via a
        fold-level commute law stripping the seed's below-`eBase` data (which `combineExp` never reads).

  No `sorry`/`admit`/`native_decide`.  See the `LAYOUT OBSTACLE` note at the end for the genuine
  remaining blocker to closing GAP 1 (the interleaved-vs-contiguous exponent-register mismatch).
-/
import FormalRV.Shor.CFS.CombineExp
import FormalRV.Shor.GidneyInPlace.Gate.Def.GateReversible

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.GidneyInPlace.GateReversible (Gate.reverse applyNat_reverse_cancel)

/-! ## §1. Clean uncompute of the `E` register. -/

/-- The uncompute gate: the reverse of `combineExp`. -/
def uncombineExp (M rBase nx ny d eBase : Nat) : Gate :=
  Gate.reverse (combineExp M rBase nx ny d eBase)

/-- **`combineExp ; uncombineExp` is the identity** — the `E` accumulator returns to its input (0 on a
    clean workspace), so the coherent oracle leaves no `E` register (matching the SELECT).  Reuses
    `applyNat_reverse_cancel` + `combineExp_wellTyped`. -/
theorem uncombineExp_clean (M rBase nx ny d eBase dim : Nat)
    (hws : rBase + 2 * M + 1 ≤ dim) (hE : eBase + (nx + ny) ≤ rBase) (f : Nat → Bool) :
    Gate.applyNat (Gate.seq (combineExp M rBase nx ny d eBase) (uncombineExp M rBase nx ny d eBase)) f
      = f := by
  unfold uncombineExp
  rw [Gate.applyNat_seq]
  exact applyNat_reverse_cancel (combineExp M rBase nx ny d eBase) dim
    (combineExp_wellTyped M rBase nx ny d eBase dim hws hE) f

/-! ## §2. The seed weld: `combineExp_correct` transfers from `combineRawInput` to the physical seed.

`combineExp` reads only the exponent register `[eBase, eBase+nx+ny)` and the workspace `[rBase, …)` — both
`≥ eBase`.  The seed's accumulator/residue data lives BELOW `eBase` and is never read, so it commutes
straight through the fold. -/

/-- **`combineExp` commutes with an update strictly below the exponent register.** -/
theorem combineExpUpto_commute_below (M rBase nx ny d eBase q : Nat) (v : Bool) (hq : q < eBase)
    (hlayout : eBase + (nx + ny) ≤ rBase) :
    ∀ n, n ≤ nx + ny → ∀ f,
      Gate.applyNat (combineExpUpto M rBase nx ny d eBase n) (update f q v)
        = update (Gate.applyNat (combineExpUpto M rBase nx ny d eBase n) f) q v := by
  intro n
  induction n with
  | zero =>
      intro _ f
      simp only [combineExpUpto, List.range_zero, List.foldl_nil, Gate.applyNat_I]
  | succ n ih =>
      intro hn f
      have hnlt : n < nx + ny := by omega
      have hsucc : combineExpUpto M rBase nx ny d eBase (n + 1)
          = Gate.seq (combineExpUpto M rBase nx ny d eBase n)
              (sqir_conditionalAddConstGate M rBase (combineWeight nx d n) (eBase + n)) := by
        unfold combineExpUpto; rw [List.range_succ, List.foldl_append]; rfl
      rw [hsucc, Gate.applyNat_seq, Gate.applyNat_seq, ih (by omega) f,
          sqir_conditionalAddConstGate_commute_update_outside M rBase (combineWeight nx d n) (eBase + n)
            q v _ (Or.inl (by omega)) (by omega) (fun i _ => by omega)]

/-- `combineExp` commutes with a below-`eBase` update (the full fold). -/
theorem combineExp_commute_below (M rBase nx ny d eBase q : Nat) (v : Bool) (f : Nat → Bool)
    (hq : q < eBase) (hlayout : eBase + (nx + ny) ≤ rBase) :
    Gate.applyNat (combineExp M rBase nx ny d eBase) (update f q v)
      = update (Gate.applyNat (combineExp M rBase nx ny d eBase) f) q v :=
  combineExpUpto_commute_below M rBase nx ny d eBase q v hq hlayout (nx + ny) (le_refl _) f

/-- `combineExp`'s workspace output ignores a finite list of below-`eBase` data. -/
theorem combineExp_strip_below (M rBase nx ny d eBase : Nat) (hlayout : eBase + (nx + ny) ≤ rBase)
    (S : List Nat) (F vals : Nat → Bool) (hS : ∀ q ∈ S, q < eBase)
    (p : Nat) (hlo : rBase ≤ p) (hhi : p < rBase + 2 * M + 1) :
    Gate.applyNat (combineExp M rBase nx ny d eBase) (S.foldr (fun q g => update g q (vals q)) F) p
      = Gate.applyNat (combineExp M rBase nx ny d eBase) F p := by
  induction S with
  | nil => rfl
  | cons q S ih =>
      have hqe : q < eBase := hS q (List.mem_cons.mpr (Or.inl rfl))
      rw [List.foldr_cons,
          combineExp_commute_below M rBase nx ny d eBase q (vals q) _ hqe hlayout,
          update_neq _ q p (vals q) (by omega)]
      exact ih (fun q' hq' => hS q' (List.mem_cons.mpr (Or.inr hq')))

/-- **★ SEED WELD ★.**  On the accumulator workspace `[rBase, rBase+2M+1)`, running `combineExp` on the
    physical seed (which agrees with `combineRawInput` on `[eBase, ∞)` but carries accumulator/residue
    data below `eBase`) agrees with running it on the isolated clean input — so `combineExp_correct`
    applies to the seed.  The below-`eBase` seed data is stripped over the finite range `[0, eBase)`. -/
theorem combineExp_seed_workspace (M rBase nx ny d e eBase : Nat) (hlayout : eBase + (nx + ny) ≤ rBase)
    (seed : Nat → Bool) (hseed_exp : ∀ p, eBase ≤ p → seed p = combineRawInput e nx ny eBase p)
    (p : Nat) (hlo : rBase ≤ p) (hhi : p < rBase + 2 * M + 1) :
    Gate.applyNat (combineExp M rBase nx ny d eBase) seed p
      = Gate.applyNat (combineExp M rBase nx ny d eBase) (combineRawInput e nx ny eBase) p := by
  have hdecomp : seed = (List.range eBase).foldr (fun q g => update g q (seed q))
      (combineRawInput e nx ny eBase) := by
    funext p'
    by_cases hpe : p' < eBase
    · rw [foldr_upd_mem (List.range eBase) seed (combineRawInput e nx ny eBase) p'
          (List.mem_range.mpr hpe)]
    · rw [foldr_upd_nonmem (List.range eBase) seed (combineRawInput e nx ny eBase) p'
          (by simp only [List.mem_range]; omega)]
      exact hseed_exp p' (by omega)
  rw [hdecomp]
  exact combineExp_strip_below M rBase nx ny d eBase hlayout (List.range eBase)
    (combineRawInput e nx ny eBase) seed (fun q hq => List.mem_range.mp hq) p hlo hhi

#verify_clean uncombineExp_clean
#verify_clean combineExp_seed_workspace

/-!
## ⚠ LAYOUT OBSTACLE — the genuine remaining blocker to closing GAP 1.

With `uncombineExp_clean` and `combineExp_seed_workspace` proven, `combineExp` correctly materialises
`combinedExp nx d e` in its accumulator on the physical seed, preserving `|x,y⟩`, and uncomputes cleanly.
But the coherent oracle `combineExp ; coherentResidueVec ; uncombineExp` still does NOT read `E`:

  * `combineExp` writes bit `k` of `E` to the Cuccaro TARGET wire `rBase + 2*k + 1` (INTERLEAVED with the
    read/carry wires at `rBase+2k+2` / `rBase+2k`), for `k < M`.
  * `coherentResidueVec` reads exponent bit `k` at the CONTIGUOUS flag wire `gidney25Dim + k`
    (`coherentMulStep … (eBase_j + k)`, which after the block shift lands at `gidney25Dim + k`), `k < M`.
  * On the seed, `gidney25Dim + k` still holds the RAW exponent bit `k` (preserved by `combineExp`, which
    writes only `[rBase, …)`).

So `coherentResidueVec` reads the raw exponent, not `E`.  Reconciling requires a NEW re-layout gate that
gathers `E`'s bits from the interleaved Cuccaro target `{rBase+2k+1}` into the contiguous exponent
register `{gidney25Dim+k}` (and swaps out the raw exponent for the uncompute) — an
interleaved→contiguous permutation the current pieces do not provide.  This is NOT derivable from
`combineExp_correct` / `residueStage_blocks_agree`; it is a genuine missing construction.

OPEN GOAL (the exact remaining lemma to close GAP 1):
  a reversible `gatherExp` with, on the post-`combineExp` state,
    `∀ k < M, applyNat gatherExp state (gidney25Dim + k) = cuccaro_target_val-bit k of E`
  (i.e. `E.testBit k`), while returning the raw exponent to a scratch register for `uncombineExp`;
  then `ehCoherentModexpOracle := combineExp ; gatherExp ; coherentResidueVec ; gatherExp⁻¹ ; uncombineExp
  ; loop4`, fed through `residueStage_blocks_agree (E := combinedExp nx d e)` and the M5 reduction.

GAP 1 remains OPEN on `gatherExp` (the interleaved→contiguous exponent re-layout).  NOT closed; no
unconditional `ehCoherentModexpOracle_seed_bridge` is claimed.
-/

end FormalRV.CFS

#verify_clean FormalRV.CFS.combineExpUpto_commute_below
#verify_clean FormalRV.CFS.combineExp_commute_below
#verify_clean FormalRV.CFS.combineExp_strip_below
