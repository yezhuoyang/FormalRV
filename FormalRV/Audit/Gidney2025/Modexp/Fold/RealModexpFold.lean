/-
  FormalRV.Audit.Gidney2025.RealModexpFold
  ==============================================================================
  MILESTONE 2, piece 1 (continued) -- the reusable per-window FOLD BRIDGE, and its
  application to the connected object's loop1 row.  (arXiv:2505.15917)

  ## The generic fold bridge (reusable for loops 2-4)

  `accumulating_fold_bridge`: for a row `seqAll ((List.range W).map step)`, if a
  clean-state invariant `Inv s f` ("`f` is a clean state whose accumulator holds
  `s < M`") is preserved by each step with the accumulator advancing by
  `contribution k`:

    `Inv s f  ->  Inv ((s + contribution k) % M) (applyNat (step k) f)`,

  then the WHOLE row accumulates:

    `Inv s0 f  ->  Inv ((s0 + Sum_{k<W} contribution k) % M) (applyNat row f)`.

  Proof: induction on `W`, peeling the last window with `applyNat_seqAll_range_succ`
  and threading the accumulator with `Nat.mod_add_mod`.  This is the reusable
  `multiplyAddAt_fold`-style lemma, generic in the step gadget and the invariant --
  loops 2-4 instantiate the SAME bridge with their own `step` / `Inv` /
  `contribution`.  The per-step hypothesis is exactly the body-value + clean-
  uncompute (non-interference is baked into `Inv` being preserved).

  ## Application to loop1 -- and the HONEST STOP

  `rowLoop1V_accumulates`: instantiating the bridge with the value-correct measured
  lookup-add step `gidneyLookupAddStep` gives, from the per-step hypothesis, that
  `rowLoop1V` accumulates `Sum_{k} Tfam_k[v]` (mod 2^32) on the object's OWN
  `applyNat`.

  Two honest stops surface here:

  * (S1) The per-step hypothesis `hstep` is the FULL returns-clean characterization
    of `gidneyLookupAddStep` (target = sum + every scratch/address/control register
    preserved-or-cleaned).  Only the target value is proven today
    (`gidneyLookupAddStep_target_val`); the full-state returns-clean is the missing
    per-step lemma.  So `rowLoop1V_accumulates` is stated WITH `hstep` explicit.

  * (S2) THE STRUCTURAL OBSTACLE (the crux).  `gidneyLookupAddStep` uses a FIXED
    address register `gLookAddr n` (NO window-index dependence), so the fold sums
    the per-window TABLES `Tfam_k` at ONE address `v` -- it is `Sum_k Tfam_k[v]`,
    NOT the windowed dlog sum `Sum_k D_k[window_k(e)]` (`dlog_value_heart_windowed`,
    DlogWindowed.lean:103), which needs PER-WINDOW exponent addresses.  The existing
    windowed fold that DOES reach the dlog sum -- `multiplyAddAt_fold`
    (WindowedComposedAt.lean:417) -- rides the per-window-placed CUCCARO `laAt`
    (cost `2n`), which would CHANGE the carried count (loop1 add `n -> 2n`).  So
    per-window addressing + value-correctness + the count-preserving `n`-cost
    measured adder do NOT coexist in the existing gadget set; reaching the dlog sum
    at the carried count needs a NEW per-window-placeable MEASURED lookup-add (or an
    `Adder`-instance of the measured adder for `multiplyAddAt_fold`) -- not built.

  ## NOT proven (piece 2, the long pole)

  The full `applyNat = g^x mod N (approx)` is NOT reached: (a) loop1 row = dlog sum
  is blocked by S1+S2; (b) rows 2-4 need their per-step hypotheses + the same
  addressing question; (c) the RNS reconstruction is from-scratch (`residueFold` is
  per-PRIME, this object per-LOOP); (d) the f-truncation eps-bound has no reusable
  truncated-accumulator machinery.  The paper is NOT implemented.

  Architecture invariant preserved: the fold bridge adds NO gadgets; the count
  stays `736656750` on `gidney2025RealModexpConnectedV` (see `RealModexpValue`).

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.
-/
import FormalRV.Audit.Gidney2025.Modexp.Value.RealModexpValue
import FormalRV.Shor.WindowedComposedAt

namespace FormalRV.Audit.Gidney2025.RealModexpFold

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.WindowedComposed
open FormalRV.Shor.WindowedComposedAt
open FormalRV.Shor.GidneyMeasuredLookupAdd
open FormalRV.Audit.Gidney2025.ToffoliReproduction
open FormalRV.Audit.Gidney2025.RealModexpValue

noncomputable section

/-============================================================================
  PART 1 -- The generic accumulating fold bridge (reusable for every loop row).
============================================================================-/

/-- **★ THE FOLD BRIDGE.**  If a clean-state invariant `Inv s f` (accumulator holds
    `s < M`) is preserved by each `step k`, advancing the accumulator by
    `contribution k` (mod `M`), then the whole `seqAll` row accumulates
    `Sum_{k<W} contribution k` (mod `M`) on the row's `applyNat`.  Generic in the
    step gadget -- loops 2-4 reuse it with their own `step` / `Inv` / `contribution`. -/
theorem accumulating_fold_bridge
    (Inv : Nat → (Nat → Bool) → Prop) (step : Nat → EGate)
    (contribution : Nat → Nat) (M : Nat)
    (hred : ∀ s f, Inv s f → s < M)
    (hstep : ∀ k s f, Inv s f → Inv ((s + contribution k) % M) (EGate.applyNat (step k) f)) :
    ∀ W s f, Inv s f →
      Inv ((s + (Finset.range W).sum contribution) % M)
          (EGate.applyNat (seqAll ((List.range W).map step)) f) := by
  intro W
  induction W with
  | zero =>
      intro s f hf
      have hlt := hred s f hf
      have happ : EGate.applyNat (seqAll ((List.range 0).map step)) f = f := by
        simp [seqAll, EGate.applyNat]
      simp only [Finset.range_zero, Finset.sum_empty, Nat.add_zero, Nat.mod_eq_of_lt hlt, happ]
      exact hf
  | succ W ih =>
      intro s f hf
      rw [applyNat_seqAll_range_succ, Finset.sum_range_succ]
      have h1 := ih s f hf
      have h2 := hstep W ((s + (Finset.range W).sum contribution) % M)
        (EGate.applyNat (seqAll ((List.range W).map step)) f) h1
      have hmod : ((s + (Finset.range W).sum contribution) % M + contribution W) % M
                = (s + ((Finset.range W).sum contribution + contribution W)) % M := by
        rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [hmod] at h2
      exact h2

/-- Non-vacuity of the bridge: instantiated with identity steps (`contribution = 0`)
    and the reduced-accumulator invariant, the fold preserves the invariant -- the
    bridge composes end-to-end and the mod-sum arithmetic checks out. -/
theorem accumulating_fold_bridge_id (M W s : Nat) (f : Nat → Bool) (hs : s < M) :
    (fun (s' : Nat) (_ : Nat → Bool) => s' < M)
        ((s + (Finset.range W).sum (fun _ => 0)) % M)
        (EGate.applyNat (seqAll ((List.range W).map (fun _ => EGate.base Gate.I))) f) := by
  refine accumulating_fold_bridge (fun s' _ => s' < M) (fun _ => EGate.base Gate.I)
    (fun _ => 0) M (fun s' _ h => h) ?_ W s f hs
  intro k s' f' h
  simp only [EGate.applyNat, Gate.applyNat, Nat.add_zero]
  exact Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) h)

/-============================================================================
  PART 2 -- Applying the bridge to loop1 (on the object's OWN applyNat).
============================================================================-/

/-- **★ loop1 ROW accumulation (on `rowLoop1V`'s own `applyNat`).**  GIVEN the
    per-step returns-clean hypothesis `hstep` for the value-correct measured
    lookup-add (target = `(s + Tfam_k[v]) mod 2^32` AND the clean state preserved),
    the whole loop1 row accumulates `Sum_k Tfam_k[v]` (mod 2^32).

    HONEST: the accumulated value is `Sum_k Tfam_k[v]` at the FIXED address `v`
    (`gidneyLookupAddStep` reads the fixed `gLookAddr n`) -- this is NOT yet the
    windowed dlog sum `Sum_k D_k[window_k(e)]`, which needs per-window addressing
    (see the module header, S2).  And `hstep` is the missing full returns-clean
    lemma (S1). -/
theorem rowLoop1V_accumulates
    (Tfam : Nat → Nat → Nat) (v : Nat)
    (Inv : Nat → (Nat → Bool) → Prop)
    (hred : ∀ s f, Inv s f → s < 2 ^ 32)
    (hstep : ∀ k s f, Inv s f →
        Inv ((s + Tfam k v) % 2 ^ 32)
          (EGate.applyNat (gidneyLookupAddStep rsa2048_w1 30 (Tfam k)) f)) :
    ∀ s f, Inv s f →
      Inv ((s + (Finset.range ((rsa2048_P_actual + 1) * rsa2048_W1)).sum (fun k => Tfam k v))
            % 2 ^ 32)
          (EGate.applyNat (rowLoop1V Tfam) f) := by
  intro s f hf
  have h := accumulating_fold_bridge Inv
    (fun k => gidneyLookupAddStep rsa2048_w1 30 (Tfam k)) (fun k => Tfam k v) (2 ^ 32)
    hred hstep ((rsa2048_P_actual + 1) * rsa2048_W1) s f hf
  unfold rowLoop1V
  exact h

end -- noncomputable section

/-! ## Verification gate -- every headline axiom-clean {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.RealModexpFold.accumulating_fold_bridge
#verify_clean FormalRV.Audit.Gidney2025.RealModexpFold.accumulating_fold_bridge_id
#verify_clean FormalRV.Audit.Gidney2025.RealModexpFold.rowLoop1V_accumulates

end FormalRV.Audit.Gidney2025.RealModexpFold
