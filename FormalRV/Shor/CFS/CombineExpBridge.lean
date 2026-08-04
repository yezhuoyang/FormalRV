/-
  FormalRV.Shor.CFS.CombineExpBridge — Milestone 7b: assembling the GAP-1 close.

  The GAP-1 exponent-layout obstacle (combineExp writes E to the INTERLEAVED Cuccaro target
  `rBase+2k+1`, while `coherentResidueVec` reads the CONTIGUOUS flag `gidney25Dim+k`) is reconciled by
  the `gatherExp` permutation gate (GatherExp.lean).  This file collects the wiring lemmas toward the
  unconditional bridge:
    * `seed_agrees` — the physical seed `selectTruncSeedInput` equals the isolated clean input
      `combineRawInput` on `[gidney25Dim, ∞)`, discharging `combineExp_seed_workspace`'s `hseed_exp`
      obligation on the actual seed (no residual seed hypothesis).

  No `sorry`/`admit`/`native_decide`.  (Reconciliation pieces verified via a multi-agent workflow.)
-/
import FormalRV.Shor.CFS.CombineExp
import FormalRV.Shor.CFS.CombineExpWeld
import FormalRV.Shor.CFS.CoherentMaskedSelect
import FormalRV.Shor.CFS.GatherExp
import FormalRV.Shor.CFS.Gidney25ModexpUnitary
import FormalRV.Shor.CFS.CoherentResidueVecCorrect

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo

/-- **★ SEED-WELD DISCHARGE ★.**  The physical seed `selectTruncSeedInput` agrees with the isolated
    clean input `combineRawInput e nx ny eBase` on the entire region `[eBase, ∞)`, where
    `eBase = gidney25Dim accBits w bits numWin numP` and the seed's exponent-register width `m = nx+ny`.
    Discharges the `hseed_exp` hypothesis of `combineExp_seed_workspace` on the actual seed. -/
theorem seed_agrees (accBits w bits numWin numP nx ny e s : Nat) :
    ∀ p, gidney25Dim accBits w bits numWin numP ≤ p →
      selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s p
        = combineRawInput e nx ny (gidney25Dim accBits w bits numWin numP) p := by
  intro p hp
  simp only [selectTruncSeedInput, combineRawInput]
  rw [if_neg (by omega)]
  by_cases hlt : p < gidney25Dim accBits w bits numWin numP + (nx + ny)
  · rw [if_pos hlt, if_pos ⟨hp, hlt⟩]
  · rw [if_neg hlt, if_neg (by omega)]

/-- **`combineExp_seed_workspace` on the ACTUAL seed**, `hseed_exp` discharged by `seed_agrees`. -/
theorem combineExp_seed_workspace_on_actual_seed
    (M rBase nx ny d e accBits w bits numWin numP s : Nat)
    (hlayout : gidney25Dim accBits w bits numWin numP + (nx + ny) ≤ rBase)
    (p : Nat) (hlo : rBase ≤ p) (hhi : p < rBase + 2 * M + 1) :
    Gate.applyNat (combineExp M rBase nx ny d (gidney25Dim accBits w bits numWin numP))
        (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s) p
      = Gate.applyNat (combineExp M rBase nx ny d (gidney25Dim accBits w bits numWin numP))
          (combineRawInput e nx ny (gidney25Dim accBits w bits numWin numP)) p :=
  combineExp_seed_workspace M rBase nx ny d e (gidney25Dim accBits w bits numWin numP) hlayout
    (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s)
    (seed_agrees accBits w bits numWin numP nx ny e s) p hlo hhi

/-! ## combineExp deposits E's bits at the Cuccaro target wires. -/

/-- **combineExp E-bit deposit.**  `combineExp` writes bit `k` of `E = combinedExp nx d e` to the Cuccaro
    TARGET wire `rBase+2k+1` (interleaved), for `k < M`.  Via the fold invariant's workspace bit-match
    (`combineExpUpto_correct`) + `cuccaro_input_F_at_b` + `combineWeight_sum_eq_combinedExp`. -/
theorem combineExp_Ebit (M rBase nx ny d e eBase : Nat)
    (hM : 1 ≤ M) (hlayout : eBase + (nx + ny) ≤ rBase)
    (he : e < 2 ^ (nx + ny)) (hwrap : combinedExp nx d e < 2 ^ M) :
    ∀ k, k < M →
      Gate.applyNat (combineExp M rBase nx ny d eBase) (combineRawInput e nx ny eBase) (rBase + 2 * k + 1)
        = (combinedExp nx d e).testBit k := by
  have hpeq : combinePSum e nx d (nx + ny) = combinedExp nx d e :=
    combineWeight_sum_eq_combinedExp nx ny d e he
  have hwrap' : combinePSum e nx d (nx + ny) < 2 ^ M := by rw [hpeq]; exact hwrap
  have hcorr := (combineExpUpto_correct M rBase nx ny d e eBase hM hlayout hwrap' (nx + ny) (le_refl _)).1
  intro k hk
  rw [show combineExp M rBase nx ny d eBase = combineExpUpto M rBase nx ny d eBase (nx + ny) from rfl,
      hcorr (rBase + 2 * k + 1) (by omega) (by omega), cuccaro_input_F_at_b, hpeq]

/-! ## Transport: the seed's residue-block region equals `residueVecInitState`'s blocks, and
`combineExp ; gatherExp` preserve it. -/

/-- (a) The seed's residue blocks `[accSpan, gidney25Dim)` equal `residueVecInitState`'s blocks
    (E- and s-independent: both are the periodic clean `y=1` encoding). -/
theorem selectTruncSeedInput_eq_residueVecInitState_on_blocks
    (accBits w bits numWin numP m e₀ s M E : Nat) :
    ∀ p, accSpan accBits ≤ p → p < gidney25Dim accBits w bits numWin numP →
      selectTruncSeedInput accBits w bits numWin numP m e₀ s p
        = residueVecInitState accBits w bits numWin M numP E p := by
  intro p hlo hhi
  have hdim : gidney25Dim accBits w bits numWin numP
      = accSpan accBits + numP * residueWidth w bits numWin := rfl
  rw [selectTruncSeedInput_agree accBits w bits numWin numP m e₀ s p hhi]
  unfold gidney25Input
  rw [if_neg (by omega)]
  unfold globalInput
  unfold residueVecInitState
  rw [if_neg (by omega), if_pos (by rw [hdim] at hhi; omega)]

/-- (b1) `combineExp` preserves every wire strictly below `eBase`. -/
theorem combineExpUpto_preserves_below (M rBase nx ny d eBase : Nat)
    (hlayout : eBase + (nx + ny) ≤ rBase) :
    ∀ n, n ≤ nx + ny → ∀ (f : Nat → Bool) (q : Nat), q < eBase →
      Gate.applyNat (combineExpUpto M rBase nx ny d eBase n) f q = f q := by
  intro n
  induction n with
  | zero => intro _ f q _; simp only [combineExpUpto, List.range_zero, List.foldl_nil, Gate.applyNat_I]
  | succ n ih =>
      intro hn f q hq
      have hnlt : n < nx + ny := by omega
      have hsucc : combineExpUpto M rBase nx ny d eBase (n + 1)
          = Gate.seq (combineExpUpto M rBase nx ny d eBase n)
              (sqir_conditionalAddConstGate M rBase (combineWeight nx d n) (eBase + n)) := by
        unfold combineExpUpto; rw [List.range_succ, List.foldl_append]; rfl
      rw [hsucc, Gate.applyNat_seq,
          sqir_conditionalAddConstGate_preserves_outside M rBase (combineWeight nx d n) (eBase + n) q _
            (fun i _ => by omega) (Or.inl (by omega))]
      exact ih (by omega) f q hq

theorem combineExp_preserves_below (M rBase nx ny d eBase : Nat)
    (hlayout : eBase + (nx + ny) ≤ rBase) (f : Nat → Bool) (q : Nat) (hq : q < eBase) :
    Gate.applyNat (combineExp M rBase nx ny d eBase) f q = f q :=
  combineExpUpto_preserves_below M rBase nx ny d eBase hlayout (nx + ny) (le_refl _) f q hq

/-- (b2) `gatherExp` (with `dimBase = gidney25Dim`) preserves every wire strictly below `gidney25Dim`. -/
theorem gatherExp_preserves_below_dimBase (M rBase accBits w bits numWin numP : Nat)
    (hdisj : gidney25Dim accBits w bits numWin numP + M < rBase)
    (f : Nat → Bool) (q : Nat) (hq : q < gidney25Dim accBits w bits numWin numP) :
    Gate.applyNat (gatherExp M rBase (gidney25Dim accBits w bits numWin numP)) f q = f q := by
  refine gatherExp_outside M rBase (gidney25Dim accBits w bits numWin numP) hdisj f q (fun k hk => ?_)
  exact ⟨by omega, by omega⟩

/-- (c) **★ RESIDUE-REGION TRANSPORT ★.**  `combineExp ; gatherExp` on the seed agrees, on the residue
    read region `[accSpan, gidney25Dim)`, with `residueVecInitState E` — both stages only touch wires
    `≥ gidney25Dim`, so the residue blocks pass through untouched (and are E-independent by (a)). -/
theorem combineGather_seed_residue_region_transport
    (M rBase accBits w bits numWin numP m e₀ s E nx ny d : Nat)
    (hlayout : gidney25Dim accBits w bits numWin numP + (nx + ny) ≤ rBase)
    (hdisj : gidney25Dim accBits w bits numWin numP + M < rBase) :
    ∀ p, accSpan accBits ≤ p → p < gidney25Dim accBits w bits numWin numP →
      Gate.applyNat (gatherExp M rBase (gidney25Dim accBits w bits numWin numP))
        (Gate.applyNat (combineExp M rBase nx ny d (gidney25Dim accBits w bits numWin numP))
          (selectTruncSeedInput accBits w bits numWin numP m e₀ s)) p
        = residueVecInitState accBits w bits numWin M numP E p := by
  intro p hlo hhi
  rw [gatherExp_preserves_below_dimBase M rBase accBits w bits numWin numP hdisj _ p hhi,
      combineExp_preserves_below M rBase nx ny d (gidney25Dim accBits w bits numWin numP) hlayout
        (selectTruncSeedInput accBits w bits numWin numP m e₀ s) p hhi]
  exact selectTruncSeedInput_eq_residueVecInitState_on_blocks accBits w bits numWin numP m e₀ s M E p hlo hhi

#verify_clean seed_agrees
#verify_clean combineExp_seed_workspace_on_actual_seed
#verify_clean combineExp_Ebit
#verify_clean combineGather_seed_residue_region_transport

end FormalRV.CFS

#verify_clean FormalRV.CFS.selectTruncSeedInput_eq_residueVecInitState_on_blocks
#verify_clean FormalRV.CFS.combineExpUpto_preserves_below
#verify_clean FormalRV.CFS.combineExp_preserves_below
#verify_clean FormalRV.CFS.gatherExp_preserves_below_dimBase
