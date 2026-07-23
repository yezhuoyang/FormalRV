/-
  FormalRV.Shor.MeasuredANDWordPhys — a WORD of plain measured-AND uncomputes.
  ════════════════════════════════════════════════════════════════════════════════════════════

  The physical realization of a read-word `mzList ((List.range W).map cIdx)` for the case where
  EVERY bit of the measured word holds a PLAIN AND of two LIVE wires,

      f (cIdx i) = f ctrl && f (bIdx i),

  as a cascade of Gidney's ORIGINAL measured-AND uncompute
  `MeasuredANDUncompute.measANDUncompute dim ctrl (bIdx i) (cIdx i)` (X-basis measure +
  classically-controlled `CZ ctrl (bIdx i)` fixup, bit by bit).

  REUSE, not new machinery: the per-bit off-diagonal theorem is EXACTLY
  `MeasuredStageCoherence.measANDUncompute_outer` (the phase-perfect measured-AND slice); this
  module only cascades it across the `W`-bit word and matches the accumulated post-state against
  the Boolean `EGate.applyNat (mzList ((List.range W).map cIdx))`, so the cascade plugs VERBATIM
  into any physical skeleton whose residual channel is stated as a read-word `mzList` (e.g.
  `GidneyModAddRegPhys.cGidneyModAddRegMeasuredPhysWithResiduals`'s `readWordClearPhys` slot).
  In particular no `measWordUncompute`/`phaseLookup`-style lookup-table word channel is needed
  when the word is bitwise `ctrl ∧ b_i` of live wires.

  Coherence content: NO cross-branch agreement on the word — the two branches' words
  `f₁ (cIdx i)` / `f₂ (cIdx i)` may DIFFER bit by bit (each is `fₖ ctrl ∧ fₖ (bIdx i)`, and both
  `ctrl` and the `bIdx` word are branch-dependent).  This is precisely the coherence the
  decohering `measReset`/`MeasCompatible` model cannot supply, and precisely what the per-bit
  `measANDUncompute_outer` does supply.

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean`).
-/
import FormalRV.Shor.MeasuredStageCoherence
import FormalRV.Verifier

namespace FormalRV.Shor.MeasuredANDWordPhys

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Arithmetic.MeasuredAdder
open FormalRV.Shor.MeasuredANDUncompute (measANDUncompute)
open FormalRV.Shor.MeasuredStageCoherence
open Matrix

/-- Cascade of plain measured-AND uncomputes clearing the word `cIdx 0 … cIdx (W-1)`, where each
    `cIdx i` holds `ctrl ∧ bIdx i` (X-basis measure + classically-controlled `CZ ctrl (bIdx i)`
    fixup per bit — Gidney's ORIGINAL measured-AND uncompute, bit by bit). -/
noncomputable def measANDWordClearPhys (dim ctrl : Nat) (bIdx cIdx : Nat → Nat) :
    Nat → BaseCom dim
  | 0     => Com.embedU (Gate.toUCom dim Gate.I)
  | W + 1 => Com.useq (measANDWordClearPhys dim ctrl bIdx cIdx W)
      (measANDUncompute dim ctrl (bIdx W) (cIdx W))

/-- Peeling the TOP wire off the Boolean `mzList` word-clear: clearing the word
    `(List.range (W+1)).map cIdx` equals clearing the word `(List.range W).map cIdx` and then
    resetting `cIdx W` — with NO injectivity hypothesis on `cIdx` (a doubly-cleared wire is
    `false` either way). -/
theorem applyNat_mzList_range_succ (cIdx : Nat → Nat) (W : Nat) (f : Nat → Bool) :
    EGate.applyNat (mzList ((List.range (W + 1)).map cIdx)) f
      = update (EGate.applyNat (mzList ((List.range W).map cIdx)) f) (cIdx W) false := by
  funext q
  by_cases hq : q = cIdx W
  · subst hq
    rw [update_eq]
    exact applyNat_mzList_clears _ f
      (List.mem_map.mpr ⟨W, List.mem_range.mpr (Nat.lt_succ_self W), rfl⟩)
  · rw [update_neq _ _ _ _ hq]
    by_cases hmem : q ∈ (List.range W).map cIdx
    · have hmem' : q ∈ (List.range (W + 1)).map cIdx := by
        obtain ⟨i, hir, hqi⟩ := List.mem_map.mp hmem
        exact List.mem_map.mpr
          ⟨i, List.mem_range.mpr (Nat.lt_succ_of_lt (List.mem_range.mp hir)), hqi⟩
      rw [applyNat_mzList_clears _ f hmem', applyNat_mzList_clears _ f hmem]
    · have hmem' : q ∉ (List.range (W + 1)).map cIdx := by
        intro hcon
        obtain ⟨i, hir, hqi⟩ := List.mem_map.mp hcon
        have hiW : i < W + 1 := List.mem_range.mp hir
        by_cases hiW' : i < W
        · exact hmem (List.mem_map.mpr ⟨i, List.mem_range.mpr hiW', hqi⟩)
        · exact hq (by rw [← hqi, show i = W by omega])
      rw [applyNat_mzList_preserves _ f hmem', applyNat_mzList_preserves _ f hmem]

/-- **★ THE MEASURED-AND WORD-CLEAR IS PHASE-PERFECT ON OFF-DIAGONALS ★** — on two INDEPENDENT
    branches `f₁`, `f₂` whose word bits each satisfy their OWN AND constraint
    `fₖ (cIdx i) = fₖ ctrl && fₖ (bIdx i)` (NO cross-branch equality anywhere — the two words may
    differ bit by bit), the cascade `measANDWordClearPhys dim ctrl bIdx cIdx W` transports the
    outer product `|f₁⟩⟨f₂|` to the EXACT Boolean post-state outer product of the word-clear
    `mzList ((List.range W).map cIdx)` on each branch.  Wire hypotheses: everything in range,
    the cleared wires distinct, and the cleared wires disjoint from `ctrl` and the whole `bIdx`
    word (the two LIVE inputs of each AND).  Induction on `W`; per bit this is EXACTLY
    `MeasuredStageCoherence.measANDUncompute_outer`. -/
theorem measANDWordClearPhys_outer (dim ctrl : Nat) (bIdx cIdx : Nat → Nat) (W : Nat)
    (hctrl : ctrl < dim) (hb : ∀ i, i < W → bIdx i < dim) (hc : ∀ i, i < W → cIdx i < dim)
    (hcb : ∀ i j, i < W → j < W → cIdx i ≠ bIdx j)
    (hcc : ∀ i j, i < W → j < W → i ≠ j → cIdx i ≠ cIdx j)
    (hcctrl : ∀ i, i < W → cIdx i ≠ ctrl) (hbctrl : ∀ i, i < W → bIdx i ≠ ctrl)
    (f₁ f₂ : Nat → Bool)
    (hand₁ : ∀ i, i < W → f₁ (cIdx i) = (f₁ ctrl && f₁ (bIdx i)))
    (hand₂ : ∀ i, i < W → f₂ (cIdx i) = (f₂ ctrl && f₂ (bIdx i))) :
    c_eval (measANDWordClearPhys dim ctrl bIdx cIdx W) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (EGate.applyNat (mzList ((List.range W).map cIdx)) f₁)
        * (f_to_vec dim (EGate.applyNat (mzList ((List.range W).map cIdx)) f₂))ᴴ := by
  revert hb hc hcb hcc hcctrl hbctrl hand₁ hand₂
  induction W with
  | zero =>
      intro _ _ _ _ _ _ _ _
      show c_eval (Com.embedU (Gate.toUCom dim Gate.I))
          (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ) = _
      rw [embedU_toUCom_outer dim Gate.I
            (show Gate.WellTyped dim Gate.I from show 0 < dim by omega) f₁ f₂]
      simp only [List.range_zero, List.map_nil]
      rfl
  | succ W ih =>
      intro hb hc hcb hcc hcctrl hbctrl hand₁ hand₂
      -- the three wires of the TOP AND are not among the first `W` cleared wires
      have hcW_notin : cIdx W ∉ (List.range W).map cIdx := by
        intro hmem
        obtain ⟨i, hir, hqi⟩ := List.mem_map.mp hmem
        have hiW : i < W := List.mem_range.mp hir
        exact hcc W i (Nat.lt_succ_self W) (Nat.lt_succ_of_lt hiW) (by omega) hqi.symm
      have hctrl_notin : ctrl ∉ (List.range W).map cIdx := by
        intro hmem
        obtain ⟨i, hir, hqi⟩ := List.mem_map.mp hmem
        exact hcctrl i (Nat.lt_succ_of_lt (List.mem_range.mp hir)) hqi
      have hbW_notin : bIdx W ∉ (List.range W).map cIdx := by
        intro hmem
        obtain ⟨i, hir, hqi⟩ := List.mem_map.mp hmem
        exact hcb i W (Nat.lt_succ_of_lt (List.mem_range.mp hir)) (Nat.lt_succ_self W) hqi
      -- per-branch AND precondition, transported to the post-(W-bit-clear) states
      have hg₁ : EGate.applyNat (mzList ((List.range W).map cIdx)) f₁ (cIdx W)
          = (EGate.applyNat (mzList ((List.range W).map cIdx)) f₁ ctrl
             && EGate.applyNat (mzList ((List.range W).map cIdx)) f₁ (bIdx W)) := by
        rw [applyNat_mzList_preserves _ f₁ hcW_notin,
            applyNat_mzList_preserves _ f₁ hctrl_notin,
            applyNat_mzList_preserves _ f₁ hbW_notin]
        exact hand₁ W (Nat.lt_succ_self W)
      have hg₂ : EGate.applyNat (mzList ((List.range W).map cIdx)) f₂ (cIdx W)
          = (EGate.applyNat (mzList ((List.range W).map cIdx)) f₂ ctrl
             && EGate.applyNat (mzList ((List.range W).map cIdx)) f₂ (bIdx W)) := by
        rw [applyNat_mzList_preserves _ f₂ hcW_notin,
            applyNat_mzList_preserves _ f₂ hctrl_notin,
            applyNat_mzList_preserves _ f₂ hbW_notin]
        exact hand₂ W (Nat.lt_succ_self W)
      show c_eval (Com.useq (measANDWordClearPhys dim ctrl bIdx cIdx W)
          (measANDUncompute dim ctrl (bIdx W) (cIdx W)))
          (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ) = _
      rw [c_eval_useq,
          ih (fun i hi => hb i (by omega)) (fun i hi => hc i (by omega))
            (fun i j hi hj => hcb i j (by omega) (by omega))
            (fun i j hi hj hij => hcc i j (by omega) (by omega) hij)
            (fun i hi => hcctrl i (by omega)) (fun i hi => hbctrl i (by omega))
            (fun i hi => hand₁ i (by omega)) (fun i hi => hand₂ i (by omega)),
          measANDUncompute_outer ctrl (bIdx W) (cIdx W) hctrl (hb W (Nat.lt_succ_self W))
            (hc W (Nat.lt_succ_self W)) (Ne.symm (hbctrl W (Nat.lt_succ_self W)))
            (Ne.symm (hcctrl W (Nat.lt_succ_self W)))
            (Ne.symm (hcb W W (Nat.lt_succ_self W) (Nat.lt_succ_self W))) _ _ hg₁ hg₂,
          applyNat_mzList_range_succ cIdx W f₁, applyNat_mzList_range_succ cIdx W f₂]

end FormalRV.Shor.MeasuredANDWordPhys

-- ✅ the Boolean word-clear peels its top wire (no injectivity needed):
#verify_clean FormalRV.Shor.MeasuredANDWordPhys.applyNat_mzList_range_succ
-- ✅ ★ THE HEADLINE: a word of plain measured-AND uncomputes is phase-perfect on off-diagonals —
--    per-branch AND preconditions only (the two branches' words may DIFFER bit by bit; NO
--    cross-branch agreement), realizing the read-word `mzList` exactly; per bit this is a pure
--    REUSE of `MeasuredStageCoherence.measANDUncompute_outer`:
#verify_clean FormalRV.Shor.MeasuredANDWordPhys.measANDWordClearPhys_outer
