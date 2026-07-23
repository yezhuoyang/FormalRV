/-
  FormalRV.Arithmetic.PowerProductLookup.MultiTargetWrite
  ==============================================================================
  GENERIC, paper-INDEPENDENT multi-target Toffoli WRITE at the `BaseCom` density
  level (extracted from the Gidney-2025 audit; the audit module is now a thin
  client).  Built ENTIRELY from existing real objects — NO new `BaseUnitary`
  constructor, NO duplicate fanout, NO resource twin:

      multiTargetANDWrite a b c targets
        =  gidneyAND a b c                                   -- 4-T temporary AND (a∧b) → clean c
        ;  Gate.toUCom (cx_gates_from_indices c targets)     -- REUSED CX fanout c → targets
        ;  measANDUncompute a b c                            -- measured uncompute of c (0 T, 1 meas)

  The fanout is the REUSED `FormalRV.BQAlgo.cx_gates_from_indices` (via `Gate.toUCom`), with its
  existing action lemmas (`applyNat_cx_gates_from_indices`, `Lookup.cnot_layer_post_state_*`); the
  earlier bespoke `fanoutCNOTs` and its induction are gone.

  SCOPE: Logic-equivalent, nonlinear-count-faithful — IMMEDIATE Clifford corrections inside
  `measANDUncompute`, NOT the paper's wandering/deferred reaction schedule; faithful to the Toffoli/T
  count and coherent Logic semantics, not to lattice-surgery reaction depth.

  No `sorry`/`admit`/`native_decide`/new axiom.  `#verify_clean`-gated.  Arithmetic module — imports NO
  Audit module.
-/
import FormalRV.Core.GidneyAND
import FormalRV.Shor.MeasuredANDUncompute
import FormalRV.Shor.MeasuredStageCoherence
import FormalRV.Arithmetic.UnaryLookup.UnaryLookupDefinitions
import FormalRV.Arithmetic.UnaryLookup.UnaryLookupGateDerivations
import FormalRV.Arithmetic.Windowed.WindowedLookupSelect
import FormalRV.Arithmetic.Correctness
import FormalRV.Resource.BaseComResourceVector
import FormalRV.Shor.Resource.PhysLookupDecomp
import FormalRV.Shor.Resource.PhysLeafCounts
import FormalRV.Verifier.ProofGate

namespace FormalRV.Arithmetic.PowerProductLookup

open FormalRV.Framework FormalRV.Framework.BaseUCom FormalRV.Framework.BaseCom FormalRV.Resource
open FormalRV.Shor.MeasuredANDUncompute FormalRV.Shor.MeasuredStageCoherence
open FormalRV.BQAlgo FormalRV.Shor.WindowedCircuit FormalRV.Arithmetic Matrix
open FormalRV.Shor.Resource
  (baseComWellTyped_measANDUncompute countToffoli_cx_gates_from_indices countCNOT_cx_gates_from_indices)
open FormalRV.Shor.Resource.PhysLeafCounts (uRVec_H uRVec_X uRVec_CZ)

/-! ## §0.  Reused CX-fanout well-typedness (over the shared `cx_gates_from_indices`).
    Resource COUNTS use the canonical `countToffoli_cx_gates_from_indices` /
    `countCNOT_cx_gates_from_indices` (`FormalRV.Shor.Resource`, imported) — no re-derivation. -/

/-- Well-typedness of the reused CX fanout (over `Gate.WellTyped`, a recursive def).  (Its signature
    differs from the repo's `Gate`-list well-typedness helpers, so it is kept local.) -/
theorem cxGates_wt {dim : Nat} (c : Nat) (targets : List Nat)
    (hdim : 0 < dim) (hc : c < dim) (htar : ∀ t ∈ targets, t < dim) (htc : ∀ t ∈ targets, t ≠ c) :
    Gate.WellTyped dim (cx_gates_from_indices c targets) := by
  induction targets with
  | nil => exact hdim
  | cons t rest ih =>
      exact ⟨ih (fun t' ht' => htar t' (List.mem_cons_of_mem t ht'))
                (fun t' ht' => htc t' (List.mem_cons_of_mem t ht')),
             hc, htar t (List.mem_cons_self ..), fun h => (htc t (List.mem_cons_self ..)) h.symm⟩

/-! ## §1.  The multi-target write object and its net Logic result. -/

/-- **★ The reusable multi-target Toffoli write** — a real `BaseCom` (not a twin). -/
noncomputable def multiTargetANDWrite (dim a b c : Nat) (targets : List Nat) : BaseCom dim :=
  Com.useq (Com.embedU (gidneyAND a b c))
    (Com.useq (Com.embedU (Gate.toUCom dim (cx_gates_from_indices c targets)))
      (measANDUncompute dim a b c))

/-- Net classical result: XOR `a∧b` into every target, clear `c`, preserve the rest. -/
def multiTargetResult (a b c : Nat) (targets : List Nat) (f : Nat → Bool) : Nat → Bool :=
  fun x => if x = c then false else if x ∈ targets then xor (f x) (f a && f b) else f x

/-- The composite `fanout ∘ gidneyAND ∘ (clear c)` result equals `multiTargetResult`. -/
theorem multiTargetResult_eq (a b c : Nat) (targets : List Nat) (hac : a ≠ c)
    (htc : ∀ t ∈ targets, t ≠ c) (hnodup : targets.Nodup) (f : Nat → Bool) :
    update (Lookup.cnot_layer_post_state c targets (update f c (f a && f b))) c false
      = multiTargetResult a b c targets f := by
  have hcnotin : c ∉ targets := fun h => htc c h rfl
  funext x; unfold multiTargetResult
  by_cases hxc : x = c
  · subst hxc; simp [update_eq]
  · rw [update_neq _ _ _ _ hxc, if_neg hxc]
    by_cases hxt : x ∈ targets
    · rw [Lookup.cnot_layer_post_state_at c targets hnodup hcnotin _ x hxt, if_pos hxt,
          update_neq _ _ _ _ hxc, update_eq]
    · rw [Lookup.cnot_layer_post_state_frame c targets _ x hxt, if_neg hxt, update_neq _ _ _ _ hxc]

/-! ## §2.  A. Arbitrary off-diagonal coherent semantics. -/

/-- **★★ A. COHERENT OFF-DIAGONAL SEMANTICS.**  On any `|f₁⟩⟨f₂|` (branches may carry DIFFERENT control
    values) the write's channel maps to `|multiTargetResult f₁⟩⟨multiTargetResult f₂|`.  Uses the REUSED
    `cx_gates_from_indices` action (`applyNat_cx_gates_from_indices` + `Lookup.cnot_layer_post_state_*`),
    the Gate basis bridge `uc_eval_toUCom_acts_on_basis`, and `measANDUncompute_outer`. -/
theorem multiTargetANDWrite_channel {dim : Nat} (a b c : Nat) (targets : List Nat)
    (ha : a < dim) (hb : b < dim) (hc : c < dim) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (htar : ∀ t ∈ targets, t < dim) (hta : ∀ t ∈ targets, t ≠ a) (htb : ∀ t ∈ targets, t ≠ b)
    (htc : ∀ t ∈ targets, t ≠ c) (hnodup : targets.Nodup)
    (f₁ f₂ : Nat → Bool) (hf₁c : f₁ c = false) (hf₂c : f₂ c = false) :
    c_eval (multiTargetANDWrite dim a b c targets) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (multiTargetResult a b c targets f₁) * (f_to_vec dim (multiTargetResult a b c targets f₂))ᴴ := by
  have hcnotin : c ∉ targets := fun h => htc c h rfl
  have hanotin : a ∉ targets := fun h => hta a h rfl
  have hbnotin : b ∉ targets := fun h => htb b h rfl
  have hwt : Gate.WellTyped dim (cx_gates_from_indices c targets) := cxGates_wt c targets (by omega) hc htar htc
  have hh : ∀ (f : Nat → Bool),
      (Lookup.cnot_layer_post_state c targets (update f c (f a && f b))) c
        = ((Lookup.cnot_layer_post_state c targets (update f c (f a && f b))) a
            && (Lookup.cnot_layer_post_state c targets (update f c (f a && f b))) b) := by
    intro f
    rw [Lookup.cnot_layer_post_state_ctrl_unchanged c targets _ hcnotin,
        Lookup.cnot_layer_post_state_frame c targets _ a hanotin,
        Lookup.cnot_layer_post_state_frame c targets _ b hbnotin,
        update_eq, update_neq _ _ _ _ hac, update_neq _ _ _ _ hbc]
  simp only [multiTargetANDWrite, c_eval_useq, c_eval_embedU]
  rw [conj_outer_product₂ (uc_eval (gidneyAND a b c)) (f_to_vec dim f₁) (f_to_vec dim f₂),
      gidneyAND_correct a b c ha hb hc hac hbc f₁ hf₁c, gidneyAND_correct a b c ha hb hc hac hbc f₂ hf₂c,
      conj_outer_product₂ (uc_eval (Gate.toUCom dim (cx_gates_from_indices c targets)))
        (f_to_vec dim (update f₁ c (f₁ a && f₁ b))) (f_to_vec dim (update f₂ c (f₂ a && f₂ b))),
      uc_eval_toUCom_acts_on_basis dim (cx_gates_from_indices c targets) hwt (update f₁ c (f₁ a && f₁ b)),
      uc_eval_toUCom_acts_on_basis dim (cx_gates_from_indices c targets) hwt (update f₂ c (f₂ a && f₂ b)),
      applyNat_cx_gates_from_indices, applyNat_cx_gates_from_indices,
      measANDUncompute_outer a b c ha hb hc hab hac hbc _ _ (hh f₁) (hh f₂),
      multiTargetResult_eq a b c targets hac htc hnodup f₁,
      multiTargetResult_eq a b c targets hac htc hnodup f₂]

/-! ## §3.  B. Cleanup ledger — result-function lemma + circuit-facing bundle. -/

/-- **B(i). RESULT-FUNCTION LEDGER (about `multiTargetResult`, not the circuit).** -/
theorem multiTargetResult_cleanup (a b c : Nat) (targets : List Nat)
    (hac : a ≠ c) (hbc : b ≠ c) (hta : ∀ t ∈ targets, t ≠ a) (htb : ∀ t ∈ targets, t ≠ b)
    (htc : ∀ t ∈ targets, t ≠ c) (f : Nat → Bool) :
    multiTargetResult a b c targets f c = false
    ∧ multiTargetResult a b c targets f a = f a
    ∧ multiTargetResult a b c targets f b = f b
    ∧ (∀ t ∈ targets, multiTargetResult a b c targets f t = xor (f t) (f a && f b))
    ∧ (∀ x, x ≠ c → x ∉ targets → multiTargetResult a b c targets f x = f x) := by
  refine ⟨by simp [multiTargetResult], ?_, ?_, ?_, ?_⟩
  · simp only [multiTargetResult, if_neg hac, if_neg (fun h => (hta a h) rfl)]
  · simp only [multiTargetResult, if_neg hbc, if_neg (fun h => (htb b h) rfl)]
  · intro t ht; simp only [multiTargetResult, if_neg (htc t ht), if_pos ht]
  · intro x hxc hxt; simp only [multiTargetResult, if_neg hxc, if_neg hxt]

/-- **★ B(ii). CIRCUIT-FACING CLEANUP (mentions `c_eval` of the real circuit; needs `Nodup`).** -/
theorem multiTargetANDWrite_channel_cleanup {dim : Nat} (a b c : Nat) (targets : List Nat)
    (ha : a < dim) (hb : b < dim) (hc : c < dim) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (htar : ∀ t ∈ targets, t < dim) (hta : ∀ t ∈ targets, t ≠ a) (htb : ∀ t ∈ targets, t ≠ b)
    (htc : ∀ t ∈ targets, t ≠ c) (hnodup : targets.Nodup) (f : Nat → Bool) (hfc : f c = false) :
    c_eval (multiTargetANDWrite dim a b c targets) (f_to_vec dim f * (f_to_vec dim f)ᴴ)
        = f_to_vec dim (multiTargetResult a b c targets f) * (f_to_vec dim (multiTargetResult a b c targets f))ᴴ
    ∧ multiTargetResult a b c targets f c = false
    ∧ multiTargetResult a b c targets f a = f a
    ∧ multiTargetResult a b c targets f b = f b
    ∧ (∀ t ∈ targets, multiTargetResult a b c targets f t = xor (f t) (f a && f b))
    ∧ (∀ x, x ≠ c → x ∉ targets → multiTargetResult a b c targets f x = f x) :=
  ⟨multiTargetANDWrite_channel a b c targets ha hb hc hab hac hbc htar hta htb htc hnodup f f hfc hfc,
   multiTargetResult_cleanup a b c targets hac hbc hta htb htc f⟩

/-! ## §4.  D. Well-typedness + a concrete witness. -/

theorem gidneyAND_wellTyped {dim : Nat} (a b c : Nat) (ha : a < dim) (hb : b < dim) (hc : c < dim)
    (hac : a ≠ c) (hbc : b ≠ c) : UCom.WellTyped dim (gidneyAND a b c) := by
  unfold gidneyAND
  repeat' apply UCom.WellTyped.seq
  all_goals first
    | exact UCom.WellTyped.app1 hc
    | exact UCom.WellTyped.app2 hb hc hbc
    | exact UCom.WellTyped.app2 ha hc hac

theorem multiTargetANDWrite_wellTyped {dim : Nat} (a b c : Nat) (targets : List Nat)
    (ha : a < dim) (hb : b < dim) (hc : c < dim) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (htar : ∀ t ∈ targets, t < dim) (htc : ∀ t ∈ targets, t ≠ c) :
    BaseComWellTyped (multiTargetANDWrite dim a b c targets) := by
  exact ⟨gidneyAND_wellTyped a b c ha hb hc hac hbc,
         Gate.WellTyped_toUCom dim _ (cxGates_wt c targets (by omega) hc htar htc),
         baseComWellTyped_measANDUncompute dim a b c ha hb hc hab⟩

theorem multiTargetANDWrite_wellTyped_witness :
    BaseComWellTyped (multiTargetANDWrite 5 0 1 2 [3, 4]) :=
  multiTargetANDWrite_wellTyped 0 1 2 [3, 4] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-! ## §5.  E. Same-object resource projections (componentwise-upper-bound). -/

theorem uRVec_gidneyAND_t {dim : Nat} (a b c : Nat) :
    (uRVec (gidneyAND a b c : BaseUCom dim)).t = 4 := tGateCount_gidneyAND a b c
theorem uRVec_meas {dim : Nat} (u : BaseUCom dim) : (uRVec u).meas = 0 := rfl

theorem cwu_measANDUncompute_t {dim : Nat} (a b c : Nat) :
    (comRVecComponentwiseUpper (measANDUncompute dim a b c)).t = 0 := by
  simp only [measANDUncompute, comRVecComponentwiseUpper_useq, comRVecComponentwiseUpper_embedU,
    comRVecComponentwiseUpper_meas, comRVecComponentwiseUpper_cskip,
    uRVec_H, uRVec_X,
    uRVec_CZ]
  rfl

theorem cwu_measANDUncompute_meas {dim : Nat} (a b c : Nat) :
    (comRVecComponentwiseUpper (measANDUncompute dim a b c)).meas = 1 := by
  simp only [measANDUncompute, comRVecComponentwiseUpper_useq, comRVecComponentwiseUpper_embedU,
    comRVecComponentwiseUpper_meas, comRVecComponentwiseUpper_cskip,
    uRVec_H, uRVec_X,
    uRVec_CZ]
  rfl

/-- **★ E. SAME-OBJECT RESOURCE PROJECTIONS** (`comRVecComponentwiseUpper` — the componentwise upper
    bound on the executing measurement branch; for `.t`/`.meas` the branches agree so these are exact).
    On EXACTLY `multiTargetANDWrite`: `.t = 4` (all from the single AND, independent of #targets), the
    measured uncompute has `0` T, and the measurement count is `1`. -/
theorem multiTargetANDWrite_resource_projections {dim : Nat} (a b c : Nat) (targets : List Nat) :
    (comRVecComponentwiseUpper (multiTargetANDWrite dim a b c targets)).t = 4
    ∧ (comRVecComponentwiseUpper (measANDUncompute dim a b c)).t = 0
    ∧ (comRVecComponentwiseUpper (multiTargetANDWrite dim a b c targets)).meas = 1 := by
  refine ⟨?_, cwu_measANDUncompute_t a b c, ?_⟩
  · simp only [multiTargetANDWrite, comRVecComponentwiseUpper_useq,
      comRVecComponentwiseUpper_embedU, RVec.add_t, uRVec_gidneyAND_t, cwu_measANDUncompute_t,
      uRVec_toUCom, countToffoli_cx_gates_from_indices]
  · simp only [multiTargetANDWrite, comRVecComponentwiseUpper_useq,
      comRVecComponentwiseUpper_embedU, RVec.add_meas, cwu_measANDUncompute_meas, uRVec_meas]

/-! ## §6.  G. Non-vacuity — the real channel on `|f₁⟩⟨f₂|` with different control values. -/

/-- **★ G. NON-VACUITY (instantiates the real channel).** -/
theorem multiTargetANDWrite_nonvacuous :
    let f₁ : Nat → Bool := fun x => x = 0 || x = 1
    let f₂ : Nat → Bool := fun x => x = 0
    c_eval (multiTargetANDWrite 5 0 1 2 [3, 4]) (f_to_vec 5 f₁ * (f_to_vec 5 f₂)ᴴ)
        = f_to_vec 5 (multiTargetResult 0 1 2 [3, 4] f₁) * (f_to_vec 5 (multiTargetResult 0 1 2 [3, 4] f₂))ᴴ
    ∧ multiTargetResult 0 1 2 [3, 4] f₁ 3 ≠ multiTargetResult 0 1 2 [3, 4] f₂ 3 := by
  intro f₁ f₂
  exact ⟨multiTargetANDWrite_channel 0 1 2 [3, 4] (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      f₁ f₂ (by decide) (by decide),
    by decide⟩

end FormalRV.Arithmetic.PowerProductLookup

/-!
  ## ANTI-CHEAT GATE — every public capstone is axiom-clean (⊆ {propext, Classical.choice, Quot.sound}).
-/
#verify_clean FormalRV.Arithmetic.PowerProductLookup.multiTargetANDWrite_channel
#verify_clean FormalRV.Arithmetic.PowerProductLookup.multiTargetANDWrite_channel_cleanup
#verify_clean FormalRV.Arithmetic.PowerProductLookup.multiTargetANDWrite_wellTyped
#verify_clean FormalRV.Arithmetic.PowerProductLookup.multiTargetANDWrite_wellTyped_witness
#verify_clean FormalRV.Arithmetic.PowerProductLookup.multiTargetANDWrite_resource_projections
#verify_clean FormalRV.Arithmetic.PowerProductLookup.multiTargetANDWrite_nonvacuous
