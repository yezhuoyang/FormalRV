/-
  FormalRV.Shor.MeasuredBabbushPhys — the PHYSICAL (phase-perfect) interpretation of the Babbush
  unary-iteration lookup `unaryQROMPos`, as a density `BaseCom` whose measured AND-ancilla uncomputes
  are Gidney's X-basis-measure + CZ-fixup (`measANDUncompute`), NOT the decohering `measReset`.
  ════════════════════════════════════════════════════════════════════════════════════════════

  `EGate.toCom dim (unaryQROMPos …)` models each `EGate.mz (cIdx d)` by `measReset` (a Z-basis
  measure-and-reset), which DECOHERES a data-dependent measured wire — and the Babbush AND-ancilla
  `cIdx d` fires with `ctrl ∧ ADDRESS`, an address-dependent value.  It is FORMALLY proved (generically)
  that WHEN the two branches carry different address bits the lookup is NOT `MeasCompatible`
  (`MeasuredBabbushCoherence.unaryQROMPos_not_MeasCompatible_of_addr_differ`).  ⚠ That the ACTUAL
  `controlled_powers` QPE prefix supplies such address-differing branch pairs is a STRUCTURAL
  expectation (the work register the address reads is entangled with the phase register) but is NOT yet
  formalized — the QPE-prefix ↔ lookup-input bridge remains open.  Either way, the `EGate.toCom`/
  `measReset` interpretation cannot preserve off-diagonal coherence for a data-dependent measured wire;
  this file supplies the coherence-preserving physical alternative.

  `unaryQROMPosPhys` is a DIFFERENT `BaseCom`, mirroring `unaryQROMPos`'s recursion EXACTLY but emitting
  the phase-perfect `MeasuredANDUncompute.measANDUncompute dim ctrl (aIdx d) (cIdx d)` in place of the
  final `EGate.mz (cIdx d)` at each level.  On basis states its action matches the Boolean post-state
  (`measANDUncompute` clears the ancilla to `|0⟩`, like `mz`), but at the AMPLITUDE level it preserves
  the off-diagonal `|f₁⟩⟨f₂|` even when the measured value differs — that is the physics `measReset`
  cannot supply.

  This is a Gidney-based SEMANTIC fill-in for QianXu/CainXu's under-specified lookup (conservative
  two-lookup accounting; NOT paper-resource-faithful).  It does NOT redefine `EGate.toCom` and does NOT
  build a separate QPE pipeline.

  Reuses: `MeasuredStageCoherence.embedU_toUCom_outer` (base gates preserve off-diagonal outer
  products), `MeasuredStageCoherence.measANDUncompute_outer` (the phase-perfect measured-AND slice),
  `MeasuredBabbushCoherence.unaryQROMPos_top_mz_fireval` (the AND-ancilla fire value = `ctrl ∧ addr`,
  supplying the `measANDUncompute` AND precondition), and `unaryQROMPos_frame`/`unaryQROMPos_anc_cleared`.

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean`).
-/
import FormalRV.Shor.MeasuredBabbushCoherence
import FormalRV.Shor.MeasuredStageCoherence
import FormalRV.Verifier

namespace FormalRV.Shor.MeasuredBabbushPhys

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasuredBabbushRead
open FormalRV.Shor.MeasuredBabbushCoherence
open FormalRV.Shor.MeasuredStageCoherence
open FormalRV.Shor.MeasuredANDUncompute (measANDUncompute)
open FormalRV.Shor.SplitPhaseFixup (cxGates_wellTyped)
open Matrix

/-! ## §1. The physical Babbush lookup `BaseCom`. -/

/-- **The PHYSICAL Babbush unary-iteration lookup** — same recursion as `unaryQROMPos`, but each
    level's final `EGate.mz (cIdx d)` is replaced by the phase-perfect `measANDUncompute dim ctrl
    (aIdx d) (cIdx d)` (X-basis measure + CZ fixup), and every base gate becomes `Com.embedU`.  A
    `BaseCom dim`, NOT an `EGate`. -/
noncomputable def unaryQROMPosPhys (dim : Nat) (aIdx cIdx pos : Nat → Nat) (W : Nat) (T : Nat → Nat) :
    Nat → Nat → Nat → BaseCom dim
  | 0,     ctrl, base =>
      Com.embedU (Gate.toUCom dim (cx_gates_from_indices ctrl (wordCnotsAt pos W (T base))))
  | d + 1, ctrl, base =>
      Com.useq (Com.useq (Com.useq (Com.useq (Com.useq
        (Com.embedU (Gate.toUCom dim (Gate.CCX ctrl (aIdx d) (cIdx d))))
        (unaryQROMPosPhys dim aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d)))
        (Com.embedU (Gate.toUCom dim (Gate.CX ctrl (cIdx d)))))
        (unaryQROMPosPhys dim aIdx cIdx pos W T d (cIdx d) base))
        (Com.embedU (Gate.toUCom dim (Gate.CX ctrl (cIdx d)))))
        (measANDUncompute dim ctrl (aIdx d) (cIdx d))

/-! ## §2. The ONE-NODE replacement theorem — isolate the top `mz → measANDUncompute` swap. -/

/-- **★ THE ONE-NODE PHASE-PERFECT REPLACEMENT ★** — for ANY prefix channel `P` that maps the
    off-diagonal outer product `|f₁⟩⟨f₂|` to `|g₁⟩⟨g₂|` (`hP`), if each post-prefix branch `g_k` carries
    the top AND-ancilla value `g_k c = g_k ctrl ∧ g_k a` (`hand₁`/`hand₂` — supplied for the Babbush top
    node by `unaryQROMPos_top_mz_fireval` on clean input), then the prefix followed by the phase-perfect
    `measANDUncompute dim ctrl a c` preserves the off-diagonal outer product and clears the ancilla `c`
    to `0` — mapping `|f₁⟩⟨f₂|` to `|update g₁ c 0⟩⟨update g₂ c 0|`.  Crucially there is NO hypothesis
    `g₁ c = g₂ c` (nor `g₁ a = g₂ a`): the measured value may DIFFER across the two branches (as the
    address does across QPE branches), and coherence still survives.  This isolates the single node where
    `unaryQROMPosPhys` replaces `unaryQROMPos`'s decohering `EGate.mz (cIdx d)`; it is a thin, faithful
    wrapper on `MeasuredStageCoherence.measANDUncompute_outer` composed with the prefix's action. -/
theorem unaryQROMPos_topNode_phasePerfect (dim : Nat) (ctrl a c : Nat)
    (P : BaseCom dim) (f₁ f₂ g₁ g₂ : Nat → Bool)
    (hctrl : ctrl < dim) (ha : a < dim) (hc : c < dim)
    (h1 : ctrl ≠ a) (h2 : ctrl ≠ c) (h3 : a ≠ c)
    (hP : c_eval P (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ) = f_to_vec dim g₁ * (f_to_vec dim g₂)ᴴ)
    (hand₁ : g₁ c = (g₁ ctrl && g₁ a)) (hand₂ : g₂ c = (g₂ ctrl && g₂ a)) :
    c_eval (Com.useq P (measANDUncompute dim ctrl a c))
        (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (update g₁ c false) * (f_to_vec dim (update g₂ c false))ᴴ := by
  rw [c_eval_useq, hP]
  exact measANDUncompute_outer ctrl a c hctrl ha hc h1 h2 h3 g₁ g₂ hand₁ hand₂

/-! ## §3. The RECURSIVE phase-perfect coherence theorem. -/

/-- The 5-op EGate prefix `unaryQROMPos … (d+1) …` wraps around before its top `mz (cIdx d)`.  It
    writes only `cIdx d` (via the `CCX`/`CX` base gates) and `pos`/`cIdx[<d]` (via the two sub-lookups),
    so any wire `p` outside `{pos j} ∪ {cIdx i : i ≤ d}` is framed through unchanged. -/
private theorem unaryQROMPos_prefix5_frame (aIdx cIdx pos : Nat → Nat) (W : Nat) (T : Nat → Nat)
    (d ctrl base : Nat) (f : Nat → Bool) (p : Nat)
    (hp_pos : ∀ j, j < W → p ≠ pos j) (hp_anc : ∀ i, i < d → p ≠ cIdx i) (hp_cd : p ≠ cIdx d) :
    EGate.applyNat
        (EGate.seq (EGate.seq (EGate.seq (EGate.seq
          (EGate.base (Gate.CCX ctrl (aIdx d) (cIdx d)))
          (unaryQROMPos aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d)))
          (EGate.base (Gate.CX ctrl (cIdx d))))
          (unaryQROMPos aIdx cIdx pos W T d (cIdx d) base))
          (EGate.base (Gate.CX ctrl (cIdx d))))
        f p = f p := by
  show Gate.applyNat (Gate.CX ctrl (cIdx d))
        (EGate.applyNat (unaryQROMPos aIdx cIdx pos W T d (cIdx d) base)
          (Gate.applyNat (Gate.CX ctrl (cIdx d))
            (EGate.applyNat (unaryQROMPos aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d))
              (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f)))) p = f p
  rw [Gate.applyNat_CX, update_neq _ _ _ _ hp_cd,
      unaryQROMPos_frame aIdx cIdx pos W T d (cIdx d) base _ p hp_pos hp_anc,
      Gate.applyNat_CX, update_neq _ _ _ _ hp_cd,
      unaryQROMPos_frame aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d) _ p hp_pos hp_anc,
      Gate.applyNat_CCX, update_neq _ _ _ _ hp_cd]

/-- **★ THE RECURSIVE PHASE-PERFECT BABBUSH-LOOKUP COHERENCE THEOREM ★** — the physical Babbush lookup
    channel `unaryQROMPosPhys` maps the off-diagonal outer product `|f₁⟩⟨f₂|` to `|applyNat(unaryQROMPos)
    f₁⟩⟨applyNat(unaryQROMPos) f₂|` (the Boolean post-state of the measured lookup), on clean AND-ancilla
    inputs, with NO address-agreement hypothesis: `f₁ (aIdx i)` may differ from `f₂ (aIdx i)`.  This is
    the full recursive lift of `unaryQROMPos_topNode_phasePerfect` — every level's measured AND-ancilla
    survives its X-basis-measure + CZ-fixup uncompute (`measANDUncompute`) coherently, even when the
    fired value differs across the two branches. -/
theorem unaryQROMPosPhys_outer_on_clean (dim : Nat) (aIdx cIdx pos : Nat → Nat) (W : Nat) (T : Nat → Nat)
    (hdim : 0 < dim) (hc_inj : ∀ i i', cIdx i = cIdx i' → i = i') :
    ∀ (d ctrl base : Nat) (f₁ f₂ : Nat → Bool),
      ctrl < dim →
      (∀ i, i < d → aIdx i < dim) → (∀ i, i < d → cIdx i < dim) → (∀ j, j < W → pos j < dim) →
      (∀ i, i < d → ctrl ≠ aIdx i) → (∀ i, i < d → ctrl ≠ cIdx i) →
      (∀ i i', i < d → aIdx i ≠ cIdx i') →
      (∀ i j, i < d → j < W → cIdx i ≠ pos j) → (∀ i j, i < d → j < W → aIdx i ≠ pos j) →
      (∀ j, j < W → ctrl ≠ pos j) →
      (∀ i, i < d → f₁ (cIdx i) = false) → (∀ i, i < d → f₂ (cIdx i) = false) →
      c_eval (unaryQROMPosPhys dim aIdx cIdx pos W T d ctrl base) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
        = f_to_vec dim (EGate.applyNat (unaryQROMPos aIdx cIdx pos W T d ctrl base) f₁)
          * (f_to_vec dim (EGate.applyNat (unaryQROMPos aIdx cIdx pos W T d ctrl base) f₂))ᴴ := by
  intro d
  induction d with
  | zero =>
    intro ctrl base f₁ f₂ hctrl _ _ hpos_dim _ _ _ _ _ hctrl_pos _ _
    -- BASE: the lookup is a single CNOT layer, framed as `Com.embedU`.
    have hwt : Gate.WellTyped dim (cx_gates_from_indices ctrl (wordCnotsAt pos W (T base))) :=
      cxGates_wellTyped dim ctrl (wordCnotsAt pos W (T base)) hdim hctrl (by
        intro t ht
        obtain ⟨j, hj, _, htj⟩ := (mem_wordCnotsAt pos W (T base) t).mp ht
        subst htj
        exact ⟨hpos_dim j hj, hctrl_pos j hj⟩)
    exact embedU_toUCom_outer dim (cx_gates_from_indices ctrl (wordCnotsAt pos W (T base))) hwt f₁ f₂
  | succ d ih =>
    intro ctrl base f₁ f₂ hctrl h_aIdx_dim h_cIdx_dim hpos_dim
      h_ctrl_aIdx h_ctrl_cIdx h_aIdx_cIdx h_cIdx_pos h_aIdx_pos hctrl_pos hclean₁ hclean₂
    -- === 1. Basic facts about the top-level indices (at depth d < d+1) ===
    have hd : d < d + 1 := Nat.lt_succ_self d
    have haIdxd : aIdx d < dim := h_aIdx_dim d hd
    have hcIdxd : cIdx d < dim := h_cIdx_dim d hd
    have hca : ctrl ≠ aIdx d := h_ctrl_aIdx d hd
    have hcc : ctrl ≠ cIdx d := h_ctrl_cIdx d hd
    have hac : aIdx d ≠ cIdx d := h_aIdx_cIdx d d hd
    have hcd_ci : ∀ i, i < d → cIdx d ≠ cIdx i := fun i hi hq => absurd (hc_inj d i hq) (by omega)
    have hcd_pos : ∀ j, j < W → cIdx d ≠ pos j := fun j hj => h_cIdx_pos d j hd hj
    have hwtA : Gate.WellTyped dim (Gate.CCX ctrl (aIdx d) (cIdx d)) :=
      ⟨hctrl, haIdxd, hcIdxd, hca, hcc, hac⟩
    have hwtX : Gate.WellTyped dim (Gate.CX ctrl (cIdx d)) := ⟨hctrl, hcIdxd, hcc⟩
    -- === 2. Weakened IH hypotheses (bounds from d+1 down to d) ===
    have wa : ∀ i, i < d → aIdx i < dim := fun i hi => h_aIdx_dim i (Nat.lt_succ_of_lt hi)
    have wc : ∀ i, i < d → cIdx i < dim := fun i hi => h_cIdx_dim i (Nat.lt_succ_of_lt hi)
    have wcd_a : ∀ i, i < d → cIdx d ≠ aIdx i :=
      fun i hi => (h_aIdx_cIdx i d (Nat.lt_succ_of_lt hi)).symm
    have wac : ∀ i i', i < d → aIdx i ≠ cIdx i' :=
      fun i i' hi => h_aIdx_cIdx i i' (Nat.lt_succ_of_lt hi)
    have wcp : ∀ i j, i < d → j < W → cIdx i ≠ pos j :=
      fun i j hi hj => h_cIdx_pos i j (Nat.lt_succ_of_lt hi) hj
    have wap : ∀ i j, i < d → j < W → aIdx i ≠ pos j :=
      fun i j hi hj => h_aIdx_pos i j (Nat.lt_succ_of_lt hi) hj
    -- === 3. Clean-ancilla after the top CCX (for the s2 IH invocation) ===
    have haclean₁ : ∀ i, i < d →
        Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₁ (cIdx i) = false := by
      intro i hi
      rw [Gate.applyNat_CCX, update_neq _ _ _ _ (hcd_ci i hi).symm]
      exact hclean₁ i (Nat.lt_succ_of_lt hi)
    have haclean₂ : ∀ i, i < d →
        Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₂ (cIdx i) = false := by
      intro i hi
      rw [Gate.applyNat_CCX, update_neq _ _ _ _ (hcd_ci i hi).symm]
      exact hclean₂ i (Nat.lt_succ_of_lt hi)
    -- === 4. s2 IH: the first sub-lookup (base + 2^d), controlled on cIdx d ===
    have hs2 := ih (cIdx d) (base + 2 ^ d)
      (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₁)
      (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₂)
      hcIdxd wa wc hpos_dim wcd_a hcd_ci wac wcp wap hcd_pos haclean₁ haclean₂
    -- === 5. Clean-ancilla after (CX ∘ s2 ∘ CCX) (for the s4 IH invocation) ===
    have hcclean₁ : ∀ i, i < d →
        Gate.applyNat (Gate.CX ctrl (cIdx d))
          (EGate.applyNat (unaryQROMPos aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d))
            (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₁)) (cIdx i) = false := by
      intro i hi
      rw [Gate.applyNat_CX, update_neq _ _ _ _ (hcd_ci i hi).symm,
        unaryQROMPos_anc_cleared aIdx cIdx pos W T hc_inj d (cIdx d) (base + 2 ^ d) _ i hi]
    have hcclean₂ : ∀ i, i < d →
        Gate.applyNat (Gate.CX ctrl (cIdx d))
          (EGate.applyNat (unaryQROMPos aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d))
            (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₂)) (cIdx i) = false := by
      intro i hi
      rw [Gate.applyNat_CX, update_neq _ _ _ _ (hcd_ci i hi).symm,
        unaryQROMPos_anc_cleared aIdx cIdx pos W T hc_inj d (cIdx d) (base + 2 ^ d) _ i hi]
    -- === 6. s4 IH: the second sub-lookup (base), controlled on cIdx d ===
    have hs4 := ih (cIdx d) base
      (Gate.applyNat (Gate.CX ctrl (cIdx d))
        (EGate.applyNat (unaryQROMPos aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d))
          (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₁)))
      (Gate.applyNat (Gate.CX ctrl (cIdx d))
        (EGate.applyNat (unaryQROMPos aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d))
          (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₂)))
      hcIdxd wa wc hpos_dim wcd_a hcd_ci wac wcp wap hcd_pos hcclean₁ hcclean₂
    -- === 7. hP: the physical 5-op prefix `PhysPre` maps |f₁⟩⟨f₂| to |P5 f₁⟩⟨P5 f₂| ===
    have hP :
        c_eval
          (Com.useq (Com.useq (Com.useq (Com.useq
            (Com.embedU (Gate.toUCom dim (Gate.CCX ctrl (aIdx d) (cIdx d))))
            (unaryQROMPosPhys dim aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d)))
            (Com.embedU (Gate.toUCom dim (Gate.CX ctrl (cIdx d)))))
            (unaryQROMPosPhys dim aIdx cIdx pos W T d (cIdx d) base))
            (Com.embedU (Gate.toUCom dim (Gate.CX ctrl (cIdx d)))))
          (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
        = f_to_vec dim
            (Gate.applyNat (Gate.CX ctrl (cIdx d))
              (EGate.applyNat (unaryQROMPos aIdx cIdx pos W T d (cIdx d) base)
                (Gate.applyNat (Gate.CX ctrl (cIdx d))
                  (EGate.applyNat (unaryQROMPos aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d))
                    (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₁)))))
          * (f_to_vec dim
            (Gate.applyNat (Gate.CX ctrl (cIdx d))
              (EGate.applyNat (unaryQROMPos aIdx cIdx pos W T d (cIdx d) base)
                (Gate.applyNat (Gate.CX ctrl (cIdx d))
                  (EGate.applyNat (unaryQROMPos aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d))
                    (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₂))))))ᴴ := by
      simp only [c_eval_useq]
      rw [embedU_toUCom_outer dim (Gate.CCX ctrl (aIdx d) (cIdx d)) hwtA, hs2,
        embedU_toUCom_outer dim (Gate.CX ctrl (cIdx d)) hwtX, hs4,
        embedU_toUCom_outer dim (Gate.CX ctrl (cIdx d)) hwtX]
    -- === 8. AND preconditions: P5 f_k (cIdx d) = P5 f_k ctrl ∧ P5 f_k (aIdx d) ===
    have e_cd₁ := unaryQROMPos_top_mz_fireval aIdx cIdx pos W T hc_inj d ctrl base f₁
      (fun i hi => h_ctrl_cIdx i (Nat.lt_succ_of_lt hi)) hcc hctrl_pos hcd_pos
    have e_ctrl₁ := unaryQROMPos_prefix5_frame aIdx cIdx pos W T d ctrl base f₁ ctrl
      hctrl_pos (fun i hi => h_ctrl_cIdx i (Nat.lt_succ_of_lt hi)) hcc
    have e_a₁ := unaryQROMPos_prefix5_frame aIdx cIdx pos W T d ctrl base f₁ (aIdx d)
      (fun j hj => h_aIdx_pos d j hd hj) (fun i hi => h_aIdx_cIdx d i hd) hac
    have hand₁ :
        Gate.applyNat (Gate.CX ctrl (cIdx d))
          (EGate.applyNat (unaryQROMPos aIdx cIdx pos W T d (cIdx d) base)
            (Gate.applyNat (Gate.CX ctrl (cIdx d))
              (EGate.applyNat (unaryQROMPos aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d))
                (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₁)))) (cIdx d)
        = (Gate.applyNat (Gate.CX ctrl (cIdx d))
            (EGate.applyNat (unaryQROMPos aIdx cIdx pos W T d (cIdx d) base)
              (Gate.applyNat (Gate.CX ctrl (cIdx d))
                (EGate.applyNat (unaryQROMPos aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d))
                  (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₁)))) ctrl
          && Gate.applyNat (Gate.CX ctrl (cIdx d))
            (EGate.applyNat (unaryQROMPos aIdx cIdx pos W T d (cIdx d) base)
              (Gate.applyNat (Gate.CX ctrl (cIdx d))
                (EGate.applyNat (unaryQROMPos aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d))
                  (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₁)))) (aIdx d)) := by
      show EGate.applyNat
          (EGate.seq (EGate.seq (EGate.seq (EGate.seq
            (EGate.base (Gate.CCX ctrl (aIdx d) (cIdx d)))
            (unaryQROMPos aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d)))
            (EGate.base (Gate.CX ctrl (cIdx d))))
            (unaryQROMPos aIdx cIdx pos W T d (cIdx d) base))
            (EGate.base (Gate.CX ctrl (cIdx d)))) f₁ (cIdx d)
        = (EGate.applyNat
            (EGate.seq (EGate.seq (EGate.seq (EGate.seq
              (EGate.base (Gate.CCX ctrl (aIdx d) (cIdx d)))
              (unaryQROMPos aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d)))
              (EGate.base (Gate.CX ctrl (cIdx d))))
              (unaryQROMPos aIdx cIdx pos W T d (cIdx d) base))
              (EGate.base (Gate.CX ctrl (cIdx d)))) f₁ ctrl
          && EGate.applyNat
            (EGate.seq (EGate.seq (EGate.seq (EGate.seq
              (EGate.base (Gate.CCX ctrl (aIdx d) (cIdx d)))
              (unaryQROMPos aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d)))
              (EGate.base (Gate.CX ctrl (cIdx d))))
              (unaryQROMPos aIdx cIdx pos W T d (cIdx d) base))
              (EGate.base (Gate.CX ctrl (cIdx d)))) f₁ (aIdx d))
      rw [e_cd₁, e_ctrl₁, e_a₁, hclean₁ d hd]; simp
    have e_cd₂ := unaryQROMPos_top_mz_fireval aIdx cIdx pos W T hc_inj d ctrl base f₂
      (fun i hi => h_ctrl_cIdx i (Nat.lt_succ_of_lt hi)) hcc hctrl_pos hcd_pos
    have e_ctrl₂ := unaryQROMPos_prefix5_frame aIdx cIdx pos W T d ctrl base f₂ ctrl
      hctrl_pos (fun i hi => h_ctrl_cIdx i (Nat.lt_succ_of_lt hi)) hcc
    have e_a₂ := unaryQROMPos_prefix5_frame aIdx cIdx pos W T d ctrl base f₂ (aIdx d)
      (fun j hj => h_aIdx_pos d j hd hj) (fun i hi => h_aIdx_cIdx d i hd) hac
    have hand₂ :
        Gate.applyNat (Gate.CX ctrl (cIdx d))
          (EGate.applyNat (unaryQROMPos aIdx cIdx pos W T d (cIdx d) base)
            (Gate.applyNat (Gate.CX ctrl (cIdx d))
              (EGate.applyNat (unaryQROMPos aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d))
                (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₂)))) (cIdx d)
        = (Gate.applyNat (Gate.CX ctrl (cIdx d))
            (EGate.applyNat (unaryQROMPos aIdx cIdx pos W T d (cIdx d) base)
              (Gate.applyNat (Gate.CX ctrl (cIdx d))
                (EGate.applyNat (unaryQROMPos aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d))
                  (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₂)))) ctrl
          && Gate.applyNat (Gate.CX ctrl (cIdx d))
            (EGate.applyNat (unaryQROMPos aIdx cIdx pos W T d (cIdx d) base)
              (Gate.applyNat (Gate.CX ctrl (cIdx d))
                (EGate.applyNat (unaryQROMPos aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d))
                  (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₂)))) (aIdx d)) := by
      show EGate.applyNat
          (EGate.seq (EGate.seq (EGate.seq (EGate.seq
            (EGate.base (Gate.CCX ctrl (aIdx d) (cIdx d)))
            (unaryQROMPos aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d)))
            (EGate.base (Gate.CX ctrl (cIdx d))))
            (unaryQROMPos aIdx cIdx pos W T d (cIdx d) base))
            (EGate.base (Gate.CX ctrl (cIdx d)))) f₂ (cIdx d)
        = (EGate.applyNat
            (EGate.seq (EGate.seq (EGate.seq (EGate.seq
              (EGate.base (Gate.CCX ctrl (aIdx d) (cIdx d)))
              (unaryQROMPos aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d)))
              (EGate.base (Gate.CX ctrl (cIdx d))))
              (unaryQROMPos aIdx cIdx pos W T d (cIdx d) base))
              (EGate.base (Gate.CX ctrl (cIdx d)))) f₂ ctrl
          && EGate.applyNat
            (EGate.seq (EGate.seq (EGate.seq (EGate.seq
              (EGate.base (Gate.CCX ctrl (aIdx d) (cIdx d)))
              (unaryQROMPos aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d)))
              (EGate.base (Gate.CX ctrl (cIdx d))))
              (unaryQROMPos aIdx cIdx pos W T d (cIdx d) base))
              (EGate.base (Gate.CX ctrl (cIdx d)))) f₂ (aIdx d))
      rw [e_cd₂, e_ctrl₂, e_a₂, hclean₂ d hd]; simp
    -- === 9. Apply the ONE-NODE phase-perfect replacement and finish ===
    have hmain := unaryQROMPos_topNode_phasePerfect dim ctrl (aIdx d) (cIdx d)
      (Com.useq (Com.useq (Com.useq (Com.useq
        (Com.embedU (Gate.toUCom dim (Gate.CCX ctrl (aIdx d) (cIdx d))))
        (unaryQROMPosPhys dim aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d)))
        (Com.embedU (Gate.toUCom dim (Gate.CX ctrl (cIdx d)))))
        (unaryQROMPosPhys dim aIdx cIdx pos W T d (cIdx d) base))
        (Com.embedU (Gate.toUCom dim (Gate.CX ctrl (cIdx d)))))
      f₁ f₂
      (Gate.applyNat (Gate.CX ctrl (cIdx d))
        (EGate.applyNat (unaryQROMPos aIdx cIdx pos W T d (cIdx d) base)
          (Gate.applyNat (Gate.CX ctrl (cIdx d))
            (EGate.applyNat (unaryQROMPos aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d))
              (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₁)))))
      (Gate.applyNat (Gate.CX ctrl (cIdx d))
        (EGate.applyNat (unaryQROMPos aIdx cIdx pos W T d (cIdx d) base)
          (Gate.applyNat (Gate.CX ctrl (cIdx d))
            (EGate.applyNat (unaryQROMPos aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d))
              (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₂)))))
      hctrl haIdxd hcIdxd hca hcc hac hP hand₁ hand₂
    rw [update_eq_Function_update, update_eq_Function_update] at hmain
    exact hmain

/-! -/

end FormalRV.Shor.MeasuredBabbushPhys

-- ✅ ★ the ONE-NODE phase-perfect replacement: prefix ; measANDUncompute preserves |f₁⟩⟨f₂| and clears
--    the AND-ancilla, with NO equal-measured-value requirement (the swap of the top decohering mz):
#verify_clean FormalRV.Shor.MeasuredBabbushPhys.unaryQROMPos_topNode_phasePerfect
-- ✅ ★ THE RECURSIVE PHASE-PERFECT BABBUSH-LOOKUP COHERENCE: the physical lookup channel `unaryQROMPosPhys`
--    maps |f₁⟩⟨f₂| ↦ |applyNat(unaryQROMPos) f₁⟩⟨applyNat(unaryQROMPos) f₂| on clean AND-ancilla inputs,
--    with NO address-agreement hypothesis (the coherence the EGate.toCom/measReset model cannot give):
#verify_clean FormalRV.Shor.MeasuredBabbushPhys.unaryQROMPosPhys_outer_on_clean
