/-
  FormalRV.Shor.MeasuredStageCoherence — OFF-DIAGONAL (coherence) outer-product preservation for
  measured `EGate` circuits.
  ════════════════════════════════════════════════════════════════════════════════════════════

  `eGate_toCom_basis` proves the DIAGONAL fact `c_eval (EGate.toCom dim g) |f⟩⟨f| = |applyNat g f⟩⟨…|`.
  Type A needs the OFF-DIAGONAL fact `c_eval (EGate.toCom dim g) |f₁⟩⟨f₂| = |applyNat g f₁⟩⟨applyNat g f₂|`
  for f₁ ≠ f₂ (the coherence QPE actually creates — e.g. one branch has control bit `j = 1`, the other
  `j = 0`).  A measured `EGate` preserves such an outer product EXACTLY when every measured (`mz`) wire
  carries the SAME value on both branches at fire time (otherwise the measurement decoheres the pair):
  `MeasCompatible g f₁ f₂` captures precisely that per-`mz` condition.

  Reusable engine (no `FormalRV.Audit.*` dependency):
    * `conj_outer_product₂` — `M (ψ₁ψ₂ᴴ) Mᴴ = (Mψ₁)(Mψ₂)ᴴ` (two-vector unitary conjugation);
    * `embedU_toUCom_outer` — a base gate preserves outer products (permutation on the basis);
    * `measReset_outer` — the measure-reset channel preserves `|f₁⟩⟨f₂|` WHEN `f₁ q = f₂ q`
        (the mz clean-measurement slice — cross-branch coherence survives iff the measured wire agrees);
    * `MeasCompatible` + `eGate_toCom_outer` — the whole-EGate off-diagonal lift by induction;
    * `eGate_toCom_outer_conj` — the routing SHELL: an `A ; B ; C` circuit (A,C unitary base gates)
        preserves outer products iff the inner `B` does — the reusable CNOT-in/CNOT-out wrapper.

  NOT diagonal-only: every result here is stated for TWO possibly-different basis states, and
  `measReset_outer` genuinely requires only `f₁ q = f₂ q` (NOT `f₁ = f₂`).  No `sorry`, no
  `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean`).
-/
import FormalRV.Shor.EGateToUnitaryBridge
import FormalRV.Shor.EGateShift
import FormalRV.Arithmetic.MeasuredAdder.MeasuredAdderDef
import FormalRV.Verifier

namespace FormalRV.Shor.MeasuredStageCoherence

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.SQIRPort
open FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.EGateToUnitaryBridge
open FormalRV.Shor.EGateShift
open FormalRV.Arithmetic.MeasuredAdder
open FormalRV.Shor.MeasuredANDUncompute (conj_outer_product measANDUncompute measAND_branch0_basis
  measAND_branch1_basis sqrt2_half_mul_star)
open Matrix

/-- **Two-vector unitary conjugation.**  `M (ψ₁ψ₂ᴴ) Mᴴ = (Mψ₁)(Mψ₂)ᴴ` — the off-diagonal analogue of
    `conj_outer_product`. -/
theorem conj_outer_product₂ {dim : Nat} (M : Square dim)
    (ψ₁ ψ₂ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    M * (ψ₁ * ψ₂ᴴ) * Mᴴ = (M * ψ₁) * (M * ψ₂)ᴴ := by
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- **A base gate preserves outer products.**  On `|f₁⟩⟨f₂|`, `Com.embedU (Gate.toUCom dim g)` (a
    permutation on computational basis states) produces `|applyNat g f₁⟩⟨applyNat g f₂|`. -/
theorem embedU_toUCom_outer (dim : Nat) (g : Gate) (h_wt : Gate.WellTyped dim g)
    (f₁ f₂ : Nat → Bool) :
    c_eval (Com.embedU (Gate.toUCom dim g)) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (Gate.applyNat g f₁) * (f_to_vec dim (Gate.applyNat g f₂))ᴴ := by
  rw [c_eval_embedU,
      conj_outer_product₂ (uc_eval (Gate.toUCom dim g)) (f_to_vec dim f₁) (f_to_vec dim f₂),
      uc_eval_toUCom_acts_on_basis dim g h_wt f₁, uc_eval_toUCom_acts_on_basis dim g h_wt f₂]

/-- **★ THE mz CLEAN-MEASUREMENT SLICE (off-diagonal) ★** — the measure-reset channel `measReset dim q`
    preserves the outer product `|f₁⟩⟨f₂|` and resets wire `q`, PROVIDED `f₁ q = f₂ q`: it maps to
    `|update f₁ q 0⟩⟨update f₂ q 0|`.  This is where cross-branch coherence survives iff the measured
    wire carries the same value on both branches; if `f₁ q ≠ f₂ q` the measurement would decohere. -/
theorem measReset_outer (dim q : Nat) (hq : q < dim) (f₁ f₂ : Nat → Bool) (hf : f₁ q = f₂ q) :
    c_eval (measReset dim q) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (Function.update f₁ q false) * (f_to_vec dim (Function.update f₂ q false))ᴴ := by
  have hupd1 : Function.update f₁ q false = update f₁ q false := by
    funext i; by_cases hi : i = q <;> simp [Function.update, update, hi]
  have hupd2 : Function.update f₂ q false = update f₂ q false := by
    funext i; by_cases hi : i = q <;> simp [Function.update, update, hi]
  rw [hupd1, hupd2]
  show c_eval (Com.embedU (BaseUCom.X q))
        (proj q dim true * (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ) * (proj q dim true)ᴴ)
      + c_eval (Com.cskip)
        (proj q dim false * (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ) * (proj q dim false)ᴴ)
      = f_to_vec dim (update f₁ q false) * (f_to_vec dim (update f₂ q false))ᴴ
  rw [c_eval_embedU,
      conj_outer_product₂ (proj q dim true) (f_to_vec dim f₁) (f_to_vec dim f₂),
      conj_outer_product₂ (uc_eval (BaseUCom.X q)) (proj q dim true * f_to_vec dim f₁)
        (proj q dim true * f_to_vec dim f₂),
      c_eval_skip,
      conj_outer_product₂ (proj q dim false) (f_to_vec dim f₁) (f_to_vec dim f₂),
      proj_true_on_f_to_vec dim q hq f₁, proj_true_on_f_to_vec dim q hq f₂,
      proj_false_on_f_to_vec dim q hq f₁, proj_false_on_f_to_vec dim q hq f₂]
  by_cases hfq : f₁ q = true
  · have hfq2 : f₂ q = true := hf ▸ hfq
    rw [if_pos hfq, if_pos hfq2, if_pos hfq, if_pos hfq2, Matrix.zero_mul, add_zero,
        f_to_vec_X_uc_eval dim q hq f₁, f_to_vec_X_uc_eval dim q hq f₂, hfq, hfq2]
    simp only [Bool.not_true]
  · have hfq1 : f₁ q = false := Bool.not_eq_true _ ▸ hfq
    have hfq2 : f₂ q = false := hf ▸ hfq1
    rw [if_neg hfq, if_neg (show ¬ f₂ q = true by rw [hfq2]; simp), Matrix.mul_zero,
        Matrix.zero_mul, zero_add, if_neg hfq, if_neg (show ¬ f₂ q = true by rw [hfq2]; simp)]
    rw [show update f₁ q false = f₁ from by rw [← hfq1]; exact update_self f₁ q,
        show update f₂ q false = f₂ from by rw [← hfq2]; exact update_self f₂ q]

/-- `MeasCompatible g f₁ f₂` — every measured (`mz`) wire of `g` carries the SAME value on the two
    branches `f₁`, `f₂` at fire time (recursively threaded through `seq`).  The exact condition under
    which the measured `EGate` `g` preserves the outer product `|f₁⟩⟨f₂|`. -/
def MeasCompatible : EGate → (Nat → Bool) → (Nat → Bool) → Prop
  | .base _,  _,  _  => True
  | .mz q,    f₁, f₂ => f₁ q = f₂ q
  | .seq a b, f₁, f₂ => MeasCompatible a f₁ f₂
      ∧ MeasCompatible b (EGate.applyNat a f₁) (EGate.applyNat a f₂)

/-- **★ THE OFF-DIAGONAL WHOLE-EGATE LIFT ★** — a well-typed measured `EGate` `g` preserves the outer
    product `|f₁⟩⟨f₂|` (mapping it to `|applyNat g f₁⟩⟨applyNat g f₂|`) EXACTLY when `MeasCompatible g
    f₁ f₂` (every measured wire agrees on both branches at fire time).  Off-diagonal analogue of
    `eGate_toCom_basis`, by induction (base via `embedU_toUCom_outer`, `mz` via `measReset_outer`,
    `seq` by composition).  Supports cross-branch `f₁ ≠ f₂`. -/
theorem eGate_toCom_outer (dim : Nat) : ∀ (g : EGate), EGate.WellTypedAt dim g →
    ∀ (f₁ f₂ : Nat → Bool), MeasCompatible g f₁ f₂ →
      c_eval (EGate.toCom dim g) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
        = f_to_vec dim (EGate.applyNat g f₁) * (f_to_vec dim (EGate.applyNat g f₂))ᴴ := by
  intro g
  induction g with
  | base gg => intro h_wt f₁ f₂ _; exact embedU_toUCom_outer dim gg h_wt f₁ f₂
  | mz q => intro h_wt f₁ f₂ h_mc; exact measReset_outer dim q h_wt f₁ f₂ h_mc
  | seq a b iha ihb =>
      intro h_wt f₁ f₂ h_mc
      obtain ⟨hwa, hwb⟩ := h_wt
      obtain ⟨hmca, hmcb⟩ := h_mc
      show c_eval (Com.useq (EGate.toCom dim a) (EGate.toCom dim b))
          (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
        = f_to_vec dim (EGate.applyNat b (EGate.applyNat a f₁))
          * (f_to_vec dim (EGate.applyNat b (EGate.applyNat a f₂)))ᴴ
      rw [c_eval_useq, iha hwa f₁ f₂ hmca,
          ihb hwb (EGate.applyNat a f₁) (EGate.applyNat a f₂) hmcb]

/-- **★ THE ROUTING SHELL ★** — a circuit `base A ; B ; base C` (unitary base gates `A`, `C` wrapping a
    measured inner `B`) preserves the outer product `|f₁⟩⟨f₂|` as soon as the INNER `B` does on the
    `A`-conjugated states.  The reusable CNOT-in/CNOT-out wrapper: it discharges the outer base gates
    with `embedU_toUCom_outer` (they are pure permutations, always coherence-preserving) and leaves
    exactly the inner obligation `h_inner`.  Cross-branch `f₁ ≠ f₂` supported. -/
theorem eGate_toCom_outer_conj (dim : Nat) (A C : Gate) (B : EGate)
    (hA : Gate.WellTyped dim A) (hC : Gate.WellTyped dim C) (f₁ f₂ : Nat → Bool)
    (h_inner : c_eval (EGate.toCom dim B)
          (f_to_vec dim (Gate.applyNat A f₁) * (f_to_vec dim (Gate.applyNat A f₂))ᴴ)
        = f_to_vec dim (EGate.applyNat B (Gate.applyNat A f₁))
          * (f_to_vec dim (EGate.applyNat B (Gate.applyNat A f₂)))ᴴ) :
    c_eval (EGate.toCom dim (EGate.seq (EGate.base A) (EGate.seq B (EGate.base C))))
        (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (EGate.applyNat (EGate.seq (EGate.base A) (EGate.seq B (EGate.base C))) f₁)
        * (f_to_vec dim (EGate.applyNat (EGate.seq (EGate.base A) (EGate.seq B (EGate.base C))) f₂))ᴴ := by
  show c_eval (Com.embedU (Gate.toUCom dim C))
      (c_eval (EGate.toCom dim B)
        (c_eval (Com.embedU (Gate.toUCom dim A)) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)))
    = f_to_vec dim (Gate.applyNat C (EGate.applyNat B (Gate.applyNat A f₁)))
      * (f_to_vec dim (Gate.applyNat C (EGate.applyNat B (Gate.applyNat A f₂))))ᴴ
  rw [embedU_toUCom_outer dim A hA f₁ f₂, h_inner,
      embedU_toUCom_outer dim C hC (EGate.applyNat B (Gate.applyNat A f₁))
        (EGate.applyNat B (Gate.applyNat A f₂))]

/-- A list of clean measurements `mzList L` is `MeasCompatible` on `f₁, f₂` whenever the two branches
    AGREE on every wire of `L`.  (At fire time each `mz` wire is either reset to `0` on both branches —
    if it was measured earlier — or still holds its input value, which agrees by hypothesis.) -/
theorem mzList_MeasCompatible (L : List Nat) (f₁ f₂ : Nat → Bool) (h : ∀ q ∈ L, f₁ q = f₂ q) :
    MeasCompatible (mzList L) f₁ f₂ := by
  induction L with
  | nil => show MeasCompatible (EGate.base Gate.I) f₁ f₂; exact True.intro
  | cons q qs ih =>
      show MeasCompatible (EGate.seq (mzList qs) (EGate.mz q)) f₁ f₂
      refine ⟨ih (fun q' hq' => h q' (List.mem_cons.mpr (Or.inr hq'))), ?_⟩
      show EGate.applyNat (mzList qs) f₁ q = EGate.applyNat (mzList qs) f₂ q
      by_cases hq : q ∈ qs
      · rw [applyNat_mzList_clears qs f₁ hq, applyNat_mzList_clears qs f₂ hq]
      · rw [applyNat_mzList_preserves qs f₁ hq, applyNat_mzList_preserves qs f₂ hq]
        exact h q (List.mem_cons.mpr (Or.inl rfl))

/-- **★ THE mzList CLEAN-MEASUREMENT SLICE (off-diagonal) ★** — a well-typed list of measured wires
    `mzList L`, all AGREEING on both branches, preserves the outer product `|f₁⟩⟨f₂|` (resetting each
    wire of `L` to `0`).  The whole measure-uncompute register of a gadget, coherence-preserved. -/
theorem mzList_outer (dim : Nat) (L : List Nat) (h_wt : EGate.WellTypedAt dim (mzList L))
    (f₁ f₂ : Nat → Bool) (h : ∀ q ∈ L, f₁ q = f₂ q) :
    c_eval (EGate.toCom dim (mzList L)) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (EGate.applyNat (mzList L) f₁) * (f_to_vec dim (EGate.applyNat (mzList L) f₂))ᴴ :=
  eGate_toCom_outer dim (mzList L) h_wt f₁ f₂ (mzList_MeasCompatible L f₁ f₂ h)

/-- **★ SHIFT TRANSPORT for `MeasCompatible` ★** — measurement-compatibility of a shifted gate reduces
    to that of the un-shifted gate on the DOWN-shifted branches: if `eg` is `MeasCompatible` on
    `(·+m)`-down-shifted `f₁, f₂`, then `shiftEGate m eg` is `MeasCompatible` on `f₁, f₂`.  This is the
    routing wrapper that lets a controlled multiplier's compatibility be proven at offset `0` and lifted
    to the work-register offset `m`.  Cross-branch (`f₁ ≠ f₂`) preserved. -/
theorem MeasCompatible_shiftEGate (m : Nat) : ∀ (eg : EGate) (f₁ f₂ : Nat → Bool),
    MeasCompatible eg (fun q => f₁ (q + m)) (fun q => f₂ (q + m)) →
      MeasCompatible (shiftEGate m eg) f₁ f₂ := by
  intro eg
  induction eg with
  | base g => intro f₁ f₂ _; exact True.intro
  | mz q => intro f₁ f₂ h; exact h
  | seq a b iha ihb =>
      intro f₁ f₂ h
      obtain ⟨ha, hb⟩ := h
      refine ⟨iha f₁ f₂ ha, ?_⟩
      apply ihb (EGate.applyNat (shiftEGate m a) f₁) (EGate.applyNat (shiftEGate m a) f₂)
      rw [show (fun q => EGate.applyNat (shiftEGate m a) f₁ (q + m))
            = EGate.applyNat a (fun k => f₁ (k + m)) from by
              funext q; exact applyNat_shiftEGate_at m a f₁ q,
          show (fun q => EGate.applyNat (shiftEGate m a) f₂ (q + m))
            = EGate.applyNat a (fun k => f₂ (k + m)) from by
              funext q; exact applyNat_shiftEGate_at m a f₂ q]
      exact hb

/-- **★ MeasCompatible FROM FOOTPRINT AGREEMENT ★** — if a measured `EGate` is `boundedBy B` (all
    referenced wires `< B`) and the two branches AGREE on `[0, B)`, then it is `MeasCompatible`: every
    intermediate state agrees on `[0, B)` (by `EGate.applyNat_congr_lt`), so every `mz` wire (also `< B`)
    agrees on both branches.  The generic discharge for a measured subgadget whose entire footprint the
    two branches share — the reusable route to `MeasCompatible` when the branch difference lies OUTSIDE
    the subgadget's footprint. -/
theorem MeasCompatible_of_boundedBy (B : Nat) : ∀ (eg : EGate), EGate.boundedBy B eg →
    ∀ (f₁ f₂ : Nat → Bool), (∀ p, p < B → f₁ p = f₂ p) → MeasCompatible eg f₁ f₂ := by
  intro eg
  induction eg with
  | base g => intro _ f₁ f₂ _; exact True.intro
  | mz q => intro h_bdd f₁ f₂ h_agree; exact h_agree q h_bdd
  | seq a b iha ihb =>
      intro h_bdd f₁ f₂ h_agree
      obtain ⟨hba, hbb⟩ := h_bdd
      refine ⟨iha hba f₁ f₂ h_agree, ?_⟩
      exact ihb hbb (EGate.applyNat a f₁) (EGate.applyNat a f₂)
        (fun p hp => EGate.applyNat_congr_lt B a hba f₁ f₂ h_agree p hp)

/-! ## §8. `MeasCompatible` from AVOIDING a branch bit — the "footprint ignores wire `c`" route.

    `MeasCompatible_of_boundedBy` needs the two branches to agree on the WHOLE footprint `[0, B)`.
    But the coherence QPE routes into a controlled multiplier makes the two branches differ EXACTLY at
    the local control wire `c` — which sits INSIDE `[0, B)`, so `boundedBy` cannot be used.  The right
    tool is the dual: a measured subgadget that never TOUCHES `c` (neither reads, writes, nor measures
    it) is `MeasCompatible` on any two branches that differ ONLY at `c`.  `AvoidsWire c eg` captures
    "eg never touches `c`" structurally (each base gate commutes with `update · c ·`; no `mz` measures
    `c`), and `MeasCompatible_of_updateAt` is the resulting compatibility — the reusable route for a
    measured subgadget whose measured wires are independent of the branch bit. -/

/-- `AvoidsWire c eg` — the measured `EGate` `eg` never references wire `c`: every base gate
    commutes with `update · c ·` (neither reads nor writes `c`) and no `mz` measures `c`.  Structural
    over the `EGate` constructors. -/
def AvoidsWire (c : Nat) : EGate → Prop
  | .base g  => ∀ (f : Nat → Bool) (v : Bool),
      Gate.applyNat g (update f c v) = update (Gate.applyNat g f) c v
  | .mz q    => q ≠ c
  | .seq a b => AvoidsWire c a ∧ AvoidsWire c b

/-- If `eg` avoids wire `c`, then `EGate.applyNat eg` COMMUTES with `update · c ·`: changing the input
    at `c` changes the output only at `c` (the gate neither reads nor writes `c`).  By induction — base
    by the per-gate commutation hypothesis, `mz` by `update_comm` (distinct indices), `seq` by
    composition. -/
theorem applyNat_update_comm_of_AvoidsWire (c : Nat) :
    ∀ (eg : EGate), AvoidsWire c eg →
      ∀ (f : Nat → Bool) (v : Bool),
        EGate.applyNat eg (update f c v) = update (EGate.applyNat eg f) c v := by
  intro eg
  induction eg with
  | base g => intro h f v; exact h f v
  | mz q =>
      intro h f v
      show Function.update (update f c v) q false = update (Function.update f q false) c v
      have e1 : Function.update (update f c v) q false = update (update f c v) q false := by
        funext i; by_cases hi : i = q <;> simp [Function.update, update, hi]
      have e2 : Function.update f q false = update f q false := by
        funext i; by_cases hi : i = q <;> simp [Function.update, update, hi]
      rw [e1, e2]
      exact update_comm f c q v false (Ne.symm h)
  | seq a b iha ihb =>
      intro h f v
      obtain ⟨ha, hb⟩ := h
      show EGate.applyNat b (EGate.applyNat a (update f c v))
        = update (EGate.applyNat b (EGate.applyNat a f)) c v
      rw [iha ha f v, ihb hb (EGate.applyNat a f) v]

/-- **★ MeasCompatible FROM AVOIDING A BRANCH BIT ★** — if a measured `EGate` `eg` avoids wire `c`
    (`AvoidsWire c eg`), then it is `MeasCompatible` on ANY two branches `update g c b₁`,
    `update g c b₂` that differ ONLY at `c`.  This is the "measured wires ignore the branch bit"
    lemma: every `mz` wire of `eg` is `≠ c` and every intermediate state agrees off `c` (the gate
    commutes with `update · c ·`), so each measured wire carries the same value on both branches.
    The reusable route to `MeasCompatible` when the branch difference lies at a wire the subgadget
    never touches — INCLUDING a wire like the local control that sits inside the subgadget's dimension
    (where `MeasCompatible_of_boundedBy` is inapplicable). -/
theorem MeasCompatible_of_updateAt (c : Nat) : ∀ (eg : EGate), AvoidsWire c eg →
    ∀ (g : Nat → Bool) (b₁ b₂ : Bool), MeasCompatible eg (update g c b₁) (update g c b₂) := by
  intro eg
  induction eg with
  | base gg => intro _ _ _ _; exact True.intro
  | mz q =>
      intro h g b₁ b₂
      show (update g c b₁) q = (update g c b₂) q
      rw [update_neq _ _ _ _ h, update_neq _ _ _ _ h]
  | seq a b iha ihb =>
      intro h g b₁ b₂
      obtain ⟨ha, hb⟩ := h
      refine ⟨iha ha g b₁ b₂, ?_⟩
      rw [applyNat_update_comm_of_AvoidsWire c a ha g b₁,
          applyNat_update_comm_of_AvoidsWire c a ha g b₂]
      exact ihb hb (EGate.applyNat a g) b₁ b₂

/-- **MeasCompatible from AGREEMENT-EXCEPT-AT-`c`.**  The convenient face of `MeasCompatible_of_updateAt`:
    if `eg` avoids wire `c` and the two branches `f₁, f₂` agree everywhere EXCEPT possibly at `c`, then
    `eg` is `MeasCompatible` on `f₁, f₂`.  (Writes both branches as updates of `f₂` at `c` and applies
    `MeasCompatible_of_updateAt`.) -/
theorem MeasCompatible_of_agree_except (c : Nat) (eg : EGate) (h_avoid : AvoidsWire c eg)
    (f₁ f₂ : Nat → Bool) (h_agree : ∀ w, w ≠ c → f₁ w = f₂ w) :
    MeasCompatible eg f₁ f₂ := by
  have hf1 : f₁ = update f₂ c (f₁ c) := by
    funext w; by_cases hw : w = c
    · subst hw; rw [update_eq]
    · rw [update_neq _ _ _ _ hw]; exact h_agree w hw
  have key := MeasCompatible_of_updateAt c eg h_avoid f₂ (f₁ c) (f₂ c)
  rw [update_self f₂ c] at key
  rw [← hf1] at key
  exact key

/-! ## §9. The PHASE-PERFECT frontier — the honest interface for measured wires that DO depend on the
    branch bit (e.g. a controlled adder's carries), which `MeasCompatible` provably cannot supply. -/

/-- `PhasePerfectPreserving dim B f₁ f₂` — the measured `EGate` `B` preserves the off-diagonal outer
    product `|f₁⟩⟨f₂|` (mapping it to `|applyNat B f₁⟩⟨applyNat B f₂|`).  This is the density fact a
    measured subgadget needs when its measured wires DIFFER across the two branches (so it is NOT
    `MeasCompatible`) but a temporary-AND measure-uncompute still returns those wires to `|0⟩` with unit
    amplitude and no relative phase on either branch.  Stated as an INTERFACE `Prop` (no axiom, no
    `sorry`): a phase-perfect density theorem must discharge it — it is exactly the residual obligation
    for gadgets like the controlled Gidney adder whose carries depend on the local control. -/
def PhasePerfectPreserving (dim : Nat) (B : EGate) (f₁ f₂ : Nat → Bool) : Prop :=
  c_eval (EGate.toCom dim B) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
    = f_to_vec dim (EGate.applyNat B f₁) * (f_to_vec dim (EGate.applyNat B f₂))ᴴ

/-- The EASY direction of the frontier: `MeasCompatible` ⟹ `PhasePerfectPreserving` (a well-typed
    measured gate whose measured wires agree on both branches preserves the outer product).  This is
    exactly `eGate_toCom_outer`, repackaged onto the interface — it shows the phase-perfect obligation
    is DISCHARGED for any subgadget we can prove `MeasCompatible` (e.g. the Babbush lookup), leaving
    ONLY the genuinely branch-dependent subgadgets (the controlled adder's carries) to a real
    phase-perfect density proof. -/
theorem phasePerfect_of_MeasCompatible (dim : Nat) (B : EGate) (h_wt : EGate.WellTypedAt dim B)
    (f₁ f₂ : Nat → Bool) (h_mc : MeasCompatible B f₁ f₂) :
    PhasePerfectPreserving dim B f₁ f₂ :=
  eGate_toCom_outer dim B h_wt f₁ f₂ h_mc

/-- **★ PHASE-PERFECT COMPOSES OVER `seq` ★** — if measured `EGate` `A` is phase-perfect on `f₁, f₂`
    and `B` is phase-perfect on the POST-`A` branches (`applyNat A f₁`, `applyNat A f₂`), then `seq A B`
    is phase-perfect on `f₁, f₂`.  The compositional glue that lets a three-part circuit
    `lookup ; adder ; lookup` be reduced piecewise (the two lookups discharged via `MeasCompatible` +
    `phasePerfect_of_MeasCompatible`, leaving only the adder's own `PhasePerfectPreserving`).  Proven by
    density composition (`c_eval_useq` then the two hypotheses), mirroring `eGate_toCom_outer`'s `seq`
    case but WITHOUT requiring either piece to be `MeasCompatible`. -/
theorem PhasePerfectPreserving_seq (dim : Nat) (A B : EGate) (f₁ f₂ : Nat → Bool)
    (hA : PhasePerfectPreserving dim A f₁ f₂)
    (hB : PhasePerfectPreserving dim B (EGate.applyNat A f₁) (EGate.applyNat A f₂)) :
    PhasePerfectPreserving dim (EGate.seq A B) f₁ f₂ := by
  unfold PhasePerfectPreserving at hA hB
  show c_eval (Com.useq (EGate.toCom dim A) (EGate.toCom dim B))
      (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
    = f_to_vec dim (EGate.applyNat B (EGate.applyNat A f₁))
      * (f_to_vec dim (EGate.applyNat B (EGate.applyNat A f₂)))ᴴ
  rw [c_eval_useq, hA, hB]

/-! ## §10. The PHASE-PERFECT route for a DATA-DEPENDENT measured wire — the off-diagonal measured-AND
    slice `measReset_outer` / `MeasCompatible` CANNOT supply.

    `measReset_outer` (and hence `MeasCompatible`) preserves `|f₁⟩⟨f₂|` only when the measured wire
    AGREES (`f₁ q = f₂ q`): the value-layer `measReset` model DECOHERES a data-dependent measured wire.
    But Gidney's REAL temporary-AND uncompute is `MeasuredANDUncompute.measANDUncompute` (X-measure the
    ancilla, then a classically-controlled `CZ` phase fixup), which is phase-COHERENT: BOTH measurement
    outcomes land on the SAME cleaned state, so the off-diagonal survives even when the measured ancilla
    carries DIFFERENT values on the two branches.  This is the correct model for the Babbush lookup's
    `ctrl ∧ address` AND-ancilla when the address differs across branches (structurally expected for the
    real QPE prefix states, since the work register the address reads is entangled with the phase
    register — though the QPE-prefix ↔ address-difference bridge is not yet formalized), and for the
    controlled adder's carries.  Here is the two-vector (off-diagonal) version of that phase-perfection. -/

/-- Two-vector scaled outer product: `(k•u)(k•v)ᴴ = (k·k̄) • (u vᴴ)`. -/
theorem smul_outer_product₂ {dim : Nat} (k : ℂ)
    (u v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    (k • u) * (k • v)ᴴ = (k * star k) • (u * vᴴ) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- **Off-diagonal channel plumbing** — if BOTH measurement branches send `ψ₁ ↦ (√2/2)ψ₁'` and
    `ψ₂ ↦ (√2/2)ψ₂'`, then the measured-AND-uncompute channel sends the OUTER product `ψ₁ψ₂ᴴ` to
    `ψ₁'ψ₂'ᴴ`.  The cross-branch analogue of `MeasuredANDUncompute.measANDUncompute_pure_step`, with NO
    requirement that `ψ₁, ψ₂` share the measured value. -/
theorem measANDUncompute_pure_step₂ {dim : Nat} (a b c : Nat)
    (ψ₁ ψ₂ ψ₁' ψ₂' : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (h0₁ : proj c dim false * (Framework.uc_eval (Framework.BaseUCom.H c : Framework.BaseUCom dim) * ψ₁)
            = (Real.sqrt 2 / 2 : ℂ) • ψ₁')
    (h1₁ : Framework.uc_eval (Framework.BaseUCom.X c : Framework.BaseUCom dim)
            * (Framework.uc_eval (Framework.BaseUCom.CZ a b : Framework.BaseUCom dim)
              * (proj c dim true * (Framework.uc_eval (Framework.BaseUCom.H c : Framework.BaseUCom dim) * ψ₁)))
            = (Real.sqrt 2 / 2 : ℂ) • ψ₁')
    (h0₂ : proj c dim false * (Framework.uc_eval (Framework.BaseUCom.H c : Framework.BaseUCom dim) * ψ₂)
            = (Real.sqrt 2 / 2 : ℂ) • ψ₂')
    (h1₂ : Framework.uc_eval (Framework.BaseUCom.X c : Framework.BaseUCom dim)
            * (Framework.uc_eval (Framework.BaseUCom.CZ a b : Framework.BaseUCom dim)
              * (proj c dim true * (Framework.uc_eval (Framework.BaseUCom.H c : Framework.BaseUCom dim) * ψ₂)))
            = (Real.sqrt 2 / 2 : ℂ) • ψ₂') :
    c_eval (measANDUncompute dim a b c) (ψ₁ * ψ₂ᴴ) = ψ₁' * ψ₂'ᴴ := by
  simp only [measANDUncompute, c_eval_useq, c_eval_meas, c_eval_embedU, c_eval_skip]
  rw [conj_outer_product₂ (Framework.uc_eval (Framework.BaseUCom.H c : Framework.BaseUCom dim)) ψ₁ ψ₂,
      conj_outer_product₂ (proj c dim true)
        (Framework.uc_eval (Framework.BaseUCom.H c : Framework.BaseUCom dim) * ψ₁)
        (Framework.uc_eval (Framework.BaseUCom.H c : Framework.BaseUCom dim) * ψ₂),
      conj_outer_product₂ (proj c dim false)
        (Framework.uc_eval (Framework.BaseUCom.H c : Framework.BaseUCom dim) * ψ₁)
        (Framework.uc_eval (Framework.BaseUCom.H c : Framework.BaseUCom dim) * ψ₂),
      conj_outer_product₂ (Framework.uc_eval (Framework.BaseUCom.CZ a b : Framework.BaseUCom dim))
        (proj c dim true * (Framework.uc_eval (Framework.BaseUCom.H c : Framework.BaseUCom dim) * ψ₁))
        (proj c dim true * (Framework.uc_eval (Framework.BaseUCom.H c : Framework.BaseUCom dim) * ψ₂)),
      conj_outer_product₂ (Framework.uc_eval (Framework.BaseUCom.X c : Framework.BaseUCom dim))
        (Framework.uc_eval (Framework.BaseUCom.CZ a b : Framework.BaseUCom dim)
          * (proj c dim true * (Framework.uc_eval (Framework.BaseUCom.H c : Framework.BaseUCom dim) * ψ₁)))
        (Framework.uc_eval (Framework.BaseUCom.CZ a b : Framework.BaseUCom dim)
          * (proj c dim true * (Framework.uc_eval (Framework.BaseUCom.H c : Framework.BaseUCom dim) * ψ₂))),
      h0₁, h0₂, h1₁, h1₂, smul_outer_product₂, sqrt2_half_mul_star, ← add_smul]
  norm_num

/-- **★ THE OFF-DIAGONAL PHASE-PERFECT MEASURED-AND SLICE ★** — Gidney's measurement-based
    AND-uncompute preserves the off-diagonal outer product `|f₁⟩⟨f₂|`, mapping it to
    `|update f₁ c 0⟩⟨update f₂ c 0|`, provided EACH branch independently satisfies its AND constraint
    `f_k c = f_k a ∧ f_k b` — with NO requirement that `f₁ c = f₂ c`.  This is EXACTLY the coherence
    `measReset_outer` / `MeasCompatible` cannot supply: the measured wire `c` may carry DIFFERENT values
    on the two branches, yet coherence survives because the classically-controlled `CZ` fixup makes BOTH
    measurement outcomes land on the same cleaned state.  The correct model for a temporary-AND uncompute
    whose ancilla is DATA-dependent — e.g. the Babbush lookup's `ctrl ∧ address` AND-ancilla on any pair
    with differing address (formally NOT `MeasCompatible`, see `MeasuredBabbushCoherence`; whether the QPE
    prefix supplies such pairs is an open bridge), or the controlled adder's
    carries.  A FIRST step toward a phase-perfect `EGate` measurement model (the `mz` constructor is
    currently modelled by the DECOHERING `measReset`, which is why the value-layer `MeasCompatible`
    route only closes same-measured-value pairs). -/
theorem measANDUncompute_outer {dim : Nat} (a b c : Nat)
    (ha : a < dim) (hb : b < dim) (hc : c < dim)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f₁ f₂ : Nat → Bool) (hf₁ : f₁ c = (f₁ a && f₁ b)) (hf₂ : f₂ c = (f₂ a && f₂ b)) :
    c_eval (measANDUncompute dim a b c) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (update f₁ c false) * (f_to_vec dim (update f₂ c false))ᴴ :=
  measANDUncompute_pure_step₂ a b c (f_to_vec dim f₁) (f_to_vec dim f₂)
    (f_to_vec dim (update f₁ c false)) (f_to_vec dim (update f₂ c false))
    (measAND_branch0_basis c hc f₁) (measAND_branch1_basis a b c ha hb hc hab hac hbc f₁ hf₁)
    (measAND_branch0_basis c hc f₂) (measAND_branch1_basis a b c ha hb hc hab hac hbc f₂ hf₂)

end FormalRV.Shor.MeasuredStageCoherence

-- ✅ two-vector unitary conjugation + a base gate preserves outer products (off-diagonal):
#verify_clean FormalRV.Shor.MeasuredStageCoherence.conj_outer_product₂
#verify_clean FormalRV.Shor.MeasuredStageCoherence.embedU_toUCom_outer
-- ✅ ★ the mz CLEAN-MEASUREMENT SLICE: measure-reset preserves |f₁⟩⟨f₂| when f₁ q = f₂ q (cross-branch
--    coherence survives iff the measured wire agrees — NOT diagonal-only):
#verify_clean FormalRV.Shor.MeasuredStageCoherence.measReset_outer
-- ✅ ★ the OFF-DIAGONAL whole-EGate lift (MeasCompatible ⟹ outer-product preservation) + the routing
--    SHELL (CNOT-in/CNOT-out wrapper reducing to the inner obligation):
#verify_clean FormalRV.Shor.MeasuredStageCoherence.eGate_toCom_outer
#verify_clean FormalRV.Shor.MeasuredStageCoherence.eGate_toCom_outer_conj
-- ✅ ★ the mzList CLEAN-MEASUREMENT SLICE: a whole measure-uncompute register (all wires agreeing on
--    both branches) preserves off-diagonal outer products:
#verify_clean FormalRV.Shor.MeasuredStageCoherence.mzList_MeasCompatible
#verify_clean FormalRV.Shor.MeasuredStageCoherence.mzList_outer
-- ✅ ★ SHIFT TRANSPORT for MeasCompatible: compatibility at the work-register offset m reduces to
--    compatibility of the un-shifted gate on the down-shifted branches (the routing wrapper):
#verify_clean FormalRV.Shor.MeasuredStageCoherence.MeasCompatible_shiftEGate
-- ✅ ★ MeasCompatible from FOOTPRINT AGREEMENT: a boundedBy-B measured gadget is MeasCompatible when
--    the two branches agree on [0,B) (the generic route via EGate.applyNat_congr_lt):
#verify_clean FormalRV.Shor.MeasuredStageCoherence.MeasCompatible_of_boundedBy
-- ✅ ★ AvoidsWire ⟹ applyNat commutes with update at c (the gate neither reads nor writes c):
#verify_clean FormalRV.Shor.MeasuredStageCoherence.applyNat_update_comm_of_AvoidsWire
-- ✅ ★ MeasCompatible from AVOIDING a branch bit: a subgadget that never touches c is MeasCompatible on
--    any two branches differing only at c — even when c is inside the subgadget's dimension (the route
--    boundedBy CANNOT take); + the agreement-except-at-c face:
#verify_clean FormalRV.Shor.MeasuredStageCoherence.MeasCompatible_of_updateAt
#verify_clean FormalRV.Shor.MeasuredStageCoherence.MeasCompatible_of_agree_except
-- ✅ the PHASE-PERFECT frontier interface + the easy direction (MeasCompatible ⟹ PhasePerfectPreserving);
--    the residual obligation for branch-DEPENDENT measured wires (e.g. controlled-adder carries):
#verify_clean FormalRV.Shor.MeasuredStageCoherence.phasePerfect_of_MeasCompatible
-- ✅ ★ PhasePerfectPreserving COMPOSES over seq (density composition; neither piece need be
--    MeasCompatible) — the glue to peel lookups off a lookup;adder;lookup step:
#verify_clean FormalRV.Shor.MeasuredStageCoherence.PhasePerfectPreserving_seq
-- ✅ ★ THE OFF-DIAGONAL PHASE-PERFECT MEASURED-AND SLICE: measANDUncompute preserves |f₁⟩⟨f₂| even when
--    the measured AND-ancilla carries DIFFERENT values on the two branches (f₁ c ≠ f₂ c) — the coherence
--    measReset/MeasCompatible CANNOT supply; the correct model for a data-dependent measured wire:
#verify_clean FormalRV.Shor.MeasuredStageCoherence.measANDUncompute_pure_step₂
#verify_clean FormalRV.Shor.MeasuredStageCoherence.measANDUncompute_outer
