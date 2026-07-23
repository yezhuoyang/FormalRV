/-
  FormalRV.Shor.MeasuredBabbushCoherence — the Babbush / unary-iteration QROM read
  (`unaryQROMPos`) is `MeasCompatible` on any two branches that differ ONLY at a wire the lookup
  never touches.
  ════════════════════════════════════════════════════════════════════════════════════════════

  In a QPE-controlled windowed multiplier the coherence QPE creates routes into a LOCAL control
  wire, so the two off-diagonal branches differ EXACTLY at that local control.  The Babbush lookup
  `unaryQROMPos` measures (`mz`) only its AND-ancillas `cIdx d`, whose fire-time value is
  `ctrl ∧ aIdx d` — the Babbush ROOT control and the ADDRESS bit, BOTH independent of the local
  control.  So the lookup's measured wires agree across the two branches, and the lookup preserves
  the off-diagonal outer product.

  We prove this WITHOUT the (inapplicable) footprint-agreement route `MeasCompatible_of_boundedBy`
  (its premise would demand equality at the local control, where the branches intentionally differ).
  Instead we show `unaryQROMPos` AVOIDS any wire `c` outside `{ctrl, aIdx, cIdx, pos}`
  (`unaryQROMPos_AvoidsWire`, a structural induction mirroring `unaryQROMPos_frame`), then apply the
  reusable `MeasuredStageCoherence.MeasCompatible_of_updateAt` — the "measured footprint ignores an
  untouched branch bit" engine.  In the routed stage `c` is the local control, which the lookup
  avoids (`c = gcCtrl + 1 ≠ gcCtrl = ctrl`, and it is neither an address, an AND-ancilla, nor a word
  position).

  Scope caveat (kept CONSERVATIVE — ⚠ read carefully): the `MeasCompatible` results here close the
  lookup ONLY for branch pairs that AGREE on the lookup's control/address/AND-ancilla wires
  (`unaryQROMPos_MeasCompatible_of_ctrl_addr_cidx_agree` makes that agreement an explicit hypothesis;
  `unaryQROMPos_MeasCompatible` is the special case where the branches differ only at a wire the lookup
  never touches).  This holds for a LOCAL-CONTROL-only difference, but the lookup's `mz` fires on
  `ctrl ∧ ADDRESS`, and the address reads the y/WORK register.  It is FORMALLY proved that for ANY pair
  carrying different address bits the `mz` values differ and the lookup is NOT `MeasCompatible`
  (`unaryQROMPos_not_MeasCompatible_of_addr_differ`), so it then needs the OFF-DIAGONAL phase-perfect
  slice `MeasuredStageCoherence.measANDUncompute_outer`, exactly like the measured controlled adder's
  carries.  ⚠ The general QPE prefix pairs are STRUCTURALLY expected to carry different addresses (the
  work register the address reads is entangled with the phase register), but that QPE-prefix ↔
  address-difference bridge is NOT yet formalized.  So these `MeasCompatible` lemmas do NOT close the
  lookup coherence for full Shor.

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean`).
-/
import FormalRV.Shor.MeasuredBabbushRead
import FormalRV.Shor.MeasuredStageCoherence
import FormalRV.Verifier

namespace FormalRV.Shor.MeasuredBabbushCoherence

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasuredBabbushRead
open FormalRV.Shor.MeasuredStageCoherence

/-! ## §1. Per-gate commutation with `update · c ·` when `c` is disjoint from the gate's wires. -/

/-- `applyNat (CX a t)` commutes with `update · c ·` when `c ∉ {a, t}`. -/
private theorem cx_commute_update (a t c : Nat) (v : Bool) (f : Nat → Bool)
    (hca : c ≠ a) (hct : c ≠ t) :
    Gate.applyNat (Gate.CX a t) (update f c v)
      = update (Gate.applyNat (Gate.CX a t) f) c v := by
  rw [Gate.applyNat_CX, Gate.applyNat_CX,
      update_neq f c t v (Ne.symm hct), update_neq f c a v (Ne.symm hca)]
  exact update_comm f c t v (xor (f t) (f a)) hct

/-- `applyNat (CCX a b tgt)` commutes with `update · c ·` when `c ∉ {a, b, tgt}`. -/
private theorem ccx_commute_update (a b tgt c : Nat) (v : Bool) (f : Nat → Bool)
    (hca : c ≠ a) (hcb : c ≠ b) (hct : c ≠ tgt) :
    Gate.applyNat (Gate.CCX a b tgt) (update f c v)
      = update (Gate.applyNat (Gate.CCX a b tgt) f) c v := by
  rw [Gate.applyNat_CCX, Gate.applyNat_CCX,
      update_neq f c tgt v (Ne.symm hct), update_neq f c a v (Ne.symm hca),
      update_neq f c b v (Ne.symm hcb)]
  exact update_comm f c tgt v (xor (f tgt) (f a && f b)) hct

/-- A whole `cx_gates_from_indices ctrl xs` layer commutes with `update · c ·` when `c ≠ ctrl` and `c`
    is not any target in `xs` (induction over the CX chain). -/
private theorem cx_gates_commute_update (ctrl c : Nat) (v : Bool) :
    ∀ (xs : List Nat) (f : Nat → Bool), c ≠ ctrl → (∀ t ∈ xs, c ≠ t) →
      Gate.applyNat (cx_gates_from_indices ctrl xs) (update f c v)
        = update (Gate.applyNat (cx_gates_from_indices ctrl xs) f) c v := by
  intro xs
  induction xs with
  | nil => intro f _ _; rfl
  | cons t rest ih =>
      intro f hc_ctrl hc_xs
      show Gate.applyNat (Gate.CX ctrl t)
            (Gate.applyNat (cx_gates_from_indices ctrl rest) (update f c v))
        = update (Gate.applyNat (Gate.CX ctrl t)
            (Gate.applyNat (cx_gates_from_indices ctrl rest) f)) c v
      rw [ih f hc_ctrl (fun t' ht' => hc_xs t' (List.mem_cons.mpr (Or.inr ht')))]
      exact cx_commute_update ctrl t c v (Gate.applyNat (cx_gates_from_indices ctrl rest) f)
        hc_ctrl (hc_xs t (List.mem_cons.mpr (Or.inl rfl)))

/-! ## §2. `unaryQROMPos` avoids any wire outside `{ctrl-chain, aIdx, cIdx, pos}`. -/

/-- **★ THE BABBUSH LOOKUP AVOIDS A LOCAL-CONTROL WIRE ★** — `unaryQROMPos aIdx cIdx pos W T d ctrl
    base` never references a wire `c` that is not the (recursion-threaded) control, not an address
    `aIdx i` (`i < d`), not an AND-ancilla `cIdx i` (`i < d`), and not a word position `pos j`
    (`j < W`).  Structural induction mirroring `unaryQROMPos_frame`: the base level is a `ctrl`-masked
    CX layer onto `pos` positions, and each recursive level is `CCX ; rec ; CX ; rec ; CX ; mz(cIdx d)`
    whose control has descended to `cIdx d` — all of which avoid `c`. -/
theorem unaryQROMPos_AvoidsWire (aIdx cIdx pos : Nat → Nat) (W : Nat) (T : Nat → Nat) (c : Nat)
    (hpos : ∀ j, j < W → c ≠ pos j) :
    ∀ (d ctrl base : Nat), c ≠ ctrl →
      (∀ i, i < d → c ≠ aIdx i) → (∀ i, i < d → c ≠ cIdx i) →
      AvoidsWire c (unaryQROMPos aIdx cIdx pos W T d ctrl base) := by
  intro d
  induction d with
  | zero =>
      intro ctrl base hctrl _ _
      show ∀ (f : Nat → Bool) (v : Bool),
        Gate.applyNat (cx_gates_from_indices ctrl (wordCnotsAt pos W (T base))) (update f c v)
          = update (Gate.applyNat (cx_gates_from_indices ctrl (wordCnotsAt pos W (T base))) f) c v
      intro f v
      refine cx_gates_commute_update ctrl c v (wordCnotsAt pos W (T base)) f hctrl (fun t ht => ?_)
      obtain ⟨j, hj, _, htj⟩ := (mem_wordCnotsAt pos W (T base) t).mp ht
      rw [htj]; exact hpos j hj
  | succ d ih =>
      intro ctrl base hctrl haIdx hcIdx
      show AvoidsWire c (EGate.seq (EGate.seq (EGate.seq (EGate.seq (EGate.seq
          (EGate.base (Gate.CCX ctrl (aIdx d) (cIdx d)))
          (unaryQROMPos aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d)))
          (EGate.base (Gate.CX ctrl (cIdx d))))
          (unaryQROMPos aIdx cIdx pos W T d (cIdx d) base))
          (EGate.base (Gate.CX ctrl (cIdx d))))
          (EGate.mz (cIdx d)))
      refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · intro f v
        exact ccx_commute_update ctrl (aIdx d) (cIdx d) c v f hctrl
          (haIdx d (Nat.lt_succ_self d)) (hcIdx d (Nat.lt_succ_self d))
      · exact ih (cIdx d) (base + 2 ^ d) (hcIdx d (Nat.lt_succ_self d))
          (fun i hi => haIdx i (Nat.lt_succ_of_lt hi))
          (fun i hi => hcIdx i (Nat.lt_succ_of_lt hi))
      · intro f v
        exact cx_commute_update ctrl (cIdx d) c v f hctrl (hcIdx d (Nat.lt_succ_self d))
      · exact ih (cIdx d) base (hcIdx d (Nat.lt_succ_self d))
          (fun i hi => haIdx i (Nat.lt_succ_of_lt hi))
          (fun i hi => hcIdx i (Nat.lt_succ_of_lt hi))
      · intro f v
        exact cx_commute_update ctrl (cIdx d) c v f hctrl (hcIdx d (Nat.lt_succ_self d))
      · exact Ne.symm (hcIdx d (Nat.lt_succ_self d))

/-! ## §3. The headline: the Babbush lookup is `MeasCompatible` across a single-bit branch difference. -/

/-- **★ THE BABBUSH LOOKUP IS MeasCompatible ACROSS A LOCAL-CONTROL BRANCH DIFFERENCE ★** — for any
    wire `c` outside the lookup's footprint (`c ≠ ctrl`, `c ∉ aIdx[<d]`, `c ∉ cIdx[<d]`, `c ∉ pos[<W]`)
    and ANY two branches `update g c b₁`, `update g c b₂` differing only at `c`, the position-mapped
    Babbush read `unaryQROMPos` is `MeasCompatible` — its measured (`mz`) AND-ancillas carry the same
    value on both branches, so it preserves the off-diagonal outer product `|·⟩⟨·|`.  This is the
    concrete Babbush-lookup MeasCompatible target (the local control is exactly such a `c`). -/
theorem unaryQROMPos_MeasCompatible (aIdx cIdx pos : Nat → Nat) (W : Nat) (T : Nat → Nat)
    (c : Nat) (hpos : ∀ j, j < W → c ≠ pos j)
    (d ctrl base : Nat) (hctrl : c ≠ ctrl)
    (haIdx : ∀ i, i < d → c ≠ aIdx i) (hcIdx : ∀ i, i < d → c ≠ cIdx i)
    (g : Nat → Bool) (b₁ b₂ : Bool) :
    MeasCompatible (unaryQROMPos aIdx cIdx pos W T d ctrl base) (update g c b₁) (update g c b₂) :=
  MeasCompatible_of_updateAt c (unaryQROMPos aIdx cIdx pos W T d ctrl base)
    (unaryQROMPos_AvoidsWire aIdx cIdx pos W T c hpos d ctrl base hctrl haIdx hcIdx) g b₁ b₂

/-- The agreement-except-at-`c` face of `unaryQROMPos_MeasCompatible`: if the two branches agree
    everywhere except (possibly) at a wire `c` the lookup avoids, the lookup is `MeasCompatible`. -/
theorem unaryQROMPos_MeasCompatible_of_agree (aIdx cIdx pos : Nat → Nat) (W : Nat) (T : Nat → Nat)
    (c : Nat) (hpos : ∀ j, j < W → c ≠ pos j)
    (d ctrl base : Nat) (hctrl : c ≠ ctrl)
    (haIdx : ∀ i, i < d → c ≠ aIdx i) (hcIdx : ∀ i, i < d → c ≠ cIdx i)
    (f₁ f₂ : Nat → Bool) (h_agree : ∀ w, w ≠ c → f₁ w = f₂ w) :
    MeasCompatible (unaryQROMPos aIdx cIdx pos W T d ctrl base) f₁ f₂ :=
  MeasCompatible_of_agree_except c (unaryQROMPos aIdx cIdx pos W T d ctrl base)
    (unaryQROMPos_AvoidsWire aIdx cIdx pos W T c hpos d ctrl base hctrl haIdx hcIdx) f₁ f₂ h_agree

/-- **★ THE BABBUSH LOOKUP IS MeasCompatible FROM CTRL/ADDRESS/ANCILLA AGREEMENT ★** — a
    footprint-free face: two branches `f₁ f₂` that agree on the root control `ctrl`, on every address
    `aIdx i` (`i < d`), and on every AND-ancilla `cIdx i` (`i < d`) — with the usual disjointness of
    the address/ancilla/control wires from the AND-ancillas and word positions — make the
    position-mapped Babbush read `unaryQROMPos` `MeasCompatible`.  Each measured (`mz`) ancilla
    `cIdx d` fires with value `ctrl ∧ aIdx d`, and the recursion clears deeper ancillas to `false`,
    so every measured wire carries the same value on both branches. -/
theorem unaryQROMPos_MeasCompatible_of_ctrl_addr_cidx_agree
    (aIdx cIdx pos : Nat → Nat) (W : Nat) (T : Nat → Nat)
    (hc_inj : ∀ i i', cIdx i = cIdx i' → i = i') :
    ∀ (d ctrl base : Nat) (f₁ f₂ : Nat → Bool),
      (∀ i i', i < d → aIdx i ≠ cIdx i') →
      (∀ i j, i < d → j < W → cIdx i ≠ pos j) →
      (∀ i j, i < d → j < W → aIdx i ≠ pos j) →
      (∀ i, i < d → ctrl ≠ cIdx i) →
      (∀ j, j < W → ctrl ≠ pos j) →
      f₁ ctrl = f₂ ctrl →
      (∀ i, i < d → f₁ (aIdx i) = f₂ (aIdx i)) →
      (∀ i, i < d → f₁ (cIdx i) = f₂ (cIdx i)) →
      MeasCompatible (unaryQROMPos aIdx cIdx pos W T d ctrl base) f₁ f₂ := by
  intro d
  induction d with
  | zero =>
      intro ctrl base f₁ f₂ _ _ _ _ _ _ _ _
      exact True.intro
  | succ d ih =>
      intro ctrl base f₁ f₂ h_aIdx_cIdx h_cIdx_pos h_aIdx_pos h_ctrl_cIdx h_ctrl_pos
            h_ag_ctrl h_ag_aIdx h_ag_cIdx
      show MeasCompatible (EGate.seq (EGate.seq (EGate.seq (EGate.seq (EGate.seq
          (EGate.base (Gate.CCX ctrl (aIdx d) (cIdx d)))
          (unaryQROMPos aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d)))
          (EGate.base (Gate.CX ctrl (cIdx d))))
          (unaryQROMPos aIdx cIdx pos W T d (cIdx d) base))
          (EGate.base (Gate.CX ctrl (cIdx d))))
          (EGate.mz (cIdx d))) f₁ f₂
      -- abbreviations for the two lookup subgadgets
      set s2 := unaryQROMPos aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d) with hs2
      set s4 := unaryQROMPos aIdx cIdx pos W T d (cIdx d) base with hs4
      -- basic disjointness facts reused throughout
      have hctrl_cd : ctrl ≠ cIdx d := h_ctrl_cIdx d (Nat.lt_succ_self d)
      -- cIdx d ≠ cIdx i for i < d (injectivity)
      have hcd_ci : ∀ i, i < d → cIdx d ≠ cIdx i := by
        intro i hi hcontra
        exact absurd (hc_inj d i hcontra) (by omega)
      -- cIdx d ≠ pos j for j < W
      have hcd_pos : ∀ j, j < W → cIdx d ≠ pos j := fun j hj => h_cIdx_pos d j (Nat.lt_succ_self d) hj
      -- =============== A1 = applyNat (CCX ctrl (aIdx d) (cIdx d)) f ===============
      -- A1 f = update f (cIdx d) (xor (f (cIdx d)) (f ctrl && f (aIdx d)))
      have a1_ctrl : Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₁ ctrl
                   = Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₂ ctrl := by
        rw [Gate.applyNat_CCX, Gate.applyNat_CCX,
            update_neq f₁ (cIdx d) ctrl _ hctrl_cd, update_neq f₂ (cIdx d) ctrl _ hctrl_cd]
        exact h_ag_ctrl
      have a1_cd : Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₁ (cIdx d)
                 = Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₂ (cIdx d) := by
        rw [Gate.applyNat_CCX, Gate.applyNat_CCX, update_eq, update_eq,
            h_ag_cIdx d (Nat.lt_succ_self d), h_ag_ctrl, h_ag_aIdx d (Nat.lt_succ_self d)]
      have a1_ai : ∀ i, i < d → Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₁ (aIdx i)
                             = Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₂ (aIdx i) := by
        intro i hi
        rw [Gate.applyNat_CCX, Gate.applyNat_CCX, update_apply, update_apply]
        by_cases hik : aIdx i = cIdx d
        · simp only [hik, if_pos]
          rw [h_ag_cIdx d (Nat.lt_succ_self d), h_ag_ctrl, h_ag_aIdx d (Nat.lt_succ_self d)]
        · simp only [hik, if_false]
          exact h_ag_aIdx i (Nat.lt_succ_of_lt hi)
      have a1_ci : ∀ i, i < d → Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₁ (cIdx i)
                             = Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₂ (cIdx i) := by
        intro i hi
        rw [Gate.applyNat_CCX, Gate.applyNat_CCX, update_apply, update_apply]
        by_cases hik : cIdx i = cIdx d
        · simp only [hik, if_pos]
          rw [h_ag_cIdx d (Nat.lt_succ_self d), h_ag_ctrl, h_ag_aIdx d (Nat.lt_succ_self d)]
        · simp only [hik, if_false]
          exact h_ag_cIdx i (Nat.lt_succ_of_lt hi)
      -- weakened disjointness hypotheses at depth d (for both recursive calls, ctrl := cIdx d)
      have h_aIdx_cIdx' : ∀ i i', i < d → aIdx i ≠ cIdx i' :=
        fun i i' hi => h_aIdx_cIdx i i' (Nat.lt_succ_of_lt hi)
      have h_cIdx_pos' : ∀ i j, i < d → j < W → cIdx i ≠ pos j :=
        fun i j hi hj => h_cIdx_pos i j (Nat.lt_succ_of_lt hi) hj
      have h_aIdx_pos' : ∀ i j, i < d → j < W → aIdx i ≠ pos j :=
        fun i j hi hj => h_aIdx_pos i j (Nat.lt_succ_of_lt hi) hj
      refine ⟨⟨⟨⟨⟨?g1, ?g2⟩, ?g3⟩, ?g4⟩, ?g5⟩, ?g6⟩
      · -- g1: MeasCompatible (base (CCX ...)) f₁ f₂ = True
        exact True.intro
      · -- g2: MeasCompatible s2 (A1 f₁) (A1 f₂)
        exact ih (cIdx d) (base + 2 ^ d)
          (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₁)
          (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₂)
          h_aIdx_cIdx' h_cIdx_pos' h_aIdx_pos' hcd_ci hcd_pos a1_cd a1_ai a1_ci
      · -- g3: MeasCompatible (base (CX ...)) _ _ = True
        exact True.intro
      · -- g4: MeasCompatible s4 (A3 f₁) (A3 f₂)
        -- A2 fk = applyNat s2 (A1 fk); A3 fk = applyNat (CX ctrl (cIdx d)) (A2 fk)
        -- Establish A2 agreements via the black-box frame / anc_cleared lemmas.
        have a2_ctrl : EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₁) ctrl
                     = EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₂) ctrl := by
          rw [hs2,
              unaryQROMPos_frame aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d) _ ctrl
                h_ctrl_pos (fun i hi => h_ctrl_cIdx i (Nat.lt_succ_of_lt hi)),
              unaryQROMPos_frame aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d) _ ctrl
                h_ctrl_pos (fun i hi => h_ctrl_cIdx i (Nat.lt_succ_of_lt hi))]
          exact a1_ctrl
        have a2_cd : EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₁) (cIdx d)
                   = EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₂) (cIdx d) := by
          rw [hs2,
              unaryQROMPos_frame aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d) _ (cIdx d)
                hcd_pos hcd_ci,
              unaryQROMPos_frame aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d) _ (cIdx d)
                hcd_pos hcd_ci]
          exact a1_cd
        have a2_ai : ∀ i, i < d →
            EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₁) (aIdx i)
              = EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₂) (aIdx i) := by
          intro i hi
          rw [hs2,
              unaryQROMPos_frame aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d) _ (aIdx i)
                (fun j hj => h_aIdx_pos i j (Nat.lt_succ_of_lt hi) hj)
                (fun i' hi' => h_aIdx_cIdx i i' (Nat.lt_succ_of_lt hi)),
              unaryQROMPos_frame aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d) _ (aIdx i)
                (fun j hj => h_aIdx_pos i j (Nat.lt_succ_of_lt hi) hj)
                (fun i' hi' => h_aIdx_cIdx i i' (Nat.lt_succ_of_lt hi))]
          exact a1_ai i hi
        have a2_ci : ∀ i, i < d →
            EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₁) (cIdx i)
              = EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₂) (cIdx i) := by
          intro i hi
          rw [hs2,
              unaryQROMPos_anc_cleared aIdx cIdx pos W T hc_inj d (cIdx d) (base + 2 ^ d) _ i hi,
              unaryQROMPos_anc_cleared aIdx cIdx pos W T hc_inj d (cIdx d) (base + 2 ^ d) _ i hi]
        -- A3 = applyNat (CX ctrl (cIdx d)) (A2 f); build a3_* from a2_*
        -- A3 f = update (A2 f) (cIdx d) (xor ((A2 f)(cIdx d)) ((A2 f) ctrl))
        have a3_cd : Gate.applyNat (Gate.CX ctrl (cIdx d))
                        (EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₁)) (cIdx d)
                   = Gate.applyNat (Gate.CX ctrl (cIdx d))
                        (EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₂)) (cIdx d) := by
          rw [Gate.applyNat_CX, Gate.applyNat_CX, update_eq, update_eq, a2_cd, a2_ctrl]
        have a3_ai : ∀ i, i < d →
            Gate.applyNat (Gate.CX ctrl (cIdx d))
                (EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₁)) (aIdx i)
              = Gate.applyNat (Gate.CX ctrl (cIdx d))
                (EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₂)) (aIdx i) := by
          intro i hi
          rw [Gate.applyNat_CX, Gate.applyNat_CX, update_apply, update_apply]
          by_cases hik : aIdx i = cIdx d
          · simp only [hik, if_pos]
            rw [a2_cd, a2_ctrl]
          · simp only [hik, if_false]
            exact a2_ai i hi
        have a3_ci : ∀ i, i < d →
            Gate.applyNat (Gate.CX ctrl (cIdx d))
                (EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₁)) (cIdx i)
              = Gate.applyNat (Gate.CX ctrl (cIdx d))
                (EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₂)) (cIdx i) := by
          intro i hi
          rw [Gate.applyNat_CX, Gate.applyNat_CX, update_apply, update_apply]
          by_cases hik : cIdx i = cIdx d
          · simp only [hik, if_pos]
            rw [a2_cd, a2_ctrl]
          · simp only [hik, if_false]
            exact a2_ci i hi
        exact ih (cIdx d) base
          (Gate.applyNat (Gate.CX ctrl (cIdx d))
            (EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₁)))
          (Gate.applyNat (Gate.CX ctrl (cIdx d))
            (EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₂)))
          h_aIdx_cIdx' h_cIdx_pos' h_aIdx_pos' hcd_ci hcd_pos a3_cd a3_ai a3_ci
      · -- g5: MeasCompatible (base (CX ...)) _ _ = True
        exact True.intro
      · -- g6: MeasCompatible (mz (cIdx d)) (A5 f₁) (A5 f₂) = (A5 f₁)(cIdx d) = (A5 f₂)(cIdx d)
        -- Reconstruct the A2/A3 agreements needed for A4/A5 at cIdx d and ctrl.
        have a2_ctrl : EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₁) ctrl
                     = EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₂) ctrl := by
          rw [hs2,
              unaryQROMPos_frame aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d) _ ctrl
                h_ctrl_pos (fun i hi => h_ctrl_cIdx i (Nat.lt_succ_of_lt hi)),
              unaryQROMPos_frame aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d) _ ctrl
                h_ctrl_pos (fun i hi => h_ctrl_cIdx i (Nat.lt_succ_of_lt hi))]
          exact a1_ctrl
        have a2_cd : EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₁) (cIdx d)
                   = EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₂) (cIdx d) := by
          rw [hs2,
              unaryQROMPos_frame aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d) _ (cIdx d)
                hcd_pos hcd_ci,
              unaryQROMPos_frame aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d) _ (cIdx d)
                hcd_pos hcd_ci]
          exact a1_cd
        -- A3 = applyNat (CX ctrl (cIdx d)) (A2 f)
        have a3_ctrl : Gate.applyNat (Gate.CX ctrl (cIdx d))
                          (EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₁)) ctrl
                     = Gate.applyNat (Gate.CX ctrl (cIdx d))
                          (EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₂)) ctrl := by
          rw [Gate.applyNat_CX, Gate.applyNat_CX,
              update_neq _ (cIdx d) ctrl _ hctrl_cd, update_neq _ (cIdx d) ctrl _ hctrl_cd]
          exact a2_ctrl
        have a3_cd : Gate.applyNat (Gate.CX ctrl (cIdx d))
                        (EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₁)) (cIdx d)
                   = Gate.applyNat (Gate.CX ctrl (cIdx d))
                        (EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₂)) (cIdx d) := by
          rw [Gate.applyNat_CX, Gate.applyNat_CX, update_eq, update_eq, a2_cd, a2_ctrl]
        -- A4 = applyNat s4 (A3 f); need a4_ctrl and a4_cd
        have a4_ctrl : EGate.applyNat s4
                          (Gate.applyNat (Gate.CX ctrl (cIdx d))
                            (EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₁))) ctrl
                     = EGate.applyNat s4
                          (Gate.applyNat (Gate.CX ctrl (cIdx d))
                            (EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₂))) ctrl := by
          rw [hs4,
              unaryQROMPos_frame aIdx cIdx pos W T d (cIdx d) base _ ctrl
                h_ctrl_pos (fun i hi => h_ctrl_cIdx i (Nat.lt_succ_of_lt hi)),
              unaryQROMPos_frame aIdx cIdx pos W T d (cIdx d) base _ ctrl
                h_ctrl_pos (fun i hi => h_ctrl_cIdx i (Nat.lt_succ_of_lt hi))]
          exact a3_ctrl
        have a4_cd : EGate.applyNat s4
                        (Gate.applyNat (Gate.CX ctrl (cIdx d))
                          (EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₁))) (cIdx d)
                   = EGate.applyNat s4
                        (Gate.applyNat (Gate.CX ctrl (cIdx d))
                          (EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₂))) (cIdx d) := by
          rw [hs4,
              unaryQROMPos_frame aIdx cIdx pos W T d (cIdx d) base _ (cIdx d) hcd_pos hcd_ci,
              unaryQROMPos_frame aIdx cIdx pos W T d (cIdx d) base _ (cIdx d) hcd_pos hcd_ci]
          exact a3_cd
        -- A5 = applyNat (CX ctrl (cIdx d)) (A4 f); goal is (A5 f₁)(cIdx d) = (A5 f₂)(cIdx d)
        -- outer CX at cIdx d reads xor of (A4 f)(cIdx d) and (A4 f) ctrl
        have cx_read : ∀ g : Nat → Bool,
            Gate.applyNat (Gate.CX ctrl (cIdx d)) g (cIdx d) = xor (g (cIdx d)) (g ctrl) := by
          intro g; rw [Gate.applyNat_CX, update_eq]
        show Gate.applyNat (Gate.CX ctrl (cIdx d))
                (EGate.applyNat s4
                  (Gate.applyNat (Gate.CX ctrl (cIdx d))
                    (EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₁)))) (cIdx d)
           = Gate.applyNat (Gate.CX ctrl (cIdx d))
                (EGate.applyNat s4
                  (Gate.applyNat (Gate.CX ctrl (cIdx d))
                    (EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f₂)))) (cIdx d)
        rw [cx_read, cx_read, a4_cd, a4_ctrl]

/-! ## §4. The REFUTATION: the Babbush lookup is NOT `MeasCompatible` when the address bit differs. -/

/-- **The top `mz` fire value (single branch).**  The 5-op prefix of `unaryQROMPos … (d+1) ctrl base`
    (everything BEFORE its final `mz (cIdx d)`) evaluates, at the measured AND-ancilla `cIdx d`, to
    `xor (f (cIdx d)) (f ctrl && f (aIdx d))`.  The two inner `CX ctrl (cIdx d)` cancel and the two
    recursive subgadgets `s2`, `s4` (with control descended to `cIdx d`) frame away `cIdx d` and
    `ctrl`, leaving only the top `CCX ctrl (aIdx d) (cIdx d)`'s effect — the AND of the Babbush ROOT
    control and the ADDRESS bit.  So the measured value is address-dependent. -/
theorem unaryQROMPos_top_mz_fireval
    (aIdx cIdx pos : Nat → Nat) (W : Nat) (T : Nat → Nat)
    (hc_inj : ∀ i i', cIdx i = cIdx i' → i = i')
    (d ctrl base : Nat) (f : Nat → Bool)
    (h_ctrl_cIdx : ∀ i, i < d → ctrl ≠ cIdx i) (hctrl_cd : ctrl ≠ cIdx d)
    (h_ctrl_pos : ∀ j, j < W → ctrl ≠ pos j)
    (h_cIdx_pos : ∀ j, j < W → cIdx d ≠ pos j) :
    EGate.applyNat
        (EGate.seq (EGate.seq (EGate.seq (EGate.seq
          (EGate.base (Gate.CCX ctrl (aIdx d) (cIdx d)))
          (unaryQROMPos aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d)))
          (EGate.base (Gate.CX ctrl (cIdx d))))
          (unaryQROMPos aIdx cIdx pos W T d (cIdx d) base))
          (EGate.base (Gate.CX ctrl (cIdx d))))
        f (cIdx d)
      = xor (f (cIdx d)) (f ctrl && f (aIdx d)) := by
  set s2 := unaryQROMPos aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d) with hs2
  set s4 := unaryQROMPos aIdx cIdx pos W T d (cIdx d) base with hs4
  -- `cIdx d ≠ cIdx i` for `i < d` (injectivity)
  have hcd_ci : ∀ i, i < d → cIdx d ≠ cIdx i :=
    fun i hi hcontra => absurd (hc_inj d i hcontra) (by omega)
  have hcd_pos : ∀ j, j < W → cIdx d ≠ pos j := h_cIdx_pos
  -- A1 = applyNat (CCX ctrl (aIdx d) (cIdx d)) f
  have a1_cd : Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f (cIdx d)
             = xor (f (cIdx d)) (f ctrl && f (aIdx d)) := by
    rw [Gate.applyNat_CCX, update_eq]
  have a1_ctrl : Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f ctrl = f ctrl := by
    rw [Gate.applyNat_CCX, update_neq f (cIdx d) ctrl _ hctrl_cd]
  -- After s2 (control descended to cIdx d): frame away cIdx d and ctrl.
  have a2_cd : EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f) (cIdx d)
             = xor (f (cIdx d)) (f ctrl && f (aIdx d)) := by
    rw [hs2, unaryQROMPos_frame aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d) _ (cIdx d) hcd_pos hcd_ci,
        a1_cd]
  have a2_ctrl : EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f) ctrl = f ctrl := by
    rw [hs2, unaryQROMPos_frame aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d) _ ctrl h_ctrl_pos
          (fun i hi => h_ctrl_cIdx i hi),
        a1_ctrl]
  -- A3 = applyNat (CX ctrl (cIdx d)) (A2 f)
  have a3_cd : Gate.applyNat (Gate.CX ctrl (cIdx d))
                  (EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f)) (cIdx d)
             = xor (xor (f (cIdx d)) (f ctrl && f (aIdx d))) (f ctrl) := by
    rw [Gate.applyNat_CX, update_eq, a2_cd, a2_ctrl]
  have a3_ctrl : Gate.applyNat (Gate.CX ctrl (cIdx d))
                  (EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f)) ctrl = f ctrl := by
    rw [Gate.applyNat_CX, update_neq _ (cIdx d) ctrl _ hctrl_cd, a2_ctrl]
  -- After s4: frame away cIdx d and ctrl again.
  have a4_cd : EGate.applyNat s4
                  (Gate.applyNat (Gate.CX ctrl (cIdx d))
                    (EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f))) (cIdx d)
             = xor (xor (f (cIdx d)) (f ctrl && f (aIdx d))) (f ctrl) := by
    rw [hs4, unaryQROMPos_frame aIdx cIdx pos W T d (cIdx d) base _ (cIdx d) hcd_pos hcd_ci, a3_cd]
  have a4_ctrl : EGate.applyNat s4
                  (Gate.applyNat (Gate.CX ctrl (cIdx d))
                    (EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f))) ctrl = f ctrl := by
    rw [hs4, unaryQROMPos_frame aIdx cIdx pos W T d (cIdx d) base _ ctrl h_ctrl_pos
          (fun i hi => h_ctrl_cIdx i hi),
        a3_ctrl]
  -- A5 = applyNat (CX ctrl (cIdx d)) (A4 f); the two CX cancel.
  show Gate.applyNat (Gate.CX ctrl (cIdx d))
          (EGate.applyNat s4
            (Gate.applyNat (Gate.CX ctrl (cIdx d))
              (EGate.applyNat s2 (Gate.applyNat (Gate.CCX ctrl (aIdx d) (cIdx d)) f)))) (cIdx d)
        = xor (f (cIdx d)) (f ctrl && f (aIdx d))
  rw [Gate.applyNat_CX, update_eq, a4_cd, a4_ctrl]
  -- xor (xor X (f ctrl)) (f ctrl) = X
  cases f ctrl <;> cases f (cIdx d) <;> cases f (aIdx d) <;> rfl

/-- **★ THE BABBUSH LOOKUP IS NOT MeasCompatible WHEN THE ADDRESS BIT DIFFERS ★** — the formal
    REFUTATION.  For two branches `f₁ f₂` that BOTH fire the Babbush root control (`f· ctrl = true`)
    and start with the top AND-ancilla clean (`f· (cIdx d) = false`) but carry DIFFERENT ADDRESS bits
    (`f₁ (aIdx d) ≠ f₂ (aIdx d)`), the position-mapped Babbush read `unaryQROMPos … (d+1) ctrl base`
    is NOT `MeasCompatible`.  The top measured (`mz`) ancilla `cIdx d` fires with value
    `ctrl ∧ aIdx d` (`unaryQROMPos_top_mz_fireval`), which under the hypotheses reduces to the address
    bit itself (`false ⊕ (true ∧ aIdx d) = aIdx d`), so the two measured values DIFFER.  This is the
    artifact that the lookup-agreement hypotheses genuinely FAIL for QPE-prefix pairs whose entangled
    work/address registers carry distinct addresses — the lookup then needs the off-diagonal
    phase-perfect slice, not `MeasCompatible`. -/
theorem unaryQROMPos_not_MeasCompatible_of_addr_differ
    (aIdx cIdx pos : Nat → Nat) (W : Nat) (T : Nat → Nat)
    (hc_inj : ∀ i i', cIdx i = cIdx i' → i = i')
    (d ctrl base : Nat) (f₁ f₂ : Nat → Bool)
    (h_ctrl_cIdx : ∀ i, i < d → ctrl ≠ cIdx i) (hctrl_cd : ctrl ≠ cIdx d)
    (h_ctrl_pos : ∀ j, j < W → ctrl ≠ pos j)
    (h_cIdx_pos : ∀ j, j < W → cIdx d ≠ pos j)
    (hc1 : f₁ ctrl = true) (hc2 : f₂ ctrl = true)
    (hz1 : f₁ (cIdx d) = false) (hz2 : f₂ (cIdx d) = false)
    (haddr : f₁ (aIdx d) ≠ f₂ (aIdx d)) :
    ¬ MeasCompatible (unaryQROMPos aIdx cIdx pos W T (d + 1) ctrl base) f₁ f₂ := by
  intro hmc
  -- The lookup at (d+1) is `seq (5-op prefix) (mz (cIdx d))`; the `mz` conjunct is the fire values.
  have hmz : EGate.applyNat
        (EGate.seq (EGate.seq (EGate.seq (EGate.seq
          (EGate.base (Gate.CCX ctrl (aIdx d) (cIdx d)))
          (unaryQROMPos aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d)))
          (EGate.base (Gate.CX ctrl (cIdx d))))
          (unaryQROMPos aIdx cIdx pos W T d (cIdx d) base))
          (EGate.base (Gate.CX ctrl (cIdx d))))
        f₁ (cIdx d)
      = EGate.applyNat
        (EGate.seq (EGate.seq (EGate.seq (EGate.seq
          (EGate.base (Gate.CCX ctrl (aIdx d) (cIdx d)))
          (unaryQROMPos aIdx cIdx pos W T d (cIdx d) (base + 2 ^ d)))
          (EGate.base (Gate.CX ctrl (cIdx d))))
          (unaryQROMPos aIdx cIdx pos W T d (cIdx d) base))
          (EGate.base (Gate.CX ctrl (cIdx d))))
        f₂ (cIdx d) := hmc.2
  -- Rewrite both measured values via the fire-value theorem.
  rw [unaryQROMPos_top_mz_fireval aIdx cIdx pos W T hc_inj d ctrl base f₁
        h_ctrl_cIdx hctrl_cd h_ctrl_pos h_cIdx_pos,
      unaryQROMPos_top_mz_fireval aIdx cIdx pos W T hc_inj d ctrl base f₂
        h_ctrl_cIdx hctrl_cd h_ctrl_pos h_cIdx_pos,
      hz1, hz2, hc1, hc2] at hmz
  -- hmz : xor false (true && f₁ (aIdx d)) = xor false (true && f₂ (aIdx d))
  simp only [Bool.false_xor, Bool.true_and] at hmz
  exact haddr hmz

end FormalRV.Shor.MeasuredBabbushCoherence

-- ✅ ★ the Babbush lookup AVOIDS any wire outside {ctrl-chain, aIdx, cIdx, pos} (structural induction):
#verify_clean FormalRV.Shor.MeasuredBabbushCoherence.unaryQROMPos_AvoidsWire
-- ✅ ★ THE BABBUSH LOOKUP IS MeasCompatible across a single-bit (local-control) branch difference —
--    its measured AND-ancillas ignore the branch bit, so it preserves off-diagonal coherence:
#verify_clean FormalRV.Shor.MeasuredBabbushCoherence.unaryQROMPos_MeasCompatible
-- ✅ the agreement-except-at-c face of the Babbush-lookup MeasCompatible result:
#verify_clean FormalRV.Shor.MeasuredBabbushCoherence.unaryQROMPos_MeasCompatible_of_agree
-- ✅ ★ the Babbush lookup is MeasCompatible from ctrl/address/AND-ancilla agreement (measured
--    ancillas fire with ctrl∧aIdx, deeper ancillas cleared to false — all branch-independent):
#verify_clean FormalRV.Shor.MeasuredBabbushCoherence.unaryQROMPos_MeasCompatible_of_ctrl_addr_cidx_agree
-- ✅ the top `mz` FIRE VALUE (single branch): the 5-op prefix at cIdx d = xor (f (cIdx d)) (f ctrl ∧ f (aIdx d)):
#verify_clean FormalRV.Shor.MeasuredBabbushCoherence.unaryQROMPos_top_mz_fireval
-- ✅ ★ THE REFUTATION: the Babbush lookup is NOT MeasCompatible when the two branches carry DIFFERENT
--    address bits — the measured value is address-dependent, so lookup-agreement fails for QPE prefixes:
#verify_clean FormalRV.Shor.MeasuredBabbushCoherence.unaryQROMPos_not_MeasCompatible_of_addr_differ
