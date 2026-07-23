/-
  FormalRV.Shor.GidneyRoutedStagePhys — the PHYSICAL routed QPE-controlled stage: the density-matrix
  (`c_eval`) realization of the routed measured stage `routedStageAt` at the physical width
  `m + ((n+1) + cGcPhysAnc w (n+1))`.
  ════════════════════════════════════════════════════════════════════════════════════════════

  `GidneyRoutedStage` built the routed stage as a syntactic measured `EGate`
  (`CX(j, m+cGcLocalCtrl) ; shift m (cGcMulEncodeGateControlledLocal) ; CX(j, m+cGcLocalCtrl)`) with
  BASIS-level value laws.  This module realizes it PHYSICALLY:

      `routedStageAtPhys m j = embedU CX ; shiftCom m (cGcMulEncodeGateControlledLocalPhys) ; embedU CX`

  as a `BaseCom (m + ((n+1) + cGcPhysAnc w (n+1)))`, and proves the outer-product transport
  `routedStageAtPhys_outer_on_encoded_work` whose RHS is EXACTLY
  `EGate.applyNat (routedStageAt m j w (n+1) a ainv N numWin)` on each branch.  NO cross-branch
  agreement is required: `F₁ j` and `F₂ j` (the QPE phase bit) may DIFFER, and `x₁ ≠ x₂` is allowed —
  the QPE cross-branch coherence is the point.  Measured semantics are NEVER taken via `EGate.toCom`
  (no decohering `mz`): the physical circuit is the genuine `Com`-level fill-in
  `cGcMulEncodeGateControlledLocalPhys`, transported to offset `m` by `ShiftBaseCom.shiftCom` and its
  kron transport theorem `c_eval_shiftCom_outer`.

  DIMENSION BUDGET: `cGcPhysAnc w bits = cGcAnc w bits + cGcPhysScratch bits` adds the comparator
  scratch band `cGcPhysScratch bits = 2*(bits+2)+2` that the physical encoded theorem needs at
  `S := bits + cGcAnc w bits` — a Gidney PHYSICAL fill-in width (extra comparator scratch vs the
  legacy `cainxuGidneyRoutedDim`), NOT QianXu paper-resource-faithful.  COUNT CAVEAT (stands, as in
  `GidneyControlledEncodePhys`): the physical circuit contains `flagComparePhaseU` Toffoli content the
  counted `EGate` does NOT include — `EGate.toffoli` is NOT the physical count until a count bridge is
  proved.

  The Audit wrapper comes NEXT (only after the Shor-level theorem is clean); the legacy
  `cainxuGidneyRoutedStageAt` (built on `EGate.toCom`, whose `mz` decoheres) remains untouched/legacy.

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean`).
-/
import FormalRV.Shor.ShiftBaseCom
import FormalRV.Shor.GidneyControlledEncodePhys
import FormalRV.Shor.GidneyRoutedStage
import FormalRV.Verifier

namespace FormalRV.Shor.GidneyRoutedStagePhys

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.Framework.BaseCom
open FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.EGateToUnitaryBridge
open FormalRV.Shor.EGateShift
open FormalRV.Shor.GidneyCheapModMul
open FormalRV.Shor.GidneyControlledStep
open FormalRV.Shor.GidneyControlledInPlace
open FormalRV.Shor.GidneyControlledEncode
open FormalRV.Shor.GidneyControlledEncodePhys
open FormalRV.Shor.MeasuredStageCoherence
open FormalRV.Shor.ShiftBaseCom
open FormalRV.Shor.GidneyRoutedStage
open FormalRV.Arithmetic.MeasuredAdder
open Matrix

/-! ## §1. Dimension budget — a Gidney PHYSICAL fill-in width (NOT QianXu paper-resource-faithful):
    the controlled ancilla band `cGcAnc` plus the comparator scratch band the physical encoded
    theorem needs at `S := bits + cGcAnc w bits`. -/

/-- The comparator scratch band of the physical encoded multiplier: `2*(bits+2)+2`
    (at `bits = n+1` this is EXACTLY the `2*(n+3)+2` band of
    `cGcMulEncodeGateControlledLocalPhys_outer_on_encoded_cval`'s `hSdim`). -/
def cGcPhysScratch (bits : Nat) : Nat := 2 * (bits + 2) + 2

/-- The PHYSICAL controlled ancilla width: the syntactic controlled band `cGcAnc` plus the
    comparator scratch band `cGcPhysScratch`. -/
def cGcPhysAnc (w bits : Nat) : Nat := cGcAnc w bits + cGcPhysScratch bits

/-! ## §2. The shifted physical encoded multiplier — the base-0 physical circuit
    `cGcMulEncodeGateControlledLocalPhys` (at `dim' := (n+1) + cGcPhysAnc w (n+1)`, scratch base
    `S := (n+1) + cGcAnc w (n+1)`) transported to offset `m` by `shiftCom` — NO re-instantiation. -/

/-- The `+m`-shifted physical encoded controlled multiplier. -/
noncomputable def shiftedEncodeMulPhys (m w n a ainv N numWin : Nat) :
    BaseCom (m + ((n + 1) + cGcPhysAnc w (n + 1))) :=
  shiftCom m (cGcMulEncodeGateControlledLocalPhys ((n + 1) + cGcPhysAnc w (n + 1))
    w n a ainv N numWin ((n + 1) + cGcAnc w (n + 1)))

/-- **★ THE SHIFTED PHYSICAL ENCODED MULTIPLIER ★** — on branches whose WHOLE high slice `[m,∞)`
    carries the controlled encoded states `cGcEncodedState xₖ cvalₖ`, the shifted physical circuit
    transports `|F₁⟩⟨F₂|` to the outer product of the EXACT shifted syntactic multiplier
    `shiftEGate m (cGcMulEncodeGateControlledLocal …)` applied to each branch.  The low `m` wires
    (the QPE register) ride along untouched — including across DIFFERENT branch values. -/
theorem shiftedEncodeMulPhys_outer_on_encoded_cval (m w n a ainv N numWin : Nat)
    (x₁ cval₁ x₂ cval₂ : Nat) (F₁ F₂ : Nat → Bool)
    (hw : 0 < w) (hbw : numWin * w = n + 1) (hN : 0 < N) (hNW : N ≤ 2 ^ (n + 1))
    (hx₁ : x₁ < N) (hx₂ : x₂ < N)
    (hcv₁ : cval₁ = 0 ∨ cval₁ = 1) (hcv₂ : cval₂ = 0 ∨ cval₂ = 1)
    (hwork₁ : ∀ k, F₁ (m + k) = cGcEncodedState w (n + 1) numWin x₁ cval₁ k)
    (hwork₂ : ∀ k, F₂ (m + k) = cGcEncodedState w (n + 1) numWin x₂ cval₂ k) :
    c_eval (shiftedEncodeMulPhys m w n a ainv N numWin)
        (f_to_vec (m + ((n + 1) + cGcPhysAnc w (n + 1))) F₁
          * (f_to_vec (m + ((n + 1) + cGcPhysAnc w (n + 1))) F₂)ᴴ)
      = f_to_vec (m + ((n + 1) + cGcPhysAnc w (n + 1)))
          (EGate.applyNat
            (shiftEGate m (cGcMulEncodeGateControlledLocal w (n + 1) a ainv N numWin)) F₁)
        * (f_to_vec (m + ((n + 1) + cGcPhysAnc w (n + 1)))
            (EGate.applyNat
              (shiftEGate m (cGcMulEncodeGateControlledLocal w (n + 1) a ainv N numWin)) F₂))ᴴ := by
  have hdim0 : 0 < (n + 1) + cGcPhysAnc w (n + 1) := by omega
  have hdim : gcCtrl w (n + 1) numWin + n + 4 ≤ (n + 1) + cGcPhysAnc w (n + 1) := by
    simp only [gcCtrl, gcYBase, adder_n_qubits, cGcPhysAnc, cGcPhysScratch, cGcAnc, hbw]
    omega
  have hSdim : ((n + 1) + cGcAnc w (n + 1)) + 2 * (n + 3) + 2
      ≤ (n + 1) + cGcPhysAnc w (n + 1) := by
    simp only [cGcPhysAnc, cGcPhysScratch]; omega
  -- the base-0 physical encoded theorem at the literal encoded states
  have hC := cGcMulEncodeGateControlledLocalPhys_outer_on_encoded_cval
    ((n + 1) + cGcPhysAnc w (n + 1)) w n a ainv N numWin ((n + 1) + cGcAnc w (n + 1))
    x₁ cval₁ x₂ cval₂ hw hbw hdim0 hN hNW hdim hx₁ hx₂ hcv₁ hcv₂ (le_refl _) hSdim
  -- rewrite the high-slice restrictions to the literal encoded states so `hC` applies
  have hr₁ : (fun k => F₁ (m + k)) = cGcEncodedState w (n + 1) numWin x₁ cval₁ := funext hwork₁
  have hr₂ : (fun k => F₂ (m + k)) = cGcEncodedState w (n + 1) numWin x₂ cval₂ := funext hwork₂
  -- THE KRON TRANSPORT (basis-outer corollary)
  have hmain := c_eval_shiftCom_outer m
    (cGcMulEncodeGateControlledLocalPhys ((n + 1) + cGcPhysAnc w (n + 1))
      w n a ainv N numWin ((n + 1) + cGcAnc w (n + 1)))
    F₁ F₂
    (EGate.applyNat (cGcMulEncodeGateControlledLocal w (n + 1) a ainv N numWin)
      (cGcEncodedState w (n + 1) numWin x₁ cval₁))
    (EGate.applyNat (cGcMulEncodeGateControlledLocal w (n + 1) a ainv N numWin)
      (cGcEncodedState w (n + 1) numWin x₂ cval₂))
    (by rw [hr₁, hr₂]; exact hC)
  -- the glue function IS the shifted syntactic multiplier's action (via the transport law)
  have hglue : ∀ (F : Nat → Bool) (x cval : Nat),
      (∀ k, F (m + k) = cGcEncodedState w (n + 1) numWin x cval k) →
      (fun q => if q < m then F q
        else EGate.applyNat (cGcMulEncodeGateControlledLocal w (n + 1) a ainv N numWin)
          (cGcEncodedState w (n + 1) numWin x cval) (q - m))
        = EGate.applyNat
            (shiftEGate m (cGcMulEncodeGateControlledLocal w (n + 1) a ainv N numWin)) F := by
    intro F x cval hworkF
    have hFdown : (fun k => F (k + m)) = cGcEncodedState w (n + 1) numWin x cval := by
      funext k
      rw [Nat.add_comm k m]
      exact hworkF k
    funext q
    rw [applyNat_shiftEGate m (cGcMulEncodeGateControlledLocal w (n + 1) a ainv N numWin) F q,
        hFdown]
    by_cases hq : q < m
    · rw [if_pos hq, if_neg (show ¬ m ≤ q by omega)]
    · rw [if_neg hq, if_pos (show m ≤ q by omega)]
  rw [hglue F₁ x₁ cval₁ hwork₁, hglue F₂ x₂ cval₂ hwork₂] at hmain
  exact hmain

/-! ## §3. ★★ THE PHYSICAL ROUTED STAGE ★★ — `embedU CX ; shiftedEncodeMulPhys ; embedU CX`,
    the exact `Com.useq` mirror of `routedStageAt`'s `EGate.seq` nesting. -/

/-- **The PHYSICAL routed QPE-controlled stage** — the `Com`-level mirror of `routedStageAt`:
    embedded routing CNOT, the shifted physical encoded multiplier, embedded un-routing CNOT. -/
noncomputable def routedStageAtPhys (m j w n a ainv N numWin : Nat) :
    BaseCom (m + ((n + 1) + cGcPhysAnc w (n + 1))) :=
  Com.useq (Com.embedU (Gate.toUCom (m + ((n + 1) + cGcPhysAnc w (n + 1)))
      (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin))))
    (Com.useq (shiftedEncodeMulPhys m w n a ainv N numWin)
      (Com.embedU (Gate.toUCom (m + ((n + 1) + cGcPhysAnc w (n + 1)))
        (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin)))))

/-- **★★ THE HEADLINE: PHYSICAL ROUTED STAGE = SYNTACTIC ROUTED STAGE ★★** — on branches whose
    high slice `[m,∞)` carries the encoded work states `cGcEncodedState xₖ 0` (local control 0 —
    the routed convention: the CX routes the QPE bit in), the physical routed stage transports
    `|F₁⟩⟨F₂|` to the outer product of EXACTLY
    `EGate.applyNat (routedStageAt m j w (n+1) a ainv N numWin)` per branch.  NO cross-branch
    agreement: `F₁ j ≠ F₂ j` and `x₁ ≠ x₂` are allowed — QPE cross-branch coherence survives. -/
theorem routedStageAtPhys_outer_on_encoded_work (m j w n a ainv N numWin : Nat)
    (x₁ x₂ : Nat) (F₁ F₂ : Nat → Bool)
    (hw : 0 < w) (hbw : numWin * w = n + 1) (hN : 0 < N) (hNW : N ≤ 2 ^ (n + 1))
    (hjm : j < m) (hx₁ : x₁ < N) (hx₂ : x₂ < N)
    (hwork₁ : ∀ k, F₁ (m + k) = cGcEncodedState w (n + 1) numWin x₁ 0 k)
    (hwork₂ : ∀ k, F₂ (m + k) = cGcEncodedState w (n + 1) numWin x₂ 0 k) :
    c_eval (routedStageAtPhys m j w n a ainv N numWin)
        (f_to_vec (m + ((n + 1) + cGcPhysAnc w (n + 1))) F₁
          * (f_to_vec (m + ((n + 1) + cGcPhysAnc w (n + 1))) F₂)ᴴ)
      = f_to_vec (m + ((n + 1) + cGcPhysAnc w (n + 1)))
          (EGate.applyNat (routedStageAt m j w (n + 1) a ainv N numWin) F₁)
        * (f_to_vec (m + ((n + 1) + cGcPhysAnc w (n + 1)))
            (EGate.applyNat (routedStageAt m j w (n + 1) a ainv N numWin) F₂))ᴴ := by
  -- the routing CX is well-typed at the physical width
  have hcLC : cGcLocalCtrl w (n + 1) numWin < (n + 1) + cGcPhysAnc w (n + 1) := by
    simp only [cGcLocalCtrl, gcCtrl, gcYBase, adder_n_qubits, cGcPhysAnc, cGcPhysScratch,
      cGcAnc, hbw]
    omega
  have hCXwt : Gate.WellTyped (m + ((n + 1) + cGcPhysAnc w (n + 1)))
      (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin)) :=
    ⟨by omega, by omega, by omega⟩
  -- the routed control value is 0-or-1
  have hcv : ∀ (F : Nat → Bool),
      (if F j then (1 : Nat) else 0) = 0 ∨ (if F j then (1 : Nat) else 0) = 1 := by
    intro F
    cases F j
    · exact Or.inl rfl
    · exact Or.inr rfl
  -- the CX writes ONLY the local-control wire: the post-CX high slice is the encoded state at
  -- cval' := if F j then 1 else 0
  have hpost : ∀ (F : Nat → Bool) (x : Nat),
      (∀ k, F (m + k) = cGcEncodedState w (n + 1) numWin x 0 k) →
      ∀ k, Gate.applyNat (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin)) F (m + k)
        = cGcEncodedState w (n + 1) numWin x (if F j then 1 else 0) k := by
    intro F x hworkF k
    rw [Gate.applyNat_CX]
    by_cases hk : k = cGcLocalCtrl w (n + 1) numWin
    · subst hk
      rw [update_eq]
      have hFt : F (m + cGcLocalCtrl w (n + 1) numWin) = false := by
        rw [hworkF, cGcEncodedState_localCtrl]
        rfl
      rw [hFt, cGcEncodedState_localCtrl]
      cases F j
      · rfl
      · rfl
    · rw [update_neq _ _ _ _ (show m + k ≠ m + cGcLocalCtrl w (n + 1) numWin by omega),
          hworkF k,
          cGcEncodedState_off w (n + 1) numWin x (if F j then 1 else 0) k hk]
  -- 3-stage compose: route CX, shifted physical multiplier, un-route CX
  simp only [routedStageAtPhys, c_eval_useq]
  rw [embedU_toUCom_outer (m + ((n + 1) + cGcPhysAnc w (n + 1)))
        (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin)) hCXwt F₁ F₂,
      shiftedEncodeMulPhys_outer_on_encoded_cval m w n a ainv N numWin
        x₁ (if F₁ j then 1 else 0) x₂ (if F₂ j then 1 else 0)
        (Gate.applyNat (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin)) F₁)
        (Gate.applyNat (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin)) F₂)
        hw hbw hN hNW hx₁ hx₂ (hcv F₁) (hcv F₂)
        (hpost F₁ x₁ hwork₁) (hpost F₂ x₂ hwork₂),
      embedU_toUCom_outer (m + ((n + 1) + cGcPhysAnc w (n + 1)))
        (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin)) hCXwt
        (EGate.applyNat
          (shiftEGate m (cGcMulEncodeGateControlledLocal w (n + 1) a ainv N numWin))
          (Gate.applyNat (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin)) F₁))
        (EGate.applyNat
          (shiftEGate m (cGcMulEncodeGateControlledLocal w (n + 1) a ainv N numWin))
          (Gate.applyNat (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin)) F₂))]
  rfl

/-! ## §4. BOUNDED-SLICE variants — the integration-brittleness fix.  The `∀ k` encoded-work
    hypotheses of §2/§3 constrain the work slice at ALL `k`, strictly stronger than what the
    circuit reads.  Here: (i) the generic wellTyped→bounded bridge, (ii) the correction-function
    plumbing, (iii) the two theorems re-proved from hypotheses restricted to
    `k < (n+1) + cGcPhysAnc w (n+1)` — SAME conclusions. -/

/-- Every `Gate.WellTyped` gate is `Gate.boundedBy` at the same dimension (well-typedness carries
    the wire bounds plus distinctness; boundedness keeps only the bounds). -/
theorem Gate.boundedBy_of_wellTyped (dim : Nat) :
    ∀ (g : Gate), Gate.WellTyped dim g → Gate.boundedBy dim g := by
  intro g
  induction g with
  | I => intro _; trivial
  | X q => intro h; exact h
  | CX c t => intro h; exact ⟨h.1, h.2.1⟩
  | CCX a b c => intro h; exact ⟨h.1, h.2.1, h.2.2.1⟩
  | seq g₁ g₂ ih₁ ih₂ => intro h; exact ⟨ih₁ h.1, ih₂ h.2⟩

/-- Every `EGate.WellTypedAt` circuit is `EGate.boundedBy` at the same dimension (base gates via
    `Gate.boundedBy_of_wellTyped`, measured qubits directly, `seq` componentwise). -/
theorem EGate.boundedBy_of_wellTypedAt (dim : Nat) :
    ∀ (eg : EGate), EGate.WellTypedAt dim eg → EGate.boundedBy dim eg := by
  intro eg
  induction eg with
  | base g => intro h; exact Gate.boundedBy_of_wellTyped dim g h
  | mz q => intro h; show q < dim; exact h
  | seq a b iha ihb => intro h; exact ⟨iha h.1, ihb h.2⟩

/-- The `+m`-shifted syntactic encoded multiplier references only wires
    `< m + ((n+1) + cGcPhysAnc w (n+1))`: canonical well-typedness at `(n+1) + cGcAnc w (n+1)`,
    shifted by `shiftEGate_wellTypedAt`, bridged to boundedness, widened by monotonicity. -/
theorem shiftedEncodeMul_boundedBy_phys (m w n a ainv N numWin : Nat)
    (hbw : numWin * w = n + 1) :
    EGate.boundedBy (m + ((n + 1) + cGcPhysAnc w (n + 1)))
      (shiftEGate m (cGcMulEncodeGateControlledLocal w (n + 1) a ainv N numWin)) := by
  have hwt := cGcMulEncodeGateControlledLocal_wellTypedAt_canonical w n a ainv N numWin hbw
  have hwts := shiftEGate_wellTypedAt m ((n + 1) + cGcAnc w (n + 1))
    (cGcMulEncodeGateControlledLocal w (n + 1) a ainv N numWin) hwt
  have hb := EGate.boundedBy_of_wellTypedAt (m + ((n + 1) + cGcAnc w (n + 1))) _ hwts
  have hle : m + ((n + 1) + cGcAnc w (n + 1)) ≤ m + ((n + 1) + cGcPhysAnc w (n + 1)) := by
    simp only [cGcPhysAnc, cGcPhysScratch]; omega
  exact EGate.boundedBy_mono hle _ hb

/-- The routed stage references only wires `< m + ((n+1) + cGcPhysAnc w (n+1))`
    (routing CNOTs: `j < m` and the local control lands inside the physical band). -/
theorem routedStageAt_boundedBy_phys (m j w n a ainv N numWin : Nat)
    (hjm : j < m) (hbw : numWin * w = n + 1) :
    EGate.boundedBy (m + ((n + 1) + cGcPhysAnc w (n + 1)))
      (routedStageAt m j w (n + 1) a ainv N numWin) := by
  have hcLC : cGcLocalCtrl w (n + 1) numWin < (n + 1) + cGcPhysAnc w (n + 1) := by
    simp only [cGcLocalCtrl, gcCtrl, gcYBase, adder_n_qubits, cGcPhysAnc, cGcPhysScratch,
      cGcAnc, hbw]
    omega
  have hCXb : Gate.boundedBy (m + ((n + 1) + cGcPhysAnc w (n + 1)))
      (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin)) := ⟨by omega, by omega⟩
  show EGate.boundedBy (m + ((n + 1) + cGcPhysAnc w (n + 1)))
    (EGate.seq (EGate.base (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin)))
      (EGate.seq (shiftEGate m (cGcMulEncodeGateControlledLocal w (n + 1) a ainv N numWin))
        (EGate.base (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin)))))
  exact ⟨hCXb, shiftedEncodeMul_boundedBy_phys m w n a ainv N numWin hbw, hCXb⟩

/-- The correction function of the bounded-slice argument: below `m` follow the branch `F`;
    at and above `m` carry the literal encoded work state `E` (read at the offset index). -/
private def hatFun (m : Nat) (F E : Nat → Bool) : Nat → Bool :=
  fun q => if q < m then F q else E (q - m)

/-- The correction function satisfies the UNBOUNDED whole-slice hypothesis by construction. -/
private theorem hatFun_work (m : Nat) (F E : Nat → Bool) :
    ∀ k, hatFun m F E (m + k) = E k := by
  intro k
  show (if m + k < m then F (m + k) else E (m + k - m)) = E k
  rw [if_neg (by omega)]
  congr 1
  omega

/-- On the window `[0, m + B)` the correction function agrees with the original branch, given
    the BOUNDED hypothesis on the slice `[m, m + B)`. -/
private theorem hatFun_agree (m B : Nat) (F E : Nat → Bool)
    (hwork : ∀ k, k < B → F (m + k) = E k) :
    ∀ q, q < m + B → F q = hatFun m F E q := by
  intro q hq
  show F q = if q < m then F q else E (q - m)
  by_cases hqm : q < m
  · rw [if_pos hqm]
  · rw [if_neg hqm]
    have h := hwork (q - m) (by omega)
    rw [show m + (q - m) = q from by omega] at h
    exact h

/-- **★ Bounded-slice variant of `shiftedEncodeMulPhys_outer_on_encoded_cval` ★** — SAME
    conclusion, but the encoded-work hypotheses constrain ONLY the slice the circuit reads
    (`k < (n+1) + cGcPhysAnc w (n+1)`), not all `k`.  Proof: correct each branch to carry the
    literal encoded state on the whole half-line, apply the unbounded theorem there, and
    transport input/output vectors back by `f_to_vec_congr` + `EGate.applyNat_congr_lt`
    (the circuit is bounded by the physical width). -/
theorem shiftedEncodeMulPhys_outer_on_encoded_cval' (m w n a ainv N numWin : Nat)
    (x₁ cval₁ x₂ cval₂ : Nat) (F₁ F₂ : Nat → Bool)
    (hw : 0 < w) (hbw : numWin * w = n + 1) (hN : 0 < N) (hNW : N ≤ 2 ^ (n + 1))
    (hx₁ : x₁ < N) (hx₂ : x₂ < N)
    (hcv₁ : cval₁ = 0 ∨ cval₁ = 1) (hcv₂ : cval₂ = 0 ∨ cval₂ = 1)
    (hwork₁ : ∀ k, k < (n + 1) + cGcPhysAnc w (n + 1) →
      F₁ (m + k) = cGcEncodedState w (n + 1) numWin x₁ cval₁ k)
    (hwork₂ : ∀ k, k < (n + 1) + cGcPhysAnc w (n + 1) →
      F₂ (m + k) = cGcEncodedState w (n + 1) numWin x₂ cval₂ k) :
    c_eval (shiftedEncodeMulPhys m w n a ainv N numWin)
        (f_to_vec (m + ((n + 1) + cGcPhysAnc w (n + 1))) F₁
          * (f_to_vec (m + ((n + 1) + cGcPhysAnc w (n + 1))) F₂)ᴴ)
      = f_to_vec (m + ((n + 1) + cGcPhysAnc w (n + 1)))
          (EGate.applyNat
            (shiftEGate m (cGcMulEncodeGateControlledLocal w (n + 1) a ainv N numWin)) F₁)
        * (f_to_vec (m + ((n + 1) + cGcPhysAnc w (n + 1)))
            (EGate.applyNat
              (shiftEGate m (cGcMulEncodeGateControlledLocal w (n + 1) a ainv N numWin)) F₂))ᴴ := by
  have hbdd := shiftedEncodeMul_boundedBy_phys m w n a ainv N numWin hbw
  -- (a) INPUT vectors: each branch equals its correction function on all `m + dim'` wires
  have hin : ∀ (F : Nat → Bool) (x cval : Nat),
      (∀ k, k < (n + 1) + cGcPhysAnc w (n + 1) →
        F (m + k) = cGcEncodedState w (n + 1) numWin x cval k) →
      f_to_vec (m + ((n + 1) + cGcPhysAnc w (n + 1))) F
        = f_to_vec (m + ((n + 1) + cGcPhysAnc w (n + 1)))
            (hatFun m F (cGcEncodedState w (n + 1) numWin x cval)) := by
    intro F x cval hworkF
    exact FormalRV.SQIRPort.f_to_vec_congr _ _ _
      (hatFun_agree m ((n + 1) + cGcPhysAnc w (n + 1)) F _ hworkF)
  -- (c) OUTPUT vectors: the circuit reads only wires `< m + dim'`, on which the branches agree
  have hout : ∀ (F : Nat → Bool) (x cval : Nat),
      (∀ k, k < (n + 1) + cGcPhysAnc w (n + 1) →
        F (m + k) = cGcEncodedState w (n + 1) numWin x cval k) →
      f_to_vec (m + ((n + 1) + cGcPhysAnc w (n + 1)))
          (EGate.applyNat
            (shiftEGate m (cGcMulEncodeGateControlledLocal w (n + 1) a ainv N numWin))
            (hatFun m F (cGcEncodedState w (n + 1) numWin x cval)))
        = f_to_vec (m + ((n + 1) + cGcPhysAnc w (n + 1)))
            (EGate.applyNat
              (shiftEGate m (cGcMulEncodeGateControlledLocal w (n + 1) a ainv N numWin)) F) := by
    intro F x cval hworkF
    exact FormalRV.SQIRPort.f_to_vec_congr _ _ _
      (fun q hq => EGate.applyNat_congr_lt _ _ hbdd _ _
        (fun q' hq' => (hatFun_agree m ((n + 1) + cGcPhysAnc w (n + 1)) F _ hworkF q' hq').symm)
        q hq)
  -- (b) apply the UNBOUNDED theorem at the correction functions, then transport back
  rw [hin F₁ x₁ cval₁ hwork₁, hin F₂ x₂ cval₂ hwork₂,
      shiftedEncodeMulPhys_outer_on_encoded_cval m w n a ainv N numWin x₁ cval₁ x₂ cval₂
        (hatFun m F₁ (cGcEncodedState w (n + 1) numWin x₁ cval₁))
        (hatFun m F₂ (cGcEncodedState w (n + 1) numWin x₂ cval₂))
        hw hbw hN hNW hx₁ hx₂ hcv₁ hcv₂
        (hatFun_work m F₁ _) (hatFun_work m F₂ _),
      hout F₁ x₁ cval₁ hwork₁, hout F₂ x₂ cval₂ hwork₂]

/-- **★★ Bounded-slice variant of `routedStageAtPhys_outer_on_encoded_work` ★★** — SAME
    conclusion (RHS still the exact `EGate.applyNat (routedStageAt …)` outer products), but the
    encoded-work hypotheses constrain ONLY the slice `k < (n+1) + cGcPhysAnc w (n+1)`. -/
theorem routedStageAtPhys_outer_on_encoded_work' (m j w n a ainv N numWin : Nat)
    (x₁ x₂ : Nat) (F₁ F₂ : Nat → Bool)
    (hw : 0 < w) (hbw : numWin * w = n + 1) (hN : 0 < N) (hNW : N ≤ 2 ^ (n + 1))
    (hjm : j < m) (hx₁ : x₁ < N) (hx₂ : x₂ < N)
    (hwork₁ : ∀ k, k < (n + 1) + cGcPhysAnc w (n + 1) →
      F₁ (m + k) = cGcEncodedState w (n + 1) numWin x₁ 0 k)
    (hwork₂ : ∀ k, k < (n + 1) + cGcPhysAnc w (n + 1) →
      F₂ (m + k) = cGcEncodedState w (n + 1) numWin x₂ 0 k) :
    c_eval (routedStageAtPhys m j w n a ainv N numWin)
        (f_to_vec (m + ((n + 1) + cGcPhysAnc w (n + 1))) F₁
          * (f_to_vec (m + ((n + 1) + cGcPhysAnc w (n + 1))) F₂)ᴴ)
      = f_to_vec (m + ((n + 1) + cGcPhysAnc w (n + 1)))
          (EGate.applyNat (routedStageAt m j w (n + 1) a ainv N numWin) F₁)
        * (f_to_vec (m + ((n + 1) + cGcPhysAnc w (n + 1)))
            (EGate.applyNat (routedStageAt m j w (n + 1) a ainv N numWin) F₂))ᴴ := by
  have hbdd := routedStageAt_boundedBy_phys m j w n a ainv N numWin hjm hbw
  -- (a) INPUT vectors: each branch equals its correction function on all `m + dim'` wires
  have hin : ∀ (F : Nat → Bool) (x : Nat),
      (∀ k, k < (n + 1) + cGcPhysAnc w (n + 1) →
        F (m + k) = cGcEncodedState w (n + 1) numWin x 0 k) →
      f_to_vec (m + ((n + 1) + cGcPhysAnc w (n + 1))) F
        = f_to_vec (m + ((n + 1) + cGcPhysAnc w (n + 1)))
            (hatFun m F (cGcEncodedState w (n + 1) numWin x 0)) := by
    intro F x hworkF
    exact FormalRV.SQIRPort.f_to_vec_congr _ _ _
      (hatFun_agree m ((n + 1) + cGcPhysAnc w (n + 1)) F _ hworkF)
  -- (c) OUTPUT vectors: the routed stage reads only wires `< m + dim'`
  have hout : ∀ (F : Nat → Bool) (x : Nat),
      (∀ k, k < (n + 1) + cGcPhysAnc w (n + 1) →
        F (m + k) = cGcEncodedState w (n + 1) numWin x 0 k) →
      f_to_vec (m + ((n + 1) + cGcPhysAnc w (n + 1)))
          (EGate.applyNat (routedStageAt m j w (n + 1) a ainv N numWin)
            (hatFun m F (cGcEncodedState w (n + 1) numWin x 0)))
        = f_to_vec (m + ((n + 1) + cGcPhysAnc w (n + 1)))
            (EGate.applyNat (routedStageAt m j w (n + 1) a ainv N numWin) F) := by
    intro F x hworkF
    exact FormalRV.SQIRPort.f_to_vec_congr _ _ _
      (fun q hq => EGate.applyNat_congr_lt _ _ hbdd _ _
        (fun q' hq' => (hatFun_agree m ((n + 1) + cGcPhysAnc w (n + 1)) F _ hworkF q' hq').symm)
        q hq)
  -- (b) apply the UNBOUNDED headline at the correction functions, then transport back
  rw [hin F₁ x₁ hwork₁, hin F₂ x₂ hwork₂,
      routedStageAtPhys_outer_on_encoded_work m j w n a ainv N numWin x₁ x₂
        (hatFun m F₁ (cGcEncodedState w (n + 1) numWin x₁ 0))
        (hatFun m F₂ (cGcEncodedState w (n + 1) numWin x₂ 0))
        hw hbw hN hNW hjm hx₁ hx₂
        (hatFun_work m F₁ _) (hatFun_work m F₂ _),
      hout F₁ x₁ hwork₁, hout F₂ x₂ hwork₂]

/-! ## §5. THE ENCODED-WORK WIDTH BRIDGE — the canonical encoding at the PHYSICAL ancilla width
    agrees, on every wire the circuit reads, with `cGcEncodedState … x 0` (which is the canonical
    encoding at the narrower `cGcAnc` width with the local control redundantly set to `0`).
    This is the Audit/QPE-side hand-off: QPE states prepared as `encodeDataZeroAnc` at the
    physical width satisfy the bounded-slice hypotheses of §4 directly. -/

/-- `encodeDataZeroAnc` data accessor, hypothesis-free (the `x < 2^n` bound of the packaged
    `encodeDataZeroAnc_data` is never used by its proof; re-derived here without it). -/
private theorem encodeDataZeroAnc_data_free (n anc x i : Nat) (hi : i < n) :
    encodeDataZeroAnc n anc x i = nat_to_funbool n x i := by
  unfold encodeDataZeroAnc FormalRV.Framework.nat_to_funbool
  have h_eq : x * 2 ^ anc / 2 ^ (n + anc - 1 - i) = x / 2 ^ (n - 1 - i) := by
    have h_pow : n + anc - 1 - i = (n - 1 - i) + anc := by omega
    rw [h_pow, pow_add, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos anc)]
  rw [h_eq]

/-- `encodeDataZeroAnc` ancilla accessor, hypothesis-free (same remark as
    `encodeDataZeroAnc_data_free`). -/
private theorem encodeDataZeroAnc_anc_free (n anc x j : Nat) (hj : j < anc) :
    encodeDataZeroAnc n anc x (n + j) = false := by
  unfold encodeDataZeroAnc FormalRV.Framework.nat_to_funbool
  have h_idx : n + anc - 1 - (n + j) = anc - 1 - j := by omega
  rw [h_idx]
  have h_split : 2 ^ anc = 2 ^ (anc - 1 - j) * 2 ^ (j + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [h_split,
      show x * (2 ^ (anc - 1 - j) * 2 ^ (j + 1)) = (x * 2 ^ (j + 1)) * 2 ^ (anc - 1 - j) from by
        ring,
      Nat.mul_div_cancel _ (Nat.two_pow_pos (anc - 1 - j))]
  have h_even : x * 2 ^ (j + 1) % 2 = 0 := by
    rw [pow_succ, show x * (2 ^ j * 2) = (x * 2 ^ j) * 2 from by ring]
    exact Nat.mul_mod_left (x * 2 ^ j) 2
  rw [h_even]
  decide

/-- **★ THE ENCODED-WORK WIDTH BRIDGE ★** — on every wire `k < (n+1) + cGcPhysAnc w (n+1)`, the
    canonical encoding at the PHYSICAL ancilla width equals `cGcEncodedState w (n+1) numWin x 0 k`:
    data wires carry the same `nat_to_funbool` bits, ancilla wires are `false` in both (the local
    control's `update` writes `decide (0 = 1) = false`, the value already there), and the physical
    scratch band beyond `cGcAnc` is out-of-band `false` on both sides. -/
theorem encodeDataZeroAnc_physWidth_eq_cGcEncodedState (w n numWin x : Nat)
    (hbw : numWin * w = n + 1) :
    ∀ k, k < (n + 1) + cGcPhysAnc w (n + 1) →
      encodeDataZeroAnc (n + 1) (cGcPhysAnc w (n + 1)) x k
        = cGcEncodedState w (n + 1) numWin x 0 k := by
  intro k hk
  have hAP : cGcAnc w (n + 1) ≤ cGcPhysAnc w (n + 1) := by
    simp only [cGcPhysAnc]; omega
  have hcLC_ge : (n + 1) ≤ cGcLocalCtrl w (n + 1) numWin := by
    simp only [cGcLocalCtrl, gcCtrl, gcYBase, adder_n_qubits, hbw]; omega
  have hcLC_lt : cGcLocalCtrl w (n + 1) numWin < (n + 1) + cGcAnc w (n + 1) := by
    simp only [cGcLocalCtrl, gcCtrl, gcYBase, adder_n_qubits, cGcAnc, hbw]; omega
  by_cases hkc : k = cGcLocalCtrl w (n + 1) numWin
  · -- the local-control wire: `false` on both sides
    subst hkc
    rw [cGcEncodedState_localCtrl,
        show cGcLocalCtrl w (n + 1) numWin
          = (n + 1) + (cGcLocalCtrl w (n + 1) numWin - (n + 1)) from by omega,
        encodeDataZeroAnc_anc_free (n + 1) (cGcPhysAnc w (n + 1)) x
          (cGcLocalCtrl w (n + 1) numWin - (n + 1)) (by omega)]
    rfl
  · -- off the local control: strip the redundant `update`, compare the two plain encodings
    have hstrip : cGcEncodedState w (n + 1) numWin x 0 k
        = encodeDataZeroAnc (n + 1) (cGcAnc w (n + 1)) x k := by
      simp only [cGcEncodedState, update_neq _ _ _ _ hkc]
    rw [hstrip]
    by_cases hkd : k < n + 1
    · -- data band: both are `nat_to_funbool (n+1) x k`
      rw [encodeDataZeroAnc_data_free (n + 1) (cGcPhysAnc w (n + 1)) x k hkd,
          encodeDataZeroAnc_data_free (n + 1) (cGcAnc w (n + 1)) x k hkd]
    · -- ancilla band: `false` on both sides (anc-accessor / out-of-band)
      obtain ⟨jj, rfl⟩ : ∃ jj, k = (n + 1) + jj := ⟨k - (n + 1), by omega⟩
      rw [encodeDataZeroAnc_anc_free (n + 1) (cGcPhysAnc w (n + 1)) x jj (by omega)]
      by_cases hkA : jj < cGcAnc w (n + 1)
      · rw [encodeDataZeroAnc_anc_free (n + 1) (cGcAnc w (n + 1)) x jj hkA]
      · rw [encodeDataZeroAnc_oob (show 0 < cGcAnc w (n + 1) from by simp only [cGcAnc]; omega)
            (show (n + 1) + cGcAnc w (n + 1) ≤ (n + 1) + jj from by omega)]

end FormalRV.Shor.GidneyRoutedStagePhys

-- ✅ ★ the shifted physical encoded multiplier realizes the exact shifted syntactic multiplier
--    on whole-high-slice encoded branches (the QPE register rides along, cross-branch):
#verify_clean FormalRV.Shor.GidneyRoutedStagePhys.shiftedEncodeMulPhys_outer_on_encoded_cval
-- ✅ ★★ THE HEADLINE: the physical routed stage's channel action on encoded-work outer products
--    is EXACTLY `EGate.applyNat (routedStageAt m j w (n+1) a ainv N numWin)` per branch:
#verify_clean FormalRV.Shor.GidneyRoutedStagePhys.routedStageAtPhys_outer_on_encoded_work
-- ✅ the generic wellTyped→bounded bridges (reusable):
#verify_clean FormalRV.Shor.GidneyRoutedStagePhys.Gate.boundedBy_of_wellTyped
#verify_clean FormalRV.Shor.GidneyRoutedStagePhys.EGate.boundedBy_of_wellTypedAt
-- ✅ ★ BOUNDED-SLICE variants: same conclusions from hypotheses restricted to the wires the
--    circuit actually reads (`k < (n+1) + cGcPhysAnc w (n+1)`):
#verify_clean FormalRV.Shor.GidneyRoutedStagePhys.shiftedEncodeMulPhys_outer_on_encoded_cval'
#verify_clean FormalRV.Shor.GidneyRoutedStagePhys.routedStageAtPhys_outer_on_encoded_work'
-- ✅ ★ the encoded-work WIDTH BRIDGE: physical-width canonical encoding = `cGcEncodedState … x 0`
--    on every wire the circuit reads:
#verify_clean FormalRV.Shor.GidneyRoutedStagePhys.encodeDataZeroAnc_physWidth_eq_cGcEncodedState
