/-
  FormalRV.Audit.CainXu2026.GidneyRoutedStagePhysReversible — HELPER A / G2: the Cain/Xu PHYSICAL
  routed stage's density action EQUALS the reversible `MeasuredQPECircuit.reversibleStageAt`'s on
  encoded-work basis-pair outer products, at the PHYSICAL width.
  ════════════════════════════════════════════════════════════════════════════════════════════

  The measured-QPE per-stage transport obligation `h_stage` compares the concrete routed stage against
  the REVERSIBLE stage `reversibleStageAt m (n+1) anc f j = Com.embedU (control j (qpeOracle … j))` on
  the QPE prefix.  This module closes the RHS-MATCH piece (G2 of the physical-width gap): on any pair of
  encoded-work computational-basis branches `|F₁⟩⟨F₂|` (bounded-slice encoded work states, local
  control 0; cross-branch `F₁ j ≠ F₂ j` and `x₁ ≠ x₂` ALLOWED), the PHYSICAL routed stage
  `cainxuGidneyRoutedStageAtPhys … j` and the reversible stage `reversibleStageAt m (n+1) (cGcPhysAnc w
  (n+1)) (cGcRevFamilyPhys …).family j` produce the SAME outer product.

  Route:
    * LHS via `cainxuGidneyRoutedStageAtPhys_outer_on_encoded_work` (physical circuit, NEVER
      `EGate.toCom`) ⇒ `|applyNat routedStageAt F₁⟩⟨applyNat routedStageAt F₂|`.
    * RHS via `ReversibleStagePhys.c_eval_reversibleStage_toUCom_outer` (the Shor-level off-diagonal
      basis action of the `control j`-wrapped shifted reversible body) ⇒ the per-branch glued images.
    * Per-branch MATCH: `applyNat routedStageAt Fₖ = (if Fₖ j then glueShift … Fₖ else Fₖ)` on the wires
      the circuits read — the routed value law (`cainxuGidneyRoutedStageAt_apply`) meets the reversible
      round-trip (`windowedPaddedRevEncode.roundTrip`) through the physical-width encoding bridge
      (`encodeDataZeroAnc_physWidth_eq_cGcEncodedState`).  Off-diagonal: split independently on `F₁ j`
      and `F₂ j`.

  REMAINING WALL (NOT addressed here): G1 — the QPE-prefix support decomposition (lifting the
  per-support-pair equality to the whole entangled prefix density by linearity of `c_eval`).  This file
  is the RHS-match building block only.  No `EGate.toCom`.  Gidney-based fill-in, no resource claim.

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean`).
-/
import FormalRV.Shor.ReversibleStagePhys
import FormalRV.Audit.CainXu2026.GidneyRoutedStagePhysWiring
import FormalRV.Verifier

namespace FormalRV.Audit.CainXu2026

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.SQIRPort
open FormalRV.BQAlgo
open FormalRV.BQAlgo.MultiplierInstances
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.GidneyControlledInPlace
open FormalRV.Shor.GidneyControlledEncode
open FormalRV.Shor.GidneyRoutedStage
open FormalRV.Shor.GidneyRoutedStagePhys
open FormalRV.Shor.MeasuredQPECircuit
open FormalRV.Shor.GidneyControlledRevFamily
open FormalRV.Shor.WindowedPaddedRevFamily
open FormalRV.Shor.ReversibleStagePhys
open FormalRV.BQAlgo.WindowedShorConnection
open FormalRV.Arithmetic.MeasuredAdder
open VerifiedShor
open Matrix

/-- The physical work width of the routed / reversible stage. -/
abbrev physDim (w n : Nat) : Nat := (n + 1) + cGcPhysAnc w (n + 1)

/-- The reversible body gate at stage `j`: the physical padded `windowedModNEncodeGate` at the
    per-oracle power `a^(2^(revIndex m j))`. -/
noncomputable def revBodyGate (w n numWin N a ainv0 m j : Nat)
    (hw : 0 < w) (hbits : numWin * w = n + 1) (hb1 : 1 ≤ n + 1)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1) : Gate :=
  (windowedPaddedRevEncode w (n + 1) numWin N (cGcPhysAnc w (n + 1)) hw hbits hb1 hN1 hN2
    (native_le_cGcPhysAnc hbits hb1)).gate (a ^ (2 ^ revIndex m j))

theorem revStage_unfold (w n numWin N a ainv0 m j : Nat)
    (hw : 0 < w) (hbits : numWin * w = n + 1)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1) :
    reversibleStageAt m (n + 1) (cGcPhysAnc w (n + 1))
        (cGcRevFamilyPhys w (n + 1) numWin N a ainv0 hw hbits (by omega) hN1 hN2 h_inv0).family j
      = Com.embedU (Framework.BaseUCom.control j
          (map_qubits (fun q => m + q)
            (Gate.toUCom (physDim w n)
              (revBodyGate w n numWin N a ainv0 m j hw hbits (by omega) hN1 hN2 h_inv0)))) := by
  rfl

/-- `revBodyGate` is well-typed at the physical work width `physDim w n`. -/
theorem revBodyGate_wellTyped (w n numWin N a ainv0 m j : Nat)
    (hw : 0 < w) (hbits : numWin * w = n + 1)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1) :
    Gate.WellTyped (physDim w n)
      (revBodyGate w n numWin N a ainv0 m j hw hbits (by omega) hN1 hN2 h_inv0) :=
  (windowedPaddedRevEncode w (n + 1) numWin N (cGcPhysAnc w (n + 1)) hw hbits (by omega) hN1 hN2
    (native_le_cGcPhysAnc hbits (by omega))).wellTyped (a ^ (2 ^ revIndex m j))

/-- **The reversible body's round-trip at the physical width** — `revBodyGate` maps the physical-width
    canonical encoding of `x` to the canonical encoding of `(cainxuRoutedPower N a m j · x) % N`
    (the per-oracle power `(a^(2^(revIndex m j))) % N` times `x`, mod `N`). -/
theorem revBodyGate_roundTrip (w n numWin N a ainv0 m j x : Nat)
    (hw : 0 < w) (hbits : numWin * w = n + 1)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1) (hx : x < N) :
    Gate.applyNat (revBodyGate w n numWin N a ainv0 m j hw hbits (by omega) hN1 hN2 h_inv0)
        (encodeDataZeroAnc (n + 1) (cGcPhysAnc w (n + 1)) x)
      = encodeDataZeroAnc (n + 1) (cGcPhysAnc w (n + 1))
          ((cainxuRoutedPower N a m j * x) % N) := by
  have hguard : ∃ d, ((a ^ (2 ^ revIndex m j)) * d) % N = 1 :=
    ⟨ainv0 ^ (2 ^ revIndex m j), by
      rw [Nat.mul_mod]; exact mul_pow_mod_one a ainv0 N (2 ^ revIndex m j) hN1 h_inv0⟩
  have hrt := (windowedPaddedRevEncode w (n + 1) numWin N (cGcPhysAnc w (n + 1)) hw hbits (by omega)
      hN1 hN2 (native_le_cGcPhysAnc hbits (by omega))).roundTrip
      (a ^ (2 ^ revIndex m j)) x hx hguard
  -- `(a^(2^ri) · x) % N = (cainxuRoutedPower N a m j · x) % N`
  rw [show ((a ^ (2 ^ revIndex m j)) * x) % N = (cainxuRoutedPower N a m j * x) % N from by
        unfold cainxuRoutedPower; rw [Nat.mod_mul_mod]] at hrt
  exact hrt

/-- **The reversible body on the down-shifted work slice = the routed value** — for a branch `F`
    whose bounded work slice `[m, m + physDim)` carries `cGcEncodedState x 0`, the reversible body
    `revBodyGate` applied to the down-shifted slice `fun k => F(m+k)` agrees, on every work wire
    `r < physDim w n`, with `cGcEncodedState … ((cainxuRoutedPower N a m j · x) % N) 0` — the SAME
    value the routed stage lands on the QPE-bit-1 branch. -/
theorem revBody_on_workSlice (w n numWin N a ainv0 m j x : Nat) (F : Nat → Bool)
    (hw : 0 < w) (hbits : numWin * w = n + 1)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1) (hx : x < N)
    (hwork : ∀ k, k < physDim w n → F (m + k) = cGcEncodedState w (n + 1) numWin x 0 k) :
    ∀ r, r < physDim w n →
      Gate.applyNat (revBodyGate w n numWin N a ainv0 m j hw hbits (by omega) hN1 hN2 h_inv0)
          (fun k => F (m + k)) r
        = cGcEncodedState w (n + 1) numWin ((cainxuRoutedPower N a m j * x) % N) 0 r := by
  intro r hr
  have hwt := revBodyGate_wellTyped w n numWin N a ainv0 m j hw hbits hN1 hN2 h_inv0
  -- the down-shifted slice agrees with the physical-width canonical encoding on `[0, physDim)`
  have hagree : ∀ p, p < physDim w n →
      (fun k => F (m + k)) p = encodeDataZeroAnc (n + 1) (cGcPhysAnc w (n + 1)) x p := by
    intro p hp
    show F (m + p) = _
    rw [hwork p hp,
        ← encodeDataZeroAnc_physWidth_eq_cGcEncodedState w n numWin x hbits p hp]
  -- transfer the input, round-trip, then the width bridge on the output value
  rw [FormalRV.Arithmetic.applyNat_congr_lt (physDim w n)
        (revBodyGate w n numWin N a ainv0 m j hw hbits (by omega) hN1 hN2 h_inv0) hwt
        (fun k => F (m + k)) (encodeDataZeroAnc (n + 1) (cGcPhysAnc w (n + 1)) x) hagree r hr,
      revBodyGate_roundTrip w n numWin N a ainv0 m j x hw hbits hN1 hN2 h_inv0 hx,
      encodeDataZeroAnc_physWidth_eq_cGcEncodedState w n numWin
        ((cainxuRoutedPower N a m j * x) % N) hbits r hr]

/-- The whole-half-line correction of a branch `F` to carry the encoded work state `x` above `m`. -/
private def corrF (m w n numWin x : Nat) (F : Nat → Bool) : Nat → Bool :=
  fun q => if q < m then F q else cGcEncodedState w (n + 1) numWin x 0 (q - m)

private theorem corrF_work (m w n numWin x : Nat) (F : Nat → Bool) :
    ∀ q, corrF m w n numWin x F (m + q) = cGcEncodedState w (n + 1) numWin x 0 q := by
  intro q
  show (if m + q < m then _ else cGcEncodedState w (n + 1) numWin x 0 (m + q - m)) = _
  rw [if_neg (by omega)]; congr 1; omega

private theorem corrF_agree (m w n numWin x : Nat) (F : Nat → Bool)
    (hwork : ∀ k, k < physDim w n → F (m + k) = cGcEncodedState w (n + 1) numWin x 0 k) :
    ∀ q, q < m + physDim w n → F q = corrF m w n numWin x F q := by
  intro q hq
  show F q = if q < m then F q else cGcEncodedState w (n + 1) numWin x 0 (q - m)
  by_cases hqm : q < m
  · rw [if_pos hqm]
  · rw [if_neg hqm]
    have h := hwork (q - m) (by omega)
    rw [show m + (q - m) = q from by omega] at h
    exact h

/-- **★ THE PER-BRANCH ROUTED = REVERSIBLE-GLUE MATCH ★** — on every wire `q < m + physDim w n`, the
    routed stage's Boolean image of a bounded-encoded-work branch `F` equals the reversible stage's
    per-branch image `if F j then glueShift … F else F`.  QPE register untouched; QPE-bit-1 work slice
    multiplies by the per-oracle power (routed value law meets the reversible round-trip); QPE-bit-0 is
    the identity on the encoded work.  This is the value content the two outer products share. -/
theorem routed_eq_glueBranch (w n numWin N a ainv0 m j x : Nat) (F : Nat → Bool)
    (hw : 0 < w) (hbits : numWin * w = n + 1)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1)
    (hjm : j < m) (hx : x < N)
    (hwork : ∀ k, k < physDim w n → F (m + k) = cGcEncodedState w (n + 1) numWin x 0 k) :
    ∀ q, q < m + physDim w n →
      EGate.applyNat (routedStageAt m j w (n + 1) (cainxuRoutedPower N a m j)
          (modInv N (a ^ (2 ^ revIndex m j))) N numWin) F q
        = (if F j then
              glueShift m (physDim w n)
                (revBodyGate w n numWin N a ainv0 m j hw hbits (by omega) hN1 hN2 h_inv0) F
            else F) q := by
  have hN_pos : 0 < N := by omega
  have hbdd := routedStageAt_boundedBy_phys m j w n (cainxuRoutedPower N a m j)
    (modInv N (a ^ (2 ^ revIndex m j))) N numWin hjm hbits
  -- the routed stage's value on the corrected branch (which meets the UNBOUNDED hg_work)
  obtain ⟨hrw, hrq⟩ := cainxuGidneyRoutedStageAt_apply w n numWin N a ainv0 m j x (F j)
    hw hbits hN1 hN2 h_inv0 hx (corrF m w n numWin x F) hjm
    (by show corrF m w n numWin x F j = F j; simp only [corrF, if_pos hjm])
    (corrF_work m w n numWin x F)
  intro q hq
  -- transfer `applyNat routedStageAt F q` to `applyNat routedStageAt (corrF …) q`
  rw [EGate.applyNat_congr_lt (m + physDim w n) _ hbdd F (corrF m w n numWin x F)
        (corrF_agree m w n numWin x F hwork) q hq]
  by_cases hqm : q < m
  · -- QPE register: both sides are `F q`
    rw [hrq q hqm]
    have hcF : corrF m w n numWin x F q = F q := by simp only [corrF, if_pos hqm]
    rw [hcF]
    by_cases hFj : F j
    · rw [if_pos hFj, glueShift_lt m (physDim w n) _ F q hqm]
    · rw [if_neg hFj]
  · -- work register `q = m + r`, `r < physDim`
    obtain ⟨r, rfl⟩ : ∃ r, q = m + r := ⟨q - m, by omega⟩
    have hr : r < physDim w n := by
      simp only [physDim] at hq ⊢; omega
    rw [hrw r]
    by_cases hFj : F j
    · -- QPE bit 1: routed value = reversible round-trip value
      rw [if_pos hFj, if_pos hFj]
      show cGcEncodedState w (n + 1) numWin ((cainxuRoutedPower N a m j * x) % N) 0 r
        = glueShift m (physDim w n)
            (revBodyGate w n numWin N a ainv0 m j hw hbits (by omega) hN1 hN2 h_inv0) F (m + r)
      rw [show glueShift m (physDim w n)
              (revBodyGate w n numWin N a ainv0 m j hw hbits (by omega) hN1 hN2 h_inv0) F (m + r)
            = Gate.applyNat (revBodyGate w n numWin N a ainv0 m j hw hbits (by omega) hN1 hN2 h_inv0)
                (fun k => F (m + k)) r from by
          simp only [glueShift, if_neg (show ¬ m + r < m by omega), Nat.add_sub_cancel_left]]
      exact (revBody_on_workSlice w n numWin N a ainv0 m j x F hw hbits hN1 hN2 h_inv0 hx hwork
        r hr).symm
    · -- QPE bit 0: identity on the encoded work
      rw [if_neg hFj, if_neg hFj]
      show cGcEncodedState w (n + 1) numWin x 0 r = F (m + r)
      exact (hwork r hr).symm

/-- The per-branch reversible-stage vector `if F j then f_to_vec (glueShift …) else f_to_vec F` equals
    the routed stage's `f_to_vec (applyNat routedStageAt F)`, via `routed_eq_glueBranch` +
    `f_to_vec_congr`. -/
private theorem revBranch_vec_eq_routed (w n numWin N a ainv0 m j x : Nat) (F : Nat → Bool)
    (hw : 0 < w) (hbits : numWin * w = n + 1)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1)
    (hjm : j < m) (hx : x < N)
    (hwork : ∀ k, k < physDim w n → F (m + k) = cGcEncodedState w (n + 1) numWin x 0 k) :
    (if F j then
        f_to_vec (m + physDim w n)
          (glueShift m (physDim w n)
            (revBodyGate w n numWin N a ainv0 m j hw hbits (by omega) hN1 hN2 h_inv0) F)
      else f_to_vec (m + physDim w n) F)
      = f_to_vec (m + physDim w n)
          (EGate.applyNat (routedStageAt m j w (n + 1) (cainxuRoutedPower N a m j)
            (modInv N (a ^ (2 ^ revIndex m j))) N numWin) F) := by
  have hbranch : (if F j then
        f_to_vec (m + physDim w n)
          (glueShift m (physDim w n)
            (revBodyGate w n numWin N a ainv0 m j hw hbits (by omega) hN1 hN2 h_inv0) F)
      else f_to_vec (m + physDim w n) F)
      = f_to_vec (m + physDim w n)
          (if F j then
              glueShift m (physDim w n)
                (revBodyGate w n numWin N a ainv0 m j hw hbits (by omega) hN1 hN2 h_inv0) F
            else F) := by
    by_cases hFj : F j
    · rw [if_pos hFj, if_pos hFj]
    · rw [if_neg hFj, if_neg hFj]
  rw [hbranch]
  exact FormalRV.SQIRPort.f_to_vec_congr _ _ _
    (fun q hq => (routed_eq_glueBranch w n numWin N a ainv0 m j x F hw hbits hN1 hN2 h_inv0
      hjm hx hwork q hq).symm)

/-- **★★ HELPER A / G2 — THE PHYSICAL ROUTED STAGE'S DENSITY ACTION = `reversibleStageAt`'s ★★** — on
    encoded-work basis-PAIR outer products (bounded-slice encoded work, local control 0; cross-branch
    `F₁ j ≠ F₂ j` and `x₁ ≠ x₂` ALLOWED), the Cain/Xu PHYSICAL routed stage
    `cainxuGidneyRoutedStageAtPhys … j` and the REVERSIBLE stage `reversibleStageAt m (n+1) (cGcPhysAnc
    w (n+1)) (cGcRevFamilyPhys …).family j` send `|F₁⟩⟨F₂|` to the SAME density.  At the PHYSICAL width
    `cainxuGidneyRoutedPhysDim w n m = m + ((n+1) + cGcPhysAnc w (n+1))`.

    The routed side is the genuine `Com`-level physical circuit — NEVER `EGate.toCom` (no decohering
    `mz`); the reversible side is `Com.embedU (control j (map_qubits (·+m) (Gate.toUCom …)))`.  Both
    reduce to the outer product of the per-branch images, matched value-by-value on the wires the
    circuits read (`routed_eq_glueBranch`).  This is the RHS-MATCH piece (G2) of the physical-width
    per-stage obligation `h_stage`; the remaining wall is G1 — the QPE-prefix support decomposition
    (lifting per-support-pair to the whole entangled prefix density by linearity of `c_eval`), NOT
    addressed here.  No resource claim. -/
theorem cainxuGidneyRoutedStageAtPhys_outer_eq_reversibleStageAt_on_encoded_work
    (w n numWin N a ainv0 m j : Nat) (x₁ x₂ : Nat) (F₁ F₂ : Nat → Bool)
    (hw : 0 < w) (hbw : numWin * w = n + 1) (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1))
    (h_inv0 : a * ainv0 % N = 1) (hjm : j < m) (hx₁ : x₁ < N) (hx₂ : x₂ < N)
    (hwork₁ : ∀ k, k < (n + 1) + cGcPhysAnc w (n + 1) →
        F₁ (m + k) = cGcEncodedState w (n + 1) numWin x₁ 0 k)
    (hwork₂ : ∀ k, k < (n + 1) + cGcPhysAnc w (n + 1) →
        F₂ (m + k) = cGcEncodedState w (n + 1) numWin x₂ 0 k) :
    c_eval (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)
        (f_to_vec (cainxuGidneyRoutedPhysDim w n m) F₁
          * (f_to_vec (cainxuGidneyRoutedPhysDim w n m) F₂)ᴴ)
      = c_eval (reversibleStageAt m (n + 1) (cGcPhysAnc w (n + 1))
            (cGcRevFamilyPhys w (n + 1) numWin N a ainv0 hw hbw (by omega) hN1 hN2 h_inv0).family j)
          (f_to_vec (cainxuGidneyRoutedPhysDim w n m) F₁
            * (f_to_vec (cainxuGidneyRoutedPhysDim w n m) F₂)ᴴ) := by
  have hN : 0 < N := by omega
  have hNW : N ≤ 2 ^ (n + 1) := by omega
  -- LHS: the physical routed stage acts as the syntactic routed EGate on each branch
  rw [cainxuGidneyRoutedStageAtPhys_outer_on_encoded_work w n numWin N a m j x₁ x₂ F₁ F₂
        hw hbw hN hNW hjm hx₁ hx₂ hwork₁ hwork₂]
  -- normalize the dimension `cainxuGidneyRoutedPhysDim w n m = m + physDim w n` on the whole goal
  show f_to_vec (m + physDim w n)
        (EGate.applyNat (routedStageAt m j w (n + 1) (cainxuRoutedPower N a m j)
          (modInv N (a ^ (2 ^ revIndex m j))) N numWin) F₁)
      * (f_to_vec (m + physDim w n)
        (EGate.applyNat (routedStageAt m j w (n + 1) (cainxuRoutedPower N a m j)
          (modInv N (a ^ (2 ^ revIndex m j))) N numWin) F₂))ᴴ
    = c_eval _ (f_to_vec (m + physDim w n) F₁ * (f_to_vec (m + physDim w n) F₂)ᴴ)
  -- RHS: unfold the reversible stage to the shifted-body control form, then STEP 2
  rw [revStage_unfold w n numWin N a ainv0 m j hw hbw hN1 hN2 h_inv0,
      c_eval_reversibleStage_toUCom_outer m (physDim w n) j
        (revBodyGate w n numWin N a ainv0 m j hw hbw (by omega) hN1 hN2 h_inv0)
        hjm
        (revBodyGate_wellTyped w n numWin N a ainv0 m j hw hbw hN1 hN2 h_inv0) F₁ F₂]
  -- match the two per-branch vectors
  rw [revBranch_vec_eq_routed w n numWin N a ainv0 m j x₁ F₁ hw hbw hN1 hN2 h_inv0 hjm hx₁ hwork₁,
      revBranch_vec_eq_routed w n numWin N a ainv0 m j x₂ F₂ hw hbw hN1 hN2 h_inv0 hjm hx₂ hwork₂]

end FormalRV.Audit.CainXu2026

-- ✅ the reversible stage unfolds to the shifted-body control form (family = padded
--    windowedModNEncodeGate at the physical width) and its body is well-typed:
#verify_clean FormalRV.Audit.CainXu2026.revStage_unfold
#verify_clean FormalRV.Audit.CainXu2026.revBodyGate_wellTyped
-- ✅ the reversible body's physical-width round-trip = the per-oracle power times the input:
#verify_clean FormalRV.Audit.CainXu2026.revBodyGate_roundTrip
-- ✅ the reversible body on the down-shifted work slice = the routed value (round-trip meets the
--    physical-width encoding bridge):
#verify_clean FormalRV.Audit.CainXu2026.revBody_on_workSlice
-- ✅ the per-branch routed = reversible-glue value match (QPE preserved; bit-1 multiplies; bit-0
--    identity), off-diagonal (independent split on F j):
#verify_clean FormalRV.Audit.CainXu2026.routed_eq_glueBranch
-- ✅ ★★ HELPER A / G2: the PHYSICAL routed stage's density action = `reversibleStageAt`'s on
--    encoded-work basis-PAIR outer products (cross-branch F₁ j ≠ F₂ j and x₁ ≠ x₂ allowed), at the
--    physical width; routed side NEVER via EGate.toCom.  Remaining wall = G1 (QPE-prefix support
--    decomposition), NOT addressed here:
#verify_clean FormalRV.Audit.CainXu2026.cainxuGidneyRoutedStageAtPhys_outer_eq_reversibleStageAt_on_encoded_work
