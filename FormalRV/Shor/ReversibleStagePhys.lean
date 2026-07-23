/-
  FormalRV.Shor.ReversibleStagePhys — the REVERSIBLE-side basis / outer-product action of a QPE
  `control j` stage whose body is a `map_qubits (·+m)`-shifted `Gate.toUCom`, at an arbitrary physical
  work width `bits + anc`.  Helper-A / G2 lower layer (Shor level, Audit-free).
  ════════════════════════════════════════════════════════════════════════════════════════════

  `MeasuredQPECircuit.reversibleStageAt m n anc f j = Com.embedU (control j (qpeOracle m n anc f j))`
  with `qpeOracle m n anc f k = map_qubits (fun q => m+q) (f (revIndex m k))`.  When the QPE oracle
  family is the padded reversible modular-multiplier family, each `f (revIndex m j)` is a
  `Gate.toUCom dim' g` for a concrete gate `g` at the physical work width `dim' = bits + anc`.

  We prove, purely from unitary/basis semantics:

    * `uc_eval_reversibleStage_toUCom_on_basis` — the `uc_eval` of `control j (map_qubits (·+m)
      (Gate.toUCom dim' g))` acts on a computational basis state `f_to_vec (m+dim') F` as
      `if F j then f_to_vec (m+dim') (glueShift m dim' g F) else f_to_vec (m+dim') F`, where the glued
      state is `F` on the QPE register `[0,m)` and `Gate.applyNat g` of the down-shifted work slice on
      `[m, m+dim')`.  (Off-diagonal-ready: the two split conditions `F₁ j` / `F₂ j` are independent.)

    * `c_eval_reversibleStage_toUCom_outer` — lifts that to the OFF-DIAGONAL density outer product
      `|F₁⟩⟨F₂|` (split independently on `F₁ j` and `F₂ j`; `F₁ j ≠ F₂ j` allowed).

  Proof route (the direct proj-decomposition, NOT a `shiftGate`-toUCom unitary bridge): the shifted
  body factors through the control register via `PadEquivBridge.uc_eval_map_qubits_shift_kron_basis_
  control_vec` (kron split of `f_to_vec (m+dim') F`, with `f_to_vec m F` the control-side basis state)
  and `Arithmetic.uc_eval_toUCom_acts_on_basis`; the `control j` wrap is peeled via
  `uc_eval_control_eq_proj_decomp` (with `is_fresh_map_qubits_shift` since `j < m`) and the
  `pad_u proj0/1_on_f_to_vec` projector lemmas.  NO `EGate.toCom`.

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean`).
-/
import FormalRV.Shor.MeasuredQPECircuit
import FormalRV.Shor.ControlledMeasuredOracle
import FormalRV.Shor.MeasuredStageCoherence
import FormalRV.QPE.PhaseKickback.PadEquivBridge
import FormalRV.QPE.PhaseKickback.ShiftedCascade
import FormalRV.Verifier

namespace FormalRV.Shor.ReversibleStagePhys

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.SQIRPort
open FormalRV.BQAlgo
open FormalRV.Shor.MeasuredQPECircuit
open FormalRV.Shor.MeasuredStageCoherence (conj_outer_product₂)
open Matrix

/-- The glued image of a `+m`-shifted body `Gate.toUCom dim' g` on `F`: unchanged on the QPE register
    `[0,m)`, and `Gate.applyNat g` of the down-shifted work slice on `[m, m+dim')`. -/
def glueShift (m dim' : Nat) (g : Gate) (F : Nat → Bool) : Nat → Bool :=
  fun q => if q < m then F q else Gate.applyNat g (fun k => F (m + k)) (q - m)

/-- `glueShift` agrees with `F` on the QPE register `[0,m)`. -/
theorem glueShift_lt (m dim' : Nat) (g : Gate) (F : Nat → Bool) (q : Nat) (hq : q < m) :
    glueShift m dim' g F q = F q := by
  simp only [glueShift, if_pos hq]

/-! ## §1. STEP 1(a) — the shifted body's basis action factors to `glueShift`. -/

/-- **The `+m`-shifted reversible body on a basis state.**  `uc_eval (map_qubits (·+m) (toUCom dim' g))`
    sends `f_to_vec (m+dim') F` to `f_to_vec (m+dim') (glueShift m dim' g F)`: the control register
    `[0,m)` is untouched (`glueShift = F` there), the work register gets `Gate.applyNat g` of the
    down-shifted slice. -/
theorem uc_eval_mapShift_toUCom_on_basis (m dim' : Nat) (g : Gate)
    (h_wt : Gate.WellTyped dim' g) (F : Nat → Bool) :
    Framework.uc_eval (map_qubits (fun q => m + q) (Gate.toUCom dim' g) : Framework.BaseUCom (m + dim'))
        * f_to_vec (m + dim') F
      = f_to_vec (m + dim') (glueShift m dim' g F) := by
  -- kron-split the control register off the front
  rw [f_to_vec_kron_split m dim' F]
  -- `f_to_vec m F` IS the control-side basis state at index `funbool_to_nat m F`
  have hbv : f_to_vec m F
      = FormalRV.Framework.basis_vector (2 ^ m)
          (⟨funbool_to_nat m F, funbool_to_nat_lt m F⟩ : Fin (2 ^ m)).val := rfl
  rw [hbv]
  -- factor the shifted body through the control-side basis state
  rw [FormalRV.SQIRPort.uc_eval_map_qubits_shift_kron_basis_control_vec
        (Gate.toUCom dim' g)
        (FormalRV.BQAlgo.wellTyped_toUCom_of_Gate_WellTyped dim' g h_wt)
        ⟨funbool_to_nat m F, funbool_to_nat_lt m F⟩ (f_to_vec dim' (fun j => F (m + j)))]
  rw [← hbv]
  -- the local body acts on the down-shifted work slice
  rw [FormalRV.BQAlgo.uc_eval_toUCom_acts_on_basis dim' g h_wt (fun j => F (m + j))]
  -- reassemble the kron product as `f_to_vec (m+dim') (glueShift …)`
  rw [f_to_vec_kron_split m dim' (glueShift m dim' g F)]
  congr 1
  · exact f_to_vec_congr m _ _ (fun i hi => (glueShift_lt m dim' g F i hi).symm)
  · exact f_to_vec_congr dim' _ _ (fun j _ => by
      simp only [glueShift, if_neg (show ¬ m + j < m by omega), Nat.add_sub_cancel_left])

/-! ## §2. STEP 1 — the `control j`-wrapped reversible stage's basis action. -/

/-- **★ STEP 1: THE REVERSIBLE STAGE'S BASIS ACTION ★** — for a control qubit `j < m` and body
    `Gate.toUCom dim' g` shifted to the work register `[m, m+dim')`, the reversible QPE stage
    `control j (map_qubits (·+m) (Gate.toUCom dim' g))` acts on a computational basis state
    `f_to_vec (m+dim') F` as `if F j then f_to_vec (m+dim') (glueShift m dim' g F) else f_to_vec
    (m+dim') F`.  Both the control decomposition and the shifted-body factorization are pure
    unitary/basis semantics — NO `EGate.toCom`. -/
theorem uc_eval_reversibleStage_toUCom_on_basis (m dim' j : Nat) (g : Gate)
    (hj : j < m) (h_wt : Gate.WellTyped dim' g) (F : Nat → Bool) :
    Framework.uc_eval
        (Framework.BaseUCom.control j (map_qubits (fun q => m + q) (Gate.toUCom dim' g))
          : Framework.BaseUCom (m + dim'))
        * f_to_vec (m + dim') F
      = if F j then f_to_vec (m + dim') (glueShift m dim' g F) else f_to_vec (m + dim') F := by
  have hjmd : j < m + dim' := by omega
  -- peel the control off via the projector decomposition
  rw [FormalRV.SQIRPort.uc_eval_control_eq_proj_decomp j
        (map_qubits (fun q => m + q) (Gate.toUCom dim' g) : Framework.BaseUCom (m + dim'))
        hjmd
        (FormalRV.SQIRPort.is_fresh_map_qubits_shift (Gate.toUCom dim' g) hj)
        (FormalRV.SQIRPort.wellTyped_map_qubits_shift (Gate.toUCom dim' g)
          (FormalRV.BQAlgo.wellTyped_toUCom_of_Gate_WellTyped dim' g h_wt)),
      Matrix.add_mul,
      Matrix.mul_assoc (pad_u (m + dim') j proj1)
        (Framework.uc_eval (map_qubits (fun q => m + q) (Gate.toUCom dim' g)
          : Framework.BaseUCom (m + dim'))) (f_to_vec (m + dim') F),
      uc_eval_mapShift_toUCom_on_basis m dim' g h_wt F,
      pad_u_proj0_on_f_to_vec (m + dim') j hjmd F,
      pad_u_proj1_on_f_to_vec (m + dim') j hjmd (glueShift m dim' g F),
      glueShift_lt m dim' g F j hj]
  by_cases hfj : F j <;> simp [hfj]

/-! ## §3. STEP 2 — the OFF-DIAGONAL outer-product action of the reversible stage. -/

/-- **★ STEP 2: THE REVERSIBLE STAGE ON AN OFF-DIAGONAL OUTER PRODUCT ★** — the density embedding of
    `control j (map_qubits (·+m) (Gate.toUCom dim' g))` maps `|F₁⟩⟨F₂|` to the outer product of the
    per-branch STEP-1 images.  The two branch conditions `F₁ j` and `F₂ j` are split INDEPENDENTLY —
    `F₁ j ≠ F₂ j` (QPE cross-branch coherence) is allowed.  Via `c_eval_embedU` +
    `conj_outer_product₂` + STEP 1 twice. -/
theorem c_eval_reversibleStage_toUCom_outer (m dim' j : Nat) (g : Gate)
    (hj : j < m) (h_wt : Gate.WellTyped dim' g) (F₁ F₂ : Nat → Bool) :
    c_eval
        (Com.embedU (Framework.BaseUCom.control j (map_qubits (fun q => m + q) (Gate.toUCom dim' g))
          : Framework.BaseUCom (m + dim')))
        (f_to_vec (m + dim') F₁ * (f_to_vec (m + dim') F₂)ᴴ)
      = (if F₁ j then f_to_vec (m + dim') (glueShift m dim' g F₁) else f_to_vec (m + dim') F₁)
        * (if F₂ j then f_to_vec (m + dim') (glueShift m dim' g F₂) else f_to_vec (m + dim') F₂)ᴴ := by
  rw [c_eval_embedU,
      conj_outer_product₂
        (Framework.uc_eval (Framework.BaseUCom.control j (map_qubits (fun q => m + q)
          (Gate.toUCom dim' g)) : Framework.BaseUCom (m + dim')))
        (f_to_vec (m + dim') F₁) (f_to_vec (m + dim') F₂),
      uc_eval_reversibleStage_toUCom_on_basis m dim' j g hj h_wt F₁,
      uc_eval_reversibleStage_toUCom_on_basis m dim' j g hj h_wt F₂]

end FormalRV.Shor.ReversibleStagePhys

-- ✅ STEP 1: the reversible QPE stage (`control j` of the `+m`-shifted `Gate.toUCom dim' g`) acts on a
--    computational basis state as `if F j then f_to_vec (glueShift …) else f_to_vec F` (proj-decomp +
--    map_qubits kron factorization; NO EGate.toCom):
#verify_clean FormalRV.Shor.ReversibleStagePhys.uc_eval_mapShift_toUCom_on_basis
#verify_clean FormalRV.Shor.ReversibleStagePhys.uc_eval_reversibleStage_toUCom_on_basis
-- ✅ STEP 2: the reversible stage on an OFF-DIAGONAL outer product `|F₁⟩⟨F₂|` (F₁ j ≠ F₂ j allowed;
--    independent split on F₁ j / F₂ j; via c_eval_embedU + conj_outer_product₂ + STEP 1 twice):
#verify_clean FormalRV.Shor.ReversibleStagePhys.c_eval_reversibleStage_toUCom_outer
