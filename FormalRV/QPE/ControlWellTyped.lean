/-
  FormalRV.QPE.ControlWellTyped — generic well-typedness of `BaseUCom.control` and `controlled_R`.

  Low, reusable home (next to `control`/`controlled_R` in `Core.UnitaryOps`), so circuits outside
  GidneyInPlace (the two-register modexp ladder, QPE stages, …) can establish well-typedness of
  controlled sub-circuits WITHOUT importing GidneyInPlace.  These were previously only available inside
  `Shor.GidneyInPlace.QPE.Spec.QpeStageWellTyped`; they are purely generic (`Core`/`Framework` deps only).

  Reuse only: `BaseUCom.controlled_R`, `Rz_well_typed`, `CNOT_well_typed`, `CCX_well_typed`, `is_fresh`,
  `BaseUCom.control`, `UCom.WellTyped.{seq,app1}`.  No `sorry`/axioms/native_decide.
-/
import FormalRV.Core.UnitaryOps
import FormalRV.Verifier.ProofGate

namespace FormalRV.SQIRPort

open FormalRV.Framework

/-- The `controlled_R q t θ φ λ` decomposition is well-typed when `q ≠ t` and both are in range. -/
theorem controlled_R_well_typed {dim : Nat} (q t : Nat) (θ φ lam : ℝ)
    (hq : q < dim) (ht : t < dim) (hqt : q ≠ t) :
    UCom.WellTyped dim (BaseUCom.controlled_R q t θ φ lam) := by
  unfold BaseUCom.controlled_R
  refine UCom.WellTyped.seq (BaseUCom.Rz_well_typed _ q hq) ?_
  refine UCom.WellTyped.seq (BaseUCom.Rz_well_typed _ t ht) ?_
  refine UCom.WellTyped.seq (BaseUCom.CNOT_well_typed _ _ hq ht hqt) ?_
  refine UCom.WellTyped.seq (UCom.WellTyped.app1 ht) ?_
  refine UCom.WellTyped.seq (BaseUCom.CNOT_well_typed _ _ hq ht hqt) ?_
  exact UCom.WellTyped.app1 ht

/-- **`control q c` is well-typed** when `c` is well-typed, `q < dim`, and `q` is FRESH in `c`
    (`is_fresh q c` — the control qubit differs from every gate qubit of `c`).  Structural induction:
    `seq` distributes; `app1 (R …)` → `controlled_R_well_typed`; `app2 CNOT` → `CCX_well_typed`;
    `app3` vacuous. -/
theorem control_well_typed {dim : Nat} (q : Nat) (c : FormalRV.Framework.BaseUCom dim)
    (hq : q < dim) :
    BaseUCom.is_fresh q c → UCom.WellTyped dim c → UCom.WellTyped dim (BaseUCom.control q c) := by
  induction c with
  | seq c1 c2 ih1 ih2 =>
    intro hfresh hwt
    obtain ⟨hf1, hf2⟩ := hfresh
    cases hwt with
    | seq h1 h2 => exact UCom.WellTyped.seq (ih1 hf1 h1) (ih2 hf2 h2)
  | app1 u t =>
    intro hfresh hwt
    cases u with
    | R θ φ lam =>
      cases hwt with
      | app1 ht => exact controlled_R_well_typed q t θ φ lam hq ht hfresh
  | app2 u a b =>
    intro hfresh hwt
    cases u with
    | CNOT =>
      cases hwt with
      | app2 ha hb hab =>
        obtain ⟨hqa, hqb⟩ := hfresh
        exact BaseUCom.CCX_well_typed q a b hq ha hb hqa hqb hab
  | app3 u a b c => intro _ _; nomatch u

#verify_clean FormalRV.SQIRPort.controlled_R_well_typed
#verify_clean FormalRV.SQIRPort.control_well_typed

end FormalRV.SQIRPort
