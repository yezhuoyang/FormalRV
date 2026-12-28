import FormalRV.QParamSpecPPM.ScopedPackets.ScopedProgramComposition
import FormalRV.QParamSpecPPM.Capsules.MeasurementCapsule

/-!
# Retained-record measurement packet

Ordinary retained-record measurement is the same operation in both languages. This module proves
that it consumes no private PPM record slot and that its identity resource map preserves every data
marginal (`identity_region`, `source`, `packet`). This leaf does not assert freshness of the source
record: that SSA obligation belongs to the checked source. Subsequent quantum-classical feed-forward
requires its own composition rule.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.MeasurementPacket

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ScopedProgramComposition FormalRV.QParamSpecPPM.Junk

/-- An unchanged source operation has identity resource junk. Source freshness, rather than
a quantum-channel premise, checks its separation from the virtual machine's private region. -/
theorem identity_region (dim D M lo hi : Nat) (C : BaseCom dim)
    (hlo : lo ≤ hi) (hD : D ≤ lo) (hhi : hi ≤ M) (hM : M < dim)
    (hf : ∀ w, D ≤ w → ComFresh w C) :
    ApproximateRegionComposition.Capsule dim D M lo hi C C id 0
      (ExactChannelBounds.factor C) (ExactChannelBounds.factor C) 1 := by
  have h : RegionComposition.Capsule dim D M lo hi C C id :=
    ⟨hlo, hD, hhi, hM, fun _ _ ↦ rfl, hf, fun _ _ _ ↦ rfl,
      fun _ _ _ _ _ h ↦ h, fun _ _ _ _ ↦ rfl, fun _ _ ↦ resourceLocal_id _⟩
  simpa only [one_mul] using ApproximateRegionComposition.of_exact h 1 (by norm_num)
    (fun _ _ ↦ by simp)

theorem source (gs : GadgetEnv) (sf : Nat) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (off : Nat) (q r : GExpr) :
    SourceExecution.At gs (sf + 1) ae dim env off (.measure q r)
      (MeasurementCapsule.command dim (off + q.eval env ae) (r.eval env ae)) := by
  intro reader
  rfl

/-- The logical record address is unshifted, as in the actual source and target interpreters.
Both logical wires must be below the private-resource boundary. -/
theorem packet (gs : GadgetEnv) (sf : Nat) (cfg : Placement) (st : Cursor)
    (ae : ArrEnv) (dim : Nat) (env : VarEnv) (D M cursor : Nat) (q r : GExpr)
    (hq : cfg.dataOff.eval env ae + q.eval env ae < D) (hr : r.eval env ae < D)
    (hD : D ≤ cursor) (hcursor : cursor ≤ M) (hM : M < dim) :
    Packet gs (sf + 1) cfg st st ae dim env (cfg.dataOff.eval env ae) D M cursor cursor
      (.measure q r) (.meas q r)
      (MeasurementCapsule.command dim (cfg.dataOff.eval env ae + q.eval env ae) (r.eval env ae))
      (MeasurementCapsule.command dim (cfg.dataOff.eval env ae + q.eval env ae) (r.eval env ae))
      id 0
      (ExactChannelBounds.factor
        (MeasurementCapsule.command dim (cfg.dataOff.eval env ae + q.eval env ae) (r.eval env ae)))
      (ExactChannelBounds.factor
        (MeasurementCapsule.command dim (cfg.dataOff.eval env ae + q.eval env ae) (r.eval env ae)))
        1 := by
  refine ⟨source gs sf ae dim env _ q r, MeasurementCapsule.allocated cfg st ae dim env q r,
    identity_region dim D M cursor cursor _ (le_refl _) hD hcursor hM ?_⟩
  intro w hw
  change w ≠ cfg.dataOff.eval env ae + q.eval env ae ∧
    BaseUCom.is_fresh w (BaseUCom.X (r.eval env ae) : BaseUCom dim) ∧ True
  exact ⟨by omega, (BaseUCom.fresh_X w _).1 (by omega), trivial⟩

#verify_clean identity_region
#verify_clean source
#verify_clean packet

end FormalRV.QParamSpecPPM.MeasurementPacket
