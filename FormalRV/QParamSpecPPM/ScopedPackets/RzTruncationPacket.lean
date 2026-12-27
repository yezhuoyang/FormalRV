import FormalRV.QParamSpecPPM.ScopedPackets.ScopedProgramComposition
import FormalRV.QParamSpecPPM.GateDictionary.RzDictionary

/-!
# Arbitrary-angle Rz truncation as a scoped packet

This module packages the arbitrary-angle Rz drop theorem as a scoped compilation packet. The policy is
explicitly `Synthesis.truncate`; an unresolved request is never silently interpreted as skip. The angle,
wire, program parameters and surrounding allocator state are arbitrary, and no VM resource is consumed by
this realization. Its nonzero `error` (`error_pos`) and unit amplification bounds are derived here
(`region`, `packet`), so structural composition needs no new channel proof at a loop or call;
`compilation`, `resolution` and `scoping` pin the compiler path.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.RzTruncationPacket

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ScopedProgramComposition FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RzDictionary (dropRz_error_at rz_channel_lipschitz_at)
open scoped Matrix.Norms.L2Operator

noncomputable def error (k : Nat) : ℝ := 2 * (Real.pi / (2 : ℝ) ^ k)

noncomputable def sourceCommand (dim q k : Nat) : BaseCom dim :=
  Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ k)) q)

theorem error_pos (k : Nat) : 0 < error k := by unfold error; positivity

theorem source (gs : GadgetEnv) (sf : Nat) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (off : Nat) (q k : GExpr) :
    SourceExecution.At gs (sf + 1) ae dim env off (.Rz q k)
      (sourceCommand dim (off + q.eval env ae) (k.eval env ae)) := fun _ ↦ rfl

/-- Unlike a generic full-register channel bound, this local rule proves nonamplification.
Consequently a run consisting of these leaves admits an additive error budget. -/
theorem region (dim D M cursor q k : Nat) (hq : q < D)
    (hD : D ≤ cursor) (hcursor : cursor ≤ M) (hM : M < dim) :
    ApproximateRegionComposition.Capsule dim D M cursor cursor Com.cskip
      (sourceCommand dim q k) id (error k) 1 1 1 := by
  have hqdim : q < dim := lt_of_lt_of_le hq (hD.trans (hcursor.trans (Nat.le_of_lt hM)))
  refine {
    ordered := le_refl _, record_after := hD, record_before := hcursor, syndrome_lt := hM
    lowering := ?_
    source_fresh := ?_
    commutes := fun _ _ _ ↦ rfl
    preserves_future := fun _ _ _ _ _ h ↦ h
    command_preserves := fun _ _ _ _ _ _ h ↦ h
    frame := fun _ _ _ _ ↦ rfl
    resource_local := fun U _ ↦ resourceLocal_id U
    error_nonneg := (error_pos k).le
    target_amp_nonneg := zero_le_one, ideal_amp_nonneg := zero_le_one
    junk_amp_nonneg := zero_le_one
    target_bound := fun _ _ ↦ by simp [c_eval]
    ideal_lipschitz := ?_
    junk_lipschitz := fun _ _ ↦ by simp }
  · intro ρ _
    simpa only [sourceCommand, error, id_eq, abs_neg,
      abs_of_pos (div_pos Real.pi_pos (pow_pos (by norm_num : (0 : ℝ) < 2) k))] using!
      dropRz_error_at dim q hqdim (-(Real.pi / (2 : ℝ) ^ k)) ρ
  · intro w hw
    simp only [sourceCommand, ComFresh, BaseUCom.Rz, BaseUCom.is_fresh]
    omega
  · intro σ τ
    simpa only [sourceCommand, id_eq, one_mul] using!
      rz_channel_lipschitz_at dim q hqdim (-(Real.pi / (2 : ℝ) ^ k)) σ τ

/-- Local packet for the explicit dropped request. The source record and all VM cursors
are unchanged. There is no closed-angle or maximum-depth assumption in the semantic rule. -/
theorem packet (gs : GadgetEnv) (sf : Nat) (cfg : Placement) (st : Cursor)
    (ae : ArrEnv) (dim : Nat) (env : VarEnv) (D M cursor : Nat) (q k : GExpr)
    (hq : cfg.dataOff.eval env ae + q.eval env ae < D)
    (hD : D ≤ cursor) (hcursor : cursor ≤ M) (hM : M < dim) :
    Packet gs (sf + 1) cfg st st ae dim env (cfg.dataOff.eval env ae) D M cursor cursor
      (.Rz q k) .nop Com.cskip
      (sourceCommand dim (cfg.dataOff.eval env ae + q.eval env ae) (k.eval env ae))
      id (error (k.eval env ae)) 1 1 1 :=
  ⟨source gs sf ae dim env _ q k, AllocatedAs.nop cfg st ae dim env,
    region dim D M cursor _ _ hq hD hcursor hM⟩

/-- A singleton source run uses the actual pending merger and final flush. -/
theorem compilation (q k : GExpr) :
    Circ.toQParamPPMAST (.Rz q k) =
      some (rotToPPM (.add (.lit 0) (.lit 0)) (rzRotSym q k)) := by
  simp [Circ.toQParamPPMAST, Circ.toPPMPending, PendingRun.empty, PendingRun.emptyAt,
    PendingRun.push, Circ.runDistinct, PendingRun.flush, PendingRun.flushAt,
    RzDictionary.merge_singleton, rotsToPPMFrom, QParamPPMAST.seqAll, QParamPPMAST.appS]

/-- An actual opaque request is discharged by the chosen policy. The syntax test is
explicit: exact Clifford/T leaves are not incorrectly claimed to disappear. -/
theorem resolution (q k : GExpr) (hopen : closedE (rzRotSym q k).exp = false) :
    Synthesis.resolve Synthesis.truncate
      (rotToPPM (.add (.lit 0) (.lit 0)) (rzRotSym q k)) = some .nop := by
  simp [rotToPPM, hopen, ppmRotSynth, Synthesis.resolve, Synthesis.truncate]

theorem scoping (gs : PPMGadgetEnv) (tf : Nat) :
    ScopedCalls.inlineCallsScoped gs (tf + 1) .nop = some (.nop, .lit 0) := rfl

#verify_clean error_pos
#verify_clean source
#verify_clean region
#verify_clean packet
#verify_clean compilation
#verify_clean resolution
#verify_clean scoping

end FormalRV.QParamSpecPPM.RzTruncationPacket
