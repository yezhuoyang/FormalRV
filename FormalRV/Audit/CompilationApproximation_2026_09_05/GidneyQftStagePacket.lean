import FormalRV.QParamSpecPPM.ScopedHCompilation
import FormalRV.QParamSpecPPM.MeasurementPacket
import FormalRV.QParamSpec.FromProg

/-!
The actual Gidney 2025 `gQftStage` is a Hadamard followed by an ordinary retained-record
measurement. Its compiler packet is the composition of those two reusable leaves. The record
expression remains exactly the parsed `mb`; it is not shifted by the private PPM record base.
This proves compilation of the gadget body, not an absent source specification or subsequent
classical feed-forward correlations in `gQftMeasure`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 200000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyQftStagePacket

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.ScopedProgramComposition
open FormalRV.QParamSpecPPM.Junk

/- The same checked parser and reflector used by `prog_env`, selecting one unit before
compiling its Lean data. Unrelated gadget bodies need no generated code for this smoke proof. -/
open Lean Lean.Elab.Command in
elab "gidney_qft_stage_source " nm:ident : command => do
  let src ← liftM (m := IO)
    (FormalRV.QParamSpec.Core.SourceLoad.loadProg "FormalRV/Audit/Gidney2025/Gidney2025.prog")
  let .ok file := Exercise.Parser.parseChecked src
    | throwError "Gidney source failed the existing checked parser"
  let some selected := file.env.find? (·.name == "gQftStage")
    | throwError "gQftStage is absent from the parsed Gidney source"
  liftTermElabM do
    Lean.addAndCompile (.defnDecl {
      name := (← getCurrNamespace) ++ nm.getId
      levelParams := []
      type := mkConst ``GadgetDef
      value := toExpr selected
      hints := .abbrev
      safety := .safe })

gidney_qft_stage_source selected

def source : Circ := selected.body

def qubit : GExpr := .add (.var "base") (.var "k")
def record : GExpr := .var "mb"

theorem source_present : selected.name = "gQftStage" := rfl

#verify_clean source_present

theorem source_shape : source = .seq (.H qubit) (.measure qubit record) := rfl

#verify_clean source_shape

def raw : QParamPPMAST :=
  .app (HCompilation.axisBlock (.lit 0) qubit) (.meas qubit record)

def target : QParamPPMAST :=
  .app (ScopedHCompilation.block qubit (.lit 0) (.lit 1) (.lit 2)) (.meas qubit record)

theorem compilation : Circ.toQParamPPMAST source = some raw := by
  rw [source_shape]
  rfl

#verify_clean compilation

theorem scoping : ScopedCalls.inlineCallsScoped [] 32 raw = some (target, .lit 3) := by
  decide

#verify_clean scoping

noncomputable def measurement (cfg : Placement) (env : VarEnv) (ae : ArrEnv) (dim : Nat) :
    BaseCom dim :=
  MeasurementCapsule.command dim (cfg.dataOff.eval env ae + qubit.eval env ae)
    (record.eval env ae)

noncomputable def command (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) : BaseCom dim :=
  Com.useq (HCompilation.command cfg st env ae dim (.lit 0) qubit) (measurement cfg env ae dim)

noncomputable def ideal (cfg : Placement) (env : VarEnv) (ae : ArrEnv) (dim : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H (cfg.dataOff.eval env ae + qubit.eval env ae)))
    (measurement cfg env ae dim)

noncomputable def junk (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) : DensityMat dim → DensityMat dim :=
  HCompilation.junk cfg st env ae dim (.lit 0)

noncomputable def targetAmp (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) : ℝ :=
  ExactChannelBounds.factor (measurement cfg env ae dim) *
    ExactChannelBounds.factor (HCompilation.command cfg st env ae dim (.lit 0) qubit)

noncomputable def junkAmp (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) : ℝ :=
  ApproximateHRegion.junkFactor dim (cfg.ancBase.eval env ae)
    (cfg.mBase.eval env ae + st.base.eval env ae)

noncomputable def idealAmp (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) : ℝ :=
  ExactChannelBounds.factor (measurement cfg env ae dim) *
    (junkAmp cfg st env ae dim * ExactChannelBounds.factor
      (Com.embedU (BaseUCom.H (cfg.dataOff.eval env ae + qubit.eval env ae)) : BaseCom dim))

private theorem seq_identity {gs : GadgetEnv} {sf : Nat} {cfg : Placement}
    {s0 s1 s2 : Cursor} {ae : ArrEnv} {dim : Nat} {env : VarEnv} {off D M a b c : Nat}
    {src1 src2 : Circ} {tgt1 tgt2 : QParamPPMAST} {P1 P2 S1 S2 : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {K1 K2 L1 L2 B : ℝ}
    (h1 : Packet gs sf cfg s0 s1 ae dim env off D M a b src1 tgt1 P1 S1 J 0 K1 L1 B)
    (h2 : Packet gs sf cfg s1 s2 ae dim env off D M b c src2 tgt2 P2 S2 id 0 K2 L2 1) :
    Packet gs (sf + 1) cfg s0 s2 ae dim env off D M a c (.seq src1 src2) (.app tgt1 tgt2)
      (Com.useq P1 P2) (Com.useq S1 S2) J 0 (K2 * K1) (L2 * L1) B := by
  simpa only [mul_zero, zero_mul, add_zero, one_mul, Function.id_comp] using h1.seq h2

/-- All client premises concern evaluated data/record addresses and the private allocation.
The measurement preserves the H leaf's final cursor and adds no private record reservation. -/
theorem packet (gadgets : GadgetEnv) (sf : Nat) (cfg : Placement) (st : Cursor)
    (env : VarEnv) (ae : ArrEnv)
    (dim D : Nat)
    (hq : cfg.dataOff.eval env ae + qubit.eval env ae < D)
    (hr : record.eval env ae < D)
    (hda : D ≤ cfg.ancBase.eval env ae)
    (har : cfg.ancBase.eval env ae + 3 ≤ cfg.mBase.eval env ae + st.base.eval env ae)
    (hrm : cfg.mBase.eval env ae + st.base.eval env ae + 9 ≤ cfg.measAnc.eval env ae)
    (hm : cfg.measAnc.eval env ae < dim) :
    Packet gadgets (sf + 1 + 1) cfg st (HCompilation.after cfg st) ae dim env
      (cfg.dataOff.eval env ae) D (cfg.measAnc.eval env ae)
      (cfg.mBase.eval env ae + st.base.eval env ae)
      (cfg.mBase.eval env ae + st.base.eval env ae + 9) source target
      (command cfg st env ae dim) (ideal cfg env ae dim) (junk cfg st env ae dim) 0
      (targetAmp cfg st env ae dim) (idealAmp cfg st env ae dim) (junkAmp cfg st env ae dim) := by
  have hh := ScopedHCompilation.packet gadgets sf cfg st env ae dim D (.lit 0) qubit
    (.lit 0) (.lit 1) (.lit 2) rfl rfl rfl hq (by simpa only [nexpr_eval, Nat.add_zero] using hda)
    (by simpa only [nexpr_eval, Nat.add_zero] using har) hrm hm
  have hm' := MeasurementPacket.packet gadgets sf cfg (HCompilation.after cfg st) ae dim env
    D (cfg.measAnc.eval env ae) (cfg.mBase.eval env ae + st.base.eval env ae + 9)
    qubit record hq hr (by omega) hrm hm
  rw [source_shape]
  exact seq_identity hh hm'

#verify_clean packet

/-- Actual parsed source, actual compiler result, and actual scoped execution. This is a
zero-error compilation statement on the explicit clean pool, not a source-algorithm theorem. -/
theorem compiled (gadgets : GadgetEnv) (ae : ArrEnv) (env : VarEnv) (dim D : Nat)
    (ab mb ma : GExpr)
    (hq : qubit.eval env ae < D) (hr : record.eval env ae < D)
    (hda : D ≤ ab.eval env ae) (har : ab.eval env ae + 3 ≤ mb.eval env ae)
    (hrm : mb.eval env ae + 9 ≤ ma.eval env ae) (hm : ma.eval env ae < dim) :
    Circ.toQParamPPMAST source = some raw ∧
      PendingCompiler.SourceAt gadgets 2 ae dim env 0 source
        (ideal ⟨ab, mb, ma, .lit 0⟩ env ae dim) ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denoteExact [] 32 ae dim ab mb ma env raw = some actual ∧
        ApproxLowersUpToJunkOn (RegionComposition.pool (ma.eval env ae)
          (mb.eval env ae) (mb.eval env ae + 9)) actual
          (ideal ⟨ab, mb, ma, .lit 0⟩ env ae dim)
          (junk ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ env ae dim) 0 := by
  have hp := packet gadgets 0 ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ env ae dim D
    (by simpa only [nexpr_eval, Nat.zero_add] using hq) hr hda
    (by simpa only [nexpr_eval, Nat.add_zero] using har)
    (by simpa only [nexpr_eval, Nat.add_zero] using hrm) hm
  simpa only [nexpr_eval, Nat.add_zero] using
    hp.correct [] 32 (.lit 3) compilation scoping

#verify_clean compiled

def witnessEnv : VarEnv := [("base", 0), ("k", 0), ("mb", 1)]

/-- A concrete admitted layout retains record 1, prepares ancillas 2–4, uses private
records 5–13, and places the parity workspace at 14. -/
theorem nonvacuous :
    qubit.eval witnessEnv [] < 2 ∧ record.eval witnessEnv [] < 2 ∧
      2 + 3 ≤ 5 ∧ 5 + 9 ≤ 14 ∧ 14 < 15 := by
  decide

#verify_clean nonvacuous

end FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyQftStagePacket
