import FormalRV.QParamSpecPPM.PrimitiveRuns.RunCertificateProducer
import FormalRV.QParamSpecPPM.GateDictionary.SymbolicPauliExchange

/-!
# Clifford merging premises from the source-run checker

The executable source-run checker supplies every semantic premise of Clifford merging. Operand bounds and
distinctness establish the dictionary axes once, by induction over the admitted source syntax
(`dataAxis_iff`, `leaf_axes`, `leaf_distinct`, `admitted_axes`, `admitted_distinct`, `merge_inputs`).
The actual maximal run is accumulated and merged unchanged, and this module introduces no gate-by-gate
flushes; `compiled_at` is the compilation result.

The remaining `Ready` input consists of finite primitive-depth and physical resource obligations for that
actual merged output. Arbitrary-angle synthesis requires its own checked local approximation rule and is
not admitted by `Ready`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CheckedRunCompilation

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParam FormalRV.Descent
open FormalRV.QParamSpecPPM.RunCertificateProducer
open FormalRV.QParamSpecPPM.SymbolicPauliExchange

theorem dataAxis_iff (dim : Nat) (env : VarEnv) (ae : ArrEnv) (off : Nat)
    (P : List PFactorS) :
    DataAxis dim env ae off P ↔
      (∀ f ∈ P, f.reg = .q) ∧ (P.map (wire env ae off)).Nodup ∧
        (∀ f ∈ P, wire env ae off f < dim) :=
  ⟨fun h ↦ ⟨h.quantum, h.distinct, h.bounded⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- The finite gate dictionary establishes valid physical axes without asking
program clients to enumerate any of its rotation recipes. -/
theorem leaf_axes {dim : Nat} {env : VarEnv} {ae : ArrEnv} {off : Nat} {c : Circ}
    (h : GateDictionary.ValidRunLeaf dim env ae off c) :
    RotMergeSoundness.GoodRun (DataAxis dim env ae off) (rotations c) := by
  cases h <;>
    simp [RotMergeSoundness.GoodRun, rotations, Circ.runRots, gateRotsSym,
      xRotsSym, hRotsSym, cxRotsSym, cczRotsSym, rzRotSym, cpRungSym,
      dataAxis_iff, wire, PReg.offset, *]

theorem leaf_distinct {dim : Nat} {env : VarEnv} {ae : ArrEnv} {off : Nat} {c : Circ}
    (h : GateDictionary.ValidRunLeaf dim env ae off c) :
    DistinctValid (distinct c) env ae := by
  cases h <;> simp [DistinctValid, distinct, Circ.runDistinct, *]

/-- A whole checked run inherits only its own gates' real operand assumptions.
No distinctness between different source gates is manufactured. -/
theorem admitted_axes {dim : Nat} {env : VarEnv} {ae : ArrEnv} {off : Nat} {c : Circ}
    (h : Admitted dim env ae off c) :
    RotMergeSoundness.GoodRun (DataAxis dim env ae off) (rotations c) := by
  induction h with
  | leaf h => exact leaf_axes h
  | seq ha hb iha ihb =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact iha r hr
    · exact ihb r hr

theorem admitted_distinct {dim : Nat} {env : VarEnv} {ae : ArrEnv} {off : Nat} {c : Circ}
    (h : Admitted dim env ae off c) :
    DistinctValid (distinct c) env ae := by
  induction h with
  | leaf h => exact leaf_distinct h
  | seq ha hb iha ihb =>
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact iha p hp
    · exact ihb p hp

theorem merge_inputs (dim : Nat) (env : VarEnv) (ae : ArrEnv) (off : Nat)
    (c : Circ) (h : check dim env ae off c = true) :
    RotMergeSoundness.GoodRun (DataAxis dim env ae off) (rotations c) ∧
      RotMergeSoundness.AxesCommute (distinct c) (DataAxis dim env ae off) dim env ae off := by
  have ha := checked dim env ae off c h
  exact ⟨admitted_axes ha, axes_commute dim env ae off (distinct c) (admitted_distinct ha)⟩

/-- Actual maximal-run compilation, allocation and source interpretation, from
the executable input check and finite physical-resource obligations alone. -/
theorem compiled_at (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (base : GExpr) (c : Circ) (data : List Nat) (gs : GadgetEnv) (fuel : Nat)
    (hf : depth c ≤ fuel) (h : check dim env ae (cfg.dataOff.eval env ae) c = true)
    (hr : PrimitiveRunCertificate.Ready cfg st env ae dim base
      (RotMerge.mergeCliffords (distinct c) (rotations c)) data) :
    ∃ Cs,
      SourceExecution.At gs fuel ae dim env (cfg.dataOff.eval env ae) c Cs ∧
      Circ.toPPMPending (PendingRun.emptyAt base) c =
        some (.nop, ⟨rotations c, distinct c, base⟩) ∧
      AllocatedAs cfg st
        (PrimitiveRunAllocation.after cfg st (RotMerge.mergeCliffords (distinct c) (rotations c)))
        ae dim env (PendingRun.flush ⟨rotations c, distinct c, base⟩)
        (ExactRunComposition.commandFrom
          (PrimitiveRunCompiler.stageList cfg st env ae dim base (rotations c) (distinct c))
          Com.cskip) ∧
      PendingCertificate.Certificate dim ae (.closed base ⟨rotations c, distinct c, base⟩)
        env (cfg.dataOff.eval env ae) c (PendingRun.flush ⟨rotations c, distinct c, base⟩)
        (ExactRunComposition.cleanPool
          (PrimitiveRunCompiler.stageList cfg st env ae dim base (rotations c) (distinct c)))
        (ExactRunComposition.commandFrom
          (PrimitiveRunCompiler.stageList cfg st env ae dim base (rotations c) (distinct c))
          Com.cskip) Cs
        (ExactRunComposition.junkFrom
          (PrimitiveRunCompiler.stageList cfg st env ae dim base (rotations c) (distinct c))
          id) 0 := by
  obtain ⟨hg, hx⟩ := merge_inputs dim env ae (cfg.dataOff.eval env ae) c h
  obtain ⟨Cs, hs, hc, hp⟩ := RunCertificateProducer.compiled_at cfg st env ae dim base c
    data gs fuel hf h (DataAxis dim env ae (cfg.dataOff.eval env ae)) hg hx hr
  exact ⟨Cs, hs, hc, PrimitiveRunCompiler.allocated cfg st env ae dim base
    (rotations c) (distinct c) data hr, hp⟩

#verify_clean leaf_axes
#verify_clean leaf_distinct
#verify_clean admitted_axes
#verify_clean admitted_distinct
#verify_clean merge_inputs
#verify_clean compiled_at

end FormalRV.QParamSpecPPM.CheckedRunCompilation
