import FormalRV.QParamSpecPPM.ScopedPackets.ScopedRunIntervals
import FormalRV.QParamSpecPPM.ScopedPackets.ScopedCheckedRunEndpoint

/-!
# Checked compact runs from scalar interval bounds

This module derives checked compact runs from scalar interval bounds. The source checker and the merger's
structural axis invariant establish every data-axis obligation (`merged_axes`, `data_valid`), and the
executable `backendCheck` (`backend_checked`) admits the surviving primitive depths. All private resource
obligations are then derived from actual compact prefix positions (`layout`), giving `correct`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedCheckedRunIntervals

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParam FormalRV.Descent
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RunCertificateProducer
open FormalRV.QParamSpecPPM.ScopedCheckedRun (merged items junk)
open FormalRV.QParamSpecPPM.ScopedRunAllocation (preparationCount)
open FormalRV.QParamSpecPPM.ScopedRunIntervals
open FormalRV.QParamSpecPPM.SymbolicPauliExchange
open FormalRV.QParamSpecPPM.RegionComposition (pool)

def backendCheck (c : Circ) : Bool :=
  (merged c).all (fun r ↦ closedE r.exp && decide (PrimitiveRotation.depth r ≤ 3))

theorem backend_checked (c : Circ) (h : backendCheck c = true) :
    ∀ r ∈ merged c, closedE r.exp = true ∧ PrimitiveRotation.depth r ≤ 3 := by
  simpa only [backendCheck, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] using! h

theorem merged_axes (D : Nat) (env : VarEnv) (ae : ArrEnv) (off : Nat) (c : Circ)
    (hc : check D env ae off c = true) :
    RotMergeSoundness.GoodRun (DataAxis D env ae off) (merged c) := by
  have hg := CheckedRunCompilation.admitted_axes (checked D env ae off c hc)
  have h2 := RotMergeSoundness.mergeRotsAux_good (distinct c) (DataAxis D env ae off)
    2 (rotations c).length (rotations c) hg
  exact RotMergeSoundness.mergeRotsAux_good (distinct c) (DataAxis D env ae off)
    1 _ _ h2

theorem data_valid (cfg : Placement) (env : VarEnv) (ae : ArrEnv) (D : Nat) (r : RotSym)
    (h : DataAxis D env ae (cfg.dataOff.eval env ae) r.axis) :
    PrimitiveRotation.DataValid cfg env ae D r := by
  have hw : ∀ f ∈ r.axis,
      wire env ae (cfg.dataOff.eval env ae) f = cfg.dataOff.eval env ae + f.qubit.eval env ae := by
    intro f hf
    simp only [wire, h.quantum f hf, PReg.offset]
  refine ⟨h.quantum, ?_, ?_⟩
  · have he := List.map_congr_left hw
    change (r.axis.map (fun f ↦ cfg.dataOff.eval env ae + f.qubit.eval env ae)).Nodup
    rw [← he]
    exact h.distinct
  · intro f hf
    rw [← hw f hf]
    exact h.bounded f hf

/-- Arbitrary start expressions are supported, so the same theorem serves
root runs and runs inside fresh call/loop scopes. -/
theorem layout (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim D : Nat) (base : GExpr) (c : Circ)
    (hc : check D env ae (cfg.dataOff.eval env ae) c = true)
    (hb : backendCheck c = true)
    (hda : D ≤ ancStart cfg env ae base)
    (har : ancStart cfg env ae base + preparationCount (merged c) ≤ recordStart cfg st env ae)
    (hrm : recordStart cfg st env ae + 3 * preparationCount (merged c) ≤ cfg.measAnc.eval env ae)
    (hm : cfg.measAnc.eval env ae < dim) :
    Layout cfg st env ae dim D base (merged c) := by
  have ha := merged_axes D env ae (cfg.dataOff.eval env ae) c hc
  exact of_intervals cfg st env ae dim D base (merged c) (backend_checked c hb)
    (fun r hr ↦ data_valid cfg env ae D r (ha r hr)) hda har hrm hm

/-- The root endpoint needs only two executable checks, fuel bounds, and the
four scalar inequalities for data, preparations, records, and workspace. -/
theorem correct (gs : GadgetEnv) (sf : Nat) (pgs : PPMGadgetEnv) (tf : Nat)
    (env : VarEnv) (ae : ArrEnv) (dim D : Nat) (ab mb ma : GExpr) (c : Circ)
    (hsf : depth c ≤ sf) (htf : (merged c).length + 16 ≤ tf)
    (hc : check D env ae 0 c = true) (hb : backendCheck c = true)
    (hda : D ≤ ab.eval env ae)
    (har : ab.eval env ae + preparationCount (merged c) ≤ mb.eval env ae)
    (hrm : mb.eval env ae + 3 * preparationCount (merged c) ≤ ma.eval env ae)
    (hm : ma.eval env ae < dim) :
    ∃ Cs : BaseCom dim,
      Circ.toQParamPPMAST c = some (PendingRun.flush ⟨rotations c, distinct c, .lit 0⟩) ∧
      PendingCompiler.SourceAt gs sf ae dim env 0 c Cs ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denoteExact pgs tf ae dim ab mb ma env
          (PendingRun.flush ⟨rotations c, distinct c, .lit 0⟩) = some actual ∧
        ApproxLowersUpToJunkOn
          (pool (ma.eval env ae) (mb.eval env ae)
            (mb.eval env ae + 3 * preparationCount (merged c))) actual Cs
          (junk ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ env ae dim (.lit 0) c) 0 := by
  have hl := layout ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ env ae dim D (.lit 0) c hc hb
    hda har hrm hm
  exact ScopedCheckedRunEndpoint.correct gs sf pgs tf env ae dim D (ma.eval env ae)
    (mb.eval env ae) (mb.eval env ae + 3 * preparationCount (merged c)) ab mb ma c (List.range D)
    hsf htf hc hl.ready (by omega) (by omega) hrm hm hl.clean hl.touched

#verify_clean backend_checked
#verify_clean merged_axes
#verify_clean data_valid
#verify_clean layout
#verify_clean correct

end FormalRV.QParamSpecPPM.ScopedCheckedRunIntervals
