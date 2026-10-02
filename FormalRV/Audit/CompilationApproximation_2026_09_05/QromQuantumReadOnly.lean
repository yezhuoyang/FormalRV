import FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantumGeometry

/-! Source-derived retained-record commutation conditions for recursive quantum assembly.
The local cleanup may write its own public outcome; earlier child outcomes remain untouched. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantumReadOnly

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open QromTargetParameters QromSourceCallFacts QromQuantumGeometry SourceWriteSupport
open ClosedQromData

theorem middle_supported (gs : GadgetEnv) (f dim dataEnd D : Nat) (p : Parameters)
    (env : VarEnv) (ae : ArrEnv) (h : Geometry dataEnd D p) (d : Nat)
    (hd : value p.depth = d+1) :
    Supported gs (f+1) ae dim env 0 (QromSourceSpine.middle p) (fun w ↦ w < dataEnd) := by
  have hw := local_wires h d hd env ae
  rw [QromSourceSpine.middle_pin]
  exact cx _ _ (by simpa using hw.1) (by simpa using hw.2.2.1)

theorem suffix_supported (gs : GadgetEnv) (f dim dataEnd D : Nat) (p : Parameters)
    (env : VarEnv) (ae : ArrEnv) (h : Geometry dataEnd D p) (d : Nat)
    (hd : value p.depth = d+1) :
    Supported gs (f+16) ae dim env 0 (QromSourceSpine.suffix p)
      (fun w ↦ w < dataEnd ∨ w = (QromSourceSpine.outcome p).eval env ae) := by
  have hw := local_wires h d hd env ae
  rw [QromSourceSpine.suffix_pin]
  unfold QromSourceSpine.correction
  repeat' first
  | apply Supported.seq
  | apply Supported.cif
  | apply SourceWriteSupport.cx
  | apply SourceWriteSupport.h
  | apply SourceWriteSupport.x
  | apply SourceWriteSupport.measure
  all_goals first
  | exact Or.inl (by simpa using hw.1)
  | exact Or.inl (by simpa using hw.2.1)
  | exact Or.inl (by simpa using hw.2.2.1)
  | exact Or.inr rfl

theorem call_readOnly (gs : GadgetEnv) (sf dim dataEnd D : Nat) (p : Parameters)
    (env : VarEnv) (ae : ArrEnv) (h : Geometry dataEnd D p)
    (hfound : gs.find lookup_source.name = some lookup_source)
    (hf : 16*value p.depth+17 ≤ sf) (r : Nat) (hr : dataEnd ≤ r)
    (hout : r < value p.cb ∨ value p.cb+(2^value p.depth-1) ≤ r) :
    ClassicalRead.ReadOnly r (ScopedProductionCore.sourceCommand gs sf ae dim env 0
      (.call lookup_source.name p.args MapExpr.idM)) := by
  apply (QromSourceSupport.call_supported gs hfound (value p.depth) sf dim dataEnd
    (supportParameters p) env ae p.args (evaluated_args p env ae) hf (source_fits h)).readOnly
  change ¬(r < dataEnd ∨ value p.cb ≤ r ∧ r < value p.cb+(2^value p.depth-1))
  omega

#verify_clean middle_supported
#verify_clean suffix_supported
#verify_clean call_readOnly

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantumReadOnly
