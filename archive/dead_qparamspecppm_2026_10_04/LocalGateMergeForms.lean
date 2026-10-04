import FormalRV.QParamSpecPPM.CXCompilerSyntax
import FormalRV.QParamSpecPPM.ScopedCheckedRun

/-! Symbolic normal forms of the existing Clifford merger, for reusable local certificates.
These are syntax theorems. Quantum operand distinctness is still checked by the run producer. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace FormalRV.QParamSpecPPM.LocalGateMergeForms

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent

def ccx (a b t : GExpr) : List RotSym :=
  [⟨false, .lit 2, [⟨t,.z,.q⟩]⟩, ⟨false, .lit 2, [⟨t,.x,.q⟩]⟩,
    ⟨false, .lit 1, [⟨t,.z,.q⟩]⟩] ++ cczRotsSym a b t ++
      [⟨false, .lit 2, [⟨t,.x,.q⟩]⟩, ⟨false, .lit 2, [⟨t,.z,.q⟩]⟩]

theorem merged_ccx (a b t : GExpr) : ScopedCheckedRun.merged (.CCX a b t) = ccx a b t := by
  simp [ScopedCheckedRun.merged, RunCertificateProducer.rotations,
    RunCertificateProducer.distinct, Circ.runRots, Circ.runDistinct, gateRotsSym,
    hRotsSym, cczRotsSym, ccx, RotMerge.mergeCliffords, RotMerge.mergeRotsAtDepth,
    RotMerge.mergeRotsAux, RotMerge.findPartner, RotMerge.mergeableAt,
    PauliAlgebra.commutesDExact, PauliAlgebra.commutesD?, PauliAlgebra.factorAntiD?,
    PauliAlgebra.sameWireD?, closedE, nexpr_eval]

theorem merged_h (q : GExpr) : ScopedCheckedRun.merged (.H q) = hRotsSym q := by
  simp [ScopedCheckedRun.merged, RunCertificateProducer.rotations,
    RunCertificateProducer.distinct, Circ.runRots, Circ.runDistinct,
    hRotsSym, RotMerge.mergeCliffords, RotMerge.mergeRotsAtDepth,
    RotMerge.mergeRotsAux, RotMerge.findPartner, RotMerge.mergeableAt,
    PauliAlgebra.commutesDExact, PauliAlgebra.commutesD?, PauliAlgebra.factorAntiD?,
    PauliAlgebra.sameWireD?, closedE, nexpr_eval]

theorem merged_cx (c t : GExpr) : ScopedCheckedRun.merged (.CX c t) = cxRotsSym c t :=
  CXCompilerCertificate.merge_cx _ _ _

theorem merged_x (q : GExpr) : ScopedCheckedRun.merged (.X q) = xRotsSym q := by
  simp [ScopedCheckedRun.merged, RunCertificateProducer.rotations,
    RunCertificateProducer.distinct, Circ.runRots, Circ.runDistinct, gateRotsSym,
    xRotsSym, RotMerge.mergeCliffords, RotMerge.mergeRotsAtDepth,
    RotMerge.mergeRotsAux, RotMerge.findPartner, RotMerge.mergeableAt, closedE, nexpr_eval]

#verify_clean merged_ccx
#verify_clean merged_h
#verify_clean merged_cx
#verify_clean merged_x

end FormalRV.QParamSpecPPM.LocalGateMergeForms
