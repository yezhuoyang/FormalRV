import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlExpanded

/-! Identify the expanded source gates with the already-proved arithmetic circuits.
The bridge reuses the original parsed call theorems and syntactic lowering injectivity. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlIdentification
open FormalRV.Framework FormalRV.QParamSpec.BasisRail

theorem gateCom_injective (dim : Nat) : Function.Injective (gateCom dim) := by
  intro g h eq
  induction g generalizing h <;> cases h <;>
    simp_all [gateCom, BaseUCom.X, BaseUCom.CNOT, BaseUCom.CCX, BaseUCom.H]
  aesop

#verify_clean gateCom_injective
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlIdentification

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlIdentification
open FormalRV.Framework FormalRV.BQAlgo FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.BasisRail (gateCom)
open FormalRV.QParamSpec.CorpusShor
open FormalRV.QParamSpec.CorpusShorRow.SlEmbed
open FormalRV.QParamSpec.CorpusShorRow.WireA
open ShorControlExpanded

def parameters (bits N a ainv control scratch : Nat) : VarEnv :=
  [("bits", bits), ("N", N), ("a", a), ("ainv", ainv),
    ("__cw", control), ("__anc", scratch)]

theorem adapter_call (bits N a ainv control scratch : Nat) :
    FormalRV.QParam.elabAt shGadgets [] 65 []
      (.call "encodeAdapter" [.lit bits] MapExpr.idM) =
    FormalRV.QParam.elabAt FormalRV.Audit.Vanilla.CtrlDescend.shGadgetsV [] 64
      (parameters bits N a ainv control scratch) (original .adapter).body := by
  qppm_kernel_rfl

theorem inPlace_call (bits N a ainv control scratch : Nat) :
    FormalRV.QParam.elabAt shGadgets [] 65 []
      (.call "modMulInPlace" [.lit bits, .lit N, .lit a, .lit ainv] MapExpr.idM) =
    FormalRV.QParam.elabAt FormalRV.Audit.Vanilla.CtrlDescend.shGadgetsV [] 64
      (parameters bits N a ainv control scratch) (original .inPlace).body := by
  qppm_kernel_rfl

/-- Reuse the already-proved parsed adapter gate identification. -/
theorem adapter_gate (bits N a ainv control scratch : Nat) :
    Circ.toGate (parameters bits N a ainv control scratch) (sourceBody .adapter) =
      encode_to_mult_adapter bits := by
  have old := slEmbed_toBaseCom_gateCom 0 [] _
    (slEmbed_of_straightLine _ (encodeAdapter_straightLine bits 54 [])) [] 0 _
    (encodeAdapter_toGate bits 54 [] [])
  rw [adapter_call bits N a ainv control scratch, gateShift_zero] at old
  have current := source_execution .adapter 0 0 (parameters bits N a ainv control scratch) []
  rw [gateShift_zero] at current
  exact gateCom_injective 0 (Option.some.inj (current.symm.trans old))

/-- Reuse the already-proved parsed multiplication gate identification. -/
theorem inPlace_gate (bits N a ainv control scratch : Nat) :
    Circ.toGate (parameters bits N a ainv control scratch) (sourceBody .inPlace) =
      modmult_inplace_candidate bits N a ainv := by
  have old := slEmbed_toBaseCom_gateCom 0 [] _
    (slEmbed_of_straightLine _ (modMulInPlace_straightLine bits N a ainv 41 [])) [] 0 _
    (modMulInPlace_toGate bits N a ainv 41 [] [])
  rw [inPlace_call bits N a ainv control scratch, gateShift_zero] at old
  have current := source_execution .inPlace 0 0 (parameters bits N a ainv control scratch) []
  rw [gateShift_zero] at current
  exact gateCom_injective 0 (Option.some.inj (current.symm.trans old))

#verify_clean adapter_call
#verify_clean inPlace_call
#verify_clean adapter_gate
#verify_clean inPlace_gate
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlIdentification
