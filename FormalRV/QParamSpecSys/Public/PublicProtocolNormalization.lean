import FormalRV.QParamSpecSys.Public.PublicProtocolCoordinates
import FormalRV.QParamSpecSys.Normalization.OperandNormalization

/-! Reuse an entire public record contract when closed operand arithmetic is kept
in the source. The same input/output records and readiness promises survive; no
record traffic is hidden and no callee execution is recomputed. -/
namespace FormalRV.QParamSpecSys.PublicProtocolNormalization
open FormalRV.System.SysProg Protocol PublicProtocolContract
set_option autoImplicit false

def certificate {declaration : GadgetInterfaceSpec.Declaration} {timing : SysParams}
    {env : String → Nat} {start finish : Nat} {ops : List SysOp}
    (saved : Certificate declaration timing env start finish
      (ops.map (OperandNormalization.operation env))) :
    Certificate declaration timing env start finish ops where
  wellFormed := saved.wellFormed
  coverage := by
    intro op member key touched
    apply saved.coverage (OperandNormalization.operation env op) (List.mem_map.mpr ⟨op, member, rfl⟩)
    have image := OperandNormalization.forward env op
    simpa only [ProtocolFraming.traffic, image.reads, image.writes,
      OperandNormalization.classical_fn, List.map_id] using touched
  decodesExact := by
    have decoded := PublicProtocolCoordinates.decoded_images OperandNormalization.identity.resource
      (IdentityTransport.resource_images (OperandNormalization.images env ops))
    change ops.flatMap (decodedBy env) =
      ((ops.map (OperandNormalization.operation env)).flatMap (decodedBy env)).map
        OperandNormalization.identity.classical at decoded
    rw [OperandNormalization.classical_fn, List.map_id] at decoded
    rw [decoded]
    exact saved.decodesExact
  localRule := by
    intro before entry
    obtain ⟨after, ran, post⟩ := saved.localRule before entry
    have moved := IdentityTransport.protocol_run OperandNormalization.identity timing
      (OperandNormalization.images env ops) before
    rw [ran] at moved
    exact ⟨after, by simpa only [OperandNormalization.protocol, Option.map_some] using moved, post⟩

#verify_clean certificate
end FormalRV.QParamSpecSys.PublicProtocolNormalization
