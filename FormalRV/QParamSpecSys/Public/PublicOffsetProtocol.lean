import FormalRV.QParamSpecSys.Public.PublicOffsetInterface
import FormalRV.QParamSpecSys.Public.PublicProtocolCoordinates
import FormalRV.QParamSpecSys.Public.PublicDecodedFromExecution

/-! Public record effects follow the same injective register relocation as the saved
execution. This rule preserves every declared decode, including pending outputs and
readiness timestamps, without checking the implementation again at its new addresses. -/
namespace FormalRV.QParamSpecSys.PublicOffsetProtocol
open FormalRV.System.SysProg Protocol PublicProtocolContract PublicOffsetInterface
set_option autoImplicit false

theorem clock_zero (before : State) : ClockTranslation.protocol 0 before = before := by
  have records : ClockTranslation.record 0 = id := by
    funext item
    cases item
    simp [ClockTranslation.record]
  have routes : ClockTranslation.route 0 = id := by funext item; cases item; rfl
  simp only [ClockTranslation.protocol, records, routes, List.map_id, Nat.add_zero]

theorem returned {source : GadgetInterfaceSpec.Declaration} {env : String → Nat}
    {finish : Nat} {before after : State} (quantum : Reg → Nat) (classical : CReg → Nat)
    (saved : Return source env finish before after) :
    Return (declaration env quantum classical source) env finish
      (IdentityTransport.protocol (RegisterOffset.frameRenaming quantum classical) before)
      (IdentityTransport.protocol (RegisterOffset.frameRenaming quantum classical) after) := by
  let rho := RegisterOffset.frameRenaming quantum classical
  have result := PublicProtocolCoordinates.returned rho.resource 0 saved
    (actual := declaration env quantum classical source) (toEnv := env)
    (RegisterOffset.record_keys env quantum classical source.reads)
    (RegisterOffset.record_keys env quantum classical source.writes)
    (RegisterOffset.record_keys env quantum classical source.decodes)
    (RegisterOffset.record_keys env quantum classical source.pending)
  simpa only [PublicProtocolCoordinates.state, clock_zero, Nat.add_zero] using result

theorem decoded {source : GadgetInterfaceSpec.Declaration} {env : String → Nat}
    {timing : SysParams} {start finish : Nat} {ops : List SysOp}
    (quantum : Reg → Nat) (classical : CReg → Nat)
    (saved : Certificate source timing env start finish ops) :
    (((ops.map (RegisterOffset.operation env quantum classical)).flatMap (decodedBy env)).eraseDups).Perm
      (recordKeys env (declaration env quantum classical source).decodes) := by
  let rho := RegisterOffset.frameRenaming quantum classical
  have images := IdentityTransport.resource_images (RegisterOffset.images env quantum classical ops)
  have exactKeys := PublicProtocolCoordinates.decoded_images rho.resource images
  have unique := (saved.decodesExact.nodup_iff).mp
    (PublicDecodedFromExecution.deduplicated_unique _)
  change List.Perm _ (recordKeys env (source.decodes.map _))
  rw [RegisterOffset.record_keys env quantum classical]
  apply List.perm_ext_iff_of_nodup
    (PublicDecodedFromExecution.deduplicated_unique _) (unique.map rho.classical_injective) |>.mpr
  intro key
  rw [List.mem_eraseDups, exactKeys, List.mem_map, List.mem_map]
  constructor <;> rintro ⟨old, present, equal⟩
  · exact ⟨old, saved.decodesExact.mem_iff.mp (List.mem_eraseDups.mpr present), equal⟩
  · exact ⟨old, List.mem_eraseDups.mp (saved.decodesExact.mem_iff.mpr present), equal⟩

/-- Full public record contract transport for a no-record-input gadget.
Record output identities are injective, so relocation cannot hide an SSA collision. -/
noncomputable def certificate {source : GadgetInterfaceSpec.Declaration} {env : String → Nat}
    {timing : SysParams} {start finish : Nat} {ops : List SysOp}
    (quantum : Reg → Nat) (classical : CReg → Nat)
    (saved : Certificate source timing env start finish ops)
    (noInputs : source.reads = []) (nonempty : ops ≠ []) :
    Certificate (declaration env quantum classical source) timing env start finish
      (ops.map (RegisterOffset.operation env quantum classical)) := by
  have entry : Entry source env start ⟨[], [], start⟩ := by
    refine ⟨?_, by simp, ?_, Nat.le_refl _⟩
    · simp [inputs, noInputs, recordKeys]
    · intro key member
      have present := saved.wellFormed.controls member
      simp [inputs, noInputs, recordKeys] at present
  obtain ⟨after, ran, post⟩ := saved.localRule _ entry
  let rho := RegisterOffset.frameRenaming quantum classical
  apply PublicProtocolFromExecution.close (wellFormed quantum classical saved.wellFormed)
    (by simp only [declaration, noInputs, List.map_nil]) (decoded quantum classical saved)
  · intro empty
    apply nonempty
    apply List.eq_nil_of_length_eq_zero
    simpa only [List.length_map, List.length_nil] using congrArg List.length empty
  · change run timing env _ (IdentityTransport.protocol rho ⟨[], [], start⟩) = _
    rw [IdentityTransport.protocol_run rho timing (RegisterOffset.images env quantum classical ops), ran]
    rfl
  · exact returned quantum classical post

#verify_clean clock_zero
#verify_clean returned
#verify_clean decoded
#verify_clean certificate
end FormalRV.QParamSpecSys.PublicOffsetProtocol
