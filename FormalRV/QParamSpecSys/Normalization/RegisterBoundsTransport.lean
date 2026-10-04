import FormalRV.QParamSpecSys.Normalization.OperandNormalizationAdmission

/-! Transfer the canonical declared-register check through proven operand images. Physical
capacity and virtual register width remain different obligations. Every allocated, used,
released and workspace identity and every read/written classical identity is included. -/
namespace FormalRV.QParamSpecSys.RegisterBoundsTransport
open FormalRV.System.SysProg IdentityTransport
set_option autoImplicit false

def quantum (env : String → Nat) (totals : Totals) (key : Lifetimes.Key) : Bool :=
  match key.1 with
  | .data => key.2 < totals.data.eval env
  | .anc => key.2 < totals.ancilla.eval env
  | _ => false

def classical (env : String → Nat) (totals : Totals) (key : Protocol.RecordKey) : Bool :=
  key.2 < (match key.1 with | .c => totals.c.eval env | .syndrome => totals.syndrome.eval env)

theorem resourceImage {ren : ResourceTransport.Renaming} {fromEnv toEnv : String → Nat}
    {source target : SysOp}
    (images : ResourceTransport.OpImage ren fromEnv toEnv source target) (old new : Totals)
    (qFits : ∀ key, quantum fromEnv old key = true → quantum toEnv new (ren.qubit key) = true)
    (cFits : ∀ key, classical fromEnv old key = true → classical toEnv new (ren.classical key) = true)
    (accepted : VerifiedResources.withinDeclarations fromEnv old source = true) :
    VerifiedResources.withinDeclarations toEnv new target = true := by
  change ((Lifetimes.allocationKeys fromEnv source ++ Lifetimes.workspaceKeys fromEnv source ++
    Lifetimes.usedKeys fromEnv source ++ Lifetimes.releasedKeys fromEnv source).all
      (quantum fromEnv old) &&
    (Protocol.recordKeys fromEnv (source.reads ++ source.writes)).all
      (classical fromEnv old)) = true at accepted
  change ((Lifetimes.allocationKeys toEnv target ++ Lifetimes.workspaceKeys toEnv target ++
    Lifetimes.usedKeys toEnv target ++ Lifetimes.releasedKeys toEnv target).all
      (quantum toEnv new) &&
    (Protocol.recordKeys toEnv (target.reads ++ target.writes)).all (classical toEnv new)) = true
  have records : Protocol.recordKeys toEnv (target.reads ++ target.writes) =
      (Protocol.recordKeys fromEnv (source.reads ++ source.writes)).map ren.classical := by
    have equal := congrArg₂ List.append images.reads images.writes
    simpa only [Protocol.recordKeys, List.flatMap_append, List.map_append] using equal
  rw [images.allocation, images.work, images.used, images.release, records]
  simp only [← List.map_append, List.all_map, Bool.and_eq_true, List.all_eq_true] at accepted ⊢
  exact ⟨fun key member ↦ qFits key (accepted.1 key member),
    fun key member ↦ cFits key (accepted.2 key member)⟩

/-- Compatibility with register-preserving relocation uses the same bounds rule. -/
theorem image {ren : Renaming} {fromEnv toEnv : String → Nat} {source target : SysOp}
    (images : OpImage ren fromEnv toEnv source target) (old new : Totals)
    (qFits : ∀ key, quantum fromEnv old key = true → quantum toEnv new (ren.qubit key) = true)
    (cFits : ∀ key, classical fromEnv old key = true → classical toEnv new (ren.classical key) = true)
    (accepted : VerifiedResources.withinDeclarations fromEnv old source = true) :
    VerifiedResources.withinDeclarations toEnv new target = true :=
  resourceImage images.resource old new qFits cFits accepted

theorem normalized (env : String → Nat) (totals : Totals) (op : SysOp)
    (accepted : VerifiedResources.withinDeclarations env totals
      (OperandNormalization.operation env op) = true) :
    VerifiedResources.withinDeclarations env totals op = true :=
  image (OperandNormalization.backward env op) totals totals
    (fun key good ↦ by simpa only [OperandNormalization.qubit] using good)
    (fun key good ↦ by simpa only [OperandNormalization.classical] using good) accepted

theorem clock (env : String → Nat) (totals : Totals) (epoch : Nat) (op : SysOp) :
    VerifiedResources.withinDeclarations env totals (ClockTranslation.operation env epoch op) =
      VerifiedResources.withinDeclarations env totals op := rfl

#verify_clean image
#verify_clean resourceImage
#verify_clean normalized
#verify_clean clock
end FormalRV.QParamSpecSys.RegisterBoundsTransport
