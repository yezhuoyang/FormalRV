import FormalRV.Examples.GE2021PreparationShared.CallerMemory
import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveSourceAssembly
import FormalRV.QParamSpecSys.SourceAssembly.SourceFamilyAssembly

/-! The six actual caller statements. Call sites retain the public contracts and the
source layout retains the parsed gadget body; no preparation instructions are copied. -/
namespace FormalRV.Examples.GE2021PreparationShared.CallerSource
open FormalRV.System.SysProg QParamSpecSys Materialize
open EncoderInput (env)
set_option autoImplicit false
set_option Elab.async false

def callTime (epoch : Nat) : Time := ⟨.lit epoch, .ns⟩

noncomputable def call (abase sbase epoch : Nat) :
    SourceServices.Block Input.timing RelocationInput.program.gadgets [] RelocationInput.fields
      (VerifiedResources.factoryDemand []) [] [] 0
      (.call "prepareYReturn" (RelocatedPublic.args abase sbase) (callTime epoch)) := by
  let child := RelocatedCall.child abase sbase epoch
  let saved := RelocatedCall.certificate abase sbase epoch
  let contract : PublicGadgetContract.Certificate (locals := []) (active := []) (offset := 0)
      (name := "prepareYReturn") (args := RelocatedPublic.args abase sbase) (time := callTime epoch)
      (gadget := RelocationInput.gadget) RelocationInput.interfaces child :=
    ⟨saved.authored, saved.named,
      ⟨saved.resources.proof, saved.resources.profile, saved.resources.named,
        saved.resources.admitted⟩,
      saved.memory, saved.routing, saved.protocol⟩
  exact PublicGadgetContract.close (by rfl) (by rfl) (by rfl) (by rfl) child contract

theorem call_actions (abase sbase epoch : Nat) :
    (call abase sbase epoch).actions = [.call (CallerMemory.summary abase sbase epoch)] := rfl

def gate (base epoch : Nat) : SysOp :=
  {kind := .gate1q 0, qubits := [⟨.anc, .lit base, none, none⟩], startAt := callTime epoch}

def release (base epoch : Nat) : SysOp :=
  {kind := .releaseAncilla (.lit 729),
    qubits := [⟨.anc, .lit base, some (.lit (base+728)), none⟩], startAt := callTime epoch}

def primitive (op : SysOp) (closed : opClosed [] op = true)
    (literal : instantiateOp [] 0 op = op) :
    SourceServices.Block Input.timing RelocationInput.program.gadgets [] RelocationInput.fields
      (VerifiedResources.factoryDemand []) [] [] 0 (.op op) :=
  PrimitiveSourceAssembly.block (ops := [op]) (by
    have source : Expands RelocationInput.program.gadgets [] [] [] 0 (.op op)
        [instantiateOp [] 0 op] := .op closed
    simpa only [literal] using source) rfl

def gateBlock (base epoch : Nat) := primitive (gate base epoch) (by rfl) (by
  change {gate base epoch with startAt := ⟨.lit (0+epoch), .ns⟩} = gate base epoch
  rw [Nat.zero_add]
  rfl)

def releaseBlock (base epoch : Nat) := primitive (release base epoch) (by rfl) (by
  change {release base epoch with startAt := ⟨.lit (0+epoch), .ns⟩} = release base epoch
  rw [Nat.zero_add]
  rfl)

def body : SysProg :=
  .seq (.call "prepareYReturn" (RelocatedPublic.args 17 13) (callTime 7))
    (.seq (.op (gate 17 11396327))
      (.seq (.op (release 17 11396367))
        (.seq (.call "prepareYReturn" (RelocatedPublic.args 30000 40000) (callTime 11396367))
          (.seq (.op (gate 30000 22792687)) (.op (release 30000 22792727))))))

theorem exact_body : RelocationInput.program.body = body := by rfl

noncomputable def block :
    SourceServices.Block Input.timing RelocationInput.program.gadgets [] RelocationInput.fields
      (VerifiedResources.factoryDemand []) [] [] 0 RelocationInput.program.body := by
  let source := SourceFamilyAssembly.sequence (call 17 13 7)
    (SourceFamilyAssembly.sequence (gateBlock 17 11396327)
      (SourceFamilyAssembly.sequence (releaseBlock 17 11396367)
        (SourceFamilyAssembly.sequence (call 30000 40000 11396367)
          (SourceFamilyAssembly.sequence (gateBlock 30000 22792687)
            (releaseBlock 30000 22792727)))))
  exact ⟨source.groups, source.actions, exact_body.symm ▸ source.layout, source.registry⟩

theorem actions : block.actions =
    [.call (CallerMemory.summary 17 13 7), .primitive (gate 17 11396327),
      .primitive (release 17 11396367), .call (CallerMemory.summary 30000 40000 11396367),
      .primitive (gate 30000 22792687), .primitive (release 30000 22792727)] := rfl

theorem six_actions : block.actions.length = 6 := by rw [actions]; rfl
theorem six_groups : block.groups.length = 6 := rfl

#verify_clean call
#verify_clean call_actions
#verify_clean primitive
#verify_clean gateBlock
#verify_clean releaseBlock
#verify_clean exact_body
#verify_clean block
#verify_clean actions
#verify_clean six_actions
#verify_clean six_groups
end FormalRV.Examples.GE2021PreparationShared.CallerSource
