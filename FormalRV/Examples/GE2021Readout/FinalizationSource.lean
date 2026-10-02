import FormalRV.Examples.GE2021Readout.ActiveExtractionSource
import FormalRV.Examples.GE2021Readout.PreparationSource

/-! The final five operations are taken from the compiled readout body, including its
explicit decoder input time and both ancilla releases. Only this fixed suffix is cached. -/
namespace FormalRV.Examples.GE2021Readout.FinalizationSource
open FormalRV.System.SysProg QParamSpecSys GE2021Round Resource Materialize
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000
set_option Elab.async false

def body := match PreparationSource.iteration with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ tail))))) => tail
  | _ => .skip

theorem source_suffix : ∃ maintenance,
    PreparationSource.iteration = .seq PreparationSource.allocation
      (.seq PreparationSource.plus (.seq PreparationSource.batches (.seq SurgerySource.loop
        (.seq ActiveExtractionSource.loop (.seq maintenance body))))) := ⟨_, rfl⟩

def bindings : Bindings :=
  [("rv_database",0), ("rv_recbase",0), ("rv_pabase",0), ("rv_synbase",0), ("i",0),
    ("dataBlocks",3), ("bits",1), ("gSep",1), ("pieceLen",1), ("pBase",0),
    ("wBase",0), ("numMults",0)]

sys_trace operations := materialize 30 bindings [] body

theorem materialized : materialize 30 bindings [] body = some operations := by rfl

theorem source : Expands [] bindings [] [] 0 body operations :=
  (materialize_sound materialized).2

def decoder : SysOp :=
  { SurgeryLeaf.op (.decodeSyndromeInput (.lit 27) (.lit 102375)) 29141640 [] with
    reads := [⟨.lit 0, .lit 19655, .syndrome⟩] }

def surgeryDecoder : SysOp :=
  { SurgeryLeaf.op (.decodeSyndrome (.lit 27)) 29256015 [] with
    reads := [⟨.lit 0, .lit 53, .c⟩] }

def measurement : SysOp :=
  { SurgeryLeaf.op (.measure 1) 29268015 [SurgeryLeaf.anc 0] with
    writes := [⟨.lit 196938, .lit 196938, .c⟩] }

def releaseMany : SysOp := SurgeryLeaf.op (.releaseAncilla (.lit 54)) 29268715
  [⟨.anc, .lit 1, some (.lit 54), none⟩]

def releaseOne : SysOp := SurgeryLeaf.op (.releaseAncilla (.lit 1)) 29268715 [SurgeryLeaf.anc 0]

def physical := [decoder, surgeryDecoder, measurement, releaseMany, releaseOne]

theorem normalized : NormalizedExecution.operations program.env operations = physical := by
  decide +kernel

theorem count : operations.length = 5 := by rfl

theorem completion : TextResourceAudit.completionNs Input.timing program.env physical ≤
    29268715 := by decide +kernel

#verify_clean source_suffix
#verify_clean materialized
#verify_clean source
#verify_clean normalized
#verify_clean count
#verify_clean completion
end FormalRV.Examples.GE2021Readout.FinalizationSource
