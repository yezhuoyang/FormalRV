import FormalRV.Examples.NestedCompactRouting.FullAdmission
import FormalRV.Examples.CompactGuardedFrames.FastNamedAdmission
import FormalRV.Examples.CompactGuardedFrames.NamedSerialAdmission
import FormalRV.Verifier.ProofSharing

/-! Instantiate existing resource theorems without rebuilding any iteration or callee proof.
The nested instances include the actual file's machine, upper/lower specs, canonical VM
admission and SSA. The guarded instances cover every path using whole-call boundaries.
The sharing gate bounds each proof body and requires the same saved theorem at every scale.
No source materializer, simulator, or resource checker runs on the large iteration counts.
-/
namespace FormalRV.Examples.HierarchicalScalability
open NestedCompactRouting CompactGuardedFrames
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def nestedEmpty := FullAdmission.written_resource_bounds false 0 1000000000
def nestedSmall := FullAdmission.written_resource_bounds false 2 3
def nestedLarge := FullAdmission.written_resource_bounds false 1000000000 1000000000
def nestedLimited := FullAdmission.written_resource_bounds true 1000000000 1000000000

def parallelSmall := FastNamedAdmission.every_path 2
def parallelLarge := FastNamedAdmission.every_path 1000000000
def gatesLarge := NamedSerialAdmission.every_path .gates (by decide +kernel) 1000000000
def decodersLarge := NamedSerialAdmission.every_path .decoders (by decide +kernel) 1000000000
def classicalLarge := NamedSerialAdmission.every_path .classical (by decide +kernel) 1000000000
def ancillaLarge := NamedSerialAdmission.every_path .ancilla (by decide +kernel) 1000000000
def qubitsLarge := NamedSerialAdmission.every_path .qubits (by decide +kernel) 1000000000

#verify_shared nestedEmpty via FullAdmission.written_resource_bounds within 32
#verify_shared nestedSmall via FullAdmission.written_resource_bounds within 32
#verify_shared nestedLarge via FullAdmission.written_resource_bounds within 32
#verify_shared nestedLimited via FullAdmission.written_resource_bounds within 32
#verify_shared parallelSmall via FastNamedAdmission.every_path within 32
#verify_shared parallelLarge via FastNamedAdmission.every_path within 32
#verify_shared gatesLarge via NamedSerialAdmission.every_path within 64
#verify_shared decodersLarge via NamedSerialAdmission.every_path within 64
#verify_shared classicalLarge via NamedSerialAdmission.every_path within 64
#verify_shared ancillaLarge via NamedSerialAdmission.every_path within 64
#verify_shared qubitsLarge via NamedSerialAdmission.every_path within 64

#verify_clean nestedEmpty
#verify_clean nestedSmall
#verify_clean nestedLarge
#verify_clean nestedLimited
#verify_clean parallelSmall
#verify_clean parallelLarge
#verify_clean gatesLarge
#verify_clean decodersLarge
#verify_clean classicalLarge
#verify_clean ancillaLarge
#verify_clean qubitsLarge
end FormalRV.Examples.HierarchicalScalability
