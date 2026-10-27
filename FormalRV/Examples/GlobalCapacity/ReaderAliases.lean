import FormalRV.Compile.Artifact.ArtifactRead
import FormalRV.Verifier.ProofGate

/-!
# Artifact reader coverage for the Lookup source

This module checks reader coverage exposed by the actual Lookup source. Specification-only dictionary
headers are ignored like the native parser (`preparation_alias`, `alias_accepted`,
`metadata_preserves_executable_source`); executable uses of unsupported functions fail
(`executable_dictionary_call_refused`), as do data preparations, malformed aliases and nested metadata
(`data_preparation_refused`, `malformed_alias_refused`, `nested_metadata_refused`).
-/

namespace FormalRV.Examples.GlobalCapacity.ReaderAliases
open FormalRV.Compile.ArtifactRead
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def preparation (destination : String) : String :=
  "code surface d=1\nprogram[q: 1, c: 0]:\n  prepare |T> -> " ++ destination ++ "\n"

theorem preparation_alias : source (preparation "anc[0]") =
    source (preparation "ancilla[0]") := by decide +kernel

theorem alias_accepted : (source (preparation "anc[0]")).isSome = true := by decide +kernel

theorem metadata_preserves_executable_source :
    source ("amps α\ndefine f(x) = x + 1\n" ++ preparation "anc[0]") =
      source (preparation "ancilla[0]") := by decide +kernel

theorem executable_dictionary_call_refused :
    source ("define f(x) = x + 1\n" ++ preparation "anc[f(0)]") = none := by rfl

theorem data_preparation_refused : source (preparation "data[0]") = none := by rfl
theorem malformed_alias_refused : source (preparation "ancillax[0]") = none := by rfl
theorem nested_metadata_refused :
    source "code surface d=1\nprogram[q: 1, c: 0]:\n  define f(x) = x\n" = none := by rfl

#verify_clean preparation_alias
#verify_clean alias_accepted
#verify_clean metadata_preserves_executable_source
#verify_clean executable_dictionary_call_refused
#verify_clean data_preparation_refused
#verify_clean malformed_alias_refused
#verify_clean nested_metadata_refused
end FormalRV.Examples.GlobalCapacity.ReaderAliases
