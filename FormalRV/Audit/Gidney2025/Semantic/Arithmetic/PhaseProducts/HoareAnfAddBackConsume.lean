import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareAnfCleanupConsume
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareAnfSubCleanup
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3AddBackMarginal

/-!
# ANF lookup arithmetic with its conditional add-back: definitions

This module defines the data for composing the corrected ANF lookup arithmetic with its conditional add-back
row: the add-back record base `backBase`, the add-back context values `backValues`, the records before it
`before` (with `before_mem`), and the word map `core` of the release after the cleared addition. The
composition itself is not proved in this module; the readout source-row consumption and the parsed parent
binding are separate obligations.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareAnfAddBackConsume

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop1Lowering (mxBase relBase releaseCommand)
open HoareLoop1AdderContract (recordBase)
open HoareAnfCleanupConsume (values)
open HoareProductReleaseConsume (endRecord)
open HoareAnfSubCleanup (cleanup)
open HoareAnfReadoutRelease (cleared)
open HoareAddNoCarryLabels (addAct)
open HoareModAddBackPlacement (Layout command)
open HoareModAddBackFamily (label)
open HoareModAddBackChain (wrap result)
open ResourceProof (gDefs)
open TransplantedLeafSpecs.Row (gDefsHere)
open GidneyEkera2021.SemanticProof (ppUpto)
open LookupPP (relAct)

def backBase (v : String → Nat) (j : Nat) : Nat := endRecord (values v (relBase v j))

def backValues (v : String → Nat) (j p rOff : Nat) : String → Nat
  | "base" => v "dlogBase"
  | "bits" => v "D" - 1
  | "cb" => backBase v j
  | "p" => p
  | "rOff" => rOff
  | n => v n

def before (v : String → Nat) (j : Nat) : List Nat :=
  (List.range (backBase v j - recordBase v j)).map (fun k ↦ recordBase v j + k)

theorem before_mem (v : String → Nat) (j q : Nat) :
    q ∈ before v j ↔ recordBase v j ≤ q ∧ q < backBase v j := by
  simp only [before, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · rintro ⟨hlo, hhi⟩
    exact ⟨q - recordBase v j, by omega, by omega⟩

noncomputable def core (v : String → Nat) (f : Nat → Bool) : Nat → Bool :=
  relAct (v "w1") (v "addrBase") (v "ppBase")
    (cleared v (addAct (v "dlogBase") (v "D" - 2) f))


#verify_clean before_mem

end FormalRV.Audit.Gidney2025.HoareAnfAddBackConsume
