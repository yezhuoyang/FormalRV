import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.HoareL3PairSpec
import FormalRV.Audit.Gidney2025.Semantic.Cleanup.HoareVent

/-!
# Loop-3 pair reading of the full-register vent row

This module reads the full-register `ventCorrectAt` row, `∀ mr ∀α`, through the coherent loop-3 pair's
parse: `Σ z α(z) (|z⟩_q[0,dim) ⊗ |mr⟩ on the records)` becomes the same family with the amplitudes
multiplied by `ventSignM(width, mr, tgtBase, tgtStride, z)`. `HoareUnloop3Coherent` parses the same
source as `SemanticProof.gVentReq` and `ResourceProof.gDefs` (`defs_eq`, `vent_eq`), so each statement
here, `blockAt` and `block` among them, is the production row `HoareVent.blockAt` read through that parse.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

namespace FormalRV.Audit.Gidney2025.HoareVentFull

open scoped BigOperators Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisTransport FormalRV.QParamSpec.Hoare
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Audit.Gidney2025.HoareUnloop3Coherent (draftVent l3Defs)
open FormalRV.Audit.Gidney2025.HoareVent (Values Geometry command names)
open FormalRV.Audit.Gidney2025.SemanticProof (gVentReq vcFamily)

/-! ### The parsed row -/

theorem defs_eq : l3Defs = ResourceProof.gDefs := rfl
theorem vent_eq : draftVent = gVentReq := rfl

def inK : Ket := vcFamily false
def outK : Ket := vcFamily true

theorem draft_assumes : draftVent.assumes = some { ket := inK } := rfl
theorem draft_ensures : draftVent.ensures = some { ket := outK } := rfl

/-! ### Labels and their vent sign -/

/-- The member `z` with the record band set to the word `mr`. -/
noncomputable def lab (v : String → Nat) (z : Nat) : BasisFn :=
  writeBits (strideWires (v "mBase") (v "stride") (v "width")) (v "mr")
    (writeBits (strideWires 0 1 (v "dim")) z (fun _ ↦ false))

/-- The number of cells whose record bit and target bit are both set. -/
def cnt (v : String → Nat) (z W : Nat) : Nat :=
  ((List.range W).filter (fun k ↦
    (v "mr").testBit k && z.testBit (v "tgtBase" + v "tgtStride" * k))).length

noncomputable def coef (c : Ctx) (v : String → Nat) (phased : Bool) (z : Nat) : ℂ :=
  c.lookupAmp "α" z * if phased then (-1 : ℂ) ^ cnt v z (v "width") else 1

/-! ### The row, read through the pair's parse -/

theorem family_density (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (h : Geometry v) (phased : Bool) :
    PreparedState l3Defs (F + 2) c (v "dim") { ket := if phased then outK else inK } =
      superOf (v "dim") (Finset.range (2 ^ v "dim")) (coef c v phased) (lab v) := by
  cases phased
  · exact HoareVent.family_density F c v hv h false
  · exact HoareVent.family_density F c v hv h true

theorem wires_rest (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v) :
    restWires (v "dim") (Ket.wires l3Defs F c inK) = [] :=
  HoareVent.wires_rest F c v hv false

theorem blockAt (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v) (h : Geometry v) :
    BlockAt draftVent l3Defs (F + 2) c (v "dim") (command v) :=
  HoareVent.blockAt F c v hv h

theorem block (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v) :
    Block draftVent l3Defs (F + 2) c (v "dim") (command v) :=
  HoareVent.block F c v hv

#verify_clean family_density
#verify_clean blockAt
#verify_clean block

end FormalRV.Audit.Gidney2025.HoareVentFull
