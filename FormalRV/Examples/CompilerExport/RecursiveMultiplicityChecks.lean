import FormalRV.Compile.SelfCallMultiplicity
import FormalRV.Compile.RecursiveResourceEnvelope
import FormalRV.Examples.CompilerExport.RecursiveLoopResources
import FormalRV.Examples.CompilerExport.RankedLookupCalls

/-! The actual Lookup body and the recursive-loop regression receive uniform immediate-child
bounds. The same binary resource envelope covers both syntax shapes. -/
namespace FormalRV.CompilerExportTests.RecursiveMultiplicityChecks

open FormalRV.Compile FormalRV.QParamPPM Instrument

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def loopBody := (RecursiveLoopResources.rank.get RecursiveLoopResources.rank_accepted).gadget.body
def loopCandidate := SelfCallMultiplicity.generate "walk" loopBody
theorem loop_accepted : loopCandidate.isSome = true := by decide +kernel
theorem loop_count : (loopCandidate.get loop_accepted).1 = 2 := by decide +kernel

theorem loop_bound (ctx : Context) : SelfCallMultiplicity.visits "walk" ctx loopBody ≤ 2 := by
  simpa only [loop_count] using (loopCandidate.get loop_accepted).2.sound ctx

def lookupCandidate := SelfCallMultiplicity.generate "unaryQROMSegCoh"
  RankedLookupCalls.certificate.gadget.body
theorem lookup_accepted : lookupCandidate.isSome = true := by decide +kernel
theorem lookup_count : (lookupCandidate.get lookup_accepted).1 = 2 := by decide +kernel

theorem lookup_bound (ctx : Context) :
    SelfCallMultiplicity.visits "unaryQROMSegCoh" ctx RankedLookupCalls.certificate.gadget.body ≤
      2 := by
  simpa only [lookup_count] using (lookupCandidate.get lookup_accepted).2.sound ctx

def symbolicRecursive : QParamPPMAST := .forRange "j" (.lit 0) (.var "n")
  (.call "walk" [.sub (.var "d") (.lit 1)] (.gen (.var "#i")))

theorem unknown_multiplicity_refused :
    (SelfCallMultiplicity.generate "walk" symbolicRecursive).isSome = false := by decide +kernel

theorem ordinary_parametric_loop_accepted :
    (SelfCallMultiplicity.generate "walk" (.forRange "j" (.lit 0) (.var "n")
      (.frameP []))).isSome = true := by decide +kernel

theorem binary_regions (base cost depth first second : Nat) (order : first < second)
    (present : second < 2) :
    RecursiveResourceEnvelope.childBase base cost 2 depth first +
        RecursiveResourceEnvelope.width cost 2 depth ≤
      RecursiveResourceEnvelope.childBase base cost 2 depth second ∧
    RecursiveResourceEnvelope.childBase base cost 2 depth second +
        RecursiveResourceEnvelope.width cost 2 depth ≤
      base + cost * (2 ^ (depth + 2) - 1) := by
  refine ⟨RecursiveResourceEnvelope.children_disjoint _ _ _ _ _ _ order, ?_⟩
  simpa only [RecursiveResourceEnvelope.width, RecursiveResourceEnvelope.binary,
    Nat.add_assoc] using RecursiveResourceEnvelope.child_inside base cost 2 depth second present

#verify_clean loop_accepted
#verify_clean loop_count
#verify_clean loop_bound
#verify_clean lookup_accepted
#verify_clean lookup_count
#verify_clean lookup_bound
#verify_clean unknown_multiplicity_refused
#verify_clean ordinary_parametric_loop_accepted
#verify_clean binary_regions

end FormalRV.CompilerExportTests.RecursiveMultiplicityChecks
