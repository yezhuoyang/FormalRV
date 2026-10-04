import FormalRV.QParamSpecSys.SourceChecks.OwnershipAssembly
import FormalRV.QParamSpecSys.Commands.SharedSource

/-! The automatic local ownership builder accepts unused caller parameters and still refuses
two opaque calls that share data during their spans, even when their physical gates do not overlap.
-/
namespace FormalRV.Examples.CompactRouting.OwnershipScopeControls
open QParamSpecSys FormalRV.System.SysProg
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

sys_def_shared disjoint from "FormalRV/Examples/GadgetServices/disjoint.sysprog"
def timing := (HeaderTiming.read disjoint.header).get (by decide +kernel)

def scopedOwnership (n i : Nat) : SourceOwnership.Block timing disjoint.gadgets
    [("n", n)] [("i", i)] [] 0 disjoint.body := by
  ownership_by_parts

def sharedBody : SysProg :=
  .seq (.call "pulse" [.lit 0] ⟨.lit 0, .ns⟩) (.call "pulse" [.lit 0] ⟨.lit 500, .ns⟩)

example (_n _i : Nat) : True := by
  fail_if_success
    have : SourceOwnership.Block timing disjoint.gadgets
        [("n", _n)] [("i", _i)] [] 0 sharedBody := by
      ownership_by_parts
  trivial

#verify_clean scopedOwnership

end FormalRV.Examples.CompactRouting.OwnershipScopeControls
