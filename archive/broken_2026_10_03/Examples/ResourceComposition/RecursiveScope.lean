import FormalRV.Examples.RecursionAdmission.Recursive
import FormalRV.Examples.RecursionAdmission.Helper
import FormalRV.Examples.GlobalCapacity.LookupNativeData

/-! The rank guard is checked on actual emitted QEC, including the production Lookup body.
These are symbolic checks: no parameter witness or table monotonicity is assumed. -/
namespace FormalRV.Examples.ResourceComposition.RecursiveScope
open FormalRV.Compile FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def guarded (file : File) (name rank : String) : Bool :=
  (file.gadgets.find? (fun g ↦ g.gname == name)).any fun g ↦
    QecRecursiveScope.check name rank false g.gbody

theorem binary_loop_checked : guarded RecursionAdmission.Recursive.target "walk" "d" = true := by
  decide +kernel

theorem helper_checked : guarded RecursionAdmission.Helper.target "walk" "d" = true := by
  decide +kernel

theorem lookup_checked :
    guarded GlobalCapacity.LookupNativeData.target "unaryQROMSegCoh" "d" = true := by
  decide +kernel

def removeProtection (rank : String) : Prog → Prog
  | .seq a b => .seq (removeProtection rank a) (removeProtection rank b)
  | .guard s b => .guard s (removeProtection rank b)
  | .forRange v lo hi b => .forRange v lo
      (if QecRecursiveScope.zeroAtZero rank hi then .lit 1 else hi) (removeProtection rank b)
  | p => p

def unprotected (file : File) (name rank : String) : File :=
  { file with gadgets := file.gadgets.map fun g ↦
      if g.gname == name then { g with gbody := removeProtection rank g.gbody } else g }

theorem binary_missing_guard_refused : guarded
    (unprotected RecursionAdmission.Recursive.target "walk" "d") "walk" "d" = false := by
  decide +kernel

theorem lookup_missing_guard_refused : guarded
    (unprotected GlobalCapacity.LookupNativeData.target "unaryQROMSegCoh" "d")
      "unaryQROMSegCoh" "d" = false := by
  decide +kernel

theorem lookup_wrong_rank_refused :
    guarded GlobalCapacity.LookupNativeData.target "unaryQROMSegCoh" "W" = false := by
  decide +kernel

def recursiveCall : Prog := .call "walk" [.sub (.var "d") (.lit 1)]
def positive : IdxExpr := .sub (.lit 1) (.sub (.lit 1) (.var "d"))

theorem runtime_guard_insufficient : QecRecursiveScope.check "walk" "d" false
    (.guard [.bits .cRec ⟨.lit 0, .lit 1⟩ 0] recursiveCall) = false := by decide +kernel

theorem rank_capture_refused : QecRecursiveScope.check "walk" "d" false
    (.forRange "branch" (.lit 0) positive
      (.forRange "d" (.lit 0) (.lit 1) recursiveCall)) = false := by decide +kernel

theorem nested_guard_preserves_rank : QecRecursiveScope.check "walk" "d" false
    (.forRange "branch" (.lit 0) positive
      (.guard [.bits .cRec ⟨.lit 0, .lit 1⟩ 0]
        (.forRange "i" (.lit 0) (.var "trips") recursiveCall))) = true := by decide +kernel

#verify_clean binary_loop_checked
#verify_clean helper_checked
#verify_clean lookup_checked
#verify_clean binary_missing_guard_refused
#verify_clean lookup_missing_guard_refused
#verify_clean lookup_wrong_rank_refused
#verify_clean runtime_guard_insufficient
#verify_clean rank_capture_refused
#verify_clean nested_guard_preserves_rank
end FormalRV.Examples.ResourceComposition.RecursiveScope
