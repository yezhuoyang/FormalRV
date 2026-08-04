import FormalRV.Shor.ProgramAdapters.SignedReleaseLoop

/-!
# ★★★★★ MORE CLOSED GADGETS — the same three lines, twice more

`SignedGadgetClosures` closed `cxCascade`.  This module closes `finalCxCascade` and `accYSwapG` by
the IDENTICAL pattern, deliberately written out the same way so the shape is obvious and the next
one is a copy:

    1. `<gadget>Body_slFwd`         : the body is in the forward straight-line fragment  (`rfl`)
    2. `<gadget>_gate_is_spec`      : rail shift `Circ.applyNat → Gate.applyNat`, via
                                      `toGate?_applyNat` + the gadget's EXISTING value theorem
    3. `<gadget>_signed_contract`   : `signedGadget_of_straightLine` + `gateShift_zero`

Nothing else is proved.  Every value theorem quoted below already existed:

* `finalCxCascadeBody_applyNat` (`Inline.lean:2260`) — the gadget's action IS the verified
  `cxCascade (fun i => 3*i) (fun i => 3*i+1) n`;
* `accYSwapGBody_applyNat` (`Inline.lean:2525`) — the INLINED gadget's action IS the verified
  `WindowedModNShor.swapCascade`;
* and `*_is_library` for each, so both are about the frozen `envD` entry.

⚠ `accYSwapG` is closed at its INLINED form (`Circ.expand envD 1 accYSwapGBody`), because that is
what its value theorem is stated about — `expand_accYSwapGBody` (`:2513`) is `rfl`, so this is the
same object, but the statement says so rather than pretending the un-expanded body is covered.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.WindowedCircuit (cxCascade)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge
open FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment

set_option autoImplicit false

/-! ## §1. `finalCxCascade` -/

theorem finalCxCascadeBody_slFwd : slFwd finalCxCascadeBody = true := rfl

theorem finalCxCascadeBody_straightLine : straightLine finalCxCascadeBody = true :=
  slFwd_straightLine finalCxCascadeBody finalCxCascadeBody_slFwd

/-- Step 2 — the rail shift.  `π` is the verified `cxCascade` gate's action. -/
theorem finalCxCascade_gate_is_spec (n : Nat) (g : Gate)
    (hg : finalCxCascadeBody.toGate? [("n", n)] [] = some g) :
    Gate.applyNat g = Gate.applyNat (cxCascade (fun i => 3 * i) (fun i => 3 * i + 1) n) := by
  funext f
  rw [← toGate?_applyNat finalCxCascadeBody finalCxCascadeBody_slFwd [("n", n)] g hg f]
  exact finalCxCascadeBody_applyNat n f

/-- Step 3 — **`finalCxCascade` CLOSED.**  `hclean` discharged; `hval` is the verified cascade. -/
theorem finalCxCascade_signed_contract (dim : Nat) (n : Nat) (g : Gate)
    (hg : finalCxCascadeBody.toGate? [("n", n)] [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim finalCxCascadeBody [("n", n)] 0
      (Gate.toUCom dim (gateShift 0 g))) :
    SignedGadget dim [] [("n", n)] 0 finalCxCascadeBody
      ⟨fun _ => false, Gate.applyNat (cxCascade (fun i => 3 * i) (fun i => 3 * i + 1) n)⟩ := by
  have hpi : Gate.applyNat (gateShift 0 g)
      = Gate.applyNat (cxCascade (fun i => 3 * i) (fun i => 3 * i + 1) n) := by
    rw [gateShift_zero g]; exact finalCxCascade_gate_is_spec n g hg
  have h := signedGadget_of_straightLine (dim := dim) [] finalCxCascadeBody
    finalCxCascadeBody_straightLine [("n", n)] 0 g hg hwt hlow
  rwa [hpi] at h

/-! ## §2. `accYSwapG`, at its inlined form -/

/-- The environment `accYSwapG`'s value theorem is stated at. -/
def aySwEnv (bits aBase aStride yBase yStride : Nat) : VarEnv :=
  [("bits", bits), ("aBase", aBase), ("aStride", aStride),
   ("yBase", yBase), ("yStride", yStride)]

theorem accYSwapG_expand_slFwd : slFwd (Circ.expand envD 1 accYSwapGBody) = true := rfl

theorem accYSwapG_expand_straightLine : straightLine (Circ.expand envD 1 accYSwapGBody) = true :=
  slFwd_straightLine _ accYSwapG_expand_slFwd

/-- Step 2 — the rail shift.  `π` is the verified `swapCascade`'s action. -/
theorem accYSwapG_gate_is_spec (bits aBase aStride yBase yStride : Nat) (g : Gate)
    (hg : (Circ.expand envD 1 accYSwapGBody).toGate?
      (aySwEnv bits aBase aStride yBase yStride) [] = some g) :
    Gate.applyNat g
      = Gate.applyNat (WindowedModNShor.swapCascade
          (fun i => aBase + aStride * i) (fun i => yBase + yStride * i) bits) := by
  funext f
  rw [← toGate?_applyNat (Circ.expand envD 1 accYSwapGBody) accYSwapG_expand_slFwd
        (aySwEnv bits aBase aStride yBase yStride) g hg f]
  exact accYSwapGBody_applyNat bits aBase aStride yBase yStride f

/-- Step 3 — **`accYSwapG` CLOSED** (at its inlined form).  `hclean` discharged; `hval` is the
verified `swapCascade`. -/
theorem accYSwapG_signed_contract (dim : Nat) (bits aBase aStride yBase yStride : Nat) (g : Gate)
    (hg : (Circ.expand envD 1 accYSwapGBody).toGate?
      (aySwEnv bits aBase aStride yBase yStride) [] = some g)
    (hwt : Gate.WellTyped dim (gateShift 0 g))
    (hlow : LowersToUnitary [] dim (Circ.expand envD 1 accYSwapGBody)
      (aySwEnv bits aBase aStride yBase yStride) 0 (Gate.toUCom dim (gateShift 0 g))) :
    SignedGadget dim [] (aySwEnv bits aBase aStride yBase yStride) 0
      (Circ.expand envD 1 accYSwapGBody)
      ⟨fun _ => false, Gate.applyNat (WindowedModNShor.swapCascade
        (fun i => aBase + aStride * i) (fun i => yBase + yStride * i) bits)⟩ := by
  have hpi : Gate.applyNat (gateShift 0 g)
      = Gate.applyNat (WindowedModNShor.swapCascade
          (fun i => aBase + aStride * i) (fun i => yBase + yStride * i) bits) := by
    rw [gateShift_zero g]
    exact accYSwapG_gate_is_spec bits aBase aStride yBase yStride g hg
  have h := signedGadget_of_straightLine (dim := dim) [] (Circ.expand envD 1 accYSwapGBody)
    accYSwapG_expand_straightLine (aySwEnv bits aBase aStride yBase yStride) 0 g hg hwt hlow
  rwa [hpi] at h

/-! ## §3. THE CLOSURES ARE ABOUT THE FROZEN GADGETS -/

theorem finalCxCascade_closure_is_frozen :
    (envD.find "finalCxCascade").map (·.body)
      = some finalCxCascadeBody := finalCxCascadeBody_is_library

theorem accYSwapG_closure_is_frozen :
    (envD.find "accYSwapG").map (·.body)
      = some accYSwapGBody := accYSwapGBody_is_library

/-- …and `accYSwapG`'s inlined form really is the body's expansion, by `rfl`. -/
theorem accYSwapG_expansion_is_the_body :
    Circ.expand envD 1 accYSwapGBody
      = Circ.seq
          (cxCascadeBodyG (GExpr.var "bits") (GExpr.var "aBase") (GExpr.var "aStride")
            (GExpr.var "yBase") (GExpr.var "yStride"))
          (Circ.seq
            (cxCascadeBodyG (GExpr.var "bits") (GExpr.var "yBase") (GExpr.var "yStride")
              (GExpr.var "aBase") (GExpr.var "aStride"))
            (cxCascadeBodyG (GExpr.var "bits") (GExpr.var "aBase") (GExpr.var "aStride")
              (GExpr.var "yBase") (GExpr.var "yStride"))) := expand_accYSwapGBody

#verify_clean finalCxCascadeBody_slFwd
#verify_clean finalCxCascade_gate_is_spec
#verify_clean finalCxCascade_signed_contract
#verify_clean accYSwapG_expand_slFwd
#verify_clean accYSwapG_gate_is_spec
#verify_clean accYSwapG_signed_contract
#verify_clean finalCxCascade_closure_is_frozen
#verify_clean accYSwapG_closure_is_frozen
#verify_clean accYSwapG_expansion_is_the_body

end FormalRV.Shor.ProgramAdapters.SignedBasis
