import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Swap.HoareSwapChain
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeConsume

/-!
# Three-cascade swap proof on arbitrary spectator families

This module runs the three-cascade Hoare proof of the swap on arbitrary spectator families. It defines
the cascade bit actions `forwardAct` and `reverseAct`, their composite `action`, and the writer `output`,
which exchanges the operands and retains the incoming spectator background; `action_output` identifies
the two. `from_rows` proves the swap from the source rows, every call receiving the full coherent state
ensured by its predecessor's source row.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.HoareSwapSpectatorChain

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCascade
open FormalRV.QParamSpec.BasisTransport
open FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open Gidney2025.HoareCascadeContract (Geometry context)
open Gidney2025.SemanticProof (gCxCascReq)
open Gidney2025.ResourceProof (gDefs)
open HoareSwapContracts (forward reverse reverse_geometry command)

def forwardAct (v : String → Nat) (f : Nat → Bool) : Nat → Bool :=
  cascActS (v "aBase") (v "aStride") (v "yBase") (v "yStride") (v "bits") f

def reverseAct (v : String → Nat) (f : Nat → Bool) : Nat → Bool :=
  cascActS (v "yBase") (v "yStride") (v "aBase") (v "aStride") (v "bits") f

def action (v : String → Nat) (f : Nat → Bool) : Nat → Bool :=
  forwardAct v (reverseAct v (forwardAct v f))

theorem forward_control (v : String → Nat) (h : Geometry (forward v))
    (f : Nat → Bool) (i : Nat) (hi : i < v "bits") :
    forwardAct v f (v "aBase" + v "aStride" * i) =
      f (v "aBase" + v "aStride" * i) :=
  cascActS_off _ _ _ _ f _ _ (fun k hk ↦ h.separated i k hi hk)

theorem reverse_control (v : String → Nat) (h : Geometry (forward v))
    (f : Nat → Bool) (i : Nat) (hi : i < v "bits") :
    reverseAct v f (v "yBase" + v "yStride" * i) =
      f (v "yBase" + v "yStride" * i) :=
  cascActS_off _ _ _ _ f _ _ (fun k hk he ↦ h.separated k i hk hi he.symm)

theorem forward_target (v : String → Nat) (h : Geometry (forward v))
    (f : Nat → Bool) (i : Nat) (hi : i < v "bits") :
    forwardAct v f (v "yBase" + v "yStride" * i) =
      (f (v "yBase" + v "yStride" * i) ^^ f (v "aBase" + v "aStride" * i)) := by
  apply cascActS_at _ _ _ _ f _ i hi h.separated
  intro j k _ _ hne he
  exact hne (Nat.eq_of_mul_eq_mul_left h.target_stride (Nat.add_left_cancel he))

theorem reverse_target (v : String → Nat) (h : Geometry (forward v))
    (f : Nat → Bool) (i : Nat) (hi : i < v "bits") :
    reverseAct v f (v "aBase" + v "aStride" * i) =
      (f (v "aBase" + v "aStride" * i) ^^ f (v "yBase" + v "yStride" * i)) := by
  apply cascActS_at _ _ _ _ f _ i hi (reverse_geometry v h).separated
  intro j k _ _ hne he
  exact hne (Nat.eq_of_mul_eq_mul_left h.control_stride (Nat.add_left_cancel he))

theorem action_left (v : String → Nat) (h : Geometry (forward v))
    (f : Nat → Bool) (i : Nat) (hi : i < v "bits") :
    action v f (v "aBase" + v "aStride" * i) = f (v "yBase" + v "yStride" * i) := by
  rw [action, forward_control v h _ i hi, reverse_target v h _ i hi,
    forward_control v h _ i hi, forward_target v h _ i hi]
  cases f (v "aBase" + v "aStride" * i) <;>
    cases f (v "yBase" + v "yStride" * i) <;> rfl

theorem action_right (v : String → Nat) (h : Geometry (forward v))
    (f : Nat → Bool) (i : Nat) (hi : i < v "bits") :
    action v f (v "yBase" + v "yStride" * i) = f (v "aBase" + v "aStride" * i) := by
  rw [action, forward_target v h _ i hi, reverse_control v h _ i hi,
    reverse_target v h _ i hi, forward_target v h _ i hi, forward_control v h _ i hi]
  cases f (v "aBase" + v "aStride" * i) <;>
    cases f (v "yBase" + v "yStride" * i) <;> rfl

theorem action_off (v : String → Nat) (f : Nat → Bool) (q : Nat)
    (ha : ∀ i < v "bits", q ≠ v "aBase" + v "aStride" * i)
    (hy : ∀ i < v "bits", q ≠ v "yBase" + v "yStride" * i) : action v f q = f q := by
  unfold action forwardAct reverseAct
  rw [cascActS_off _ _ _ _ _ _ q hy, cascActS_off _ _ _ _ _ _ q ha,
    cascActS_off _ _ _ _ _ _ q hy]

/-- The output writer exchanges the operands and retains the incoming spectator background. -/
def output (v : String → Nat) (f : Nat → Bool) : Nat → Bool :=
  writeBits (strideWires (v "yBase") (v "yStride") (v "bits"))
    (bitWord (fun i ↦ f (v "aBase" + v "aStride" * i)) (v "bits"))
    (writeBits (strideWires (v "aBase") (v "aStride") (v "bits"))
      (bitWord (fun i ↦ f (v "yBase" + v "yStride" * i)) (v "bits")) f)

theorem action_output (v : String → Nat) (h : Geometry (forward v))
    (f : Nat → Bool) : action v f = output v f := by
  funext q
  by_cases ha : ∃ i < v "bits", q = v "aBase" + v "aStride" * i
  · obtain ⟨i, hi, rfl⟩ := ha
    rw [action_left v h f i hi, output,
      writeBits_stride_off (v "yBase") (v "yStride") _ (v "bits") _
        (v "aBase" + v "aStride" * i)
        (fun j hj ↦ h.separated i j hi hj),
      writeBits_stride_at (v "aBase") (v "aStride") _ h.control_stride _ _ i hi,
      testBit_bitWord _ _ _ hi]
  · by_cases hy : ∃ i < v "bits", q = v "yBase" + v "yStride" * i
    · obtain ⟨i, hi, rfl⟩ := hy
      rw [action_right v h f i hi, output,
        writeBits_stride_at (v "yBase") (v "yStride") _ h.target_stride _ _ i hi,
        testBit_bitWord _ _ _ hi]
    · push Not at ha hy
      rw [action_off v f q ha hy, output, writeBits_stride_off _ _ _ _ _ _ hy,
        writeBits_stride_off _ _ _ _ _ _ ha]

/-- Every call receives the full coherent state ensured by its predecessor's source row. -/
theorem from_rows (F : Nat) (c : Ctx) (v : String → Nat) (h : Geometry (forward v))
    {I : Type} (S : Finset I) (a : I → ℂ) (f : I → Nat → Bool)
    (first : Block gCxCascReq gDefs (F + (v "bits" + 1))
      (context c (forward v)) (v "dim") (Gidney2025.HoareCascadeContract.command (forward v)))
    (middle : Block gCxCascReq gDefs (F + (v "bits" + 1))
      (context c (reverse v)) (v "dim") (Gidney2025.HoareCascadeContract.command (reverse v)))
    (last : Block gCxCascReq gDefs (F + (v "bits" + 1))
      (context c (forward v)) (v "dim") (Gidney2025.HoareCascadeContract.command (forward v))) :
    Triple (fun rho ↦ rho = superOf (v "dim") S a f) (command v)
      (fun rho ↦ rho = superOf (v "dim") S a (fun i ↦ output v (f i))) := by
  have firstRow := Gidney2025.HoareCascadeConsume.row_on_superposition F c (forward v)
    h S a f _ first
  have middleRow := Gidney2025.HoareCascadeConsume.row_on_superposition F c (reverse v)
    (reverse_geometry v h) S a (fun i ↦ forwardAct v (f i)) _ middle
  have lastRow := Gidney2025.HoareCascadeConsume.row_on_superposition F c (forward v)
    h S a (fun i ↦ reverseAct v (forwardAct v (f i))) _ last
  have h1 : Triple (fun rho ↦ rho = superOf (v "dim") S a f)
      (Gidney2025.HoareCascadeContract.command (forward v))
      (fun rho ↦ rho = superOf (v "dim") S a (fun i ↦ forwardAct v (f i))) :=
    Triple.exactState firstRow
  have h2 : Triple (fun rho ↦ rho = superOf (v "dim") S a (fun i ↦ forwardAct v (f i)))
      (Gidney2025.HoareCascadeContract.command (reverse v))
      (fun rho ↦ rho = superOf (v "dim") S a
        (fun i ↦ reverseAct v (forwardAct v (f i)))) := Triple.exactState middleRow
  have h3 : Triple (fun rho ↦ rho = superOf (v "dim") S a
      (fun i ↦ reverseAct v (forwardAct v (f i))))
      (Gidney2025.HoareCascadeContract.command (forward v))
      (fun rho ↦ rho = superOf (v "dim") S a (fun i ↦ output v (f i))) := by
    intro rho hr
    rw [hr]
    simpa only [← action_output v h, action, forwardAct, forward] using! lastRow
  exact Triple.seq h1 (Triple.seq h2 h3)

#verify_clean forward_control
#verify_clean reverse_control
#verify_clean forward_target
#verify_clean reverse_target
#verify_clean action_left
#verify_clean action_right
#verify_clean action_off
#verify_clean action_output
#verify_clean from_rows

end FormalRV.Audit.HoareSwapSpectatorChain
