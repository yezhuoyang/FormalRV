import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.HoareUnloop3RoundMembers
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.HoareUnloop3RoundsReq
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.HoareUnloop3RoundsChain

/-!
# Rounds row's member labels

This module gives the rounds row's member labels `rsIn` and `rsOut`, as its parsed `assumes` and `ensures`
writers write them at a member `(z, dlog)`, and the trip values (`rt_` lemmas) through which they meet each
trip's round labels: after `u` trips the running label is the `assumes` label with its residue slots holding
`l3Old(W3a-2-u)`, which is a member of trip `u`'s round at `z` with the rounds' record region cleared.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open HoareDlogTables (Tables)
open HoareUnloop3StepCells (bandWidth)
open HoareUnloop3StepLowering (flag)
open HoareLookupWriters (clearBand)
open HoareConstAddCoherent (writeBits_ite1 writeBits_ite3)
open HoareUnloop3RoundsLowering (trip)
open HoareUnloop3RoundsCells (withU2)

/-! ### The trip values -/

section tripv
variable (v : String → Nat) (u : Nat)
theorem rt_cb : trip v u "cb" = v "cb" + u * (2 * v "W3b" * bandWidth v) := rfl
theorem rt_u2 : trip v u "u2" = u := rfl
theorem rt_w3 : trip v u "w3" = v "w3" := rfl
theorem rt_W3a : trip v u "W3a" = v "W3a" := rfl
theorem rt_W3b : trip v u "W3b" = v "W3b" := rfl
theorem rt_ell : trip v u "ell" = v "ell" := rfl
theorem rt_dlogBase : trip v u "dlogBase" = v "dlogBase" := rfl
theorem rt_resBase : trip v u "resBase" = v "resBase" := rfl
theorem rt_addrBase : trip v u "addrBase" = v "addrBase" := rfl
theorem rt_ppBase : trip v u "ppBase" = v "ppBase" := rfl
theorem rt_helpBase : trip v u "helpBase" = v "helpBase" := rfl
theorem rt_recBase : trip v u "recBase" = v "recBase" := rfl
theorem rt_recTop : trip v u "recTop" = v "recTop" := rfl
theorem rt_dim : trip v u "dim" = v "dim" := rfl
theorem rt_top : trip v u "top" = v "top" := rfl
theorem rt_i : trip v u "i" = v "i" := rfl
theorem rt_rec : trip v u "rec" = v "rec" := rfl
theorem rt_modulus : trip v u "modulus" = v "modulus" := rfl
theorem rt_bw : bandWidth (trip v u) = bandWidth v := rfl
theorem rt_slotA : slotA (trip v u) = slotA v := rfl
theorem rt_flag : flag (trip v u) = flag v := rfl
theorem rt_RWn : RWn (trip v u) = RWn v := rfl
theorem rt_recNN : recNN (trip v u) = recNN v := rfl
theorem rt_CWFN : CWFN (trip v u) = CWFN v := rfl
theorem rt_L4WN : L4WN (trip v u) = L4WN v := rfl
theorem rt_isRes (q : Nat) : isRes (trip v u) q ↔ isRes v q := Iff.rfl
theorem rt_updRes : updRes (trip v u) = updRes v := rfl

theorem rt_recPosW : recPosW (trip v u) = recPosW (withU2 v 0) := by
  funext t
  change recPosN (v "w3") (v "W3a") (v "W3b") (v "ell") (v "recBase")
      (v "cb" + u * (2 * v "W3b" * bandWidth v) - u * (2 * v "W3b" * bandWidth v) - CWFN v -
        L4WN v) t =
    recPosN (v "w3") (v "W3a") (v "W3b") (v "ell") (v "recBase")
      (v "cb" - 0 * (2 * v "W3b" * bandWidth v) - CWFN v - L4WN v) t
  rw [Nat.add_sub_cancel, Nat.zero_mul, Nat.sub_zero]

theorem rt_recWires : recWires (trip v u) = recWires (withU2 v 0) := by
  unfold recWires; rw [rt_recPosW]; rfl
end tripv

/-! ### The rounds' member labels -/

/-- The rounds' whole record region width. -/
def allW (v : String → Nat) : Nat := (v "W3a" - 2) * (2 * v "W3b" * bandWidth v)

/-- The `assumes` label below the record band's writer. -/
noncomputable def rsInIn (T : Tables) (v : String → Nat) (z d : Nat) : Nat → Bool :=
  clearBand [slotA v] <| clearBand (strideWires (v "cb") 1 (allW v)) <|
  clearBand [flag v] <| clearBand (strideWires (v "helpBase" + 2) 3 (v "ell" + 1)) <|
  clearBand (strideWires (v "helpBase" + 1) 3 (v "ell" + 1)) <|
  clearBand (strideWires (v "helpBase") 3 (v "ell" + 1)) <|
  clearBand (strideWires (v "ppBase") 1 (2 ^ (2 * v "w3"))) <|
  clearBand (strideWires (v "addrBase") 1 (2 * v "w3")) <|
  writeBits (strideWires (v "resBase" + 1) 3 (RWn v))
    (oldN T (v "w3") (v "i") d (v "W3a" - 2)) <|
  writeBits (strideWires (v "dlogBase" + 1) 3 (v "W3a" * v "w3")) d <|
  writeBits (strideWires 0 1 (v "dim")) z (fun _ ↦ false)

noncomputable def rsIn (T : Tables) (v : String → Nat) (z d : Nat) : Nat → Bool :=
  writeBits (recWires (withU2 v 0)) (v "rec") (rsInIn T v z d)

/-- The `ensures` label below the record band's writer. -/
noncomputable def rsOutIn (T : Tables) (v : String → Nat) (z d : Nat) : Nat → Bool :=
  clearBand [slotA v] <| clearBand [flag v] <|
  clearBand (strideWires (v "helpBase" + 2) 3 (v "ell" + 1)) <|
  clearBand (strideWires (v "helpBase" + 1) 3 (v "ell" + 1)) <|
  clearBand (strideWires (v "helpBase") 3 (v "ell" + 1)) <|
  clearBand (strideWires (v "ppBase") 1 (2 ^ (2 * v "w3"))) <|
  clearBand (strideWires (v "addrBase") 1 (2 * v "w3")) <|
  writeBits (strideWires (v "resBase" + 1) 3 (RWn v)) (oldN T (v "w3") (v "i") d 0) <|
  writeBits (strideWires (v "dlogBase" + 1) 3 (v "W3a" * v "w3")) d <|
  writeBits (strideWires (v "cb" + allW v) 1 (v "dim" - (v "cb" + allW v)))
    (z >>> (v "cb" + allW v)) <|
  writeBits (strideWires 0 1 (v "cb")) z (fun _ ↦ false)

noncomputable def rsOut (T : Tables) (v : String → Nat) (z d : Nat) : Nat → Bool :=
  writeBits (recWires (withU2 v 0)) (v "rec") (rsOutIn T v z d)

theorem rsInIn_ite (T : Tables) (v : String → Nat) (z d q : Nat) :
    rsInIn T v z d q =
      if q = slotA v then false
      else if v "cb" ≤ q ∧ q < v "cb" + allW v then false
      else if q = flag v then false
      else if v "helpBase" + 2 ≤ q ∧ q < v "helpBase" + 2 + 3 * (v "ell" + 1) ∧
          (q - (v "helpBase" + 2)) % 3 = 0 then false
      else if v "helpBase" + 1 ≤ q ∧ q < v "helpBase" + 1 + 3 * (v "ell" + 1) ∧
          (q - (v "helpBase" + 1)) % 3 = 0 then false
      else if v "helpBase" ≤ q ∧ q < v "helpBase" + 3 * (v "ell" + 1) ∧
          (q - v "helpBase") % 3 = 0 then false
      else if v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ (2 * v "w3") then false
      else if v "addrBase" ≤ q ∧ q < v "addrBase" + 2 * v "w3" then false
      else if v "resBase" + 1 ≤ q ∧ q < v "resBase" + 1 + 3 * RWn v ∧
          (q - (v "resBase" + 1)) % 3 = 0 then
        (oldN T (v "w3") (v "i") d (v "W3a" - 2)).testBit ((q - (v "resBase" + 1)) / 3)
      else if v "dlogBase" + 1 ≤ q ∧ q < v "dlogBase" + 1 + 3 * (v "W3a" * v "w3") ∧
          (q - (v "dlogBase" + 1)) % 3 = 0 then d.testBit ((q - (v "dlogBase" + 1)) / 3)
      else if 0 ≤ q ∧ q < 0 + v "dim" then z.testBit (q - 0) else false := by
  simp only [rsInIn, clearBand_one_ite, clearBand_ite1, clearBand_ite3, writeBits_ite1,
    writeBits_ite3]

theorem rsOutIn_ite (T : Tables) (v : String → Nat) (z d q : Nat) :
    rsOutIn T v z d q =
      if q = slotA v then false
      else if q = flag v then false
      else if v "helpBase" + 2 ≤ q ∧ q < v "helpBase" + 2 + 3 * (v "ell" + 1) ∧
          (q - (v "helpBase" + 2)) % 3 = 0 then false
      else if v "helpBase" + 1 ≤ q ∧ q < v "helpBase" + 1 + 3 * (v "ell" + 1) ∧
          (q - (v "helpBase" + 1)) % 3 = 0 then false
      else if v "helpBase" ≤ q ∧ q < v "helpBase" + 3 * (v "ell" + 1) ∧
          (q - v "helpBase") % 3 = 0 then false
      else if v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ (2 * v "w3") then false
      else if v "addrBase" ≤ q ∧ q < v "addrBase" + 2 * v "w3" then false
      else if v "resBase" + 1 ≤ q ∧ q < v "resBase" + 1 + 3 * RWn v ∧
          (q - (v "resBase" + 1)) % 3 = 0 then
        (oldN T (v "w3") (v "i") d 0).testBit ((q - (v "resBase" + 1)) / 3)
      else if v "dlogBase" + 1 ≤ q ∧ q < v "dlogBase" + 1 + 3 * (v "W3a" * v "w3") ∧
          (q - (v "dlogBase" + 1)) % 3 = 0 then d.testBit ((q - (v "dlogBase" + 1)) / 3)
      else if v "cb" + allW v ≤ q ∧ q < v "cb" + allW v + (v "dim" - (v "cb" + allW v)) then
        (z >>> (v "cb" + allW v)).testBit (q - (v "cb" + allW v))
      else if 0 ≤ q ∧ q < 0 + v "cb" then z.testBit (q - 0) else false := by
  simp only [rsOutIn, clearBand_one_ite, clearBand_ite1, clearBand_ite3, writeBits_ite1,
    writeBits_ite3]

#verify_clean rt_recWires
#verify_clean rsInIn_ite
#verify_clean rsOutIn_ite

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
