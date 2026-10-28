import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphLabels
import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphPhase
import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareXReadoutPhysicalWeights

/-!
# Numeric graph families of the masked readout assertion

This module defines the numeric graph families for the authored masked readout assertion: the input label
`input`, the output label `output` and the readout sign `sign`. It reads the data and record values off the
labels (`data_value`, `record_value`), gives the selected branch (`selected`), shows when a branch retains a
pair of inputs (`retained_iff`), and proves the uniform branch weight (`uniform`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025

namespace ReadoutGraphFamily

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam.Ex1W
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.QParamSpec.Meaning (bandReadsProb)
open FormalRV.QParamSpec.BasisRail (strideWires)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareReadoutContracts HoareXReadoutInstrument HoareXReadoutBranches
open ReadoutGraphInsertion ReadoutGraphLabels ReadoutGraphPhase

def input (base stride W y z : Nat) : Nat → Bool :=
  Nat.testBit (z + packed (fun k ↦ base + stride * k) W y)

def output (cb W m z : Nat) : Nat → Bool :=
  Nat.testBit (z + packed (fun k ↦ cb + k) W m)

noncomputable def sign (W m y : Nat) : ℂ := (-1 : ℂ) ^
  (∑ k ∈ Finset.range W, (if m.testBit k then 1 else 0 : Nat) *
    (if y.testBit k then 1 else 0 : Nat))

theorem data_value (base stride W y z k : Nat) (hs : 0 < stride) (hk : k < W)
    (hd : ∀ j < W, z.testBit (base + stride * j) = false) :
    input base stride W y z (base + stride * k) = y.testBit k := by
  have hi : ∀ i j, i < W → j < W → base + stride * i = base + stride * j → i = j :=
    fun _ _ _ _ he ↦ Nat.eq_of_mul_eq_mul_left hs (Nat.add_left_cancel he)
  rw [input, packed_bits _ _ _ _ hi hd]
  exact bandOverW_at _ _ _ _ _ hk hi

theorem record_value (base stride cb W y z k : Nat) (hs : 0 < stride) (hk : k < W)
    (sep : ∀ i j, i < W → j < W → base + stride * i ≠ cb + j)
    (hd : ∀ j < W, z.testBit (base + stride * j) = false)
    (hr : ∀ j < W, z.testBit (cb + j) = false) :
    input base stride W y z (cb + k) = false := by
  rw [input, packed_bits _ _ _ _
    (fun _ _ _ _ he ↦ Nat.eq_of_mul_eq_mul_left hs (Nat.add_left_cancel he)) hd,
    bandOverW_off _ _ _ _ _ (fun j hj ↦ Ne.symm (sep j k hj hk)), hr k hk]

theorem selected (dim base stride cb W : Nat) (hs : 0 < stride)
    (fit : ∀ k < W, base + stride * k < dim) (rf : cb + W ≤ dim)
    (sep : ∀ i j, i < W → j < W → base + stride * i ≠ cb + j)
    (S : Finset Nat) (a : Nat → ℂ) (word : Nat → Nat)
    (hd : ∀ z ∈ S, ∀ k < W, z.testBit (base + stride * k) = false)
    (hr : ∀ z ∈ S, ∀ k < W, z.testBit (cb + k) = false) (m : Fin (2 ^ W)) :
    RecordPartition.branch dim cb W m (c_eval (mxChain dim base stride cb W)
      (superOf dim S a (fun z ↦ input base stride W (word z) z))) =
      (1 / 2 : ℂ) ^ W •
        superOf dim S (fun z ↦ a z * sign W m.val (word z)) (output cb W m.val) := by
  rw [chain_family_selected dim W base stride cb hs fit rf sep S a _
    (fun z hz k hk ↦ record_value _ _ _ _ _ _ _ hs hk sep (hd z hz) (hr z hz)) m]
  congr 1
  unfold familyState superOf
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro t ht
  have b (x : Nat) (hx : x ∈ S) :
      branch base stride cb W m.val (input base stride W (word x) x) = output cb W m.val x :=
    branch_packed _ _ _ _ _ _ _ hs (hd x hx) (hr x hx)
  have p (x : Nat) (hx : x ∈ S) :
      phase base stride W m.val (input base stride W (word x) x) = sign W m.val (word x) :=
    phase_word _ _ _ _ _ _ (fun k hk ↦ data_value _ _ _ _ _ _ hs hk (hd x hx))
  dsimp only
  rw [b z hz, b t ht, p z hz, p t ht]

theorem retained_iff (dim base stride cb W x y m : Nat) (word : Nat → Nat)
    (hs : 0 < stride)
    (hx : x < 2 ^ dim) (hy : y < 2 ^ dim)
    (hxd : ∀ k < W, x.testBit (base + stride * k) = false)
    (hyd : ∀ k < W, y.testBit (base + stride * k) = false)
    (hxr : ∀ k < W, x.testBit (cb + k) = false)
    (hyr : ∀ k < W, y.testBit (cb + k) = false) :
    funbool_to_nat dim (branch base stride cb W m (input base stride W (word x) x)) =
        funbool_to_nat dim (branch base stride cb W m (input base stride W (word y) y)) ↔
      funbool_to_nat dim (input base stride W (word x) x) =
        funbool_to_nat dim (input base stride W (word y) y) := by
  have hd : ∀ i j, i < W → j < W → base + stride * i = base + stride * j → i = j :=
    fun _ _ _ _ he ↦ Nat.eq_of_mul_eq_mul_left hs (Nat.add_left_cancel he)
  have hr : ∀ i j, i < W → j < W → cb + i = cb + j → i = j :=
    fun _ _ _ _ he ↦ Nat.add_left_cancel he
  constructor
  · intro he
    rw [input, input, branch_packed _ _ _ _ _ _ _ hs hxd hxr,
      branch_packed _ _ _ _ _ _ _ hs hyd hyr,
      packed_bits _ _ _ _ hr hxr, packed_bits _ _ _ _ hr hyr] at he
    have hxy := clean_overwrite_injective dim W x y m m _ hx hy hxr hyr he
    subst y
    rfl
  · intro he
    rw [input, input, packed_bits _ _ _ _ hd hxd, packed_bits _ _ _ _ hd hyd] at he
    have hxy := clean_overwrite_injective dim W x y (word x) (word y) _ hx hy hxd hyd he
    subst y
    rfl

theorem uniform (dim base stride cb W : Nat) (hs : 0 < stride)
    (fit : ∀ k < W, base + stride * k < dim) (rf : cb + W ≤ dim)
    (sep : ∀ i j, i < W → j < W → base + stride * i ≠ cb + j)
    (S : Finset Nat) (a : Nat → ℂ) (word : Nat → Nat)
    (hS : ∀ z ∈ S, z < 2 ^ dim)
    (hd : ∀ z ∈ S, ∀ k < W, z.testBit (base + stride * k) = false)
    (hr : ∀ z ∈ S, ∀ k < W, z.testBit (cb + k) = false)
    (hv : ValidState (superOf dim S a (fun z ↦ input base stride W (word z) z)))
    (m : Fin (2 ^ W)) :
    bandReadsProb dim (strideWires cb 1 W) m.val (c_eval (mxChain dim base stride cb W)
      (superOf dim S a (fun z ↦ input base stride W (word z) z))) = 1 / (2 : ℂ) ^ W := by
  apply HoareXReadoutPhysicalWeights.uniform_weight dim W base stride cb hs fit rf sep S a _
    (fun z hz k hk ↦ record_value _ _ _ _ _ _ _ hs hk sep (hd z hz) (hr z hz)) m ?_ hv
  intro x hx y hy
  exact retained_iff dim base stride cb W x y m.val word hs (hS x hx) (hS y hy)
    (hd x hx) (hd y hy) (hr x hx) (hr y hy)

#verify_clean data_value
#verify_clean record_value
#verify_clean selected
#verify_clean retained_iff
#verify_clean uniform

end ReadoutGraphFamily

end FormalRV.Audit.Gidney2025
