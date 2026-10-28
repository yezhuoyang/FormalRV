import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphInsertion
import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareXReadoutPhysicalWeights

/-!
# Label identities of the readout insertion

This module proves label identities of the readout insertion with no source contract assumed: overwriting a
clean band and then zeroing it restores the label (`zero_restore`), the readout branch of a packed data word
is the packed record word (`branch_packed`), and overwriting clean bands is injective
(`clean_overwrite_injective`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025

namespace ReadoutGraphLabels

open FormalRV.Framework FormalRV.QParam.Ex1W
open FormalRV.Audit.Gidney2025.HoareXReadoutInstrument
open ReadoutGraphInsertion

theorem zero_restore (wire : Nat → Nat) (n y : Nat) (f : Nat → Bool)
    (hi : ∀ i j, i < n → j < n → wire i = wire j → i = j)
    (hz : ∀ k < n, f (wire k) = false) :
    bandOverW (bandOverW f wire n y) wire n 0 = f := by
  funext q
  by_cases hq : ∃ k < n, q = wire k
  · obtain ⟨k, hk, rfl⟩ := hq
    rw [bandOverW_at _ _ _ _ _ hk hi, Nat.zero_testBit, hz k hk]
  · have ho : ∀ k < n, q ≠ wire k := fun k hk he ↦ hq ⟨k, hk, he⟩
    rw [bandOverW_off _ _ _ _ _ ho, bandOverW_off _ _ _ _ _ ho]

theorem branch_packed (base stride cb W z y m : Nat) (hs : 0 < stride)
    (hd : ∀ k < W, z.testBit (base + stride * k) = false)
    (hr : ∀ k < W, z.testBit (cb + k) = false) :
    branch base stride cb W m (Nat.testBit (z + packed (fun k ↦ base + stride * k) W y)) =
      Nat.testBit (z + packed (fun k ↦ cb + k) W m) := by
  have hi : ∀ i j, i < W → j < W → base + stride * i = base + stride * j → i = j := by
    intro i j _ _ he
    exact Nat.eq_of_mul_eq_mul_left hs (Nat.add_left_cancel he)
  rw [packed_bits _ _ _ _ hi hd,
    packed_bits _ _ _ _ (fun _ _ _ _ he ↦ Nat.add_left_cancel he) hr]
  unfold branch
  rw [zero_restore _ _ _ _ hi hd]

theorem clean_overwrite_injective (dim n x y a b : Nat) (wire : Nat → Nat)
    (hx : x < 2 ^ dim) (hy : y < 2 ^ dim)
    (hxc : ∀ k < n, x.testBit (wire k) = false)
    (hyc : ∀ k < n, y.testBit (wire k) = false)
    (he : funbool_to_nat dim (bandOverW (Nat.testBit x) wire n a) =
      funbool_to_nat dim (bandOverW (Nat.testBit y) wire n b)) : x = y := by
  have same := FormalRV.QParam.Ex1.funbool_to_nat_inj_lt dim _ _ he
  apply Nat.eq_of_testBit_eq
  intro q
  by_cases hq : q < dim
  · by_cases hw : ∃ k < n, q = wire k
    · obtain ⟨k, hk, rfl⟩ := hw
      rw [hxc k hk, hyc k hk]
    · have ho : ∀ k < n, q ≠ wire k := fun k hk he ↦ hw ⟨k, hk, he⟩
      simpa only [bandOverW_off _ _ _ _ _ ho] using same q hq
  · have hle : 2 ^ dim ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (hx.trans_le hle), Nat.testBit_lt_two_pow (hy.trans_le hle)]

#verify_clean zero_restore
#verify_clean branch_packed
#verify_clean clean_overwrite_injective

end ReadoutGraphLabels

end FormalRV.Audit.Gidney2025
