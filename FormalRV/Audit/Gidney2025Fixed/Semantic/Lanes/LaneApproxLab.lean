import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneApproxReq

/-!
# The lane approximate modular exponentiation's labels

The lane program keeps the lanes' extra registers clean, `[dlogBase + 3(D+2), accBase)` and
`[accBase + 3(f+2), resBase)`, where Gidney2025 has the spectator word. Its label `labAL` is
Gidney2025's `labA` with those registers clean; on a member below `2^dim` it is `labA` at the
spectator word with those bits cleared (`labAL_eq`), so Gidney2025's label lemmas apply.
-/

set_option autoImplicit false
set_option maxRecDepth 16000

namespace FormalRV.Audit.Gidney2025Fixed.Lanes

open FormalRV.Audit.Gidney2025
open FormalRV.QParamSpec.BasisRail (bitWord bitWord_lt testBit_bitWord testBit_bitWord_high)
open ApproxFramed (labA)

/-- the lanes' extra registers -/
def inLane (u : String → Nat) (q : Nat) : Prop :=
  (u "dlogBase" + 3 * (u "D" + 2) ≤ q ∧ q < u "accBase") ∨
    (u "accBase" + 3 * (u "f" + 2) ≤ q ∧ q < u "resBase")

instance (u : String → Nat) (q : Nat) : Decidable (inLane u q) := by
  unfold inLane; infer_instance

/-- the spectator word with the lanes' extra registers cleared -/
def zc (u : String → Nat) (z : Nat) : Nat :=
  bitWord (fun q ↦ z.testBit q && !decide (inLane u q)) (u "dim")

theorem zc_lt (u : String → Nat) (z : Nat) : zc u z < 2 ^ u "dim" := bitWord_lt _ _

theorem zc_testBit (u : String → Nat) (z q : Nat) (hq : q < u "dim") :
    (zc u z).testBit q = (z.testBit q && !decide (inLane u q)) :=
  testBit_bitWord _ _ _ hq

theorem zc_testBit_high (u : String → Nat) (z q : Nat) (hq : u "dim" ≤ q) :
    (zc u z).testBit q = false := testBit_bitWord_high _ _ _ hq

/-- the lane approximate label: Gidney2025's, with the lanes' extra registers clean -/
def labAL (u : String → Nat) (z y d e : Nat) (q : Nat) : Bool :=
  if inLane u q then false else labA u z y d e q

/-- on a member below `2^dim`, the lane label is Gidney2025's at the cleared spectator word -/
theorem labAL_eq (u : String → Nat) (hres : u "resBase" ≤ u "dim")
    (hexp : u "expBase" + u "m" ≤ u "dlogBase")
    (hac : u "dlogBase" + 3 * (u "D" + 2) ≤ u "accBase")
    (hfr : u "accBase" + 3 * (u "f" + 2) ≤ u "resBase")
    (hhelp : u "resBase" ≤ u "helpBase") (hcb : u "resBase" ≤ u "cb")
    (hrec : u "resBase" ≤ u "recBase")
    (z y d e : Nat) (hz : z < 2 ^ u "dim") :
    labAL u z y d e = labA u (zc u z) y d e := by
  funext q
  unfold labAL labA
  by_cases hq : q < u "dim"
  · rw [zc_testBit u z q hq]
    by_cases hl : inLane u q
    · rw [ite_eq_left hl]
      unfold inLane at hl
      split_ifs <;> first | rfl | (exfalso; omega) | (simp; intro _; exact hl)
    · rw [ite_eq_right hl]
      simp [hl]
  · have hz' : z.testBit q = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [zc_testBit_high u z q (by omega), hz']
    have hl : ¬ inLane u q := by unfold inLane; omega
    rw [ite_eq_right hl]

end FormalRV.Audit.Gidney2025Fixed.Lanes
