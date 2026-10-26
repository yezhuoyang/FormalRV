import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneApproxReq2

/-!
# The lane approximate label against the prime loop's label

The prime loop's row label `labL` leaves the tail's records to the spectator word; Gidney2025's
approximate label `labA` cleans them. With the tail's record bits cleared as well (`zA`), the lane
approximate label is the prime loop's row label (`labA_labL`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025Fixed.Lanes

open FormalRV.Audit.Gidney2025
open FormalRV.QParamSpec.BasisRail (bitWord bitWord_lt testBit_bitWord testBit_bitWord_high)
open ApproxFramed (labA)
open OnePrimeFramed (pW)
open HoareTailRow (tailWidth)

/-- the tail's record band -/
def inTail (u : String → Nat) (q : Nat) : Prop :=
  u "cb" + u "P" * pW u ≤ q ∧ q < u "cb" + (u "P" * pW u + tailWidth u)

instance (u : String → Nat) (q : Nat) : Decidable (inTail u q) := by
  unfold inTail; infer_instance

/-- the spectator word with the lanes' extra registers and the tail's records cleared -/
def zA (u : String → Nat) (z : Nat) : Nat :=
  bitWord (fun q ↦ (zc u z).testBit q && !decide (inTail u q)) (u "dim")

theorem zA_lt (u : String → Nat) (z : Nat) : zA u z < 2 ^ u "dim" := bitWord_lt _ _

theorem zA_testBit (u : String → Nat) (z q : Nat) (hq : q < u "dim") :
    (zA u z).testBit q = ((z.testBit q && !decide (inLane u q)) && !decide (inTail u q)) := by
  unfold zA; rw [testBit_bitWord _ _ _ hq, zc_testBit u z q hq]

/-- ★ below `dim`, the lane approximate label is the prime loop's row label -/
theorem labA_labL (u : String → Nat) (hu : Concrete.LaneFacts u)
    (hcrec : u "cb" + (u "P" * pW u + tailWidth u) ≤ u "recBase") (z y d e q : Nat)
    (hq : q < u "dim") :
    labA u (zc u z) y d e q = Concrete.labL u (zA u z) y d e q := by
  have := hu.exp_dlog; have := hu.dlog_acc; have := hu.dstride; have := hu.acc_buf
  have := hu.buf_res; have := hu.res_help; have := hu.help_addr; have := hu.addr_pp1
  have := hu.pp_blk1; have := hu.blocks_top; have := hu.top_cb; have := hu.cb_rec
  have := hu.recTop_dim; have := hu.K_pos
  have hp2 := Nat.two_pow_pos (u "w1")
  have hd := Nat.mul_le_mul_right (u "dlogStride") (show 1 ≤ u "K" from hu.K_pos)
  have hr := Nat.mul_le_mul_right (u "restStride") (show 1 ≤ u "K" from hu.K_pos)
  unfold labA Concrete.labL
  rw [zc_testBit u z q hq, zA_testBit u z q hq]
  unfold inLane inTail
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 <;>
    first
    | rfl
    | (exfalso; omega)
    | (have : ¬ ((u "dlogBase" + 3 * (u "D" + 2) ≤ q ∧ q < u "accBase") ∨
          (u "accBase" + 3 * (u "f" + 2) ≤ q ∧ q < u "resBase")) := by omega
       have : ¬ (u "cb" + u "P" * pW u ≤ q ∧ q < u "cb" + (u "P" * pW u + tailWidth u)) := by omega
       simp [*])
    | (have : (u "dlogBase" + 3 * (u "D" + 2) ≤ q ∧ q < u "accBase") ∨
          (u "accBase" + 3 * (u "f" + 2) ≤ q ∧ q < u "resBase") := by omega
       simp [this])
    | (have : u "cb" + u "P" * pW u ≤ q ∧ q < u "cb" + (u "P" * pW u + tailWidth u) := by omega
       simp [this])

end FormalRV.Audit.Gidney2025Fixed.Lanes
