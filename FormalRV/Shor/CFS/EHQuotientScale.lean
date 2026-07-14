/-
  FormalRV.Shor.CFS.EHQuotientScale — the honest QUOTIENT-SCALE reindex arithmetic (Step 1 building block).

  The actual welded target register is QUOTIENT-space (`readout = s + truncCleanReadout` at `Q = N/2^t` scale);
  the existing Leg A (`ehWeldedLinearDeficit_canonical`) is N-space with a `·2^t` lift.  Bridging Leg A into
  Q-space needs the honest per-branch distance reindex `Nat.dist (a/2^t) b ≤ Nat.dist a (b·2^t)/2^t + 1` — the
  `+1` is the genuine floor-division rounding term (NOT claimed exact; it is `0` only when `2^t ∣ a`).

  This is `Nat.dist` (LINEAR window distance, the object `masked_amplitude_identity_dist` / `ehGlobalLinearDeficit_le`
  actually use), NOT a modular `modDev` distance — deliberately, since the retracted "bit-count basis distance"
  route was unsound.  Pure `Nat.div`/`Nat.dist` arithmetic; no new theory, no `sorry`/`admit`/`axiom`/`native_decide`.
-/
import FormalRV.Shor.CFS.ModularDeviation
import FormalRV.Verifier.ProofGate

namespace FormalRV.CFS

/-- **★ Honest quotient-scale distance reindex (Step 1).**  Dividing both sides of a linear window distance by
    `2^t` costs at most one `+1` rounding unit: `Nat.dist (a/2^t) b ≤ Nat.dist a (b·2^t)/2^t + 1`.  The `+1` is
    the floor-division slack from `a % 2^t` (it is `0` exactly when `2^t ∣ a`).  This is the ONLY new arithmetic
    obligation for lifting Leg A into the circuit's native quotient space (`ehGlobalLinearDeficit_le` is
    target-generic and reuses verbatim at `D := N/2^t`). -/
theorem natDist_div_reindex (t a b : ℕ) :
    Nat.dist (a / 2 ^ t) b ≤ Nat.dist a (b * 2 ^ t) / 2 ^ t + 1 := by
  have hPpos : 0 < 2 ^ t := Nat.two_pow_pos t
  have hdm : 2 ^ t * (a / 2 ^ t) + a % 2 ^ t = a := Nat.div_add_mod a (2 ^ t)
  have hmod : a % 2 ^ t < 2 ^ t := Nat.mod_lt a hPpos
  have hcomm : (a / 2 ^ t) * 2 ^ t = 2 ^ t * (a / 2 ^ t) := Nat.mul_comm _ _
  have key : Nat.dist (a / 2 ^ t) b * 2 ^ t ≤ Nat.dist a (b * 2 ^ t) + 2 ^ t := by
    rcases Nat.lt_or_ge (a / 2 ^ t) b with hqb | hbq
    · -- `a/2^t < b`
      have hle : a ≤ b * 2 ^ t := by
        have h1 : 2 ^ t * (a / 2 ^ t + 1) ≤ 2 ^ t * b := Nat.mul_le_mul_left _ hqb
        have h2 : 2 ^ t * (a / 2 ^ t + 1) = 2 ^ t * (a / 2 ^ t) + 2 ^ t := by ring
        have h3 : 2 ^ t * b = b * 2 ^ t := Nat.mul_comm _ _
        omega
      have hd1 : Nat.dist (a / 2 ^ t) b = b - a / 2 ^ t := by unfold Nat.dist; omega
      have hd2 : Nat.dist a (b * 2 ^ t) = b * 2 ^ t - a := by unfold Nat.dist; omega
      have hmul : (b - a / 2 ^ t) * 2 ^ t = b * 2 ^ t - (a / 2 ^ t) * 2 ^ t := Nat.sub_mul _ _ _
      rw [hd1, hd2, hmul]; omega
    · -- `b ≤ a/2^t`
      have hge : b * 2 ^ t ≤ a := by
        have h1 : b * 2 ^ t ≤ (a / 2 ^ t) * 2 ^ t := Nat.mul_le_mul_right _ hbq
        omega
      have hd1 : Nat.dist (a / 2 ^ t) b = a / 2 ^ t - b := by unfold Nat.dist; omega
      have hd2 : Nat.dist a (b * 2 ^ t) = a - b * 2 ^ t := by unfold Nat.dist; omega
      have hmul : (a / 2 ^ t - b) * 2 ^ t = (a / 2 ^ t) * 2 ^ t - b * 2 ^ t := Nat.sub_mul _ _ _
      rw [hd1, hd2, hmul]; omega
  calc Nat.dist (a / 2 ^ t) b
      = Nat.dist (a / 2 ^ t) b * 2 ^ t / 2 ^ t := (Nat.mul_div_cancel _ hPpos).symm
    _ ≤ (Nat.dist a (b * 2 ^ t) + 2 ^ t) / 2 ^ t := Nat.div_le_div_right key
    _ = Nat.dist a (b * 2 ^ t) / 2 ^ t + 1 := Nat.add_div_right _ hPpos

#verify_clean natDist_div_reindex

end FormalRV.CFS
