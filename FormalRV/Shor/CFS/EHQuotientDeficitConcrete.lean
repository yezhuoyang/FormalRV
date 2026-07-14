/-
  FormalRV.Shor.CFS.EHQuotientDeficitConcrete — the CONCRETE quotient masked-window deficit on the ACTUAL gate.

  P2 of the reviewer plan: make the `ε`-grounding concrete, not a generic restatement.  Instantiates the quotient
  Leg-A per-branch distance to the REAL `selectTruncEHModexpOf` readout:
    baseQ(x,y)  = ehCfsTarget g h N x y / 2^t   (the exact EH group target, quotiented)
    actualQ(x,y) = truncCleanReadout … (x+d·y)  (the gate's mask-free register readout, `s=0`)
  and DERIVES the Q-space distance by CONSUMING the proven gate lemmas:
    `selectTruncEHModexpOf_seed_deviation_global`  (N-space modular deviation of the gate)
    `selectTruncEHModexpOf_seed_readout`           (the `s=0` readout IS `truncCleanReadout`)
    `quotient_dist_from_Nspace_dev`                (÷2^t with the honest `+1` rounding slack, EXPLICIT).

  The one bridge the chain needs — `modDev` (modular, what the gate lemma gives) → `Nat.dist` (linear, what the
  masked window uses) — is proved here: `modDev N a b = min (Nat.dist a b) (N − Nat.dist a b)`, so under a no-wrap
  witness (`2·Nat.dist a b ≤ N`) they coincide.  No N-space window overlap, no quotient Leg-B claim.
  No `sorry`/`admit`/`axiom`/`native_decide`.
-/
import FormalRV.Shor.CFS.SelectTruncEHModexp
import FormalRV.Shor.CFS.EHQuotientLegA
import FormalRV.Shor.CFS.ModularDeviation
import FormalRV.Verifier.ProofGate

namespace FormalRV.CFS

open FormalRV.CFS.EHCfsTarget (ehCfsTarget ehCfsTarget_lt)

/-! ## §1. The `modDev` → `Nat.dist` bridge (modular vs linear distance under no-wrap). -/

/-- For `a, b < N` the one-directional cyclic distance is the linear gap, or its complement across the wrap. -/
theorem fwdDist_of_lt (N a b : ℕ) (ha : a < N) (hb : b < N) :
    fwdDist N a b = if b ≤ a then a - b else N - (b - a) := by
  unfold fwdDist
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  split_ifs with hba
  · have h1 : a + (N - b) = N + (a - b) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · have h1 : a + (N - b) = N - (b - a) := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega)]

/-- **★ modDev = Nat.dist under no-wrap.**  For `a,b < N`, `modDev N a b = min (Nat.dist a b) (N − Nat.dist a b)`;
    so when the linear gap is at most half the modulus (`2·Nat.dist a b ≤ N`, i.e. the two do not wrap around
    `0/N`), the modular and linear distances coincide. -/
theorem natDist_eq_modDev_of_noWrap (N a b : ℕ) (ha : a < N) (hb : b < N)
    (hnw : 2 * Nat.dist a b ≤ N) : modDev N a b = Nat.dist a b := by
  have hd : Nat.dist a b = (a - b) + (b - a) := rfl
  rw [hd] at hnw ⊢
  unfold modDev
  rw [fwdDist_of_lt N a b ha hb, fwdDist_of_lt N b a hb ha, Nat.min_def]
  split_ifs <;> omega

/-- **★ Linear deviation from modular deviation, under no-wrap.**  The linear `Nat.dist` is bounded by the same
    `B` that bounds the modular `modDev`, provided the two values do not wrap (`2·Nat.dist ≤ N`). -/
theorem natDist_le_of_modDev_le (N a b B : ℕ) (ha : a < N) (hb : b < N)
    (hnw : 2 * Nat.dist a b ≤ N) (h : modDev N a b ≤ B) : Nat.dist a b ≤ B :=
  (natDist_eq_modDev_of_noWrap N a b ha hb hnw) ▸ h

/-! ## §2. The concrete per-branch quotient deficit on `selectTruncEHModexpOf`. -/

/-- **★★★ CONCRETE QUOTIENT DEFICIT ON THE ACTUAL GATE (P2).**  For each register branch `(x,y)`, the Q-space
    distance between the quotiented EH group target `ehCfsTarget g h N x y / 2^t` and the gate's mask-free readout
    `truncCleanReadout … (x + d·y)` is bounded by the gate's own N-space modular deviation divided by `2^t`, plus
    the honest `+1` floor-division slack.  Derived by consuming `selectTruncEHModexpOf_seed_deviation_global`
    (modular) → `natDist_le_of_modDev_le` (no-wrap ⇒ linear) → `quotient_dist_from_Nspace_dev` (÷2^t, `+1`), with
    the `s=0` readout identified by `selectTruncEHModexpOf_seed_readout`.  This is the honest, instantiated `ε`
    magnitude (the input `baseQ`/`actualQ` to `ehWeldedLinearDeficit_canonical_quotient`), NOT a generic
    restatement.  `hNoWrap` is the physical no-wrap witness (the accurate truncated readout does not wrap `0/N`). -/
theorem gidney25_EH_quotient_deficit_on_selectTruncEHModexpOf
    (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g h N nx ny dbits d M accBits t : Nat) (W : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (hNge : 2 ≤ N) (hM : 1 ≤ M)
    (hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (P i.val) (P j.val))
    (hL : N ^ M ≤ ∏ i : Fin numP, P i.val) (h_pow : h ≡ g ^ d [MOD N])
    (x y : Nat) (hx : x < 2 ^ nx) (hy : y < 2 ^ ny) (hd : d < 2 ^ dbits)
    (hnx : nx < M) (hdny : dbits + ny < M)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < M → ainvssOf (x + d * y) j k < P j ∧
        residueConst g N (P j) (x + d * y) k * ainvssOf (x + d * y) j k % (P j) = 1)
    (hW : 0 < W) (hnw_read : truncCleanReadout P numP g N M bits t (x + d * y) + W ≤ N / 2 ^ t)
    (hNoWrap : 2 * Nat.dist (ehCfsTarget g h N x y)
        (truncCleanReadout P numP g N M bits t (x + d * y) * 2 ^ t) ≤ N) :
    Nat.dist (ehCfsTarget g h N x y / 2 ^ t) (truncCleanReadout P numP g N M bits t (x + d * y))
      ≤ ((numP * bits) * modDev N (∏ i : Fin numP, P i.val) 0 + (numP * bits) * 2 ^ t) / 2 ^ t + 1 := by
  -- Step 1: the gate's N-space modular deviation (at the `s = 0` seed).
  have hdev := selectTruncEHModexpOf_seed_deviation_global P ainvssOf numP w bits numWin g h N nx ny dbits d M
    accBits t hnumP hw hbits haccBits h2t hQfit hNge hM hco hL h_pow x y hx hy hd hnx hdny hP
  -- Step 2: identify the `s = 0` readout with `truncCleanReadout`.
  have hread := selectTruncEHModexpOf_seed_readout P ainvssOf numP w bits numWin g N nx ny d M accBits t
    hnumP hw hbits haccBits h2t hQfit x y hx hy hP W 0 hW hnw_read
  rw [hread] at hdev
  simp only [Nat.zero_add] at hdev
  -- Step 3: bound the linear gap `< N` (no wrap of the readout itself).
  have hReadoutLt : truncCleanReadout P numP g N M bits t (x + d * y) * 2 ^ t < N := by
    have h1 : truncCleanReadout P numP g N M bits t (x + d * y) + 1 ≤ N / 2 ^ t := by omega
    have h2 : (truncCleanReadout P numP g N M bits t (x + d * y) + 1) * 2 ^ t
        ≤ (N / 2 ^ t) * 2 ^ t := by gcongr
    have h3 : (N / 2 ^ t) * 2 ^ t ≤ N := Nat.div_mul_le_self N (2 ^ t)
    have hp : 0 < 2 ^ t := Nat.two_pow_pos t
    rw [add_mul, one_mul] at h2
    omega
  -- Step 4: modular ⇒ linear (no-wrap witness), then ÷2^t with the `+1` slack.
  have hNlin := natDist_le_of_modDev_le N (ehCfsTarget g h N x y)
    (truncCleanReadout P numP g N M bits t (x + d * y) * 2 ^ t)
    ((numP * bits) * modDev N (∏ i : Fin numP, P i.val) 0 + (numP * bits) * 2 ^ t)
    (ehCfsTarget_lt g h N x y (by omega)) hReadoutLt hNoWrap hdev
  exact quotient_dist_from_Nspace_dev t (ehCfsTarget g h N x y)
    (truncCleanReadout P numP g N M bits t (x + d * y))
    ((numP * bits) * modDev N (∏ i : Fin numP, P i.val) 0 + (numP * bits) * 2 ^ t) hNlin

#verify_clean fwdDist_of_lt
#verify_clean natDist_eq_modDev_of_noWrap
#verify_clean natDist_le_of_modDev_le
#verify_clean gidney25_EH_quotient_deficit_on_selectTruncEHModexpOf

end FormalRV.CFS
