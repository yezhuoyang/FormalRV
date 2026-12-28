import FormalRV.Audit.IonQ.Semantic.Success.IdealOracle
import FormalRV.Audit.IonQ.Resource.Logical.SuccessModel

/-!
# The paper's point: registers of 257 and 209 bits on secp256k1

The program reads `w0 + nWin·wWin = 18 + 28·16 = 466` exponent bits, the first `nb + 1 = 257` as the
scalar of the generator and the other `209` as the scalar of the target (three windows of 16 bits
fewer than a second register of 257).

* `paper_oracle_success`: on the group of secp256k1, approximate oracles drawn at random, every
  input failing with probability at most `p_f = 0.03346`, read a good pair with expected probability
  at least `0.553`: the paper's figure before logical errors.  The hypotheses are about the oracle
  (its exactness outside the failing inputs and the bound `p_f`); Mosca's bound and the bound for an
  approximate oracle are proved.
* `first_register`: `2r < 2^257`, so the first outcome of a good pair determines the character `k`
  (`Shor.DiscreteLog.good_first`).
* `second_register`: `2r/2^209 + 1 ≤ 2^48`, so the second outcome leaves at most `2^48` candidates
  for `d·k mod r` (`Shor.DiscreteLog.good_second`), hence for the logarithm: the search the paper's
  dropped windows leave to the classical post-processing.
-/

set_option autoImplicit false

namespace FormalRV.Audit.IonQ.Success

open scoped BigOperators
open FormalRV.Shor.DiscreteLog
open FormalRV.Audit.IonQ.Resource.Logical (secpOrder moscaBound pFail oracle_bound sqrt_mosca)

/-- The bits of the generator's scalar: `nb + 1`. -/
def scalarBits1 : ℕ := 257

/-- The bits of the target's scalar: `w0 + nWin·wWin − (nb + 1)`. -/
def scalarBits2 : ℕ := 209

theorem scalarBits_total : scalarBits1 + scalarBits2 = 18 + 28 * 16 := rfl

theorem secpOrder_pos : 0 < secpOrder := by norm_num [secpOrder]

set_option exponentiation.threshold 300 in
/-- `2r < 2^257`: the first outcome of a good pair determines the character. -/
theorem first_register : 2 * secpOrder < 2 ^ scalarBits1 := by
  unfold secpOrder scalarBits1
  decide

/-- `2r/2^209 + 1 ≤ 2^48`: the second outcome leaves at most `2^48` candidates. -/
theorem second_register : 2 * secpOrder / 2 ^ scalarBits2 + 1 ≤ 2 ^ 48 := by
  norm_num [secpOrder, scalarBits2]

open scoped Classical in
/-- **The paper's `0.553`.**  On secp256k1, with registers of 257 and 209 bits, approximate oracles
`h ω` drawn with weights `w ω`, each agreeing with the ideal oracle outside its failing inputs
`B ω`, every input failing with probability at most `p_f = 0.03346` over the draw, read a good pair
with expected probability at least `0.553`. -/
theorem paper_oracle_success {Ω : Type*} [Fintype Ω] (d : ℕ)
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (h : Ω → Pair scalarBits1 scalarBits2 → EuclideanSpace ℂ (Fin secpOrder))
    (B : Ω → Finset (Pair scalarBits1 scalarBits2))
    (hagree : ∀ ω, ∀ e ∉ B ω, dlogOracle secpOrder d scalarBits1 scalarBits2 secpOrder_pos e =
    h ω e) (hh : ∀ ω e, ‖h ω e‖ ≤ 1)
    (hp : ∀ e, ∑ ω, w ω * (if e ∈ B ω then 1 else 0) ≤ pFail) :
    (553 : ℝ) / 1000 ≤ ∑ ω, w ω * prob (dlogKernel scalarBits1 scalarBits2)
      (goodOutcomes secpOrder d scalarBits1 scalarBits2) (h ω) := by
  have hmain := approximate_oracle_good secpOrder d scalarBits1 scalarBits2 secpOrder_pos
    (by norm_num [scalarBits1]) (by norm_num [scalarBits2]) w hw0 hw1 h B hagree hh pFail hp
  have hs := sqrt_mosca
  have hb := oracle_bound.1
  unfold moscaBound at hs hb
  have hpos : 0 ≤ Real.sqrt (((secpOrder : ℝ) - 1) / secpOrder * (8 / Real.pi ^ 2) ^ 2) -
      2 * pFail := by
    unfold pFail
    linarith [hs.1]
  refine hb.trans (le_trans ?_ hmain)
  exact pow_le_pow_left₀ hpos (le_max_right _ _) 2

#verify_clean first_register
#verify_clean second_register
#verify_clean paper_oracle_success

end FormalRV.Audit.IonQ.Success
