/-
  FormalRV.Shor.GidneyInPlace.CosetStateOrthonormal — orthonormality of the Zalka/Gidney coset states.

  The GE2021 selected-coset oracle writes an ENCODED target: residue `r` ↦ its coset state
  `cosetState dim N m r` (a uniform superposition over the `2^m`-representative window), NOT a raw basis
  vector.  To feed this encoding into the encoded-target ideal-QFT marginal
  (`prob_partial_meas_twoRegEncodedQFTMeasState`), we need the coset states to be an ORTHONORMAL family.

  This file proves exactly that, on the real state, from the two combinatorial facts already in the repo:
    * `cosetWindow_disjoint` — distinct canonical residues `r ≠ r' (< N)` have disjoint windows ⇒ cross
      inner products vanish;
    * `cosetWindow_card` — each window has exactly `2^m` representatives ⇒ the diagonal is `2^m·(1/2^m)=1`.

  HONEST SCOPE: this is the coherent ideal-QFT semantic ingredient (an orthonormality fact about the coset
  encoding), NOT the selected-coset output equality, semi-classical recycling, or any resource weld.
  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Shor.GidneyInPlace.OutOfPlaceCoset.Def.CosetEphys
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.GidneyInPlace.CosetStateOrthonormal

open scoped BigOperators
open FormalRV.Shor.GidneyInPlace.ApproxOp (cosetState)
open FormalRV.Shor.GidneyInPlace.CosetClass (cosetWindow cosetWindow_card)
open FormalRV.Shor.GidneyInPlace.CosetEphys (cosetWindow_disjoint)

/-- **★ Orthonormality of the coset encoding (canonical residues).**  For canonical residues `r, r' < N`
    (with the window for `r` fitting the register), the inner product of the coset states is the Kronecker
    delta `δ_{r r'}`.  Cross terms vanish by `cosetWindow_disjoint`; the diagonal is `2^m·(1/2^m) = 1` by
    `cosetWindow_card`.  This is exactly the `enc`-orthonormality hypothesis
    `prob_partial_meas_twoRegEncodedQFTMeasState` consumes with `enc r := cosetState dim N m r`. -/
theorem cosetState_inner (dim N m r r' : Nat) (hN : 0 < N)
    (hr : r < N) (hr' : r' < N) (hfit : r + (2 ^ m - 1) * N < dim) :
    (∑ z : Fin dim, starRingEnd ℂ (cosetState dim N m r' z 0) * cosetState dim N m r z 0)
      = if r = r' then (1 : ℂ) else 0 := by
  by_cases hrr : r = r'
  · subst hrr
    rw [if_pos rfl]
    have hterm : ∀ z : Fin dim,
        starRingEnd ℂ (cosetState dim N m r z 0) * cosetState dim N m r z 0
          = if z ∈ cosetWindow dim N m r then ((1 / 2 ^ m : ℝ) : ℂ) else 0 := by
      intro z
      simp only [cosetState]
      by_cases hz : z ∈ cosetWindow dim N m r
      · rw [if_pos hz, Complex.conj_ofReal, ← Complex.ofReal_mul, if_pos hz]
        congr 1
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity)]
      · simp only [if_neg hz, map_zero, mul_zero]
    rw [Finset.sum_congr rfl (fun z _ => hterm z), Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, cosetWindow_card dim N m r hN hfit, nsmul_eq_mul]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    norm_num
  · rw [if_neg hrr]
    refine Finset.sum_eq_zero (fun z _ => ?_)
    have hdisj := cosetWindow_disjoint dim N m r r' hN hr hr' hrr
    by_cases hzr : z ∈ cosetWindow dim N m r
    · have hzr' : z ∉ cosetWindow dim N m r' := Finset.disjoint_left.mp hdisj hzr
      simp only [cosetState, if_neg hzr', map_zero, zero_mul]
    · simp only [cosetState, if_neg hzr, mul_zero]

#verify_clean FormalRV.Shor.GidneyInPlace.CosetStateOrthonormal.cosetState_inner

end FormalRV.Shor.GidneyInPlace.CosetStateOrthonormal
