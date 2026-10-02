import FormalRV.Examples.Grover.ClosedForm
import Mathlib.Analysis.Complex.Trigonometric

set_option autoImplicit false

namespace FormalRV.Examples.Grover.OddBinomial

open scoped BigOperators

theorem sum_pairs {R : Type*} [AddCommMonoid R] (f : Nat → R) (n : Nat) :
    (∑ i ∈ Finset.range (2*n), f i) = ∑ j ∈ Finset.range n, (f (2*j) + f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    exact add_assoc _ _ _

theorem power_im (x y : ℝ) (k : Nat) :
    (((x : ℂ) + (y : ℂ)*Complex.I)^(2*k+1)).im =
      ∑ j ∈ Finset.range (k+1), (-1:ℝ)^j * (Nat.choose (2*k+1) (2*j+1):ℝ) *
        x^(2*(k-j)) * y^(2*j+1) := by
  rw [show (x:ℂ)+(y:ℂ)*Complex.I = (y:ℂ)*Complex.I+(x:ℂ) by ring, add_pow]
  rw [← Complex.imCLM_apply, map_sum]
  simp only [Complex.imCLM_apply]
  rw [show 2*k+1+1 = 2*(k+1) by omega, sum_pairs]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
  have he : (Complex.I : ℂ)^(2*j) = (-1:ℂ)^j := by rw [pow_mul, Complex.I_sq]
  have ho : (Complex.I : ℂ)^(2*j+1) = (-1:ℂ)^j * Complex.I := by rw [pow_add, he, pow_one]
  have hex : 2*k+1-(2*j+1) = 2*(k-j) := by omega
  simp only [mul_pow, he, ho, hex, show (-1:ℂ) = Complex.ofReal (-1) from by norm_num,
    ← Complex.ofReal_pow]
  simp only [Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
    Complex.natCast_im, Complex.I_re, Complex.I_im]
  norm_num
  ring

theorem sine (θ : ℝ) (k : Nat) :
    Real.sin ((2*(k:ℝ)+1)*θ) =
      ∑ j ∈ Finset.range (k+1), (-1:ℝ)^j * (Nat.choose (2*k+1) (2*j+1):ℝ) *
        (Real.cos θ)^(2*(k-j)) * (Real.sin θ)^(2*j+1) := by
  have hd := congrArg Complex.im (Complex.cos_add_sin_mul_I_pow (2*k+1) (θ:ℂ))
  have harg : ((2*k+1:Nat):ℂ)*(θ:ℂ) = Complex.ofReal ((2*(k:ℝ)+1)*θ) := by push_cast; ring
  rw [harg] at hd
  have hp := power_im (Real.cos θ) (Real.sin θ) k
  have ht (z : ℝ) : (Complex.cos (Complex.ofReal z) + Complex.sin (Complex.ofReal z)*Complex.I).im = Real.sin z := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
  rw [← hp]
  calc
    Real.sin ((2*(k:ℝ)+1)*θ) =
        (Complex.cos (Complex.ofReal ((2*(k:ℝ)+1)*θ)) +
          Complex.sin (Complex.ofReal ((2*(k:ℝ)+1)*θ))*Complex.I).im := (ht _).symm
    _ = _ := by simpa only [Complex.ofReal_cos,Complex.ofReal_sin] using hd.symm

#verify_clean FormalRV.Examples.Grover.OddBinomial.power_im
#verify_clean FormalRV.Examples.Grover.OddBinomial.sine

end FormalRV.Examples.Grover.OddBinomial
