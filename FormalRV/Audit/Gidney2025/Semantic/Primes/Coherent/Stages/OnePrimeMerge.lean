import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Stages.OnePrimeStage5

/-!
# Third-loop branch signs cancel and the branches merge

The third loop's branch sign and the reverse third loop's sign cancel at every member: `sign_cancel` shows
that their product depends on the reading of the records alone, and `κrec_norm` that the merged sign `κrec`
has modulus `1 / √2^N`, so the branches merge once the records are forgotten.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open HoareUnloop3Coherent (sgnS phaseN)
open FormalRV.QParamSpec.BasisRail (bitN)
open HoareLoop3Coherent (nRec givenW)
open HoareDlogTables (Tables)

/-- the merged sign of a reading `M` of the third loop's records -/
noncomputable def κrec (w : String → Nat) (M : Nat) : ℂ :=
  (-1 : ℂ) ^ ((List.range ((w "W3a" - 2) * w "W3b")).foldl (fun acc t ↦ acc + bitN M t) 0) /
    (Real.sqrt ((2 : ℝ) ^ nRec w) : ℂ)

/-- the two loops' signs cancel up to the reading's own sign -/
theorem sign_cancel (T : Tables) (w3 w5 : String → Nat) (hw : w5 "w3" = w3 "w3") (hA : w5 "W3a" = w3 "W3a")
    (hB : w5 "W3b" = w3 "W3b") (he : w5 "ell" = w3 "ell") (hi : w5 "i" = w3 "i") (M d : Nat) :
    l3κ T (Symbolic.Env.update w3 "rec" M) d * sgnS T (Symbolic.Env.update w5 "rec" M) d = κrec w3 M := by
  have a3 (s : String) (h : s ≠ "rec") : Symbolic.Env.update w3 "rec" M s = w3 s := by simp [Symbolic.Env.update, h]
  have a5 (s : String) (h : s ≠ "rec") : Symbolic.Env.update w5 "rec" M s = w5 s := by simp [Symbolic.Env.update, h]
  have r3 : Symbolic.Env.update w3 "rec" M "rec" = M := by simp [Symbolic.Env.update]
  have r5 : Symbolic.Env.update w5 "rec" M "rec" = M := by simp [Symbolic.Env.update]
  have hn : nRec (Symbolic.Env.update w3 "rec" M) = nRec w3 := by
    simp [nRec, HoareLoop3Coherent.tripLen, Symbolic.Env.update]
  unfold l3κ sgnS κrec
  rw [hn, a3 "W3a" (by decide), a3 "w3" (by decide), a3 "W3b" (by decide), a3 "ell" (by decide),
    a3 "i" (by decide), r3, a5 "W3a" (by decide), a5 "w3" (by decide), a5 "W3b" (by decide),
    a5 "ell" (by decide), a5 "i" (by decide), r5, hw, hA, hB, he, hi]
  set S := (List.range (w3 "W3a" - 2)).foldl (fun acc u ↦ acc +
    phaseN T (w3 "w3") (w3 "W3a") (w3 "W3b") (w3 "ell") (w3 "i") M d u) 0
  set P := (List.range ((w3 "W3a" - 2) * w3 "W3b")).foldl (fun acc t ↦ acc + bitN M t) 0
  have h1 : ((-1 : ℂ) ^ S) * (-1) ^ S = 1 := by rw [← mul_pow]; norm_num
  calc (-1 : ℂ) ^ S / (Real.sqrt ((2 : ℝ) ^ nRec w3) : ℂ) * (-1) ^ (S + P)
      = ((-1 : ℂ) ^ S * (-1) ^ S) * (-1) ^ P / (Real.sqrt ((2 : ℝ) ^ nRec w3) : ℂ) := by
        rw [pow_add]; ring
    _ = (-1 : ℂ) ^ P / (Real.sqrt ((2 : ℝ) ^ nRec w3) : ℂ) := by rw [h1, one_mul]

/-- the merged sign has modulus `1 / √2^N` -/
theorem κrec_norm (w : String → Nat) (M : Nat) :
    (2 ^ nRec w : ℂ) * (κrec w M * star (κrec w M)) = 1 := by
  set P := (List.range ((w "W3a" - 2) * w "W3b")).foldl (fun acc t ↦ acc + bitN M t) 0
  set s := Real.sqrt ((2 : ℝ) ^ nRec w) with hsdef
  have hs : s * s = (2 : ℝ) ^ nRec w := Real.mul_self_sqrt (by positivity)
  have hs0 : s * s ≠ 0 := by rw [hs]; positivity
  have hr : κrec w M = (((-1 : ℝ) ^ P / s : ℝ) : ℂ) := by
    unfold κrec; push_cast; rfl
  have h1 : ((-1 : ℝ) ^ P) * ((-1) ^ P) = 1 := by rw [← mul_pow]; norm_num
  have key : (2 : ℝ) ^ nRec w * ((-1) ^ P / s) * ((-1) ^ P / s) = 1 := by
    calc (2 : ℝ) ^ nRec w * ((-1) ^ P / s) * ((-1) ^ P / s)
        = (2 : ℝ) ^ nRec w * ((-1) ^ P * (-1) ^ P) / (s * s) := by ring
      _ = 1 := by rw [h1, hs, mul_one, div_self (by positivity)]
  rw [hr, Complex.star_def, Complex.conj_ofReal]
  push_cast
  have := congrArg (fun r : ℝ ↦ (r : ℂ)) key
  push_cast at this
  linear_combination this

#verify_clean sign_cancel
#verify_clean κrec_norm

end FormalRV.Audit.Gidney2025.OnePrimeFramed
