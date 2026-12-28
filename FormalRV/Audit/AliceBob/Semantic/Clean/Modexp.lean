import FormalRV.Audit.AliceBob.Semantic.Clean.OnePrime
import FormalRV.Audit.AliceBob.Semantic.Clean.Tail

/-!
# Clean targets in `AliceBob.prog`: the primes and the modular exponentiation

`abPrimes_clean`: the primes, each in its own window of records; `abApproxModexp_clean`: the
approximate modular exponentiation (the mask scattered into the accumulator, the primes, the tail);
`Clean/Program` consumes them.
-/

set_option autoImplicit false

namespace FormalRV.Audit.AliceBob.Semantic.Clean

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Audit.AliceBob.Compilation

variable {ae : ArrEnv} {dim : Nat}

set_option maxHeartbeats 400000 in
/-- **`abPrimes`**: `P` primes, each in its own window. -/
theorem abPrimes_clean (L : Lay) (hL : L.Ok) (env : VarEnv) (hE : L.Env env ae) (P cb : Nat)
    (hP : (GExpr.var "P").eval env ae = P) (e₁ : GExpr) (he₁ : e₁.eval env ae = cb)
    (hcb : L.top ≤ cb) (hcbe : cb + P *
    (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) +
    (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) *
    (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 *
    (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) +
    ((L.W3a - 2) * (2 * L.W3b *
    (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell +
    2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)) ≤ L.recBase) (K : Know)
    (hK : ZeroOn K (L.W cb (cb + P *
    (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) +
    (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) *
    (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 *
    (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) +
    ((L.W3a - 2) * (2 * L.W3b *
    (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell +
    2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2))))) :
    CleanJ abSourceGadgets ae dim env 0 K (.call "abPrimes" [e₁] MapExpr.idM)
      (K.coarse L.top L.Z (L.R cb
      (cb + P * (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) +
      (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) *
      (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 *
      (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) +
      ((L.W3a - 2) * (2 * L.W3b *
      (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 *
      L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2))))) := by
  have hZ : ZeroOn K L.Z := fun w hw ↦ hK w (by simp [Lay.W, hw])
  have hL' := hL
  obtain ⟨eD, ecl, ef, eell, eW1, ew1, ew3, eW3b, ew4, eW4, eW3a, edl, eacc, eres, ehelp, eaddr,
    epp, etop, erec⟩ := hE
  ev_simp at eD ecl ef eell eW1 ew1 ew3 eW3b ew4 eW4 eW3a edl eacc eres ehelp eaddr epp etop erec hP
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.weaken (K := K.coarse L.top L.Z (L.R cb cb)) ?_ (Know.coarse_le_self hZ)
    (Know.Le.refl _)
  refine CleanJ.forRange_le
    (fun i ↦ K.coarse L.top L.Z
    (L.R cb (cb + i * (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) +
    (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) *
    (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 *
    (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) +
    ((L.W3a - 2) * (2 * L.W3b *
    (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell +
    2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)))))
    (fun i hi ↦ ?_) (Know.coarse_mono (by lay_tac)) ?_
  · ev_simp [hP] at hi
    have hZ1 : (i + 1) * (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)) = i * (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)) + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)) := Nat.succ_mul _ _
    have hZ2 : (i + 1) * (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)) ≤ P * (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)) := Nat.mul_le_mul_right _ (by omega)
    refine CleanJ.weaken (abOnePrime_clean L hL' _ ⟨by ev_simp [eD], by ev_simp [ecl],
      by ev_simp [ef], by ev_simp [eell], by ev_simp [eW1], by ev_simp [ew1], by ev_simp [ew3],
      by ev_simp [eW3b], by ev_simp [ew4], by ev_simp [eW4], by ev_simp [eW3a], by ev_simp [edl],
      by ev_simp [eacc], by ev_simp [eres], by ev_simp [ehelp], by ev_simp [eaddr],
      by ev_simp [epp], by ev_simp [etop], by ev_simp [erec]⟩ i
        (cb + i * (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) +
        (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) *
        (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 *
        (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) +
        ((L.W3a - 2) * (2 * L.W3b *
        (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 *
        L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2))) _ _ (by ev_simp)
      (by ev_simp [eW1, ew1, eD, ecl, ew3, eW3a, eW3b, eell, ew4, eW4, ef, he₁, Nat.zero_add])
      (by omega) (by omega) _ ?hstep) (Know.Le.refl _)
      ((Know.coarse_mono (by lay_tac)).trans (Know.coarse_twice K))
    case hstep =>
      exact zeroOn_mono (zeroOn_coarse
        (R' := fun w ↦ decide (cb + i *
        (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) +
        (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) *
        (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 *
        (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) +
        ((L.W3a - 2) * (2 * L.W3b *
        (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 *
        L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)) ≤ w ∧
        w < cb + i * (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)) + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)))) (zeroOn_mono hK (by lay_tac)) (by lay_tac)) (by lay_tac)
  · ev_simp [hP]
    exact Know.Le.refl _

set_option maxHeartbeats 300000 in
/-- **`abApproxModexp`**: the mask scattered into the accumulator, the primes, the tail. -/
theorem abApproxModexp_clean (L : Lay) (hL : L.Ok) (env : VarEnv) (hE : L.Env env ae)
    (P M cb : Nat) (hP : (GExpr.var "P").eval env ae = P)
    (hM : (GExpr.var "maskBits").eval env ae = M) (hMf : M ≤ L.f + 1) (e₁ : GExpr)
    (he₁ : e₁.eval env ae = cb) (hcb : L.top ≤ cb) (hcbe : cb + (P * (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)) + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + L.W1 * (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2))) ≤ L.recBase)
    (K : Know) (hK : ZeroOn K (L.W cb (cb + (P * (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)) + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + L.W1 * (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2)))))) :
    CleanJ abSourceGadgets ae dim env 0 K (.call "abApproxModexp" [e₁] MapExpr.idM)
      (K.coarse L.top L.Z (L.R cb (cb + (P * (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)) + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + L.W1 * (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2)))))) := by
  have hZ : ZeroOn K L.Z := fun w hw ↦ hK w (by simp [Lay.W, hw])
  have hL' := hL
  have hE' := hE
  obtain ⟨eD, ecl, ef, eell, eW1, ew1, ew3, eW3b, ew4, eW4, eW3a, edl, eacc, eres, ehelp, eaddr,
    epp, etop, erec⟩ := hE
  ev_simp at hP hM
  ev_simp at eD ecl ef eell eW1 ew1 ew3 eW3b ew4 eW4 eW3a edl eacc eres ehelp eaddr epp etop erec
  obtain ⟨hcl, hclD, hf', hell', hdlog, hacc', hres, hhelp, haddr, hpp', hrec, hw1', hw3', hw4,
    ha1, ha3, ha4, hp1, hp3, hp4, hres3, hres4, hW3a⟩ := hL
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.weaken (K := K.coarse L.top L.Z (L.R cb cb)) ?_ (Know.coarse_le_self hZ)
    (Know.Le.refl _)
  -- the mask
  refine CleanJ.seq (CleanJ.weaken (scatterBand_clean _ 0 L.accBase M (by ev_simp [eacc])
      (by ev_simp [hM]) _) (Know.Le.refl _) (K₁ := K.coarse L.top L.Z (L.R cb cb))
      (Know.coarse_step_forget (R₂ := fun _ ↦ false) (by lay_tac) (by ev_simp; lay_tac)
        (by ev_simp; lay_tac))) ?_
  -- the primes
  refine CleanJ.seq (CleanJ.weaken (abPrimes_clean L hL' _ ⟨by ev_simp [eD], by ev_simp [ecl],
      by ev_simp [ef], by ev_simp [eell], by ev_simp [eW1], by ev_simp [ew1], by ev_simp [ew3],
      by ev_simp [eW3b], by ev_simp [ew4], by ev_simp [eW4], by ev_simp [eW3a], by ev_simp [edl],
      by ev_simp [eacc], by ev_simp [eres], by ev_simp [ehelp], by ev_simp [eaddr],
      by ev_simp [epp], by ev_simp [etop], by ev_simp [erec]⟩ P cb (by ev_simp [hP]) _
      (by ev_simp [he₁]) hcb (by omega) _ ?hpr) (Know.Le.refl _)
      (K₁ := K.coarse L.top L.Z
        (L.R cb (cb + P * (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) *
        (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) *
        (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 *
        (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) +
        ((L.W3a - 2) * (2 * L.W3b *
        (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 *
        L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)))))
      ((Know.coarse_mono (by lay_tac)).trans (Know.coarse_twice K))) ?_
  case hpr =>
    exact zeroOn_mono (zeroOn_coarse (R' := fun w ↦ decide (cb ≤ w ∧ w < cb + (P * (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)) + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + L.W1 * (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2)))))
      (zeroOn_mono hK (by lay_tac)) (by lay_tac)) (by lay_tac)
  -- the tail
  refine CleanJ.weaken (tailAfterPrimes_clean L hL' _ ⟨by ev_simp [eD], by ev_simp [ecl],
      by ev_simp [ef], by ev_simp [eell], by ev_simp [eW1], by ev_simp [ew1], by ev_simp [ew3],
      by ev_simp [eW3b], by ev_simp [ew4], by ev_simp [eW4], by ev_simp [eW3a], by ev_simp [edl],
      by ev_simp [eacc], by ev_simp [eres], by ev_simp [ehelp], by ev_simp [eaddr],
      by ev_simp [epp], by ev_simp [etop], by ev_simp [erec]⟩
        (cb + P * (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) +
        (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) *
        (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 *
        (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) +
        ((L.W3a - 2) * (2 * L.W3b *
        (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 *
        L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2))) _
      (by ev_simp [eW1, ew1, eD, ecl, ew3, eW3a, eW3b, eell, ew4, eW4, ef, he₁, hP]) (by omega)
      (by omega) _ ?htl) (Know.Le.refl _)
      ((Know.coarse_mono (by lay_tac)).trans (Know.coarse_twice K))
  case htl =>
    exact zeroOn_mono (zeroOn_coarse
      (R' := fun w ↦ decide (cb + P *
      (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) +
      (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) *
      (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 *
      (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) +
      ((L.W3a - 2) * (2 * L.W3b *
      (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 *
      L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)) ≤ w ∧
      w < cb + (P * (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)) + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + L.W1 * (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2))))) (zeroOn_mono hK (by lay_tac)) (by lay_tac)) (by lay_tac)

#verify_clean abPrimes_clean
#verify_clean abApproxModexp_clean

end FormalRV.Audit.AliceBob.Semantic.Clean
