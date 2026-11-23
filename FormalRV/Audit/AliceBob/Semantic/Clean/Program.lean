import FormalRV.Audit.AliceBob.Semantic.Clean.Modexp

/-!
# Clean targets in `AliceBob.prog`: the program body

`abProgram_clean`: the body of `alicebob`, from a start with every lane some Toffoli writes and
every record the program writes at `0`, ends in the coarse state over the program's records.  With
`CleanJ.ccxClean` it gives the clean premise of `endpoint_spec_and`: every Toffoli of every
execution of the body finds its target at `0` (`Compilation/CatEndToEnd.source_ccx_clean`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace FormalRV.Audit.AliceBob.Semantic.Clean

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Audit.AliceBob.Compilation

variable {ae : ArrEnv} {dim : Nat}

set_option maxHeartbeats 600000 in
/-- **The body of `alicebob`**: from a start with every lane some Toffoli writes and every record
the program writes at `0`, the exponent prepared, the approximate modular exponentiation, the
measurement of the accumulator's data lanes, the phase gradient and the two semiclassical Fourier
transforms end in the coarse state over the program's records `[top, L.top + (P * (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)) + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + L.W1 * (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2))) + L.f + 1 + (mx + (mx - 1) * (g - 1)) + (my + (my - 1) * (g - 1)))`. -/
theorem abProgram_clean (L : Lay) (hL : L.Ok) (env : VarEnv) (hE : L.Env env ae)
    (P M m expBase mx my g : Nat) (hP : (GExpr.var "P").eval env ae = P)
    (hM : (GExpr.var "maskBits").eval env ae = M) (hMf : M ≤ L.f + 1)
    (hm : (GExpr.var "m").eval env ae = m) (hexp : (GExpr.var "expBase").eval env ae = expBase)
    (hmx : (GExpr.var "mx").eval env ae = mx) (hmy : (GExpr.var "my").eval env ae = my)
    (hg : (GExpr.var "gradBits").eval env ae = g)
    (hgB : (GExpr.var "gradBase").eval env ae = L.dlogBase) (hexpD : expBase + m ≤ L.dlogBase)
    (hmxy : mx + my = m) (hmx1 : 1 ≤ mx) (hmy1 : 1 ≤ my) (hg2 : 2 ≤ g) (hgD : g ≤ L.D)
    (hrecs : L.top + (P * (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)) + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + L.W1 * (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2))) + L.f + 1 + (mx + (mx - 1) * (g - 1)) + (my + (my - 1) * (g - 1)) ≤ L.recBase) (K : Know) (hK : ZeroOn K (L.W L.top (L.top + (P * (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)) + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + L.W1 * (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2))) + L.f + 1 + (mx + (mx - 1) * (g - 1)) + (my + (my - 1) * (g - 1))))) :
    CleanJ abSourceGadgets ae dim env 0 K abSourceProgram
      (K.coarse L.top L.Z (L.R L.top (L.top + (P * (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)) + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + L.W1 * (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2))) + L.f + 1 + (mx + (mx - 1) * (g - 1)) + (my + (my - 1) * (g - 1))))) := by
  have hZ : ZeroOn K L.Z := fun w hw ↦ hK w (by simp [Lay.W, hw])
  have hL' := hL
  have hE' := hE
  obtain ⟨eD, ecl, ef, eell, eW1, ew1, ew3, eW3b, ew4, eW4, eW3a, edl, eacc, eres, ehelp, eaddr,
    epp, etop, erec⟩ := hE
  ev_simp at hP hM hm hexp hmx hmy hg hgB
  ev_simp at eD ecl ef eell eW1 ew1 ew3 eW3b ew4 eW4 eW3a edl eacc eres ehelp eaddr epp etop erec
  obtain ⟨hcl, hclD, hf', hell', hdlog, hacc', hres, hhelp, haddr, hpp', hrec, hw1', hw3', hw4,
    ha1, ha3, ha4, hp1, hp3, hp4, hres3, hres4, hW3a⟩ := hL
  unfold abSourceProgram
  refine CleanJ.weaken (K := K.coarse L.top L.Z (L.R L.top L.top)) ?_ (Know.coarse_le_self hZ)
    (Know.Le.refl _)
  -- the exponent register in uniform superposition
  refine CleanJ.seq (CleanJ.loop_const (fun b hb ↦ CleanJ.weaken (CleanJ.H_forget
    (K := K.coarse L.top L.Z (L.R L.top L.top))
    (F := fun w ↦ decide (expBase ≤ w ∧ w < expBase + m))
    (by ev_simp [hexp, hm] at hb ⊢; simp only [decide_eq_true_eq]; omega)) (Know.forget_le _ _)
    (Know.coarse_step_forget (R₂ := fun _ ↦ false) (by lay_tac) (by lay_tac) (by lay_tac)))) ?_
  -- the approximate modular exponentiation
  refine CleanJ.seq (CleanJ.weaken (abApproxModexp_clean L hL' env hE' P M L.top hP hM hMf _
      (by ev_simp [etop]) le_rfl (by omega) _ ?hmod) (Know.Le.refl _)
      (K₁ := K.coarse L.top L.Z (L.R L.top (L.top + (P * (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)) + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + L.W1 * (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2))))))
      ((Know.coarse_mono (by lay_tac)).trans (Know.coarse_twice K))) ?_
  case hmod =>
    exact zeroOn_mono (zeroOn_coarse (R' := fun w ↦ decide (L.top ≤ w ∧ w < L.top + (P * (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)) + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + L.W1 * (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2))) + L.f + 1 + (mx + (mx - 1) * (g - 1)) + (my + (my - 1) * (g - 1))))
      (zeroOn_mono hK (by lay_tac)) (by lay_tac)) (by lay_tac)
  -- the accumulator's data lanes measured
  refine CleanJ.seq (CleanJ.weaken (mzDescending_clean _ 0 (L.f + 1) (L.accBase + 1) (L.top + (P * (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)) + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + L.W1 * (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2)))) _ _ _ _
      (by ev_simp [ef]) (by ev_simp [eacc]) (by ev_simp)
      (by ev_simp [etop, hP, eW1, ew1, eD, ecl, ew3, eW3a, eW3b, eell, ew4, eW4, ef]; omega) _)
      (Know.Le.refl _) (K₁ := K.coarse L.top L.Z (L.R L.top (L.top + (P * (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)) + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + L.W1 * (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2))) + L.f + 1)))
      (Know.coarse_step_forget (R₂ := L.R (L.top + (P * (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)) + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + L.W1 * (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2)))) (L.top + (P * (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)) + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + L.W1 * (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2))) + L.f + 1)) (by lay_tac) (by lay_tac)
        (by lay_tac))) ?_
  -- the phase gradient
  refine CleanJ.seq (CleanJ.weaken (gGradientPrep_clean _ 0 g L.dlogBase _ _ (by ev_simp [hg])
      (by ev_simp [hgB]) _) (Know.Le.refl _)
      (K₁ := K.coarse L.top L.Z (L.R L.top (L.top + (P * (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)) + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + L.W1 * (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2))) + L.f + 1)))
      (Know.coarse_step_forget (R₂ := fun _ ↦ false) (by lay_tac) (by lay_tac) (by lay_tac))) ?_
  -- the two semiclassical Fourier transforms
  refine CleanJ.seq (CleanJ.weaken (gQftMeasure_clean L hL' _ expBase mx g (L.top + (P * (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)) + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + L.W1 * (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2))) + L.f + 1)
      _ _ _ _ _ (by ev_simp [hexp]) (by ev_simp [hmx]) (by ev_simp [hgB]) (by ev_simp [hg])
      (by ev_simp [etop, hP, eW1, ew1, eD, ecl, ew3, eW3a, eW3b, eell, ew4, eW4, ef]; omega)
      hmx1 (by omega) hg2 hgD (by omega) (by omega) _ ?hq1) (Know.Le.refl _)
      (K₁ := K.coarse L.top L.Z (L.R L.top (L.top + (P * (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)) + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + L.W1 * (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2))) + L.f + 1 + (mx + (mx - 1) * (g - 1)))))
      ((Know.coarse_mono (by lay_tac)).trans (Know.coarse_twice K))) ?_
  case hq1 =>
    exact zeroOn_mono (zeroOn_coarse (R' := fun w ↦ decide (L.top + (P * (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)) + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + L.W1 * (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2))) + L.f + 1 ≤ w ∧ w < L.top + (P * (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)) + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + L.W1 * (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2))) + L.f + 1 + (mx + (mx - 1) * (g - 1)) + (my + (my - 1) * (g - 1))))
      (zeroOn_mono hK (by lay_tac)) (by lay_tac)) (by lay_tac)
  refine CleanJ.weaken (gQftMeasure_clean L hL' _ (expBase + mx) my g (L.top + (P * (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)) + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + L.W1 * (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2))) + L.f + 1 + (mx + (mx - 1) * (g - 1)))
      _ _ _ _ _ (by ev_simp [hexp, hmx]) (by ev_simp [hmy]) (by ev_simp [hgB]) (by ev_simp [hg])
      (by
        ev_simp [etop, hP, eW1, ew1, eD, ecl, ew3, eW3a, eW3b, eell, ew4, eW4, ef, hmx, hg]
        omega)
      hmy1 (by omega) hg2 hgD (by omega) (by omega) _ ?hq2) (Know.Le.refl _)
      ((Know.coarse_mono (by lay_tac)).trans (Know.coarse_twice K))
  case hq2 =>
    exact zeroOn_mono (zeroOn_coarse (R' := fun w ↦ decide (L.top + (P * (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)) + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + L.W1 * (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2))) + L.f + 1 + (mx + (mx - 1) * (g - 1)) ≤ w ∧ w < L.top + (P * (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)) + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + L.W1 * (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2))) + L.f + 1 + (mx + (mx - 1) * (g - 1)) + (my + (my - 1) * (g - 1))))
      (zeroOn_mono hK (by lay_tac)) (by lay_tac)) (by lay_tac)

#verify_clean abProgram_clean

end FormalRV.Audit.AliceBob.Semantic.Clean
