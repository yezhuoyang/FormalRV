import FormalRV.Audit.AliceBob.Semantic.Clean.Reduce
import FormalRV.Audit.AliceBob.Semantic.Clean.Loop1
import FormalRV.Audit.AliceBob.Semantic.Clean.Loop3
import FormalRV.Audit.AliceBob.Semantic.Clean.Loop4
import FormalRV.Audit.AliceBob.Semantic.Clean.Unloop3

/-!
# Clean targets in `AliceBob.prog`: one prime

`abOnePrime_clean`: the first loop, the reduction, the third loop, the fourth loop, the
uncomputation of the third loop and of the reduction, each in its own window of records;
`Clean/Modexp` consumes it.
-/

set_option autoImplicit false

namespace FormalRV.Audit.AliceBob.Semantic.Clean

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Audit.AliceBob.Compilation

variable {ae : ArrEnv} {dim : Nat}

set_option maxHeartbeats 1000000 in
/-- **`abOnePrime`**: one prime of the residue computation: the first loop, the reduction, the third
loop, the fourth loop, the uncomputation of the third loop and of the reduction, each in its own
window of records from `cb`, with the wrap records of prime `i` from `recBase + i ((W3a-2) W3b + 2)`
on. -/
theorem abOnePrime_clean (L : Lay) (hL : L.Ok) (env : VarEnv) (hE : L.Env env ae) (i cb : Nat)
    (e₁ e₂ : GExpr) (he₁ : e₁.eval env ae = i) (he₂ : e₂.eval env ae = cb) (hcb : L.top ≤ cb)
    (hcbe : cb + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2)) ≤ L.recBase) (K : Know) (hK : ZeroOn K (L.W cb (cb + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2))))) :
    CleanJ abSourceGadgets ae dim env 0 K (.call "abOnePrime" [e₁, e₂] MapExpr.idM)
      (K.coarse L.top L.Z (L.R cb
      (cb + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) +
      (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) *
      (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 *
      (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) +
      ((L.W3a - 2) * (2 * L.W3b *
      (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 *
      L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2))))) := by
  have hL' := hL
  obtain ⟨eD, ecl, ef, eell, eW1, ew1, ew3, eW3b, ew4, eW4, eW3a, edl, eacc, eres, ehelp, eaddr,
    epp, etop, erec⟩ := hE
  ev_simp at eD ecl ef eell eW1 ew1 ew3 eW3b ew4 eW4 eW3a edl eacc eres ehelp eaddr epp etop erec
  obtain ⟨hcl, hclD, hf', hell', hdlog, hacc', hres, hhelp, haddr, hpp', hrec, hw1', hw3', hw4,
    ha1, ha3, ha4, hp1, hp3, hp4, hres3, hres4, hW3a⟩ := hL
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  -- the first loop
  refine CleanJ.seq (gLoop1_clean L hL' _ cb _ _ _ _ _ _ _ _ _ _ (by ev_simp [eW1])
    (by ev_simp [ew1]) (by ev_simp [eD]) (by ev_simp [edl]) (by ev_simp [eaddr]) (by ev_simp [epp])
    (by ev_simp [he₂]) hcb (by omega) K (zeroOn_mono hK (by lay_tac))) ?_
  -- the reduction modulo `p - 1`
  refine CleanJ.seq (CleanJ.weaken
    (abReduce_clean L hL' _ (cb + L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2)) _ _ _ _ _
    (by ev_simp [eD])
    (by ev_simp [ecl]) (by ev_simp [edl]) (by ev_simp [eW1, ew1, eD, he₂]) (by omega) (by omega) _
    ?h2) (Know.Le.refl _) (K₁ :=
      K.coarse L.top L.Z (L.R cb (cb + L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) *
        (L.D + L.cl - 2))))
    ((Know.coarse_mono (by lay_tac)).trans (Know.coarse_twice K))) ?_
  case h2 =>
    exact zeroOn_mono (zeroOn_coarse
      (R' := fun w ↦ decide (cb + L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) ≤ w ∧ w <
      cb + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) +
      (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) *
      (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 *
      (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) +
      ((L.W3a - 2) * (2 * L.W3b *
      (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 *
      L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2))))
      (zeroOn_mono hK (by lay_tac)) (by lay_tac)) (by lay_tac)
  refine CleanJ.seq (CleanJ.weaken (accYSwapG_clean _ 0 1 (L.dlogBase + 3 * L.cl + 1)
      (L.dlogBase + 3 * (L.D + 1) + 1) _ _ _ _ _ (by ev_simp) (by ev_simp [edl, ecl]) (by ev_simp)
      (by ev_simp [edl, eD]) (by ev_simp) _) (Know.Le.refl _)
      (K₁ := K.coarse L.top L.Z
        (L.R cb (cb + L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2))))
      (Know.coarse_step_forget (R₂ := fun _ ↦ false) (by lay_tac) (by ev_simp; lay_tac)
        (by ev_simp; lay_tac))) ?_
  -- the third loop
  refine CleanJ.seq (CleanJ.weaken (gLoop3_clean L hL' _ (L.recBase + i * ((L.W3a - 2) * L.W3b + 2))
    (cb + L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2)) _ _ _ _ _ _ _ _
    _ _ _ _ _ (by ev_simp [ew3]) (by ev_simp [eW3a]) (by ev_simp [eW3b])
    (by ev_simp [eell]) (by ev_simp [eres]) (by ev_simp [eaddr])
    (by ev_simp [epp]) (by ev_simp [ehelp]) (by ev_simp [erec, he₁, eW3a, eW3b])
    (by ev_simp [eW1, ew1, eD, ecl, he₂]) (by omega) (by omega) (by omega) _ ?h3) (Know.Le.refl _)
    (K₁ := K.coarse L.top L.Z
      (L.R cb (cb + L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) +
      (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) *
      (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1))))
    ((Know.coarse_mono (by lay_tac)).trans (Know.coarse_twice K))) ?_
  case h3 =>
    exact zeroOn_mono (zeroOn_coarse (R' := fun w ↦ decide (cb + L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) ≤ w ∧ w < cb + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2))))
      (zeroOn_mono hK (by lay_tac)) (by lay_tac)) (by lay_tac)
  -- the fourth loop
  refine CleanJ.seq (CleanJ.weaken
    (gLoop4_clean L hL' _ (cb + L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) *
    (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) *
    (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1)) _ _ _ _ _ _ _ _ _ _
    (by ev_simp [ew4]) (by ev_simp [eW4]) (by ev_simp [ef]) (by ev_simp [eacc]) (by ev_simp [eaddr])
    (by ev_simp [epp]) (by ev_simp [eW1, ew1, eD, ecl, ew3, eW3a, eW3b, eell, he₂]) (by omega)
    (by omega) _ ?h4) (Know.Le.refl _)
      (K₁ := K.coarse L.top L.Z
      (L.R cb (cb + L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) +
      (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) *
      (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 *
      (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4))))
    ((Know.coarse_mono (by lay_tac)).trans (Know.coarse_twice K))) ?_
  case h4 =>
    exact zeroOn_mono (zeroOn_coarse (R' := fun w ↦ decide (cb + L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) ≤ w ∧ w < cb + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2))))
      (zeroOn_mono hK (by lay_tac)) (by lay_tac)) (by lay_tac)
  -- the uncomputation of the third loop
  refine CleanJ.seq (CleanJ.weaken
    (gUnloop3_clean L hL' _ (cb + L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) *
    (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) *
    (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 *
    (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4)) _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ (by ev_simp [ew3]) (by ev_simp [eW3a]) (by ev_simp [eW3b]) (by ev_simp [eell])
    (by ev_simp [eres]) (by ev_simp [eaddr]) (by ev_simp [epp]) (by ev_simp [ehelp])
    (by ev_simp [eW1, ew1, eD, ecl, ew3, eW3a, eW3b, eell, ew4, eW4, ef, he₂]) (by omega) (by omega)
    _ ?h5) (Know.Le.refl _) (K₁ :=
      K.coarse L.top L.Z (L.R cb (cb + L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) *
        (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) *
        (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 *
        (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) +
        ((L.W3a - 2) * (2 * L.W3b *
        (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 *
        L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)))))
    ((Know.coarse_mono (by lay_tac)).trans (Know.coarse_twice K))) ?_
  case h5 =>
    exact zeroOn_mono (zeroOn_coarse (R' := fun w ↦ decide (cb + L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) ≤ w ∧ w < cb + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2))))
      (zeroOn_mono hK (by lay_tac)) (by lay_tac)) (by lay_tac)
  refine CleanJ.seq (CleanJ.weaken (accYSwapG_clean _ 0 1 (L.dlogBase + 3 * L.cl + 1)
      (L.dlogBase + 3 * (L.D + 1) + 1) _ _ _ _ _ (by ev_simp) (by ev_simp [edl, ecl]) (by ev_simp)
      (by ev_simp [edl, eD]) (by ev_simp) _) (Know.Le.refl _)
      (K₁ := K.coarse L.top L.Z
        (L.R cb (cb + L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) +
        (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) *
        (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 *
        (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) +
        ((L.W3a - 2) * (2 * L.W3b *
        (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 *
        L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)))))
      (Know.coarse_step_forget (R₂ := fun _ ↦ false) (by lay_tac) (by ev_simp; lay_tac)
        (by ev_simp; lay_tac))) ?_
  -- the uncomputation of the reduction
  refine CleanJ.weaken (abUnreduce_clean L hL' _
    (cb + L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) +
    (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) *
    (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 *
    (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) +
    ((L.W3a - 2) * (2 * L.W3b *
    (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell +
    2 + 2 * (2 ^ L.w3 - L.w3 - 1))) _ _ _ _ _ (by ev_simp [eD]) (by ev_simp [ecl])
    (by ev_simp [edl]) (by ev_simp [eW1, ew1, eD, ecl, ew3, eW3a, eW3b, eell, ew4, eW4, ef, he₂])
    (by omega) (by omega) _ ?h6) (Know.Le.refl _)
    ((Know.coarse_mono (by lay_tac)).trans (Know.coarse_twice K))
  case h6 =>
    exact zeroOn_mono (zeroOn_coarse (R' := fun w ↦ decide (cb + L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) ≤ w ∧ w < cb + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (L.D - L.cl) * (L.D + L.cl - 2) + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) + ((L.W3a - 2) * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) + (L.D - L.cl) * (L.D + L.cl - 2))))
      (zeroOn_mono hK (by lay_tac)) (by lay_tac)) (by lay_tac)

#verify_clean abOnePrime_clean

end FormalRV.Audit.AliceBob.Semantic.Clean
