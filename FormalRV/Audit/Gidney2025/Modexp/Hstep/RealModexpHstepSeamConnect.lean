/-
  FormalRV.Audit.Gidney2025.RealModexpHstepSeamConnect
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- CONNECTOR: the loop2->loop3 seam output IS the
  `hout` hypothesis of `perPrimeStep_advance` (the per-prime `crtInvSelf`-preservation).

  ## Where this sits (the hstep discharge chain)

  The last genuine circuit-wiring ledger item of the modexp value-correctness is
  `hstep` (GAP-3): each per-prime step preserves the carried `crtInvSelf` invariant,
  advancing the shared runway accumulator by `crtMulTableNat p j (crtResidueNat ..)`
  mod `trunc`.  `perPrimeStep_advance` (RealModexpPerPrimeReduced.lean) PROVES exactly
  that CrtInv-preservation for a GENERIC per-prime object `obj : Nat -> EGate`, but it
  consumes a hypothesis

      hout : ExpModNStepInvFramed wE wM (numWin3*wM) numWin3 numExpWin3 r_pj S 0 g0
                (EGate.applyNat (obj j) f)

  i.e. the loop2->loop3 residue-generation OUTPUT for the per-prime object `obj j`.

  This file supplies that `hout` for the CONCRETE per-prime object
  `obj j := loop2_loop3_obj_at_fixed (D j) ..`, directly from the CLOSED seam
  `loop2_loop3_residue_seam_frameclosed` (RealModexpAssembly.lean, axiom-clean).  So
  the `hout` arrow of the hstep discharge map ("seam output -> perPrimeStep_advance's
  hout") is CLOSED here, for the concrete loop2->loop3 gate -- `obj` is NOT abstract
  once instantiated this way; its correctness is precisely the closed seam.

  ## What this delivers (ONE connector lemma, ADDITIVE)

    * `seam_provides_perPrimeStep_hout` -- for the concrete
      `obj := loop2_loop3_obj_at_fixed (D j) ..` and residue
      `r_pj := g_pj^S * 1 % pj` (with `S` the seam's windowed dlog accumulator),
      the seam delivers a witness `g0` with
      `ExpModNStepInvFramed wE wM (numWin3*wM) numWin3 numExpWin3 r_pj S 0 g0
         (EGate.applyNat (obj j) f)`
      -- literally the `hout` `perPrimeStep_advance` asks for.  Pure REUSE of the
      seam (via `hbits3 : numWin3*wM = bits3`); NO new arithmetic, NO new invariant.

  This is the CLEANEST sub-part of the hstep discharge (arrow 1 of 3): it does NOT
  discharge the layout side-conditions (h_anc_*, hclean, hwf, the clean-base residuals)
  nor the per-prime CLEAN BASE assembly -- those are the remaining arrows, characterised
  in `.autoresearch/gidney25/ASSEMBLY_MAP.md` (the "hstep discharge" section).

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only.
-/
import FormalRV.Audit.Gidney2025.Modexp.Assembly.RealModexpAssembly
import FormalRV.Audit.Gidney2025.Modexp.PerPrime.RealModexpPerPrimeReduced
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.RealModexpHstepSeamConnect

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.Shor
open FormalRV.CFS
open FormalRV.Shor.MeasUncompute
open FormalRV.Audit.Gidney2025.RealModexpAssembly
open FormalRV.Audit.Gidney2025.RealModexpLoop3ModP
open FormalRV.Audit.Gidney2025.RealModexpLoop2Measured
open FormalRV.Audit.Gidney2025.RealModexpLoop3Windowed (mSel)

noncomputable section

/-- **The concrete per-prime loop2->loop3 object family.**  Instantiate the seam's
    composed `loop2_loop3_obj_at_fixed` per prime index `j` from per-prime layout data
    `D j / pj j / B2 j / ..`.  This is the concrete `obj : Nat -> EGate` that
    `perPrimeStep`/`perPrimeStepReduced` (and hence `hstep`) run per prime -- NOT an
    abstract free parameter, but the CLOSED loop2->loop3 residue-generation gate. -/
def concreteObj
    (D : Nat → (Nat → Nat)) (w1 w bits : Nat) (pj : Nat → Nat) (numWin : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat)
    (B2 yBase2 flagPos2 : Nat)
    (Tfwd Tinv : Nat → (Nat → Nat → Nat → Nat)) : Nat → EGate :=
  fun j =>
    loop2_loop3_obj_at_fixed (D j) w1 w bits (pj j) numWin wE wM bits3 numWin3 numExpWin3
      B2 yBase2 flagPos2 (Tfwd j) (Tinv j)

/-- **★ CONNECTOR (arrow 1 of the hstep discharge): the seam output IS
    `perPrimeStep_advance`'s `hout`.**  For the concrete per-prime object
    `concreteObj .. j = loop2_loop3_obj_at_fixed (D j) ..`, the CLOSED seam
    `loop2_loop3_residue_seam_frameclosed` delivers a witness `g0` satisfying

        ExpModNStepInvFramed wE wM (numWin3*wM) numWin3 numExpWin3
          (g_pj ^ S * 1 % pj) S 0 g0
          (EGate.applyNat (concreteObj .. j) f)

    where `S := (Sum_k windowDlog (D j) w1 k (window w e k)) % (pj j - 1)` is the seam's
    windowed dlog accumulator -- LITERALLY the `hout` that `perPrimeStep_advance` consumes
    (its residue index `r_pj := g_pj ^ S * 1 % (pj j)`, `bits := numWin3*wM` via
    `hbits3 : numWin3*wM = bits3`).  So supplying `hout` in the hstep discharge is REUSE
    of the seam; `obj` is the concrete loop2->loop3 gate, whose correctness IS this seam.
    Pure re-packaging of `loop2_loop3_residue_seam_frameclosed`; axiom-clean. -/
theorem seam_provides_perPrimeStep_hout
    (D : Nat → (Nat → Nat)) (w1 w bits : Nat) (pj : Nat → Nat) (numWin e : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat) (g_pj g_pjinv : Nat)
    (B2 yBase2 flagPos2 : Nat) (f : Nat → Bool)
    (Tfwd Tinv : Nat → (Nat → Nat → Nat → Nat)) (j : Nat)
    (hw : 0 < w) (hpj1 : 1 < pj j) (hN2 : 2 * (pj j - 1) ≤ 2 ^ bits)
    (hTred : ∀ jj v, windowDlog (D j) w1 jj v < pj j - 1)
    (hwM : 0 < wM) (hbits3 : numWin3 * wM = bits3) (hb1 : 1 ≤ bits3)
    (hp2 : 2 * pj j ≤ 2 ^ bits3)
    (hg : g_pj * g_pjinv % pj j = 1)
    (hq : 2 * w < B2) (hyBase : B2 + (2 * bits + 1) ≤ yBase2)
    (hflag_hi : B2 + 2 * bits + 1 ≤ flagPos2)
    (hflag_y : yBase2 + numWin * w ≤ flagPos2)
    (hbase : ModNStepInvAt w bits (pj j - 1) numWin e B2 yBase2 flagPos2 0 f)
    (hSlt : (∑ k ∈ Finset.range numWin,
              windowDlog (D j) w1 k (WindowedArith.window w e k)) % (pj j - 1)
              < (2 ^ wE) ^ numExpWin3)
    (hwin : ∀ z, z < pj j → z < (2 ^ wM) ^ numWin3)
    (hTredF : ∀ k jj addr, Tfwd j k jj addr < pj j)
    (hTredI : ∀ k jj addr, Tinv j k jj addr < pj j)
    (hrowF : ∀ k, k < numExpWin3 → ∀ yv, yv < pj j → ∀ l, l < numWin3 →
      Tfwd j k l (WindowedArith.window wM yv l + 2 ^ wM * WindowedArith.window wE
          ((∑ k ∈ Finset.range numWin, windowDlog (D j) w1 k (WindowedArith.window w e k)) % (pj j - 1)) k)
        = (mSel (pj j) g_pj wE
            ((∑ k ∈ Finset.range numWin, windowDlog (D j) w1 k (WindowedArith.window w e k)) % (pj j - 1)) k
            * (2 ^ wM) ^ l * WindowedArith.window wM yv l) % pj j)
    (hrowI : ∀ k, k < numExpWin3 → ∀ yv, yv < pj j → ∀ l, l < numWin3 →
      Tinv j k l (WindowedArith.window wM ((mSel (pj j) g_pj wE
            ((∑ k ∈ Finset.range numWin, windowDlog (D j) w1 k (WindowedArith.window w e k)) % (pj j - 1)) k * yv) % pj j) l
                + 2 ^ wM * WindowedArith.window wE
          ((∑ k ∈ Finset.range numWin, windowDlog (D j) w1 k (WindowedArith.window w e k)) % (pj j - 1)) k)
        = ((pj j - mSel (pj j) g_pjinv wE
            ((∑ k ∈ Finset.range numWin, windowDlog (D j) w1 k (WindowedArith.window w e k)) % (pj j - 1)) k)
            * (2 ^ wM) ^ l
            * WindowedArith.window wM ((mSel (pj j) g_pj wE
            ((∑ k ∈ Finset.range numWin, windowDlog (D j) w1 k (WindowedArith.window w e k)) % (pj j - 1)) k * yv) % pj j) l) % pj j)
    (hframed : Loop2Loop3FramedInputAtFixed (D j) w1 w bits (pj j) numWin e wE wM bits3 numWin3 numExpWin3
              B2 yBase2 flagPos2 f) :
    ∃ g0 : Nat → Bool,
      ExpModNStepInvFramed wE wM (numWin3 * wM) numWin3 numExpWin3
        (g_pj ^ ((∑ k ∈ Finset.range numWin,
            windowDlog (D j) w1 k (WindowedArith.window w e k)) % (pj j - 1)) * 1 % pj j)
        ((∑ k ∈ Finset.range numWin,
            windowDlog (D j) w1 k (WindowedArith.window w e k)) % (pj j - 1)) 0
        g0
        (EGate.applyNat
          (concreteObj D w1 w bits pj numWin wE wM bits3 numWin3 numExpWin3 B2 yBase2 flagPos2 Tfwd Tinv j)
          f) := by
  -- `bits3 = numWin3*wM`, so the seam's `bits3`-framed output IS the (numWin3*wM)-framed `hout`.
  subst hbits3
  -- unfold the concrete object to the seam's `loop2_loop3_obj_at_fixed` and REUSE the seam.
  unfold concreteObj
  exact loop2_loop3_residue_seam_frameclosed (D j) w1 w bits (pj j) numWin e
    wE wM (numWin3 * wM) numWin3 numExpWin3 g_pj g_pjinv B2 yBase2 flagPos2 f (Tfwd j) (Tinv j)
    hw hpj1 hN2 hTred hwM rfl hb1 hp2 hg hq hyBase hflag_hi hflag_y hbase hSlt hwin
    hTredF hTredI hrowF hrowI hframed

#verify_clean FormalRV.Audit.Gidney2025.RealModexpHstepSeamConnect.seam_provides_perPrimeStep_hout

end

end FormalRV.Audit.Gidney2025.RealModexpHstepSeamConnect
