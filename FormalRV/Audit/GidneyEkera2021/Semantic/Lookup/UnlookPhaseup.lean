import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.MaskedPhaseFlips
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.ReadoutOutcomes
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.PPReleaseCell
import FormalRV.Examples.Lookup.SegCohLowering
import FormalRV.Audit.Semantic.Shared.Readout.Outcomes.DeterministicOutcomes
import FormalRV.QParamSpec.Basis.BandProjBasis
import FormalRV.QParamSpec.Triple.SpecTripleMeasFrame
import FormalRV.QParamSpec.QParam.QParamFromProg
import FormalRV.QParamSpec.QParam.QParamLayering

/-!
# `ge2021UnlookPhaseup`'s parsed body, and the masked-phase helpers other papers share

`ge2021UnlookPhaseup` measures each position wire in the `X` basis into its record and flips it
back on outcome `1`, then calls `maskedPhaseParity` once (§5, `upp_defines`). Its row is proved in
`FullState/Lookup/UnlookPhaseup*`.

The masked `CZ` grid (`mpfCom`, §1), its per-trip measured cell (`phCell`, §2) and loop
(`phLoop`, §3), and the lowering of a `maskedPhaseFlips` call in any gadget table that carries that
gadget (`mpf_arg_lower`, §4) are used by Gidney2025 and CainXu2026, whose programs keep the
per-bit unlookup.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCZ
open FormalRV.QParamSpec.BasisAsc
open FormalRV.QParam (elabAt)
open FormalRV.Examples.MeasAdder (MxLC)
open FormalRV.Examples.MeasAdder.Spec (bandMix mxInto_chan_mixture Frames)
open FormalRV.Audit.Gidney2025.PPRelease (actFold MxLC_loop Frames_update_false)
-- ⚠ `trace_bandMix` MOVED to the rail (`QParamSpec/SpecTripleMeasFrame.lean` §1), where the
--   converse of `bandMix_support` needs it; it was a general `bandMix` fact stranded here.
open FormalRV.QParamSpec.MeasFrame (trace_bandMix)
open Matrix

/-! ## §1 THE FIXUP IS DIAGONAL — it fixes every scaled basis state. -/

theorem mpf_fixes_smul_pureOf (dim : Nat) (msk : Nat → Nat → Bool) (ppLow ppHigh nL nH : Nat)
    (hlo : ∀ i, i < nL → ppLow + i < dim) (hhi : ∀ j, j < nH → ppHigh + j < dim)
    (hne : ∀ i, i < nL → ∀ j, j < nH → ppLow + i ≠ ppHigh + j)
    (z : ℂ) (g : BasisFn) :
    c_eval (mpfCom dim msk ppLow ppHigh nL nH) (z • pureOf dim g) = z • pureOf dim g := by
  have hchan : c_eval (mpfCom dim msk ppLow ppHigh nL nH) (z • pureOf dim g)
      = czGridMat dim msk (fun i => ppLow + i) (fun j => ppHigh + j) nL nH
          * (z • pureOf dim g)
          * (czGridMat dim msk (fun i => ppLow + i) (fun j => ppHigh + j) nL nH)ᴴ := by
    rw [mpfCom, c_eval_czGridCom]
  rw [hchan]
  have hb := czGridMat_on_basis dim msk (fun i => ppLow + i) (fun j => ppHigh + j) nL nH
    hlo hhi hne g
  have hpure : pureOf dim g = f_to_vec dim g * (f_to_vec dim g)ᴴ := rfl
  rw [hpure, Matrix.mul_smul, Matrix.smul_mul,
    FormalRV.Shor.MeasuredANDUncompute.conj_outer_product _ (f_to_vec dim g), hb,
    FormalRV.Shor.MeasuredANDUncompute.smul_outer_product]
  have hs : ∀ e : Nat, ((-1 : ℂ) ^ e) * star ((-1 : ℂ) ^ e) = 1 := by
    intro e
    rw [star_pow, star_neg, star_one, ← mul_pow]
    norm_num
  rw [hs, one_smul]

/-! ## §2 ONE TRIP, AS AN `MxLC`. -/

noncomputable def phCell (dim : Nat) (msk : Nat → Nat → Bool)
    (q ppLow ppHigh nL nH r : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H q))
    (Com.useq (Com.meas q (Com.embedU (BaseUCom.X r)) Com.cskip)
      (Com.meas r (Com.useq (mpfCom dim msk ppLow ppHigh nL nH) (Com.embedU (BaseUCom.X q)))
        Com.cskip))

theorem MxLC_phCell (dim : Nat) (msk : Nat → Nat → Bool) (q ppLow ppHigh nL nH r : Nat)
    (hq : q < dim) (hr : r < dim) (hqr : q ≠ r)
    (hlo : ∀ i, i < nL → ppLow + i < dim) (hhi : ∀ j, j < nH → ppHigh + j < dim)
    (hne : ∀ i, i < nL → ∀ j, j < nH → ppLow + i ≠ ppHigh + j) :
    MxLC dim r 1 (phCell dim msk q ppLow ppHigh nL nH r) (fun f => update f q false) := by
  intro f hf
  have hfs : f r = false := by simpa using hf 0 (by omega)
  have hmix := mxInto_chan_mixture dim q r hq hr hqr (mpfCom dim msk ppLow ppHigh nL nH)
    (fun z g => mpf_fixes_smul_pureOf dim msk ppLow ppHigh nL nH hlo hhi hne z g) f hfs
  refine Eq.trans hmix ?_
  show _ = ((1 : ℂ) / 2) • (bandMix dim r 0 (update f q false)
      + bandMix dim r 0 (update (update f q false) (r + 0) true))
  show _ = ((1 : ℂ) / 2) • (pureOf dim (update f q false)
      + pureOf dim (update (update f q false) (r + 0) true))
  rw [Nat.add_zero, smul_add]
  exact add_comm _ _

/-! ## §3 THE LOOP — one record bit per trip, the position wire cleared. -/

noncomputable def phLoop (dim : Nat) (msk : Nat → Nat → Nat → Bool) (pos : Nat → Nat)
    (ppLow ppHigh nL nH cb W : Nat) : BaseCom dim :=
  (List.range W).foldl
    (fun acc i => Com.useq acc (phCell dim (msk i) (pos i) ppLow ppHigh nL nH (cb + i)))
    Com.cskip

/-- the basis action: every position wire the loop touches is returned to `|0⟩`. -/
noncomputable def phAct (pos : Nat → Nat) (W : Nat) : BasisFn → BasisFn :=
  actFold (fun i f => update f (pos i) false) W

theorem MxLC_phLoop (dim : Nat) (msk : Nat → Nat → Nat → Bool) (pos : Nat → Nat)
    (ppLow ppHigh nL nH cb W : Nat)
    (hpos : ∀ i, i < W → pos i < cb) (hposd : ∀ i, i < W → pos i < dim)
    (hcbd : cb + W ≤ dim)
    (hlo : ∀ i, i < nL → ppLow + i < dim) (hhi : ∀ j, j < nH → ppHigh + j < dim)
    (hne : ∀ i, i < nL → ∀ j, j < nH → ppLow + i ≠ ppHigh + j) :
    MxLC dim cb W (phLoop dim msk pos ppLow ppHigh nL nH cb W) (phAct pos W) := by
  refine MxLC_loop cb cb (le_refl cb) _ _ W (fun i hi => ?_) (fun i hi => ?_)
  · exact MxLC_phCell dim (msk i) (pos i) ppLow ppHigh nL nH (cb + i)
      (hposd i hi) (by omega) (by have := hpos i hi; omega) hlo hhi hne
  · exact Frames_update_false cb (pos i) (hpos i hi)

/-! ## §4 THE LOWERING -/

open FormalRV.Examples.Lookup.SegCohLowering
  (toBaseCom_seq_some toBaseCom_H toBaseCom_X toBaseCom_measure toBaseCom_cif)

/-- a gadget table carrying the per-bit `maskedPhaseFlips` gadget -/
abbrev MpfDefines (genv : GadgetEnv) : Prop :=
    ∃ d : GadgetDef, GadgetEnv.find genv "maskedPhaseFlips" = some d
      ∧ d.params = ["kL", "kH", "ppLow", "ppHigh", "tOff"]
      ∧ d.body =
          Circ.forRange "mL" (.lit 0) (GExpr.pow (.lit 2) (.var "kL"))
            (Circ.forRange "mH" (.lit 0) (GExpr.pow (.lit 2) (.var "kH"))
              (Circ.ite
                (GPred.testBit
                  (GExpr.idx "Tbar" (GExpr.add (.var "tOff") (.var "mL"))) (.var "mH"))
                (Circ.ctrl (GExpr.add (.var "ppLow") (.var "mL"))
                  (Circ.Rz (GExpr.add (.var "ppHigh") (.var "mH")) (.lit 0)))
                Circ.skip))

set_option maxHeartbeats 2000000 in
/-- ★ the `maskedPhaseFlips` CALL, at ARBITRARY argument expressions, lowers to `mpfCom`. -/
theorem mpf_arg_lower (genv : GadgetEnv) (hdef : MpfDefines genv) (dim f : Nat) (aenv : ArrEnv)
    (eenv venv : VarEnv)
    (kLE kHE plE phE toE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (tb : Nat → Nat) (hT : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb))
    (kL kH ppLow ppHigh tOff : Nat)
    (hkL : kLE.eval eenv aenv = kL) (hkH : kHE.eval eenv aenv = kH)
    (hpl : plE.eval eenv aenv = ppLow) (hph : phE.eval eenv aenv = ppHigh)
    (hto : toE.eval eenv aenv = tOff) :
    (elabAt genv aenv (f + 6) eenv
        (Circ.call "maskedPhaseFlips" [kLE, kHE, plE, phE, toE] m)).toBaseCom aenv dim venv 0
      = some (mpfCom dim (fun i j => Nat.testBit (tb (tOff + i)) j) ppLow ppHigh
          (2 ^ kL) (2 ^ kH)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := hdef
  have hsub : d.body.substE (d.params.zip
      ([kLE, kHE, plE, phE, toE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "mL" (.lit 0) (GExpr.pow (.lit 2) (.lit (kLE.eval eenv aenv)))
          (Circ.forRange "mH" (.lit 0) (GExpr.pow (.lit 2) (.lit (kHE.eval eenv aenv)))
            (Circ.ite
              (GPred.testBit
                (GExpr.idx "Tbar" (GExpr.add (.lit (toE.eval eenv aenv)) (.var "mL")))
                (.var "mH"))
              (Circ.ctrl (GExpr.add (.lit (plE.eval eenv aenv)) (.var "mL"))
                (Circ.Rz (GExpr.add (.lit (phE.eval eenv aenv)) (.var "mH")) (.lit 0)))
              Circ.skip)) := by
    rw [hparams, hbody]; rfl
  rw [hkL, hkH, hpl, hph, hto] at hsub
  rw [show f + 6 = (f + 5) + 1 from rfl,
    FormalRV.QParam.elab_call_idM (genv := genv) (aenv := aenv) (f := f + 5) (env := eenv)
      (h := hfind) (args := [kLE, kHE, plE, phE, toE]) (hm := hm), hsub,
    show f + 5 = (f + 4) + 1 from rfl, FormalRV.QParam.elab_forRange]
  have hb0 : ((GExpr.pow (.lit 2) (.lit kL)).eval eenv aenv - (GExpr.lit 0).eval eenv aenv)
      = 2 ^ kL := by
    simp [nexpr_eval]
  have hl0 : (GExpr.lit 0).eval eenv aenv = 0 := rfl
  rw [hb0, hl0, mpfCom, czGridCom]
  refine FormalRV.QParamSpec.BasisAsc.toBaseCom_unrollAsc_asc aenv venv 0 _ _ (fun i => ?_) _
  rw [czRowCom, show f + 4 = (f + 3) + 1 from rfl, FormalRV.QParam.elab_forRange]
  have hb1 : ((GExpr.pow (.lit 2) (.lit kH)).eval (("mL", 0 + i) :: eenv) aenv
      - (GExpr.lit 0).eval (("mL", 0 + i) :: eenv) aenv) = 2 ^ kH := by
    simp [nexpr_eval]
  have hl1 : (GExpr.lit 0).eval (("mL", 0 + i) :: eenv) aenv = 0 := rfl
  rw [hb1, hl1]
  refine FormalRV.QParamSpec.BasisAsc.toBaseCom_unrollAsc_asc aenv venv 0 _ _ (fun j => ?_) _
  rw [show f + 3 = (f + 2) + 1 from rfl, FormalRV.QParam.elab_ite]
  have hp : (GPred.testBit (GExpr.idx "Tbar" (GExpr.add (.lit tOff) (.var "mL"))) (.var "mH")).eval
      (("mH", 0 + j) :: ("mL", 0 + i) :: eenv) aenv
      = Nat.testBit (tb (tOff + i)) j := by
    simp [GPred.eval, nexpr_eval, hT]
  rw [hp]
  have hcell : (if Nat.testBit (tb (tOff + i)) j then
        elabAt genv aenv (f + 2) (("mH", 0 + j) :: ("mL", 0 + i) :: eenv)
          (Circ.ctrl (GExpr.add (.lit ppLow) (.var "mL"))
            (Circ.Rz (GExpr.add (.lit ppHigh) (.var "mH")) (.lit 0)))
      else elabAt genv aenv (f + 2) (("mH", 0 + j) :: ("mL", 0 + i) :: eenv) Circ.skip)
      = (if Nat.testBit (tb (tOff + i)) j then
          Circ.ctrl (GExpr.lit (ppLow + i)) (Circ.Rz (GExpr.lit (ppHigh + j)) (GExpr.lit 0))
        else Circ.skip) := by
    by_cases hbit : Nat.testBit (tb (tOff + i)) j
    · rw [if_pos hbit, if_pos hbit]
      show Circ.ctrl (GExpr.lit (ppLow + (0 + i)))
          (Circ.Rz (GExpr.lit (ppHigh + (0 + j))) (GExpr.lit 0)) = _
      rw [Nat.zero_add, Nat.zero_add]
    · rw [if_neg hbit, if_neg hbit]
      rfl
  rw [hcell]
  exact toBaseCom_czCell dim _ (ppLow + i) (ppHigh + j) aenv venv

/-! ## §5 THE PHASEUP BODY, AS PARSED -/

/-- the measured position wire, transcribed from the artifact. -/
abbrev uppPos (PB SS SL PS : GExpr) : GExpr :=
  .add (.add PB (.mul SS (.div (.var "i") SL))) (.mul PS (.mod (.var "i") SL))

/-- one phase-free trip, as parsed -/
abbrev uppCell (PB PS SL SS CB : GExpr) : Circ :=
  Circ.seq (Circ.H (uppPos PB SS SL PS))
    (Circ.seq (Circ.measure (uppPos PB SS SL PS) (.add CB (.var "i")))
      (Circ.cif (.add CB (.var "i")) (Circ.X (uppPos PB SS SL PS))))

/-- the phaseup body, as parsed: the loop, then one `maskedPhaseParity` call -/
abbrev uppBody (W PB PS SL SS KL KH PL PH TO CB : GExpr) : Circ :=
  Circ.seq (Circ.forRange "i" (.lit 0) W (uppCell PB PS SL SS CB))
    (Circ.call "maskedPhaseParity" [W, KL, KH, PL, PH, TO, CB] (MapExpr.gen (.var "#i")))

/-- ★★★ **THE TRANSCRIPTION IS THE FILE.** -/
theorem upp_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "ge2021UnlookPhaseup" = some d
      ∧ d.params = ["W", "posBase", "posStride", "segLen", "segStride", "kL", "kH",
                    "ppLow", "ppHigh", "tOff", "cb"]
      ∧ d.body = uppBody (.var "W") (.var "posBase") (.var "posStride") (.var "segLen")
                   (.var "segStride") (.var "kL") (.var "kH") (.var "ppLow") (.var "ppHigh")
                   (.var "tOff") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

/-- the position wire of trip `i` — the file's own `posWire(...)`. -/
def posOf (pb ps sl ss : Nat) (i : Nat) : Nat := pb + ss * (i / sl) + ps * (i % sl)

/-- the mask offset of trip `i` — the call's third argument, verbatim. -/
def tripOff (Wv kL tv : Nat) (i : Nat) : Nat := tv * (Wv * 2 ^ kL) + i * 2 ^ kL

/-! ## §8 THE BASIS ACTION OF THE LOOP -/

theorem phAct_at (pos : Nat → Nat) : ∀ (W : Nat) (f : BasisFn) (i : Nat), i < W →
    phAct pos W f (pos i) = false := by
  intro W
  induction W with
  | zero => intro _ _ h; omega
  | succ m ih =>
      intro f i hi
      show update (phAct pos m f) (pos m) false (pos i) = false
      by_cases he : pos i = pos m
      · rw [he]; exact update_eq _ _ _
      · rw [update_neq _ _ _ _ he]
        refine ih f i ?_
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
        · exact h
        · exact absurd (by rw [h]) he

theorem phAct_off (pos : Nat → Nat) : ∀ (W : Nat) (f : BasisFn) (w : Nat),
    (∀ m, m < W → w ≠ pos m) → phAct pos W f w = f w := by
  intro W
  induction W with
  | zero => intro _ _ _; rfl
  | succ m ih =>
      intro f w h
      show update (phAct pos m f) (pos m) false w = f w
      rw [update_neq _ _ _ _ (h m (by omega)), ih f w (fun k hk => h k (by omega))]

/-! ## §15 THE AXIOM AUDIT — EVERY theorem in this file, checked for `sorry`, `axiom` and
`native_decide`. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.mpf_fixes_smul_pureOf
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.MxLC_phCell
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.MxLC_phLoop
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.mpf_arg_lower
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.upp_defines
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.phAct_at
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.phAct_off
#verify_clean FormalRV.QParamSpec.MeasFrame.trace_bandMix

end FormalRV.Audit.GidneyEkera2021.SemanticProof
