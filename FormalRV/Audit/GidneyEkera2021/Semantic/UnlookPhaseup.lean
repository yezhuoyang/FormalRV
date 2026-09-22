import FormalRV.Audit.GidneyEkera2021.Semantic.MaskedPhaseFlips
import FormalRV.Audit.GidneyEkera2021.Semantic.ReadoutOutcomes
import FormalRV.Audit.Gidney2025.Semantic.PPReleaseCell
import FormalRV.Examples.Lookup.SegCohLowering
import FormalRV.Audit.DeterministicOutcomes
import FormalRV.QParamSpec.Basis.BandProjBasis
import FormalRV.QParamSpec.SpecTripleMeasFrame
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.QParamLayering

/-!
# `FormalRV.Audit.GidneyEkera2021.Semantic.UnlookPhaseup`

★★★★★★ **`60_GE2021.prog`'s `ge2021UnlookPhaseup` ROW — BOTH COLUMNS.**  This is the measured
half of Gidney–Ekerå's unary-lookup uncomputation: a Hadamard on a position wire, a measurement
into the unit's own record band, and — only on the outcome-`1` branch — a masked grid of `CZ`s
followed by the `X` that returns the position wire to `|0⟩`.

    gadget ge2021UnlookPhaseup[q: dim, c: cb + W](W, posBase, posStride, segLen, segStride,
                                                  kL, kH, ppLow, ppHigh, tOff, cb):
      for 0 ≤ i < W:
        H((posBase + segStride*(i//segLen) + posStride*(i%segLen)))
        measure (posBase + segStride*(i//segLen) + posStride*(i%segLen)) ↦ c[cb + i]
        when c[cb + i]:
          maskedPhaseFlips(kL, kH, ppLow, ppHigh, tOff*(W*2^kL) + i*2^kL) @ id()
          X((posBase + segStride*(i//segLen) + posStride*(i%segLen)))

Two obligations are discharged, and the file's two headline theorems are exactly them:

* `ge2021UnlookPhaseup_correct` — the **`ensures`** column, as `specTriple` of the PARSED block.
  UNCONDITIONAL: no `recBase` hypothesis, because the `ensures` never mentions a `c`-band.
* `ge2021UnlookPhaseup_outcomes` — the **`outcomes`** column, `Pr[ c[cb + i] = 1 ] = 1/2`, under
  `hRec : cc.recBase = 0`.  ⚠ THAT HYPOTHESIS IS NOT DECORATION AND IS NOT DROPPABLE: `Band.wires`
  of a `c`-band ADDS `recBase` to the slot, so at `recBase ≠ 0` the parsed band is `[recBase+cb+i]`
  — a wire this circuit never touches — and the claim would be about the wrong slot.  It is carried
  all the way to the witness, where `uppCtx_recBase` discharges it by `rfl`.

── HOW THE ROW IS PROVED ─────────────────────────────────────────────────────

1. **§4–§5 THE LOWERING.**  `mpf_arg_lower` is the missing sibling of the shipped
   `maskedPhaseFlips_lower`: the latter lowers a call whose arguments are already bound in the
   environment, but `ge2021UnlookPhaseup` calls `maskedPhaseFlips` at five ARGUMENT EXPRESSIONS
   (the mask offset is `tOff*(W*2^kL) + i*2^kL`, which mentions the loop variable), so the call has
   to be lowered through `elab_call_idM` + `substE` at arbitrary expressions.  `upp_cell_lower`
   then lowers ONE trip to `phCell`, and `upp_lower` folds `W` of them into `phLoop`.

2. **§2–§3 THE CHANNEL.**  One trip is an `MxLC` — a "measure into a fresh slot" cell — because
   the fixup branch is DIAGONAL: `mpf_fixes_smul_pureOf` says the masked `CZ` grid returns every
   scaled basis state unchanged, which is what `mxInto_chan_mixture` needs to turn the trip into an
   unbiased two-term mixture.  `MxLC_loop` (from `70_Gidney2025`'s release cell, shared verbatim)
   folds the trips: `MxLC_phLoop`.  The loop's basis action is `phAct` — every position wire it
   touches ends at `|0⟩`, and nothing else moves.

3. **§11 THE `ensures`.**  `specTriple_of_basis_mixture_creg` reduces the triple to: the mixture is
   a density operator, it is supported where the `ensures` projects, and it IS the channel's
   output.  §8–§10 are the three support facts (`phAct_at` for the pinned position wire, and
   `phAct_off` + `uppEnc_low`/`uppEnc_high` for the two untouched `pp` bands).

4. **§12 THE `outcomes`.**  `slot_reads_half` is the arithmetic heart: inside a band of `W`
   independent unbiased slots, the trace of `proj (cb+i) true` against `bandMix` is EXACTLY `1/2`.
   It is proved by induction on the band, splitting on `i = m` (where `proj_bandMix_above` collapses
   one summand to `0` and `trace_bandMix` normalises the other) and on `i < m` (where the two
   halves each give `1/2` by the induction hypothesis).

⚠ `Tbar` IS READ TWICE — by the CIRCUIT through the `ArrEnv` and by the RESOURCE line through
`Ctx.arrs`.  `hT` below is the statement that the circuit's table is the file's table.

★★ **ANTI-VACUITY.**  §13 exhibits a concrete point (`uppCtx`: `W = 2`, position wires `{4,5}`, pp
bands `{0,1}`/`{2,3}`, record band `{6,7}`, `dim = 8`) at which BOTH columns hold and at which the
circuit is the one the `.prog` produces (`ge2021UnlookPhaseup_is_satisfiable` returns the elaborated
`Circ.call`, not a hand-built command).  `upp_ensures_is_not_the_assumes` and
`upp_outcomes_is_not_deterministic` say the two columns are not the trivial ones — the `ensures`
pins the position wire where the `assumes` carries a free binder, and the `outcomes` is a genuine
`1/2`, not the `= 1` every other closed column in this paper carries.

⚠ ANTI-DRIFT: every constant here is the PARSE.  `geUppReq` is a `qparmspec_def` reading
`FormalRV/Audit/GidneyEkera2021/60_GE2021.prog` off disk — there is no hand-built `SpecBlock` in
this file — and `upp_defines`, `upp_binders`, `upp_assumes`, `upp_ensures`, `upp_outcomes`,
`upp_qWidth`, `posWire_lookup` and `czMasked_is_a_define` pin the shape of that parse by `rfl`, so
a drifting `.prog` reddens a pin rather than silently rebinding the row.

No `sorry`, no `axiom`, no `native_decide`.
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

theorem mpf_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "maskedPhaseFlips" = some d
      ∧ d.params = ["kL", "kH", "ppLow", "ppHigh", "tOff"]
      ∧ d.body =
          Circ.forRange "mL" (.lit 0) (GExpr.pow (.lit 2) (.var "kL"))
            (Circ.forRange "mH" (.lit 0) (GExpr.pow (.lit 2) (.var "kH"))
              (Circ.ite
                (GPred.testBit
                  (GExpr.idx "Tbar" (GExpr.add (.var "tOff") (.var "mL"))) (.var "mH"))
                (Circ.ctrl (GExpr.add (.var "ppLow") (.var "mL"))
                  (Circ.Rz (GExpr.add (.var "ppHigh") (.var "mH")) (.lit 0)))
                Circ.skip)) :=
  ⟨_, rfl, rfl, rfl⟩

set_option maxHeartbeats 2000000 in
/-- ★ the `maskedPhaseFlips` CALL, at ARBITRARY argument expressions, lowers to `mpfCom`. -/
theorem mpf_arg_lower (dim f : Nat) (aenv : ArrEnv) (eenv venv : VarEnv)
    (kLE kHE plE phE toE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (tb : Nat → Nat) (hT : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb))
    (kL kH ppLow ppHigh tOff : Nat)
    (hkL : kLE.eval eenv aenv = kL) (hkH : kHE.eval eenv aenv = kH)
    (hpl : plE.eval eenv aenv = ppLow) (hph : phE.eval eenv aenv = ppHigh)
    (hto : toE.eval eenv aenv = tOff) :
    (elabAt geGadgets aenv (f + 6) eenv
        (Circ.call "maskedPhaseFlips" [kLE, kHE, plE, phE, toE] m)).toBaseCom aenv dim venv 0
      = some (mpfCom dim (fun i j => Nat.testBit (tb (tOff + i)) j) ppLow ppHigh
          (2 ^ kL) (2 ^ kH)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := mpf_defines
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
    FormalRV.QParam.elab_call_idM (genv := geGadgets) (aenv := aenv) (f := f + 5) (env := eenv)
      (h := hfind) (args := [kLE, kHE, plE, phE, toE]) (hm := hm), hsub,
    show f + 5 = (f + 4) + 1 from rfl, FormalRV.QParam.elab_forRange]
  have hb0 : ((GExpr.pow (.lit 2) (.lit kL)).eval eenv aenv - (GExpr.lit 0).eval eenv aenv)
      = 2 ^ kL := by
    simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  have hl0 : (GExpr.lit 0).eval eenv aenv = 0 := rfl
  rw [hb0, hl0, mpfCom, czGridCom]
  refine FormalRV.QParamSpec.BasisAsc.toBaseCom_unrollAsc_asc aenv venv 0 _ _ (fun i => ?_) _
  rw [czRowCom, show f + 4 = (f + 3) + 1 from rfl, FormalRV.QParam.elab_forRange]
  have hb1 : ((GExpr.pow (.lit 2) (.lit kH)).eval (("mL", 0 + i) :: eenv) aenv
      - (GExpr.lit 0).eval (("mL", 0 + i) :: eenv) aenv) = 2 ^ kH := by
    simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  have hl1 : (GExpr.lit 0).eval (("mL", 0 + i) :: eenv) aenv = 0 := rfl
  rw [hb1, hl1]
  refine FormalRV.QParamSpec.BasisAsc.toBaseCom_unrollAsc_asc aenv venv 0 _ _ (fun j => ?_) _
  rw [show f + 3 = (f + 2) + 1 from rfl, FormalRV.QParam.elab_ite]
  have hp : (GPred.testBit (GExpr.idx "Tbar" (GExpr.add (.lit tOff) (.var "mL"))) (.var "mH")).eval
      (("mH", 0 + j) :: ("mL", 0 + i) :: eenv) aenv
      = Nat.testBit (tb (tOff + i)) j := by
    simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hT]
  rw [hp]
  have hcell : (if Nat.testBit (tb (tOff + i)) j then
        elabAt geGadgets aenv (f + 2) (("mH", 0 + j) :: ("mL", 0 + i) :: eenv)
          (Circ.ctrl (GExpr.add (.lit ppLow) (.var "mL"))
            (Circ.Rz (GExpr.add (.lit ppHigh) (.var "mH")) (.lit 0)))
      else elabAt geGadgets aenv (f + 2) (("mH", 0 + j) :: ("mL", 0 + i) :: eenv) Circ.skip)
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

abbrev uppCell (W PB PS SL SS KL KH PL PH TO CB : GExpr) : Circ :=
  Circ.seq (Circ.H (uppPos PB SS SL PS))
    (Circ.seq (Circ.measure (uppPos PB SS SL PS) (.add CB (.var "i")))
      (Circ.cif (.add CB (.var "i"))
        (Circ.seq
          (Circ.call "maskedPhaseFlips"
            [KL, KH, PL, PH,
             .add (.mul TO (.mul W (.pow (.lit 2) KL))) (.mul (.var "i") (.pow (.lit 2) KL))]
            (MapExpr.gen (.var "#i")))
          (Circ.X (uppPos PB SS SL PS)))))

abbrev uppBody (W PB PS SL SS KL KH PL PH TO CB : GExpr) : Circ :=
  Circ.forRange "i" (.lit 0) W (uppCell W PB PS SL SS KL KH PL PH TO CB)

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

set_option maxHeartbeats 1000000 in
/-- ★★★★★ **ONE TRIP LOWERS TO `phCell`.** -/
theorem upp_cell_lower (dim g : Nat) (aenv : ArrEnv) (eenv venv : VarEnv)
    (tb : Nat → Nat) (hT : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb))
    (Wv pb ps sl ss kL kH pl ph tv cb i : Nat) :
    (elabAt geGadgets aenv (g + 10) (("i", 0 + i) :: eenv)
        (uppCell (.lit Wv) (.lit pb) (.lit ps) (.lit sl) (.lit ss) (.lit kL) (.lit kH)
          (.lit pl) (.lit ph) (.lit tv) (.lit cb))).toBaseCom aenv dim venv 0
      = some (phCell dim (fun a b => Nat.testBit (tb (tripOff Wv kL tv i + a)) b)
          (posOf pb ps sl ss i) pl ph (2 ^ kL) (2 ^ kH) (cb + i)) := by
  set env0 : VarEnv := ("i", 0 + i) :: eenv with henv0
  have hi : (GExpr.var "i").eval env0 aenv = i := by
    show (0 + i) = i
    omega
  have hpos : (uppPos (.lit pb) (.lit ss) (.lit sl) (.lit ps)).eval env0 aenv
      = posOf pb ps sl ss i := by
    show pb + ss * ((GExpr.var "i").eval env0 aenv / sl)
        + ps * ((GExpr.var "i").eval env0 aenv % sl) = _
    rw [hi, posOf]
  have hslot : (GExpr.add (.lit cb) (.var "i")).eval env0 aenv = cb + i := by
    show cb + (GExpr.var "i").eval env0 aenv = _
    rw [hi]
  have hto : ((GExpr.add (.mul (.lit tv) (.mul (.lit Wv) (.pow (.lit 2) (.lit kL))))
        (.mul (.var "i") (.pow (.lit 2) (.lit kL))))).eval env0 aenv = tripOff Wv kL tv i := by
    show tv * (Wv * 2 ^ kL) + (GExpr.var "i").eval env0 aenv * 2 ^ kL = _
    rw [hi, tripOff]
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_H, FormalRV.QParam.elab_seq,
    FormalRV.QParam.elab_measure, FormalRV.QParam.elab_cif, FormalRV.QParam.elab_seq,
    FormalRV.QParam.elab_X, hpos, hslot, phCell]
  refine toBaseCom_seq_some aenv dim venv 0 _ _ _ _ (toBaseCom_H aenv dim venv _)
    (toBaseCom_seq_some aenv dim venv 0 _ _ _ _ (toBaseCom_measure aenv dim venv _ _)
      (toBaseCom_cif aenv dim venv _ _ _
        (toBaseCom_seq_some aenv dim venv 0 _ _ _ _ ?_ (toBaseCom_X aenv dim venv _))))
  exact mpf_arg_lower dim g aenv env0 venv (.lit kL) (.lit kH) (.lit pl) (.lit ph)
    (.add (.mul (.lit tv) (.mul (.lit Wv) (.pow (.lit 2) (.lit kL))))
      (.mul (.var "i") (.pow (.lit 2) (.lit kL)))) (MapExpr.gen (.var "#i")) rfl tb hT
    kL kH pl ph (tripOff Wv kL tv i) rfl rfl rfl rfl hto


set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **THE WHOLE GADGET CALL LOWERS TO `phLoop`.** -/
theorem upp_lower (dim g : Nat) (aenv : ArrEnv) (eenv venv : VarEnv)
    (tb : Nat → Nat) (hT : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb))
    (WE pbE psE slE ssE kLE kHE plE phE toE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (Wv pb ps sl ss kL kH pl ph tv cb : Nat)
    (hW : WE.eval eenv aenv = Wv) (hpb : pbE.eval eenv aenv = pb)
    (hps : psE.eval eenv aenv = ps) (hsl : slE.eval eenv aenv = sl)
    (hss : ssE.eval eenv aenv = ss) (hkL : kLE.eval eenv aenv = kL)
    (hkH : kHE.eval eenv aenv = kH) (hpl : plE.eval eenv aenv = pl)
    (hph : phE.eval eenv aenv = ph) (htv : toE.eval eenv aenv = tv)
    (hcb : cbE.eval eenv aenv = cb) :
    (elabAt geGadgets aenv (g + 12) eenv
        (Circ.call "ge2021UnlookPhaseup"
          [WE, pbE, psE, slE, ssE, kLE, kHE, plE, phE, toE, cbE] m)).toBaseCom aenv dim venv 0
      = some (phLoop dim (fun i a b => Nat.testBit (tb (tripOff Wv kL tv i + a)) b)
          (posOf pb ps sl ss) pl ph (2 ^ kL) (2 ^ kH) cb Wv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := upp_defines
  have hsub : d.body.substE (d.params.zip
      ([WE, pbE, psE, slE, ssE, kLE, kHE, plE, phE, toE, cbE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = uppBody (.lit (WE.eval eenv aenv)) (.lit (pbE.eval eenv aenv))
          (.lit (psE.eval eenv aenv)) (.lit (slE.eval eenv aenv)) (.lit (ssE.eval eenv aenv))
          (.lit (kLE.eval eenv aenv)) (.lit (kHE.eval eenv aenv)) (.lit (plE.eval eenv aenv))
          (.lit (phE.eval eenv aenv)) (.lit (toE.eval eenv aenv))
          (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  rw [hW, hpb, hps, hsl, hss, hkL, hkH, hpl, hph, htv, hcb] at hsub
  rw [show g + 12 = (g + 11) + 1 from rfl,
    FormalRV.QParam.elab_call_idM (genv := geGadgets) (aenv := aenv) (f := g + 11) (env := eenv)
      (h := hfind) (args := [WE, pbE, psE, slE, ssE, kLE, kHE, plE, phE, toE, cbE]) (hm := hm),
    hsub, uppBody, FormalRV.QParam.elab_forRange]
  have hcnt : (GExpr.lit Wv).eval eenv aenv - (GExpr.lit 0).eval eenv aenv = Wv := by
    simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  have hlo : (GExpr.lit 0).eval eenv aenv = 0 := rfl
  rw [hcnt, hlo, phLoop]
  exact toBaseCom_unrollAsc aenv dim venv 0 _
    (fun i => phCell dim (fun a b => Nat.testBit (tb (tripOff Wv kL tv i + a)) b)
      (posOf pb ps sl ss i) pl ph (2 ^ kL) (2 ^ kH) (cb + i))
    (fun i => upp_cell_lower dim g aenv eenv venv tb hT Wv pb ps sl ss kL kH pl ph tv cb i) Wv


/-! ## §6 THE ARTIFACT'S BLOCK, AS PARSED -/

qparmspec_def geUppReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"
  for "ge2021UnlookPhaseup"

/-- ⚠ ANTI-DRIFT: `specTriple` reads a MISSING `ensures` as **False**. -/
theorem geUppReq_is_a_full_triple :
    (geUppReq.assumes.isSome && geUppReq.ensures.isSome) = true := rfl

/-- ⚠ ANTI-DRIFT: the block bound above is the one whose gadget §5 transcribes. -/
theorem geUppReq_names_its_unit : geUppReq.unit = "ge2021UnlookPhaseup" := rfl

def uppPosE : SExpr :=
  .app "posWire" [.var "posBase", .var "posStride", .var "segLen", .var "segStride", .var "i"]

def uppBandP : Band := .one .q uppPosE
def uppBandL : Band :=
  .range .q (.var "ppLow") ((SExpr.var "ppLow").add ((SExpr.lit 2).pow (.var "kL")))
def uppBandH : Band :=
  .range .q (.var "ppHigh") ((SExpr.var "ppHigh").add ((SExpr.lit 2).pow (.var "kH")))

def uppPre : Writer :=
  ((Writer.ketE (.var "b") uppBandP).tensor (Writer.ketE (.var "u") uppBandL)).tensor
    (Writer.ketE (.var "v") uppBandH)

def uppPost : Writer :=
  ((Writer.ketConst false uppBandP).tensor (Writer.ketE (.var "u") uppBandL)).tensor
    (Writer.ketE (.var "v") uppBandH)

theorem upp_binders : geUppReq.binders
    = [("b", some (SExpr.lit 2)),
       ("u", some ((SExpr.lit 2).pow ((SExpr.lit 2).pow (.var "kL")))),
       ("v", some ((SExpr.lit 2).pow ((SExpr.lit 2).pow (.var "kH")))),
       ("i", some (SExpr.var "W"))] := rfl

theorem upp_assumes : geUppReq.assumes = some { ket := .w uppPre } := rfl
theorem upp_ensures : geUppReq.ensures = some { ket := .w uppPost } := rfl

theorem upp_outcomes : geUppReq.outcomes
    = Outcomes.prCmp (Band.one Space.c ((SExpr.var "cb").add (.var "i"))) (SExpr.lit 1)
        CmpOp.eq ((SExpr.lit 1).div (SExpr.lit 2)) := rfl

theorem upp_qWidth : geUppReq.qWidth = some (SExpr.var "dim") := rfl

/-! ## §7 `posWire` IS NOT A FREE NAME -/

theorem posWire_lookup : geDefs.find? (fun p => p.1 == "posWire")
    = some ("posWire",
        { params := ["posBase", "posStride", "segLen", "segStride", "i"],
          body := ((SExpr.var "posBase").add
                    ((SExpr.var "segStride").mul ((SExpr.var "i").fdiv (SExpr.var "segLen")))).add
                  ((SExpr.var "posStride").mul ((SExpr.var "i").mod (SExpr.var "segLen"))) }) := rfl

theorem posWire_value (F : Nat) (c : Ctx) (pb ps sl ss i : Nat) (hslpos : 0 < sl)
    (hpb : c.lookupVar "posBase" = (pb : ℂ)) (hps : c.lookupVar "posStride" = (ps : ℂ))
    (hsl : c.lookupVar "segLen" = (sl : ℂ)) (hss : c.lookupVar "segStride" = (ss : ℂ))
    (hi : c.lookupVar "i" = (i : ℂ)) :
    SExpr.evalF geDefs (F + 1) c uppPosE = ((posOf pb ps sl ss i : Nat) : ℂ) := by
  have hunf : SExpr.evalF geDefs (F + 1) c uppPosE
      = SExpr.evalF geDefs F
          { c with vars := [("posBase", SExpr.evalF geDefs F c (.var "posBase")),
                            ("posStride", SExpr.evalF geDefs F c (.var "posStride")),
                            ("segLen", SExpr.evalF geDefs F c (.var "segLen")),
                            ("segStride", SExpr.evalF geDefs F c (.var "segStride")),
                            ("i", SExpr.evalF geDefs F c (.var "i"))] ++ c.vars }
          (((SExpr.var "posBase").add
              ((SExpr.var "segStride").mul ((SExpr.var "i").fdiv (SExpr.var "segLen")))).add
            ((SExpr.var "posStride").mul ((SExpr.var "i").mod (SExpr.var "segLen")))) := by
    conv_lhs => rw [uppPosE, SExpr.evalF]
    rw [posWire_lookup]
    rfl
  rw [hunf, valN_var geDefs F c "posBase" pb hpb, valN_var geDefs F c "posStride" ps hps,
    valN_var geDefs F c "segLen" sl hsl, valN_var geDefs F c "segStride" ss hss,
    valN_var geDefs F c "i" i hi]
  set c' : Ctx := { c with vars := [("posBase", (pb : ℂ)), ("posStride", (ps : ℂ)),
                                    ("segLen", (sl : ℂ)), ("segStride", (ss : ℂ)),
                                    ("i", (i : ℂ))] ++ c.vars } with hc'
  rw [posOf,
    valN_add geDefs F c' _ _ (pb + ss * (i / sl)) (ps * (i % sl))
      (valN_add geDefs F c' _ _ pb (ss * (i / sl)) (valN_var _ _ _ _ _ rfl)
        (valN_mul geDefs F c' _ _ ss (i / sl) (valN_var _ _ _ _ _ rfl)
          (valN_fdiv geDefs F c' _ _ i sl (valN_var _ _ _ _ _ rfl)
            (valN_var _ _ _ _ _ rfl) hslpos)))
      (valN_mul geDefs F c' _ _ ps (i % sl) (valN_var _ _ _ _ _ rfl)
        (valN_mod geDefs F c' _ _ i sl (valN_var _ _ _ _ _ rfl)
          (valN_var _ _ _ _ _ rfl) hslpos))]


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

/-! ## §9 THE INPUT STATE THE `assumes` DENOTES -/

def uppEnc (posw pl ph kL kH bv u v : Nat) : BasisFn :=
  writeBits (strideWires ph 1 (2 ^ kH)) v
    (writeBits (strideWires pl 1 (2 ^ kL)) u
      (writeBits [posw] bv (fun _ => false)))

theorem uppEnc_high (posw pl ph kL kH bv u v S : Nat) (hS : S < 2 ^ kH) :
    uppEnc posw pl ph kL kH bv u v (ph + S) = Nat.testBit v S := by
  rw [uppEnc, show ph + S = ph + 1 * S from by omega,
    writeBits_stride_at ph 1 v (by omega) (2 ^ kH) _ S hS]

theorem uppEnc_low (posw pl ph kL kH bv u v S : Nat) (hS : S < 2 ^ kL)
    (hsep : pl + 2 ^ kL ≤ ph) :
    uppEnc posw pl ph kL kH bv u v (pl + S) = Nat.testBit u S := by
  rw [uppEnc,
    writeBits_stride_off ph 1 v (2 ^ kH) _ (pl + S) (fun k _ => by omega),
    show pl + S = pl + 1 * S from by omega,
    writeBits_stride_at pl 1 u (by omega) (2 ^ kL) _ S hS]

theorem uppEnc_off (posw pl ph kL kH bv u v w : Nat)
    (hL : ∀ S, S < 2 ^ kL → w ≠ pl + S) (hH : ∀ S, S < 2 ^ kH → w ≠ ph + S)
    (hp : w ≠ posw) :
    uppEnc posw pl ph kL kH bv u v w = false := by
  rw [uppEnc,
    writeBits_stride_off ph 1 v (2 ^ kH) _ w (fun k hk => by
      have := hH k hk; omega),
    writeBits_stride_off pl 1 u (2 ^ kL) _ w (fun k hk => by
      have := hL k hk; omega),
    writeBits_one, update_neq _ _ _ _ hp]

/-! ## §10 TWO BAND-SUPPORT HELPERS -/

theorem ketE_band_support (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat)
    (e : SExpr) (band : Band) (a n val : Nat)
    (hw : Band.wires de F c band = strideWires a 1 n)
    (hval : toN (SExpr.evalF de F c e) = val)
    (f : BasisFn) (hd : ∀ j, j < n → a + j < dim)
    (hf : ∀ j, j < n → f (a + j) = Nat.testBit val j) :
    Writer.proj de F c dim (Writer.ketE e band) * pureOf dim f = pureOf dim f := by
  show bandProj dim (Band.wires de F c band)
      (fun j => Nat.testBit (toN (SExpr.evalF de F c e)) j) * _ = _
  have hsw : strideWires a 1 n = FormalRV.QParamSpec.QParamSpec.Bridge.recWires a n := by
    show (List.range n).map (fun j => a + 1 * j) = (List.range n).map (fun j => a + j)
    simp
  rw [hw, hval, hsw]
  exact FormalRV.QParamSpec.QParamSpec.Bridge.bandProj_recWires_support _ a n _
    (fun j hj => FormalRV.Audit.DeterministicOutcomes.proj_pureOf dim (a + j) (hd j hj) _ _
      (hf j hj))

theorem ketConst_one_support (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat)
    (e : SExpr) (bit : Bool) (w : Nat)
    (hw : Band.wires de F c (Band.one Space.q e) = [w])
    (f : BasisFn) (hd : w < dim) (hf : f w = bit) :
    Writer.proj de F c dim (Writer.ketConst bit (Band.one Space.q e)) * pureOf dim f
      = pureOf dim f := by
  show bandProj dim (Band.wires de F c (Band.one Space.q e)) (fun _ => bit) * _ = _
  rw [hw]
  show (1 : Square dim) * BaseUCom.proj w dim bit * pureOf dim f = _
  rw [Matrix.one_mul]
  exact FormalRV.Audit.DeterministicOutcomes.proj_pureOf dim w hd bit f hf


/-! ## §11 THE ROW — the `ensures` column -/

set_option maxHeartbeats 2000000 in
/-- ★★★★★★ **THE ROW: `specTriple` OF THE PARSED `spec ge2021UnlookPhaseup` BLOCK.**

The hypotheses are the block's own `requires` conjuncts (`0 < segLen`, the two band-separation
families, `ppLow + 2^kL ≤ ppHigh`, `ppHigh + 2^kH ≤ dim`, `ppHigh + 2^kH ≤ cb`, every position wire
below `cb`) plus the reading of the ten parameters out of the `Ctx`.

★ UNCONDITIONAL IN `recBase`: the `assumes`/`ensures` name only `q`-bands, so no record band is
projected and no `recBase` question arises.  The `outcomes` column (§12b) is the one that needs it.

The proof is `specTriple_of_basis_mixture_creg` fed three facts: the channel is
`bandMix dim cb W (phAct pos W (uppEnc …))` (§3), that mixture is a density operator, and every
basis state in its support satisfies the `ensures` — the position wire is `false` by `phAct_at`,
and the two `pp` bands are untouched by `phAct_off`. -/
theorem ge2021UnlookPhaseup_correct (F : Nat) (c : Ctx) (dim : Nat)
    (Wv pb ps sl ss kL kH pl ph cb : Nat) (msk : Nat → Nat → Nat → Bool)
    (hslpos : 0 < sl)
    (hposcb : ∀ m, m < Wv → posOf pb ps sl ss m < cb)
    (hposL : ∀ m, m < Wv → ∀ S, S < 2 ^ kL → posOf pb ps sl ss m ≠ pl + S)
    (hposH : ∀ m, m < Wv → ∀ S, S < 2 ^ kH → posOf pb ps sl ss m ≠ ph + S)
    (hsep : pl + 2 ^ kL ≤ ph) (hdim : ph + 2 ^ kH ≤ dim) (hcb : ph + 2 ^ kH ≤ cb)
    (hcbd : cb + Wv ≤ dim)
    (hW : c.lookupVar "W" = (Wv : ℂ))
    (hpb : c.lookupVar "posBase" = (pb : ℂ)) (hps : c.lookupVar "posStride" = (ps : ℂ))
    (hsl : c.lookupVar "segLen" = (sl : ℂ)) (hss : c.lookupVar "segStride" = (ss : ℂ))
    (hkL : c.lookupVar "kL" = (kL : ℂ)) (hkH : c.lookupVar "kH" = (kH : ℂ))
    (hpl : c.lookupVar "ppLow" = (pl : ℂ)) (hph : c.lookupVar "ppHigh" = (ph : ℂ)) :
    specTriple geUppReq geDefs (F + 2) c dim
      (phLoop dim msk (posOf pb ps sl ss) pl ph (2 ^ kL) (2 ^ kH) cb Wv) := by
  have hp2L : (0 : Nat) < 2 ^ kL := Nat.two_pow_pos kL
  have hp2H : (0 : Nat) < 2 ^ kH := Nat.two_pow_pos kH
  have hposd : ∀ m, m < Wv → posOf pb ps sl ss m < dim := fun m hm => by
    have := hposcb m hm; omega
  have hlo : ∀ j, j < 2 ^ kL → pl + j < dim := fun j hj => by omega
  have hhi : ∀ j, j < 2 ^ kH → ph + j < dim := fun j hj => by omega
  have hnexy : ∀ j, j < 2 ^ kL → ∀ k, k < 2 ^ kH → pl + j ≠ ph + k := fun j hj k hk => by omega
  refine FormalRV.Audit.GidneyEkera2021.ReadoutOutcomes.specTriple_of_basis_mixture_creg
    geUppReq geDefs (F + 2) c dim _ _ _ uppPre uppPost upp_assumes rfl upp_ensures rfl rfl ?_
  rw [upp_binders]
  intro bv _ uv _ vv _ iv hiv
  set c4 : Ctx := ((((c.withVar "b" ((bv : Nat) : ℂ)).withVar "u" ((uv : Nat) : ℂ)).withVar
    "v" ((vv : Nat) : ℂ)).withVar "i" ((iv : Nat) : ℂ)) with hc4
  have hiv2 : iv < Wv := by
    have h : toN (SExpr.evalF geDefs (F + 2)
        (((c.withVar "b" ((bv : Nat) : ℂ)).withVar "u" ((uv : Nat) : ℂ)).withVar
          "v" ((vv : Nat) : ℂ)) (SExpr.var "W")) = Wv :=
      valN_toN (valN_var geDefs (F + 2) _ "W" Wv (by rw [← hW]; rfl))
    rwa [h] at hiv
  have hpbx : c4.lookupVar "posBase" = (pb : ℂ) := by rw [hc4, ← hpb]; rfl
  have hpsx : c4.lookupVar "posStride" = (ps : ℂ) := by rw [hc4, ← hps]; rfl
  have hslx : c4.lookupVar "segLen" = (sl : ℂ) := by rw [hc4, ← hsl]; rfl
  have hssx : c4.lookupVar "segStride" = (ss : ℂ) := by rw [hc4, ← hss]; rfl
  have hkLx : c4.lookupVar "kL" = (kL : ℂ) := by rw [hc4, ← hkL]; rfl
  have hkHx : c4.lookupVar "kH" = (kH : ℂ) := by rw [hc4, ← hkH]; rfl
  have hplx : c4.lookupVar "ppLow" = (pl : ℂ) := by rw [hc4, ← hpl]; rfl
  have hphx : c4.lookupVar "ppHigh" = (ph : ℂ) := by rw [hc4, ← hph]; rfl
  have hix : c4.lookupVar "i" = ((iv : Nat) : ℂ) := by rw [hc4]; rfl
  have hbx : c4.lookupVar "b" = ((bv : Nat) : ℂ) := by rw [hc4]; rfl
  have hux : c4.lookupVar "u" = ((uv : Nat) : ℂ) := by rw [hc4]; rfl
  have hvx : c4.lookupVar "v" = ((vv : Nat) : ℂ) := by rw [hc4]; rfl
  have hposv : SExpr.evalF geDefs (F + 2) c4 uppPosE
      = ((posOf pb ps sl ss iv : Nat) : ℂ) :=
    posWire_value (F + 1) c4 pb ps sl ss iv hslpos hpbx hpsx hslx hssx hix
  set posw : Nat := posOf pb ps sl ss iv with hposw
  have hwP : Band.wires geDefs (F + 2) c4 uppBandP = [posw] :=
    wires_one_q geDefs (F + 2) c4 uppPosE posw hposv
  have hwL : Band.wires geDefs (F + 2) c4 uppBandL = strideWires pl 1 (2 ^ kL) := by
    rw [uppBandL, wires_range_q geDefs (F + 2) c4 _ _ pl (pl + 2 ^ kL)
      (valN_var _ _ _ _ _ hplx)
      (valN_add _ _ _ _ _ pl (2 ^ kL) (valN_var _ _ _ _ _ hplx)
        (valN_pow _ _ _ _ _ 2 kL (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hkLx)))]
    congr 1
    omega
  have hwH : Band.wires geDefs (F + 2) c4 uppBandH = strideWires ph 1 (2 ^ kH) := by
    rw [uppBandH, wires_range_q geDefs (F + 2) c4 _ _ ph (ph + 2 ^ kH)
      (valN_var _ _ _ _ _ hphx)
      (valN_add _ _ _ _ _ ph (2 ^ kH) (valN_var _ _ _ _ _ hphx)
        (valN_pow _ _ _ _ _ 2 kH (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hkHx)))]
    congr 1
    omega
  have hxb : toN (SExpr.evalF geDefs (F + 2) c4 (SExpr.var "b")) = bv :=
    valN_toN (valN_var _ _ _ _ _ hbx)
  have hxu : toN (SExpr.evalF geDefs (F + 2) c4 (SExpr.var "u")) = uv :=
    valN_toN (valN_var _ _ _ _ _ hux)
  have hxv : toN (SExpr.evalF geDefs (F + 2) c4 (SExpr.var "v")) = vv :=
    valN_toN (valN_var _ _ _ _ _ hvx)
  have hbasis : basisOf geDefs (F + 2) c4 uppPre (fun _ => false)
      = uppEnc posw pl ph kL kH bv uv vv := by
    show writeBits (Band.wires geDefs (F + 2) c4 uppBandH)
        (toN (SExpr.evalF geDefs (F + 2) c4 (SExpr.var "v")))
        (writeBits (Band.wires geDefs (F + 2) c4 uppBandL)
          (toN (SExpr.evalF geDefs (F + 2) c4 (SExpr.var "u")))
          (writeBits (Band.wires geDefs (F + 2) c4 uppBandP)
            (toN (SExpr.evalF geDefs (F + 2) c4 (SExpr.var "b"))) (fun _ => false))) = _
    rw [hwP, hwL, hwH, hxb, hxu, hxv, uppEnc]
  have hclean : ∀ m, m < Wv → uppEnc posw pl ph kL kH bv uv vv (cb + m) = false := by
    intro m _
    have hpc := hposcb iv hiv2
    exact uppEnc_off posw pl ph kL kH bv uv vv (cb + m)
      (fun S hS => by omega) (fun S hS => by omega) (by omega)
  have hchan := MxLC_phLoop dim msk (posOf pb ps sl ss) pl ph (2 ^ kL) (2 ^ kH) cb Wv
    hposcb hposd hcbd hlo hhi hnexy _ hclean
  set gg : BasisFn := phAct (posOf pb ps sl ss) Wv (uppEnc posw pl ph kL kH bv uv vv) with hgg
  have hggP : gg posw = false := phAct_at (posOf pb ps sl ss) Wv _ iv hiv2
  have hggL : ∀ S, S < 2 ^ kL → gg (pl + S) = Nat.testBit uv S := by
    intro S hS
    rw [hgg, phAct_off (posOf pb ps sl ss) Wv _ (pl + S)
      (fun m hm => (hposL m hm S hS).symm),
      uppEnc_low posw pl ph kL kH bv uv vv S hS hsep]
  have hggH : ∀ S, S < 2 ^ kH → gg (ph + S) = Nat.testBit vv S := by
    intro S hS
    rw [hgg, phAct_off (posOf pb ps sl ss) Wv _ (ph + S)
      (fun m hm => (hposH m hm S hS).symm),
      uppEnc_high posw pl ph kL kH bv uv vv S hS]
  refine ⟨FormalRV.Examples.MeasAdder.Spec.bandMix dim cb Wv gg,
    FormalRV.Examples.MeasAdder.bandMix_conjT dim cb Wv gg, ?_, ?_⟩
  · refine FormalRV.Examples.MeasAdder.bandMix_support dim cb _ Wv gg (fun h2 hh2 => ?_)
    have hpc := hposcb iv hiv2
    have hP : Writer.proj geDefs (F + 2) c4 dim (Writer.ketConst false uppBandP)
        * pureOf dim h2 = pureOf dim h2 :=
      ketConst_one_support geDefs (F + 2) c4 dim uppPosE false posw hwP h2
        (hposd iv hiv2) (by rw [hh2 posw (by omega)]; exact hggP)
    have hL : Writer.proj geDefs (F + 2) c4 dim (Writer.ketE (.var "u") uppBandL)
        * pureOf dim h2 = pureOf dim h2 :=
      ketE_band_support geDefs (F + 2) c4 dim (.var "u") uppBandL pl (2 ^ kL) uv hwL hxu h2
        hlo (fun j hj => by rw [hh2 (pl + j) (by omega)]; exact hggL j hj)
    have hH : Writer.proj geDefs (F + 2) c4 dim (Writer.ketE (.var "v") uppBandH)
        * pureOf dim h2 = pureOf dim h2 :=
      ketE_band_support geDefs (F + 2) c4 dim (.var "v") uppBandH ph (2 ^ kH) vv hwH hxv h2
        hhi (fun j hj => by rw [hh2 (ph + j) (by omega)]; exact hggH j hj)
    show (Writer.proj geDefs (F + 2) c4 dim (Writer.ketConst false uppBandP)
          * Writer.proj geDefs (F + 2) c4 dim (Writer.ketE (.var "u") uppBandL))
        * Writer.proj geDefs (F + 2) c4 dim (Writer.ketE (.var "v") uppBandH)
        * pureOf dim h2 = pureOf dim h2
    rw [Matrix.mul_assoc, hH, Matrix.mul_assoc, hL, hP]
  · rw [hbasis]
    exact hchan


/-! ## §12 THE `outcomes` COLUMN — a measured slot is an unbiased coin -/

/- ⚠⚠ **`trace_bandMix` MOVED TO THE RAIL** — `FormalRV/QParamSpec/SpecTripleMeasFrame.lean` §1,
namespace `FormalRV.QParamSpec.MeasFrame`, and `open`ed at the top of this file.  It says nothing
about GE2021: `Tr (bandMix dim cb m g) = 1` at every width, for every core.  It is the ONLY analytic
input to the converse of `bandMix_support` (a projector that KILLS a band mixture cannot be one the
mixture satisfies), which is what lets a caller read a MEASURING callee's `ensures` back out of the
mixture — so it had to be reachable from the rail, and this lane file is three imports above it.
`slot_reads_half` below still reads it, by the same name. -/

theorem bandProj_one (dim w : Nat) (bitAt : Nat → Bool) :
    bandProj dim [w] bitAt = BaseUCom.proj w dim (bitAt 0) := by
  show (1 : Square dim) * BaseUCom.proj w dim (bitAt 0) = _
  rw [Matrix.one_mul]

/-- ★ a projector ABOVE the mixed band either fixes the mixture or kills it. -/
theorem proj_bandMix_above (dim cb w : Nat) (hw : w < dim) (b : Bool) :
    ∀ (m : Nat) (g : BasisFn), cb + m ≤ w →
      BaseUCom.proj w dim b * FormalRV.Examples.MeasAdder.Spec.bandMix dim cb m g
        = if g w = b then FormalRV.Examples.MeasAdder.Spec.bandMix dim cb m g else 0 := by
  intro m
  induction m with
  | zero =>
      intro g _
      show BaseUCom.proj w dim b * (f_to_vec dim g * (f_to_vec dim g)ᴴ) = _
      rw [← bandProj_one dim w (fun _ => b), ← Matrix.mul_assoc,
        FormalRV.QParamSpec.BasisBandProj.bandProj_mul_f_to_vec dim [w] (fun _ => b) g
          (fun x hx => by simp at hx; omega)]
      by_cases h : g w = b
      · rw [if_pos (by simpa using h), if_pos h]
        rfl
      · rw [if_neg (by simpa using h), if_neg h, Matrix.zero_mul]
  | succ m ih =>
      intro g hle
      have hne : w ≠ cb + m := by omega
      have hup : (update g (cb + m) true) w = g w := by
        show (if w = cb + m then true else g w) = g w
        rw [if_neg hne]
      show BaseUCom.proj w dim b * (((1 : ℂ) / 2)
          • (FormalRV.Examples.MeasAdder.Spec.bandMix dim cb m g
            + FormalRV.Examples.MeasAdder.Spec.bandMix dim cb m (update g (cb + m) true))) = _
      rw [Matrix.mul_smul, Matrix.mul_add, ih g (by omega),
        ih (update g (cb + m) true) (by omega), hup]
      by_cases h : g w = b
      · rw [if_pos h, if_pos h, if_pos h]
        rfl
      · rw [if_neg h, if_neg h, if_neg h, add_zero, smul_zero]

/-- ★★★★★★ **A SLOT INSIDE THE MEASURED BAND READS `1` WITH PROBABILITY EXACTLY `1/2`.** -/
theorem slot_reads_half (dim cb : Nat) : ∀ (m i : Nat) (g : BasisFn), i < m →
    (∀ k, k < m → cb + k < dim) → (∀ k, k < m → g (cb + k) = false) →
    Matrix.trace (BaseUCom.proj (cb + i) dim true
        * FormalRV.Examples.MeasAdder.Spec.bandMix dim cb m g) = 1 / 2 := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ m ih =>
      intro i g hi hd hc
      have hdm : cb + m < dim := hd m (by omega)
      have hgm : g (cb + m) = false := hc m (by omega)
      have hupd : ∀ k, k < m → (update g (cb + m) true) (cb + k) = false := by
        intro k hk
        show (if cb + k = cb + m then true else g (cb + k)) = false
        rw [if_neg (by omega)]
        exact hc k (by omega)
      have hupm : (update g (cb + m) true) (cb + m) = true := by
        show (if cb + m = cb + m then true else g (cb + m)) = true
        rw [if_pos rfl]
      show Matrix.trace (BaseUCom.proj (cb + i) dim true * (((1 : ℂ) / 2)
          • (FormalRV.Examples.MeasAdder.Spec.bandMix dim cb m g
            + FormalRV.Examples.MeasAdder.Spec.bandMix dim cb m (update g (cb + m) true)))) = _
      rw [Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add]
      by_cases him : i = m
      · subst him
        rw [proj_bandMix_above dim cb (cb + i) hdm true i g (by omega),
          proj_bandMix_above dim cb (cb + i) hdm true i (update g (cb + i) true) (by omega),
          hgm, hupm, if_neg (by simp), if_pos rfl, Matrix.trace_zero, zero_add,
          trace_bandMix dim cb i (update g (cb + i) true)]
        norm_num
      · have him2 : i < m := by omega
        rw [ih i g him2 (fun k hk => hd k (by omega)) (fun k hk => hc k (by omega)),
          ih i (update g (cb + m) true) him2 (fun k hk => hd k (by omega)) hupd]
        norm_num

/-! ### §12b THE COLUMN ITSELF -/

set_option maxHeartbeats 1000000 in
-- ⚠ `hdim` IS KEPT DELIBERATELY, AND THE LINTER IS RIGHT THAT NOTHING READS IT.  It is the
--   block's own `requires` conjunct `ppHigh + 2^kH ≤ dim`; here it happens to follow from `hcb`
--   and `hcbd`, but the hypothesis list of this row is the parsed `requires` list, and dropping a
--   conjunct because today's proof does not need it is how a row drifts away from its block.
set_option linter.unusedVariables false in
/-- ★★★★★★ **THE `outcomes` COLUMN OF THE PARSED BLOCK: `Pr[ c[cb + i] = 1 ] = 1/2`.**

The loop's output is `bandMix dim cb W gg` — `W` independent unbiased record slots over the basis
state the position wires are returned to — and `slot_reads_half` reads slot `i` out of it.

⚠ `hRec : cc.recBase = 0` IS LOAD-BEARING AND MUST NOT BE DROPPED: `Band.wires` of a `c`-band
adds `recBase` to the slot expression, so without it the parsed band is `[recBase + cb + i]`, a
wire this circuit never touches, and the column would be a claim about the wrong slot. -/
theorem ge2021UnlookPhaseup_outcomes (F : Nat) (cc : Ctx) (dim : Nat)
    (Wv pb ps sl ss kL kH pl ph cb bv uv vv iv : Nat) (msk : Nat → Nat → Nat → Bool)
    (hiv2 : iv < Wv)
    (hposcb : ∀ m, m < Wv → posOf pb ps sl ss m < cb)
    (hsep : pl + 2 ^ kL ≤ ph) (hdim : ph + 2 ^ kH ≤ dim) (hcb : ph + 2 ^ kH ≤ cb)
    (hcbd : cb + Wv ≤ dim)
    (hcbv : cc.lookupVar "cb" = (cb : ℂ)) (hivv : cc.lookupVar "i" = ((iv : Nat) : ℂ))
    (hRec : cc.recBase = 0) :
    specOutcomes geUppReq geDefs (F + 2) cc dim
      (c_eval (phLoop dim msk (posOf pb ps sl ss) pl ph (2 ^ kL) (2 ^ kH) cb Wv)
        (pureOf dim (uppEnc (posOf pb ps sl ss iv) pl ph kL kH bv uv vv))) := by
  have hp2L : (0 : Nat) < 2 ^ kL := Nat.two_pow_pos kL
  have hp2H : (0 : Nat) < 2 ^ kH := Nat.two_pow_pos kH
  have hposd : ∀ m, m < Wv → posOf pb ps sl ss m < dim := fun m hm => by
    have := hposcb m hm; omega
  have hlo : ∀ j, j < 2 ^ kL → pl + j < dim := fun j hj => by omega
  have hhi : ∀ j, j < 2 ^ kH → ph + j < dim := fun j hj => by omega
  have hnexy : ∀ j, j < 2 ^ kL → ∀ k, k < 2 ^ kH → pl + j ≠ ph + k := fun j hj k hk => by omega
  have hpc := hposcb iv hiv2
  have hclean : ∀ m, m < Wv →
      uppEnc (posOf pb ps sl ss iv) pl ph kL kH bv uv vv (cb + m) = false := by
    intro m _
    exact uppEnc_off _ pl ph kL kH bv uv vv (cb + m)
      (fun S hS => by omega) (fun S hS => by omega) (by omega)
  have hchan := MxLC_phLoop dim msk (posOf pb ps sl ss) pl ph (2 ^ kL) (2 ^ kH) cb Wv
    hposcb hposd hcbd hlo hhi hnexy _ hclean
  set gg : BasisFn :=
    phAct (posOf pb ps sl ss) Wv (uppEnc (posOf pb ps sl ss iv) pl ph kL kH bv uv vv) with hgg
  have hchan2 : c_eval (phLoop dim msk (posOf pb ps sl ss) pl ph (2 ^ kL) (2 ^ kH) cb Wv)
      (pureOf dim (uppEnc (posOf pb ps sl ss iv) pl ph kL kH bv uv vv))
      = FormalRV.Examples.MeasAdder.Spec.bandMix dim cb Wv gg := hchan
  -- the record band is still clean after the loop's basis action (it writes only position wires)
  have hggC : ∀ k, k < Wv → gg (cb + k) = false := by
    intro k hk
    rw [hgg, phAct_off (posOf pb ps sl ss) Wv _ (cb + k)
      (fun m hm => by have := hposcb m hm; omega)]
    exact hclean k hk
  -- the parsed `c`-band, as one wire
  have hwC : Band.wires geDefs (F + 2) cc (Band.one Space.c ((SExpr.var "cb").add (.var "i")))
      = [cb + iv] := by
    have hv : SExpr.evalF geDefs (F + 2) cc ((SExpr.var "cb").add (.var "i"))
        = ((cb + iv : Nat) : ℂ) :=
      valN_add geDefs (F + 2) cc _ _ cb iv (valN_var _ _ _ _ _ hcbv) (valN_var _ _ _ _ _ hivv)
    have hsp : ((Space.c == Space.c) = true) := by decide
    simp only [Band.wires, valN_toN hv, hsp, if_true, hRec, Nat.zero_add]
  show outcomesHolds geDefs (F + 2) cc dim _ geUppReq.outcomes
  rw [upp_outcomes]
  show CmpOp.relR CmpOp.eq
      (bandReadsProb dim
        (Band.wires geDefs (F + 2) cc (Band.one Space.c ((SExpr.var "cb").add (.var "i"))))
        (toN (SExpr.evalF geDefs (F + 2) cc (SExpr.lit 1))) _).re
      (SExpr.evalF geDefs (F + 2) cc ((SExpr.lit 1).div (SExpr.lit 2))).re
  rw [hwC, hchan2, show toN (SExpr.evalF geDefs (F + 2) cc (SExpr.lit 1)) = 1 from
    valN_toN (valN_lit geDefs (F + 2) cc 1)]
  have hrhs : SExpr.evalF geDefs (F + 2) cc ((SExpr.lit 1).div (SExpr.lit 2)) = (1 : ℂ) / 2 := by
    simp [SExpr.evalF]
  show (bandReadsProb dim [cb + iv] 1 (FormalRV.Examples.MeasAdder.Spec.bandMix dim cb Wv gg)).re
      = (SExpr.evalF geDefs (F + 2) cc ((SExpr.lit 1).div (SExpr.lit 2))).re
  rw [hrhs]
  unfold bandReadsProb
  rw [bandProj_one dim (cb + iv) (fun j => Nat.testBit 1 j),
    show Nat.testBit 1 0 = true from rfl,
    slot_reads_half dim cb Wv iv gg hiv2 (fun k hk => by omega) hggC]



/-! ## §13 THE ROW, FROM THE PARSE, AND THE ANTI-VACUITY WITNESS -/

def uppTbl : Nat → Nat := fun j => if j = 0 then 3 else 0

/-- the witness point: `W = 2, posBase = 4, posStride = 1, segLen = 2, segStride = 2,
    kL = kH = 1, ppLow = 0, ppHigh = 2, tOff = 0, cb = 6, dim = 8`.
    Position wires `{4, 5}`, pp bands `{0,1}` and `{2,3}`, record band `{6,7}`. -/
noncomputable def uppCtx : Ctx :=
  { vars := [("W", ((2 : Nat) : ℂ)), ("posBase", ((4 : Nat) : ℂ)),
             ("posStride", ((1 : Nat) : ℂ)), ("segLen", ((2 : Nat) : ℂ)),
             ("segStride", ((2 : Nat) : ℂ)), ("kL", ((1 : Nat) : ℂ)), ("kH", ((1 : Nat) : ℂ)),
             ("ppLow", ((0 : Nat) : ℂ)), ("ppHigh", ((2 : Nat) : ℂ)), ("tOff", ((0 : Nat) : ℂ)),
             ("cb", ((6 : Nat) : ℂ)), ("dim", ((8 : Nat) : ℂ))],
    arrs := [("Tbar", fun j => ((uppTbl j : Nat) : ℂ))] }

theorem uppCtx_recBase : uppCtx.recBase = 0 := rfl

theorem upp_pos_values : posOf 4 1 2 2 0 = 4 ∧ posOf 4 1 2 2 1 = 5 := by
  constructor <;> rfl

set_option maxHeartbeats 2000000 in
/-- ★★★★★★ **THE ROW IS INHABITED, AND ITS CIRCUIT IS THE ONE THE `.prog` PRODUCES.** -/
theorem ge2021UnlookPhaseup_is_satisfiable (F : Nat) :
    ∃ C : BaseCom 8,
      (elabAt geGadgets [("Tbar", uppTbl)] (0 + 12) []
          (Circ.call "ge2021UnlookPhaseup"
            [.lit 2, .lit 4, .lit 1, .lit 2, .lit 2, .lit 1, .lit 1, .lit 0, .lit 2, .lit 0,
             .lit 6] MapExpr.idM)).toBaseCom [("Tbar", uppTbl)] 8 [] 0 = some C
      ∧ specTriple geUppReq geDefs (F + 2) uppCtx 8 C := by
  refine ⟨_, upp_lower 8 0 [("Tbar", uppTbl)] [] [] uppTbl rfl
    (.lit 2) (.lit 4) (.lit 1) (.lit 2) (.lit 2) (.lit 1) (.lit 1) (.lit 0) (.lit 2) (.lit 0)
    (.lit 6) MapExpr.idM rfl 2 4 1 2 2 1 1 0 2 0 6
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_⟩
  refine ge2021UnlookPhaseup_correct F uppCtx 8 2 4 1 2 2 1 1 0 2 6 _
    (by norm_num) ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · intro m hm
    interval_cases m <;> decide
  · intro m hm S hS
    norm_num at hS
    interval_cases m <;> interval_cases S <;> decide
  · intro m hm S hS
    norm_num at hS
    interval_cases m <;> interval_cases S <;> decide

set_option maxHeartbeats 1000000 in
/-- ★★★★★ **AND ITS `outcomes` COLUMN HOLDS AT THE SAME POINT** — the measured slot really is an
unbiased coin, at `i = 0` and at `i = 1`. -/
theorem ge2021UnlookPhaseup_outcomes_is_satisfiable (F : Nat) (bv uv vv : Nat) :
    specOutcomes geUppReq geDefs (F + 2) (uppCtx.withVar "i" ((0 : Nat) : ℂ)) 8
      (c_eval (phLoop 8 (fun i a b => Nat.testBit (uppTbl (tripOff 2 1 0 i + a)) b)
          (posOf 4 1 2 2) 0 2 (2 ^ 1) (2 ^ 1) 6 2)
        (pureOf 8 (uppEnc (posOf 4 1 2 2 0) 0 2 1 1 bv uv vv))) := by
  refine ge2021UnlookPhaseup_outcomes F (uppCtx.withVar "i" ((0 : Nat) : ℂ)) 8
    2 4 1 2 2 1 1 0 2 6 bv uv vv 0 _ (by norm_num) ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl
  intro m hm
  interval_cases m <;> decide

/-- ⚠ ANTI-VACUITY: the `ensures` is NOT the `assumes` — the position wire is pinned to `|0⟩`
    where the `assumes` carries the free binder `b`. -/
theorem upp_ensures_is_not_the_assumes : geUppReq.ensures ≠ geUppReq.assumes := by
  intro h
  rw [upp_assumes, upp_ensures] at h
  exact absurd h (by simp [uppPre, uppPost])

/-- ⚠ ANTI-VACUITY: the `outcomes` line is a genuine `1/2`, not the deterministic `1` every
    already-proved column in this paper carries. -/
theorem upp_outcomes_is_not_deterministic :
    geUppReq.outcomes ≠ Outcomes.prCmp (Band.one Space.c ((SExpr.var "cb").add (.var "i")))
      (SExpr.lit 1) CmpOp.eq (SExpr.lit 1) := by
  rw [upp_outcomes]
  simp



/-! ## §14 THE `resource` COLUMN'S ANTI-VACUITY GATE, AND THE PARSED KEYS -/

theorem upp_resource_keys : geUppReq.resource.map (·.1)
    = [ResKey.toffoli, ResKey.t, ResKey.clifford, ResKey.rot, ResKey.meas] := rfl

/-- ⚠ ANTI-VACUITY: every key the block writes is a key something can CHECK
    (`resKeyHasMeaning`) — no `width`/`ops`/`qubits`. -/
theorem upp_resource_is_fully_meant :
    resourceIsFullyMeant geUppReq := by
  intro k v hk
  have h : (k, v) ∈ geUppReq.resource := hk
  revert h
  show (k, v) ∈ [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
      (ResKey.clifford,
        ((SExpr.lit 2).mul (SExpr.var "W")).add
          ((SExpr.lit 3).mul
            (SExpr.sum "i" (SExpr.var "W")
              (SExpr.app "czMasked"
                [SExpr.var "kL", SExpr.var "kH",
                 ((SExpr.var "tOff").mul
                   ((SExpr.var "W").mul ((SExpr.lit 2).pow (SExpr.var "kL")))).add
                   ((SExpr.var "i").mul ((SExpr.lit 2).pow (SExpr.var "kL")))])))),
      (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.var "W")] → resKeyHasMeaning k = true
  intro hm
  rcases List.mem_cons.mp hm with h | hm
  · cases h; rfl
  rcases List.mem_cons.mp hm with h | hm
  · cases h; rfl
  rcases List.mem_cons.mp hm with h | hm
  · cases h; rfl
  rcases List.mem_cons.mp hm with h | hm
  · cases h; rfl
  rcases List.mem_cons.mp hm with h | hm
  · cases h; rfl
  cases hm

/-- ★ `czMasked` IS NOT A FREE NAME EITHER — the resource line's only `define` call. -/
theorem czMasked_is_a_define : geDefs.find? (fun p => p.1 == "czMasked")
    = some ("czMasked",
        { params := ["kL", "kH", "tOff"],
          body := SExpr.sum "mL" ((SExpr.lit 2).pow (.var "kL"))
                    (.sum "mH" ((SExpr.lit 2).pow (.var "kH"))
                      (.app "bit"
                        [.idx "Tbar" ((SExpr.var "tOff").add (.var "mL")), .var "mH"])) }) := rfl


/-! ## §15 THE AXIOM AUDIT — EVERY theorem in this file, checked for `sorry`, `axiom` and
`native_decide`. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.mpf_fixes_smul_pureOf
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.MxLC_phCell
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.MxLC_phLoop
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.mpf_defines
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.mpf_arg_lower
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.upp_defines
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.upp_cell_lower
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.upp_lower
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.geUppReq_is_a_full_triple
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.geUppReq_names_its_unit
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.upp_binders
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.upp_assumes
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.upp_ensures
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.upp_outcomes
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.upp_qWidth
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.posWire_lookup
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.posWire_value
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.phAct_at
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.phAct_off
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.uppEnc_high
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.uppEnc_low
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.uppEnc_off
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ketE_band_support
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ketConst_one_support
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ge2021UnlookPhaseup_correct
#verify_clean FormalRV.QParamSpec.MeasFrame.trace_bandMix
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.bandProj_one
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.proj_bandMix_above
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.slot_reads_half
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ge2021UnlookPhaseup_outcomes
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.uppCtx_recBase
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.upp_pos_values
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ge2021UnlookPhaseup_is_satisfiable
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ge2021UnlookPhaseup_outcomes_is_satisfiable
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.upp_ensures_is_not_the_assumes
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.upp_outcomes_is_not_deterministic
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.upp_resource_keys
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.upp_resource_is_fully_meant
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.czMasked_is_a_define

end FormalRV.Audit.GidneyEkera2021.SemanticProof
