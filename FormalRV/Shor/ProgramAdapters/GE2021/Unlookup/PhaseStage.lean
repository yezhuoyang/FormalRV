/-
  FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.PhaseStage
  ════════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★★ **THE CORRECTION STAGE OF THE SHIPPED UNLOOKUP, ON THE DENSITY RAIL —
  the join that gives `sweep_defers_for_masked_cz_product` its first call site.**

  ## The gap this closes

  `ge2021Unlookup` is seven factors.  Stage 1 (the X-basis measurement sweep) and stage 7 (the
  outcome-conditioned reset) already have density-rail anchors —
  `SweepDeferral.shipped_measure_sweep_is_blockProd` and `shipped_reset_sweep_is_blockProd`.
  **Stage 4, the correction, had none**, and that is why `PhaseLayerSemantics`' §13/§14 capstones had
  ZERO call sites: they are stated about `BaseUCom.npar` families, and nothing connected the frozen
  `maskedPhaseFlips` to one.

  The obstruction was real and had two halves:

  * `maskedPhaseFlips` is a **doubly-nested** `forRange` (`mL` over `2^kL`, `mH` over `2^kH`), while
    the capstones take a FLAT product indexed by one `i`;
  * its cells are `Circ.ite (testBit Tbar …) (Circ.CZ …) Circ.skip`, so the lowered term carries
    `Com.cskip` factors, while `FoldAlgebra.blockProd_embedU_npar` requires every cell to be
    `Com.embedU`.

  Both halves are now generic lemmas — `FoldAlgebra.blockProd_nested` (row-major flattening) and
  `FoldAlgebra.blockProd_masked_embedU_npar` (a masked product IS an `npar` of `u`/`SKIP`) — so this
  module is a JOIN, not new algebra.

  ## What §2 delivers, and to whom

      mpfBody  ⟶  Com.embedU (npar (2^kL · 2^kH) (fun i => if mask i then CZ … else SKIP))

  which is EXACTLY the correction family `PhaseLayerSemantics.czProductMasked_meets_all_three` and
  `sweep_defers_for_masked_cz_product` consume.  ⇒ The unlookup's deferral is now wired to the frozen
  gadget rather than to an abstract stand-in.

  ⚠ The wire hypotheses are bounded by the loops' own ranges (`a < 2^kL`, `b < 2^kH`), per the
  satisfiability rule — an unbounded `∀ a, off + ppLow + a < dim` would be unsatisfiable, which is the
  defect this column shipped three times.  `Unlookup/PhaseSeparation.flattened_cz_in_blocks` is what
  discharges them at a real layout, and it proves exactly this row-major indexing.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.PhaseLayerSemantics
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Bodies
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021UnlookupPhaseStage

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies (mpfInner mpfBody)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra
open FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics (maskedPhaseFlips_cell_channel)

set_option autoImplicit false

noncomputable section

/-! ## §1. THE CELL — the table bit as a plain `Bool`, and the cell's channel -/

/-- The table bit at grid cell `(a, b)`, as a plain `Bool` in the loop's own environment.

⚠ Named rather than left as a `GPred.eval` inside the `npar`: the capstones quantify over
`msk : Nat → Nat → Bool`, and a `GPred` buried under the `if` would not match. -/
def mpfMask (aenv : ArrEnv) (env : VarEnv) (tOffE : GExpr) (a b : Nat) : Bool :=
  decide ((GPred.testBit (.idx "Tbar" (.add tOffE (.var "mL"))) (.var "mH")).eval
    (("mH", (0 : Nat) + b) :: ("mL", (0 : Nat) + a) :: env) aenv)

/-- The table bit read in an ARBITRARY cell environment.  ⚠ Parameterised by the cell env rather
than reconstructed from a base env: the two `forRange` lifts each extend the environment, so a lemma
that rebuilt `("mH",…) :: ("mL",…) :: env` internally would not compose under them. -/
def mpfMaskAt (aenv : ArrEnv) (cenv : VarEnv) (tOffE : GExpr) : Bool :=
  decide ((GPred.testBit (.idx "Tbar" (.add tOffE (.var "mL"))) (.var "mH")).eval cenv aenv)

/-- The grid cell's target channel, in the concrete wire form the capstones consume. -/
def cellT (dim off : Nat) (msk : Bool) (lo hi : Nat) : BaseCom dim :=
  if msk then Com.embedU (BaseUCom.CZ (off + lo) (off + hi)) else Com.cskip

/-- **★★★ ONE GRID CELL'S CHANNEL.**  A genuine `CZ` between the two power-product wires when the
table bit is set, and `cskip` when it is clear — the frozen gadget's own `ite`. -/
theorem mpfInner_channel (dim : Nat) (aenv : ArrEnv) (cenv : VarEnv) (off : Nat)
    (ppLowE ppHighE tOffE : GExpr)
    (ha : off + (GExpr.add ppLowE (.var "mL")).eval cenv aenv < dim)
    (hb : off + (GExpr.add ppHighE (.var "mH")).eval cenv aenv < dim)
    (hab : off + (GExpr.add ppLowE (.var "mL")).eval cenv aenv
         ≠ off + (GExpr.add ppHighE (.var "mH")).eval cenv aenv) :
    ∃ C : BaseCom dim,
      (mpfInner ppLowE ppHighE tOffE).toBaseCom aenv dim cenv off = some C
      ∧ c_equiv C
          (cellT dim off (mpfMaskAt aenv cenv tOffE)
            ((GExpr.add ppLowE (.var "mL")).eval cenv aenv)
            ((GExpr.add ppHighE (.var "mH")).eval cenv aenv)) := by
  obtain ⟨C, hC, hE⟩ := maskedPhaseFlips_cell_channel dim aenv cenv off
    (GPred.testBit (.idx "Tbar" (.add tOffE (.var "mL"))) (.var "mH"))
    (.add ppLowE (.var "mL")) (.add ppHighE (.var "mH")) ha hb hab
  refine ⟨C, hC, hE.trans ?_⟩
  by_cases hm : (GPred.testBit (.idx "Tbar" (.add tOffE (.var "mL"))) (.var "mH")).eval cenv aenv
  · rw [if_pos hm]
    have hmb : mpfMaskAt aenv cenv tOffE = true := decide_eq_true hm
    rw [cellT, hmb, if_pos rfl]
  · rw [if_neg hm]
    have hmb : mpfMaskAt aenv cenv tOffE = false := decide_eq_false hm
    rw [cellT, hmb]
    simp

/-! ## §2. ★★★★★ THE TWO LOOPS — the frozen `mpfBody` IS a nested `blockProd` of masked cells

Both lifts go through `FoldAlgebra.forRange_blockProd_congr_of_lt`, whose cell hypothesis is bounded
by the loop's OWN range.  That is what makes the wire bounds satisfiable. -/

/-- **★★★★ THE INNER LOOP (over `mH`) IS A `blockProd` OF CELLS**, at any outer environment. -/
theorem mpfInnerLoop_channel (dim : Nat) (aenv : ArrEnv) (oenv : VarEnv) (off : Nat)
    (kHE ppLowE ppHighE tOffE : GExpr)
    (hw : ∀ b, b < (GExpr.pow (.lit 2) kHE).eval oenv aenv - (GExpr.lit 0).eval oenv aenv →
      (off + (GExpr.add ppLowE (.var "mL")).eval
          (("mH", (GExpr.lit 0).eval oenv aenv + b) :: oenv) aenv < dim)
      ∧ (off + (GExpr.add ppHighE (.var "mH")).eval
          (("mH", (GExpr.lit 0).eval oenv aenv + b) :: oenv) aenv < dim)
      ∧ (off + (GExpr.add ppLowE (.var "mL")).eval
            (("mH", (GExpr.lit 0).eval oenv aenv + b) :: oenv) aenv
         ≠ off + (GExpr.add ppHighE (.var "mH")).eval
            (("mH", (GExpr.lit 0).eval oenv aenv + b) :: oenv) aenv)) :
    ∃ C : BaseCom dim,
      (Circ.forRange "mH" (.lit 0) (.pow (.lit 2) kHE)
        (mpfInner ppLowE ppHighE tOffE)).toBaseCom aenv dim oenv off = some C
      ∧ c_equiv C (blockProd
          (fun b => cellT dim off
            (mpfMaskAt aenv (("mH", (GExpr.lit 0).eval oenv aenv + b) :: oenv) tOffE)
            ((GExpr.add ppLowE (.var "mL")).eval
              (("mH", (GExpr.lit 0).eval oenv aenv + b) :: oenv) aenv)
            ((GExpr.add ppHighE (.var "mH")).eval
              (("mH", (GExpr.lit 0).eval oenv aenv + b) :: oenv) aenv))
          (List.range ((GExpr.pow (.lit 2) kHE).eval oenv aenv
            - (GExpr.lit 0).eval oenv aenv))) :=
  forRange_blockProd_congr_of_lt aenv oenv off "mH" (.lit 0) (.pow (.lit 2) kHE) _ _
    (fun b hb =>
      mpfInner_channel dim aenv _ off ppLowE ppHighE tOffE
        (hw b hb).1 (hw b hb).2.1 (hw b hb).2.2)

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupPhaseStage.mpfInner_channel
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupPhaseStage.mpfInnerLoop_channel

/-! ## §3. ★★★★★ THE WHOLE `maskedPhaseFlips` BODY — nested `blockProd`, then ONE FLAT `npar`

§3a lifts the outer loop; §3b flattens row-major and collapses to `Com.embedU (npar …)`, which is
the family `PhaseLayerSemantics.czProductMasked_meets_all_three` and
`sweep_defers_for_masked_cz_product` consume.

The hypotheses are stated in NORMALISED form (`hkL`, `hkH`, `hlo`, `hhi`, `hmk`): each says an
evaluation in the loop's environment equals a concrete value.  That is what a call site actually has,
and it keeps the conclusion free of `GExpr.eval`. -/

/-- **★★★★★ §3a — THE FROZEN `mpfBody` IS A NESTED `blockProd` OF MASKED `CZ` CELLS.** -/
theorem mpfBody_channel_nested (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (kLE kHE ppLowE ppHighE tOffE : GExpr) (kL kH ppLow ppHigh : Nat)
    (msk : Nat → Nat → Bool)
    (hkL : (GExpr.pow (.lit 2) kLE).eval env aenv = 2 ^ kL)
    (hkH : ∀ a, (GExpr.pow (.lit 2) kHE).eval (("mL", (0 : Nat) + a) :: env) aenv = 2 ^ kH)
    (hlo : ∀ a b, (GExpr.add ppLowE (.var "mL")).eval
            (("mH", (0 : Nat) + b) :: ("mL", (0 : Nat) + a) :: env) aenv = ppLow + a)
    (hhi : ∀ a b, (GExpr.add ppHighE (.var "mH")).eval
            (("mH", (0 : Nat) + b) :: ("mL", (0 : Nat) + a) :: env) aenv = ppHigh + b)
    (hmk : ∀ a b, mpfMaskAt aenv
            (("mH", (0 : Nat) + b) :: ("mL", (0 : Nat) + a) :: env) tOffE = msk a b)
    (hdlo : ∀ a b, a < 2 ^ kL → b < 2 ^ kH → off + (ppLow + a) < dim)
    (hdhi : ∀ a b, a < 2 ^ kL → b < 2 ^ kH → off + (ppHigh + b) < dim)
    (hne : ∀ a b, a < 2 ^ kL → b < 2 ^ kH → ppLow + a ≠ ppHigh + b) :
    ∃ C : BaseCom dim,
      (mpfBody kLE kHE ppLowE ppHighE tOffE).toBaseCom aenv dim env off = some C
      ∧ c_equiv C (blockProd
          (fun a => blockProd
            (fun b => cellT dim off (msk a b) (ppLow + a) (ppHigh + b)) (List.range (2 ^ kH)))
          (List.range (2 ^ kL))) := by
  -- `(GExpr.lit 0).eval` is `0` in EVERY environment; normalising it is what makes the loop
  -- indices `0 + a` / `0 + b` match the hypotheses syntactically.
  have hidx : ∀ E : VarEnv, (GExpr.lit 0).eval E aenv = 0 := fun _ => rfl
  have hrL : (GExpr.pow (.lit 2) kLE).eval env aenv - (GExpr.lit 0).eval env aenv = 2 ^ kL := by
    rw [hkL, hidx, Nat.sub_zero]
  have hrH : ∀ a : Nat,
      (GExpr.pow (.lit 2) kHE).eval (("mL", (0 : Nat) + a) :: env) aenv
        - (GExpr.lit 0).eval (("mL", (0 : Nat) + a) :: env) aenv = 2 ^ kH := by
    intro a; rw [hkH a, hidx, Nat.sub_zero]
  have hcell : ∀ a, a < (GExpr.pow (.lit 2) kLE).eval env aenv - (GExpr.lit 0).eval env aenv →
      ∃ C : BaseCom dim,
        (Circ.forRange "mH" (.lit 0) (.pow (.lit 2) kHE)
          (mpfInner ppLowE ppHighE tOffE)).toBaseCom aenv dim
            (("mL", (GExpr.lit 0).eval env aenv + a) :: env) off = some C
        ∧ c_equiv C (blockProd
            (fun b => cellT dim off (msk a b) (ppLow + a) (ppHigh + b))
            (List.range (2 ^ kH))) := by
    intro a ha
    rw [hrL] at ha
    rw [hidx env]
    obtain ⟨C, hC, hE⟩ := mpfInnerLoop_channel dim aenv (("mL", (0 : Nat) + a) :: env) off
      kHE ppLowE ppHighE tOffE (by
        intro b hb
        rw [hrH a] at hb
        rw [hidx, hlo a b, hhi a b]
        exact ⟨hdlo a b ha hb, hdhi a b ha hb, by have := hne a b ha hb; omega⟩)
    refine ⟨C, hC, hE.trans ?_⟩
    rw [hrH a]
    refine blockProd_congr _ _ _ (fun b hb => ?_)
    rw [hidx, hlo a b, hhi a b, hmk a b]
    exact c_equiv_refl _
  obtain ⟨C, hC, hE⟩ := forRange_blockProd_congr_of_lt aenv env off "mL" (.lit 0)
    (.pow (.lit 2) kLE) _ _ hcell
  refine ⟨C, hC, ?_⟩
  rw [hrL] at hE
  exact hE

/-- **★★★★★ §3b — …AND THAT NESTED PRODUCT IS ONE FLAT `npar`, ROW-MAJOR.**

    mpfBody  ⩮  Com.embedU (npar (2^kL · 2^kH) (fun i => if msk … then CZ … else SKIP))

⇒ **This is the correction family the deferral capstones take.**  `sweep_defers_for_masked_cz_product`
now has a route from the frozen gadget, and `PhaseSeparation.phaseWiresOffOutput_flattened` discharges
its layout obligation at exactly this `i / 2^kH`, `i % 2^kH` indexing. -/
theorem mpfBody_channel_npar (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (kLE kHE ppLowE ppHighE tOffE : GExpr) (kL kH ppLow ppHigh : Nat)
    (msk : Nat → Nat → Bool)
    (hkL : (GExpr.pow (.lit 2) kLE).eval env aenv = 2 ^ kL)
    (hkH : ∀ a, (GExpr.pow (.lit 2) kHE).eval (("mL", (0 : Nat) + a) :: env) aenv = 2 ^ kH)
    (hlo : ∀ a b, (GExpr.add ppLowE (.var "mL")).eval
            (("mH", (0 : Nat) + b) :: ("mL", (0 : Nat) + a) :: env) aenv = ppLow + a)
    (hhi : ∀ a b, (GExpr.add ppHighE (.var "mH")).eval
            (("mH", (0 : Nat) + b) :: ("mL", (0 : Nat) + a) :: env) aenv = ppHigh + b)
    (hmk : ∀ a b, mpfMaskAt aenv
            (("mH", (0 : Nat) + b) :: ("mL", (0 : Nat) + a) :: env) tOffE = msk a b)
    (hdlo : ∀ a b, a < 2 ^ kL → b < 2 ^ kH → off + (ppLow + a) < dim)
    (hdhi : ∀ a b, a < 2 ^ kL → b < 2 ^ kH → off + (ppHigh + b) < dim)
    (hne : ∀ a b, a < 2 ^ kL → b < 2 ^ kH → ppLow + a ≠ ppHigh + b) :
    ∃ C : BaseCom dim,
      (mpfBody kLE kHE ppLowE ppHighE tOffE).toBaseCom aenv dim env off = some C
      ∧ c_equiv C (Com.embedU (FormalRV.Framework.BaseUCom.npar (2 ^ kL * 2 ^ kH)
          (fun i => if msk (i / 2 ^ kH) (i % 2 ^ kH)
                    then BaseUCom.CZ (off + (ppLow + i / 2 ^ kH)) (off + (ppHigh + i % 2 ^ kH))
                    else (BaseUCom.SKIP : BaseUCom dim)))) := by
  obtain ⟨C, hC, hE⟩ := mpfBody_channel_nested dim aenv env off kLE kHE ppLowE ppHighE tOffE
    kL kH ppLow ppHigh msk hkL hkH hlo hhi hmk hdlo hdhi hne
  refine ⟨C, hC, hE.trans ?_⟩
  refine c_equiv_trans
    (blockProd_nested (fun a b => cellT dim off (msk a b) (ppLow + a) (ppHigh + b))
      (2 ^ kL) (2 ^ kH) (pow_pos (by norm_num) kH)) ?_
  exact blockProd_masked_embedU_npar hd _ _ _

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupPhaseStage.mpfBody_channel_nested
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupPhaseStage.mpfBody_channel_npar

end

end FormalRV.Shor.ProgramAdapters.GE2021UnlookupPhaseStage
