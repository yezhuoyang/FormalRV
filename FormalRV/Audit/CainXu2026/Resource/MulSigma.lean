/-
  FormalRV.Audit.CainXu2026.Resource.MulSigma — §19: **`mulInPlaceConst` AND `cosetPrepFromZero`
  — THE `Σ` OVER A *MOVING* CONSTANT.**

  Includes §19a′/§19b′/§19c′, the `low`-WIDE family added by the coset-prep overcharge fix
  (`00143407`), which needed NO new rule — only new witnesses at the wider registers.

  Split out of `CainXu2026/ResourceProof.lean` on 2026-08-26; content byte-identical.

  ⚠ This file spends `look_n1p`, which §17 (`Resource/Loops.lean`) used to declare `private`.  The
  split is what made that crossing visible; the `private` was dropped and nothing else changed.
-/
import FormalRV.Audit.CainXu2026.Resource.Loops
open FormalRV.QParamSpec.BasisCostAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.ResourceProof

-- ⚠ `Binding` is the one that carries `ctxOf`; without it `cxCtx` below elaborates to an
--   `autoImplicit` and the whole file type-checks about nothing.  That is why
--   `autoImplicit` is OFF above — the same guard `FormalRV.Examples.MeasAdder.Gadgets.lean` sets, for the same reason.
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.CainXu2026.ProgramProof
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisRail (binWeight wgt_eq_binWeight log_eq_of_pow_le
  draperPSum draperGSum draperCSum toN_cast)

/-! ## §19 ★★★★★★ **`mulInPlaceConst` AND `cosetPrepFromZero` — THE `Σ` OVER A *MOVING* CONSTANT**

★ THE SHAPE THE LEDGER CALLED "blocked on `relocAdder` being reachable at a MOVING constant".  It
is reachable, and no new rule was needed: `Grover.cost_call_forRange_sum` prices the loop and
`QParamEval.evalF_sum_nat` evaluates the matching `Σ` in the `resource` line.  What was missing was
that the two sums be shown to have THE SAME SUMMAND — the cell's constant is
`(cst·2^i) mod 2^bits` on BOTH rails, and §19d is where they are matched pointwise.

★ THE CHAIN.  `mulInPlaceConst → mulAccConst → ctrlAddConst → {cPrepMasked, relocAdder}` and
`accYSwapG → cxCascade`; then `cosetPrepFromZero → {hadamards, mulFromLowConst, addConstInto}`,
`mulFromLowConst → {mulAccConstLow, accYSwapG, mulAccConst}` and
`addConstInto → {cPrepConst, relocAdder}`.  Every leaf already has a pricing lemma (§6b, §12e,
§13f), so the seven `*_elab_cost`s below are composition only.

⚠⚠ **§19 WAS RE-MEASURED, NOT REPLAYED.**  `00143407` replaced `mulInPlaceConst` by
`mulFromLowConst` inside `cosetPrepFromZero`, so the subject CIRCUIT of the coset column ceased to
exist and five `rfl` pins failed.  Everything marked `′` below is the narrow-loop family that fix
introduced; every `mulInPlaceConst_*` theorem is UNCHANGED — that column was never about the
gadget that moved.

⚠ `mulAccConst`, `ctrlAddConst`, `addConstInto`, `cxCascade` and `accYSwapG` ship with **NO `spec`
by design** — they are internal, exactly like §15's nine carry-tree gadgets.  They get pricing
lemmas and NO column; do not invent specs for them.

⚠⚠ **AND THE ARITHMETIC IS NONLINEAR, SO `omega` IS THE WRONG TACTIC.**  `toffMulAccConst(b)` is
`b · 2b`; the closed forms below are matched with `ring`, and every place a `Cost` field is compared
the comparison is against `(mulAccConstCost …).t` AS AN ATOM, never against an expanded product.
That is why `mulInPlaceCost` is spelled in terms of `mulAccConstCost` rather than in `b`. -/

/-! ### §19a THE `*_defines` PINS — `rfl` AGAINST `cxGadgets` (`scripts/ProbeCainXuMul.lean`) -/

theorem ctrlAddConst_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "ctrlAddConst" = some d
      ∧ d.params = ["bits", "cst", "ctrlIdx", "accBase", "addBase"]
      ∧ d.body =
          Circ.seq
            (Circ.call "cPrepMasked"
              [.var "ctrlIdx", .var "addBase", .var "cst", .var "bits"]
              (MapExpr.gen (.var "#i")))
            (Circ.seq
              (Circ.call "relocAdder" [.var "bits", .var "accBase", .var "addBase"]
                (MapExpr.gen (.var "#i")))
              (Circ.call "cPrepMasked"
                [.var "ctrlIdx", .var "addBase", .var "cst", .var "bits"]
                (MapExpr.gen (.var "#i")))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem addConstInto_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "addConstInto" = some d
      ∧ d.params = ["bits", "cst", "accBase", "addBase"]
      ∧ d.body =
          Circ.seq
            (Circ.call "cPrepConst" [.var "addBase", .var "cst", .var "bits"]
              (MapExpr.gen (.var "#i")))
            (Circ.seq
              (Circ.call "relocAdder" [.var "bits", .var "accBase", .var "addBase"]
                (MapExpr.gen (.var "#i")))
              (Circ.call "cPrepConst" [.var "addBase", .var "cst", .var "bits"]
                (MapExpr.gen (.var "#i")))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem mulAccConst_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "mulAccConst" = some d
      ∧ d.params = ["bits", "cst", "srcBase", "accBase", "addBase"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0) (.var "bits")
            (Circ.call "ctrlAddConst"
              [.var "bits",
               GExpr.mod (GExpr.mul (.var "cst") (GExpr.pow (.lit 2) (.var "i")))
                 (GExpr.pow (.lit 2) (.var "bits")),
               GExpr.add (.var "srcBase") (.var "i"), .var "accBase", .var "addBase"]
              (MapExpr.gen (.var "#i"))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem cxCascade_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "cxCascade" = some d
      ∧ d.params = ["n", "cStride", "cBase", "tStride", "tBase"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0) (.var "n")
            (Circ.CX (GExpr.add (.var "cBase") (GExpr.mul (.var "cStride") (.var "i")))
                     (GExpr.add (.var "tBase") (GExpr.mul (.var "tStride") (.var "i")))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem accYSwapG_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "accYSwapG" = some d
      ∧ d.params = ["bits", "aBase", "aStride", "yBase", "yStride"]
      ∧ d.body =
          Circ.seq
            (Circ.call "cxCascade"
              [.var "bits", .var "aStride", .var "aBase", .var "yStride", .var "yBase"]
              (MapExpr.gen (.var "#i")))
            (Circ.seq
              (Circ.call "cxCascade"
                [.var "bits", .var "yStride", .var "yBase", .var "aStride", .var "aBase"]
                (MapExpr.gen (.var "#i")))
              (Circ.call "cxCascade"
                [.var "bits", .var "aStride", .var "aBase", .var "yStride", .var "yBase"]
                (MapExpr.gen (.var "#i")))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem mulInPlaceConst_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "mulInPlaceConst" = some d
      ∧ d.params = ["bits", "cst", "cstInv", "regBase", "accBase", "addBase"]
      ∧ d.body =
          Circ.seq
            (Circ.call "mulAccConst"
              [.var "bits", .var "cst", .var "regBase", .var "accBase", .var "addBase"]
              (MapExpr.gen (.var "#i")))
            (Circ.seq
              (Circ.call "accYSwapG"
                [.var "bits", .var "regBase", .lit 1, .var "accBase", .lit 1]
                (MapExpr.gen (.var "#i")))
              (Circ.call "mulAccConst"
                [.var "bits",
                 GExpr.mod (GExpr.sub (GExpr.pow (.lit 2) (.var "bits")) (.var "cstInv"))
                   (GExpr.pow (.lit 2) (.var "bits")),
                 .var "regBase", .var "accBase", .var "addBase"]
                (MapExpr.gen (.var "#i")))) :=
  ⟨_, rfl, rfl, rfl⟩

/-! #### §19a′ ★★★★ **THE `low`-WIDE FAMILY** (`00143407`, the coset-prep overcharge fix)

★ `mulAccConstLow` / `mulFromLowConst` are a SECOND family, not an edit to the first: `mulAccConst`
and `mulInPlaceConst` keep their full-width loops and every `mulInPlaceConst_*` theorem below is
untouched.  `cosetPrepFromZero` is the only caller that moved.

⚠⚠ **ONLY THE FIRST OF THE TWO MULTIPLY-ACCUMULATES NARROWS**, and the artifact says so twice: the
circuit's third statement is still `mulAccConst(bits, …)` and the `define` `cliffMulFromLow` still
ends in `cliffMulAccConst(b, …)`.  A witness that narrowed both would be a DIFFERENT circuit; these
`rfl` pins are where that is recorded. -/

theorem mulAccConstLow_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "mulAccConstLow" = some d
      ∧ d.params = ["bits", "low", "cst", "srcBase", "accBase", "addBase"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0) (.var "low")
            (Circ.call "ctrlAddConst"
              [.var "bits",
               GExpr.mod (GExpr.mul (.var "cst") (GExpr.pow (.lit 2) (.var "i")))
                 (GExpr.pow (.lit 2) (.var "bits")),
               GExpr.add (.var "srcBase") (.var "i"), .var "accBase", .var "addBase"]
              (MapExpr.gen (.var "#i"))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ⚠ THE SECOND CALL IS `mulAccConst`, NOT `mulAccConstLow` — the narrowing is ONE-SIDED. -/
theorem mulFromLowConst_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "mulFromLowConst" = some d
      ∧ d.params = ["bits", "low", "cst", "cstInv", "regBase", "accBase", "addBase"]
      ∧ d.body =
          Circ.seq
            (Circ.call "mulAccConstLow"
              [.var "bits", .var "low", .var "cst", .var "regBase", .var "accBase",
               .var "addBase"]
              (MapExpr.gen (.var "#i")))
            (Circ.seq
              (Circ.call "accYSwapG"
                [.var "bits", .var "regBase", .lit 1, .var "accBase", .lit 1]
                (MapExpr.gen (.var "#i")))
              (Circ.call "mulAccConst"
                [.var "bits",
                 GExpr.mod (GExpr.sub (GExpr.pow (.lit 2) (.var "bits")) (.var "cstInv"))
                   (GExpr.pow (.lit 2) (.var "bits")),
                 .var "regBase", .var "accBase", .var "addBase"]
                (MapExpr.gen (.var "#i")))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ⚠⚠ **THE SECOND STATEMENT IS `mulFromLowConst` NOW, AND `low` IS BOUND TO `cm`.**  Before
`00143407` it was `mulInPlaceConst` and this pin read six arguments; the pin is what forced the
whole of §19 to be re-measured rather than replayed. -/
theorem cosetPrepFromZero_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "cosetPrepFromZero" = some d
      ∧ d.params = ["bits", "cm", "N", "Ninv", "kOff", "regBase", "accBase", "addBase"]
      ∧ d.body =
          Circ.seq
            (Circ.call "hadamards" [.var "regBase", .var "cm"] (MapExpr.gen (.var "#i")))
            (Circ.seq
              (Circ.call "mulFromLowConst"
                [.var "bits", .var "cm", .var "N", .var "Ninv", .var "regBase", .var "accBase",
                 .var "addBase"] (MapExpr.gen (.var "#i")))
              (Circ.call "addConstInto"
                [.var "bits", .var "kOff", .var "regBase", .var "addBase"]
                (MapExpr.gen (.var "#i")))) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §19b THE COST WITNESSES

⚠ `mulAccConstCost` IS SPELLED AS THE `Σ` `cost_call_forRange_sum` RETURNS, field by field, so
§19c's loop step is a rewrite and not an arithmetic identity.  The closed forms it satisfies are
proved separately (`mulAcc_t`/`mulAcc_toff`), because the `toffoli` line is `b · 2b` and the
`clifford` line genuinely is NOT closed-form — it is a popcount sum over a moving constant. -/

def ctrlAddConstCost (b cst : Nat) : Cost :=
  { t := 14 * b, toff := 2 * b, cliff := 2 * popCount cst b + 4 * b }

def mulAccCell (b cst i : Nat) : Cost := ctrlAddConstCost b ((cst * 2 ^ i) % 2 ^ b)

def mulAccConstCost (b cst : Nat) : Cost :=
  { t     := ∑ i ∈ Finset.range b, (mulAccCell b cst i).t
  , toff  := ∑ i ∈ Finset.range b, (mulAccCell b cst i).toff
  , cliff := ∑ i ∈ Finset.range b, (mulAccCell b cst i).cliff
  , rot   := ∑ i ∈ Finset.range b, (mulAccCell b cst i).rot
  , meas  := ∑ i ∈ Finset.range b, (mulAccCell b cst i).meas }

theorem mulAcc_t (b cst : Nat) : (mulAccConstCost b cst).t = 7 * (b * (2 * b)) := by
  simp only [mulAccConstCost, mulAccCell, ctrlAddConstCost, Finset.sum_const, Finset.card_range,
    smul_eq_mul]
  ring

theorem mulAcc_toff (b cst : Nat) : (mulAccConstCost b cst).toff = b * (2 * b) := by
  simp only [mulAccConstCost, mulAccCell, ctrlAddConstCost, Finset.sum_const, Finset.card_range,
    smul_eq_mul]

theorem mulAcc_rot (b cst : Nat) : (mulAccConstCost b cst).rot = 0 := by
  simp [mulAccConstCost, mulAccCell, ctrlAddConstCost]

theorem mulAcc_meas (b cst : Nat) : (mulAccConstCost b cst).meas = 0 := by
  simp [mulAccConstCost, mulAccCell, ctrlAddConstCost]

theorem mulAcc_cliff (b cst : Nat) :
    (mulAccConstCost b cst).cliff
      = ∑ i ∈ Finset.range b, (2 * popCount ((cst * 2 ^ i) % 2 ^ b) b + 4 * b) := rfl

/-- ⚠ `3·b`, not `3·bits` in the abstract: `accYSwapG` is THREE `cxCascade`s of `bits` `CX`s. -/
def accSwapCost (b : Nat) : Cost := { cliff := 3 * b }

/-- ⚠ SPELLED IN `mulAccConstCost`, NOT IN `b`.  Every comparison below then has
    `(mulAccConstCost …).t` as an ATOM and stays LINEAR; expanded it would be `b·2b` and `omega`
    refuses nonlinear ℕ goals. -/
def mulInPlaceCost (b cst cstInv : Nat) : Cost :=
  { t     := (mulAccConstCost b cst).t + (mulAccConstCost b ((2 ^ b - cstInv) % 2 ^ b)).t
  , toff  := (mulAccConstCost b cst).toff + (mulAccConstCost b ((2 ^ b - cstInv) % 2 ^ b)).toff
  , cliff := ((mulAccConstCost b cst).cliff + 3 * b)
             + (mulAccConstCost b ((2 ^ b - cstInv) % 2 ^ b)).cliff }

theorem mulInPlace_t (b cst cstInv : Nat) :
    (mulInPlaceCost b cst cstInv).t = 7 * (2 * (b * (2 * b))) := by
  simp only [mulInPlaceCost, mulAcc_t]; ring

theorem mulInPlace_toff (b cst cstInv : Nat) :
    (mulInPlaceCost b cst cstInv).toff = 2 * (b * (2 * b)) := by
  simp only [mulInPlaceCost, mulAcc_toff]; ring

/-! #### §19b′ THE `low`-WIDE COST WITNESSES

⚠ Note the `b` in `popCount _ b` does NOT narrow — only the RANGE does.  That is exactly what
`cliffMulAccConstLow`'s `Σ i < low` says, and getting the pair the wrong way round is precisely the
transcription error the circuit and spec halves would never catch separately. -/

/-- The `low`-wide twin of `mulAccConstCost`: the SAME cell (`mulAccCell`), a SHORTER range. -/
def mulAccConstLowCost (b cst low : Nat) : Cost :=
  { t     := ∑ i ∈ Finset.range low, (mulAccCell b cst i).t
  , toff  := ∑ i ∈ Finset.range low, (mulAccCell b cst i).toff
  , cliff := ∑ i ∈ Finset.range low, (mulAccCell b cst i).cliff
  , rot   := ∑ i ∈ Finset.range low, (mulAccCell b cst i).rot
  , meas  := ∑ i ∈ Finset.range low, (mulAccCell b cst i).meas }

theorem mulAccLow_t (b cst low : Nat) :
    (mulAccConstLowCost b cst low).t = 7 * (low * (2 * b)) := by
  simp only [mulAccConstLowCost, mulAccCell, ctrlAddConstCost, Finset.sum_const,
    Finset.card_range, smul_eq_mul]
  ring

theorem mulAccLow_toff (b cst low : Nat) :
    (mulAccConstLowCost b cst low).toff = low * (2 * b) := by
  simp only [mulAccConstLowCost, mulAccCell, ctrlAddConstCost, Finset.sum_const,
    Finset.card_range, smul_eq_mul]

theorem mulAccLow_rot (b cst low : Nat) : (mulAccConstLowCost b cst low).rot = 0 := by
  simp [mulAccConstLowCost, mulAccCell, ctrlAddConstCost]

theorem mulAccLow_meas (b cst low : Nat) : (mulAccConstLowCost b cst low).meas = 0 := by
  simp [mulAccConstLowCost, mulAccCell, ctrlAddConstCost]

theorem mulAccLow_cliff (b cst low : Nat) :
    (mulAccConstLowCost b cst low).cliff
      = ∑ i ∈ Finset.range low, (2 * popCount ((cst * 2 ^ i) % 2 ^ b) b + 4 * b) := rfl

/-- ⚠ THE SECOND SUMMAND IS `mulAccConstCost`, AT THE FULL WIDTH `b`.  After `accYSwapG` the source
    register holds `cst·x mod 2^b`, which is full width; only the FIRST loop may narrow. -/
def mulFromLowCost (b low cst cstInv : Nat) : Cost :=
  { t     := (mulAccConstLowCost b cst low).t + (mulAccConstCost b ((2 ^ b - cstInv) % 2 ^ b)).t
  , toff  := (mulAccConstLowCost b cst low).toff
             + (mulAccConstCost b ((2 ^ b - cstInv) % 2 ^ b)).toff
  , cliff := ((mulAccConstLowCost b cst low).cliff + 3 * b)
             + (mulAccConstCost b ((2 ^ b - cstInv) % 2 ^ b)).cliff }

theorem mulFromLow_t (b low cst cstInv : Nat) :
    (mulFromLowCost b low cst cstInv).t = 7 * (low * (2 * b) + b * (2 * b)) := by
  simp only [mulFromLowCost, mulAccLow_t, mulAcc_t]; ring

theorem mulFromLow_toff (b low cst cstInv : Nat) :
    (mulFromLowCost b low cst cstInv).toff = low * (2 * b) + b * (2 * b) := by
  simp only [mulFromLowCost, mulAccLow_toff, mulAcc_toff]

/-- ⚠⚠ **AND `low` IS REALLY BOUND.**  At `low = bits` the narrow family recovers the full one
    EXACTLY — which is the sense in which `mulFromLowConst`'s `∀ x < 2^low` is a RE-DERIVATION of
    `mulInPlaceConst`'s statement and not a `requires` weakened to dodge a disagreement. -/
theorem mulFromLow_at_full_width_is_mulInPlace (b cst cstInv : Nat) :
    mulFromLowCost b b cst cstInv = mulInPlaceCost b cst cstInv := by
  first
    | rfl
    | simp [mulFromLowCost, mulInPlaceCost, mulAccConstLowCost, mulAccConstCost]

/-- ⚠ `cosetPrepFromZero` now runs `mulFromLowConst` at `low = cm`, so `cm` enters the Toffoli
    column as well as the Clifford one.  Before `00143407` it read `2·(b·2b) + 2b`. -/
def cosetPrepCost (b cm nn ninv k : Nat) : Cost :=
  { t     := (mulFromLowCost b cm nn ninv).t + (ctrlAddConstCost b k).t
  , toff  := (mulFromLowCost b cm nn ninv).toff + (ctrlAddConstCost b k).toff
  , cliff := (cm + (mulFromLowCost b cm nn ninv).cliff) + (ctrlAddConstCost b k).cliff }

theorem cosetPrep_t (b cm nn ninv k : Nat) :
    (cosetPrepCost b cm nn ninv k).t = 7 * ((cm * (2 * b) + b * (2 * b)) + 2 * b) := by
  simp only [cosetPrepCost, mulFromLow_t, ctrlAddConstCost]; ring

theorem cosetPrep_toff (b cm nn ninv k : Nat) :
    (cosetPrepCost b cm nn ninv k).toff = (cm * (2 * b) + b * (2 * b)) + 2 * b := by
  simp only [cosetPrepCost, mulFromLow_toff, ctrlAddConstCost]

/-! ### §19c THE PRICING LEMMAS -/

theorem ctrlAddConst_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE cstE ctrlE accE addE : GExpr) (m : MapExpr) (hm : m.isId = true) (bv cv : Nat)
    (hbE : bitsE.eval eenv aenv = bv) (hcE : cstE.eval eenv aenv = cv) :
    (elabAt cxGadgets aenv (f + 12) eenv
        (Circ.call "ctrlAddConst" [bitsE, cstE, ctrlE, accE, addE] m)).costN? 0 lenv aenv
      = some (ctrlAddConstCost bv cv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := ctrlAddConst_defines
  have hsub : d.body.substE (d.params.zip
      ([bitsE, cstE, ctrlE, accE, addE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "cPrepMasked"
            [.lit (ctrlE.eval eenv aenv), .lit (addE.eval eenv aenv),
             .lit (cstE.eval eenv aenv), .lit (bitsE.eval eenv aenv)]
            (MapExpr.gen (.var "#i")))
          (Circ.seq
            (Circ.call "relocAdder"
              [.lit (bitsE.eval eenv aenv), .lit (accE.eval eenv aenv),
               .lit (addE.eval eenv aenv)] (MapExpr.gen (.var "#i")))
            (Circ.call "cPrepMasked"
              [.lit (ctrlE.eval eenv aenv), .lit (addE.eval eenv aenv),
               .lit (cstE.eval eenv aenv), .lit (bitsE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 11 + 1) eenv
    (Circ.call "ctrlAddConst" [bitsE, cstE, ctrlE, accE, addE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 11) eenv hfind
        [bitsE, cstE, ctrlE, accE, addE] hm, hsub,
      show f + 11 = f + 10 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 10 = f + 9 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cPrepMasked_elab_cost (aenv := aenv) eenv lenv (f + 6) _ _ _ _
      (MapExpr.gen (.var "#i")) rfl cv bv (by simpa using hcE) (by simpa using hbE))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (relocAdder_elab_cost (aenv := aenv) eenv lenv f _ _ _
        (MapExpr.gen (.var "#i")) rfl bv (by simpa using hbE))
      (cPrepMasked_elab_cost (aenv := aenv) eenv lenv (f + 5) _ _ _ _
        (MapExpr.gen (.var "#i")) rfl cv bv (by simpa using hcE) (by simpa using hbE)))) ?_
  simp only [Option.some_inj, ctrlAddConstCost, cPrepMaskedCost, relocAdderCost,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

theorem addConstInto_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE cstE accE addE : GExpr) (m : MapExpr) (hm : m.isId = true) (bv cv : Nat)
    (hbE : bitsE.eval eenv aenv = bv) (hcE : cstE.eval eenv aenv = cv) :
    (elabAt cxGadgets aenv (f + 12) eenv
        (Circ.call "addConstInto" [bitsE, cstE, accE, addE] m)).costN? 0 lenv aenv
      = some (ctrlAddConstCost bv cv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := addConstInto_defines
  have hsub : d.body.substE (d.params.zip
      ([bitsE, cstE, accE, addE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "cPrepConst"
            [.lit (addE.eval eenv aenv), .lit (cstE.eval eenv aenv),
             .lit (bitsE.eval eenv aenv)] (MapExpr.gen (.var "#i")))
          (Circ.seq
            (Circ.call "relocAdder"
              [.lit (bitsE.eval eenv aenv), .lit (accE.eval eenv aenv),
               .lit (addE.eval eenv aenv)] (MapExpr.gen (.var "#i")))
            (Circ.call "cPrepConst"
              [.lit (addE.eval eenv aenv), .lit (cstE.eval eenv aenv),
               .lit (bitsE.eval eenv aenv)] (MapExpr.gen (.var "#i")))) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 11 + 1) eenv
    (Circ.call "addConstInto" [bitsE, cstE, accE, addE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 11) eenv hfind
        [bitsE, cstE, accE, addE] hm, hsub,
      show f + 11 = f + 10 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 10 = f + 9 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cPrepConst_elab_cost (aenv := aenv) eenv lenv (f + 6) _ _ _
      (MapExpr.gen (.var "#i")) rfl cv bv (by simpa using hcE) (by simpa using hbE))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (relocAdder_elab_cost (aenv := aenv) eenv lenv f _ _ _
        (MapExpr.gen (.var "#i")) rfl bv (by simpa using hbE))
      (cPrepConst_elab_cost (aenv := aenv) eenv lenv (f + 5) _ _ _
        (MapExpr.gen (.var "#i")) rfl cv bv (by simpa using hcE) (by simpa using hbE)))) ?_
  simp only [Option.some_inj, ctrlAddConstCost, cPrepConstCost, relocAdderCost,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

/-- ★★★★★★ **THE MOVING CONSTANT.**  Trip `i` runs `ctrlAddConst` at `(cst·2^i) mod 2^bits`, so the
    cell's Clifford count CHANGES with the index and `cost_call_forRange_const` does not apply.
    `cost_call_forRange_sum` does, and the summand is `mulAccCell` — the SAME function §19d shows
    the `resource` line's `Σ` evaluates to. -/
theorem mulAccConst_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE cstE srcE accE addE : GExpr) (m : MapExpr) (hm : m.isId = true) (bv cv : Nat)
    (hbE : bitsE.eval eenv aenv = bv) (hcE : cstE.eval eenv aenv = cv) :
    (elabAt cxGadgets aenv (f + 14) eenv
        (Circ.call "mulAccConst" [bitsE, cstE, srcE, accE, addE] m)).costN? 0 lenv aenv
      = some (mulAccConstCost bv cv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := mulAccConst_defines
  have hsub : d.body.substE (d.params.zip
      ([bitsE, cstE, srcE, accE, addE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "i" (.lit 0) (.lit (bitsE.eval eenv aenv))
          (Circ.call "ctrlAddConst"
            [.lit (bitsE.eval eenv aenv),
             GExpr.mod (GExpr.mul (.lit (cstE.eval eenv aenv))
                 (GExpr.pow (.lit 2) (.var "i")))
               (GExpr.pow (.lit 2) (.lit (bitsE.eval eenv aenv))),
             GExpr.add (.lit (srcE.eval eenv aenv)) (.var "i"),
             .lit (accE.eval eenv aenv), .lit (addE.eval eenv aenv)]
            (MapExpr.gen (.var "#i"))) := by
    rw [hparams, hbody]; rfl
  have hcell : ∀ k : Nat,
      (elabAt cxGadgets aenv (f + 12) (("i", (GExpr.lit 0).eval eenv aenv + k) :: eenv)
        (Circ.call "ctrlAddConst"
          [.lit (bitsE.eval eenv aenv),
           GExpr.mod (GExpr.mul (.lit (cstE.eval eenv aenv)) (GExpr.pow (.lit 2) (.var "i")))
             (GExpr.pow (.lit 2) (.lit (bitsE.eval eenv aenv))),
           GExpr.add (.lit (srcE.eval eenv aenv)) (.var "i"),
           .lit (accE.eval eenv aenv), .lit (addE.eval eenv aenv)]
          (MapExpr.gen (.var "#i")))).costN? 0 lenv aenv
        = some (mulAccCell bv cv k) := by
    intro k
    exact ctrlAddConst_elab_cost (aenv := aenv) _ lenv f _ _ _ _ _
      (MapExpr.gen (.var "#i")) rfl bv ((cv * 2 ^ k) % 2 ^ bv)
      (by simpa using hbE) (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hbE, hcE])
  have hloop := FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_sum
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 12) hfind
    [bitsE, cstE, srcE, accE, addE] hm rfl hsub (mulAccCell bv cv) hcell
  rw [show ((GExpr.lit (bitsE.eval eenv aenv)).eval eenv aenv
              - (GExpr.lit 0).eval eenv aenv) = bv from by simpa using hbE] at hloop
  show (elabAt cxGadgets aenv (f + 12 + 2) eenv
    (Circ.call "mulAccConst" [bitsE, cstE, srcE, accE, addE] m)).costN? 0 lenv aenv = _
  rw [hloop]
  rfl

theorem cxCascade_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE cSE cBE tSE tBE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv : Nat)
    (hnE : nE.eval eenv aenv = nv) :
    (elabAt cxGadgets aenv (f + 3) eenv
        (Circ.call "cxCascade" [nE, cSE, cBE, tSE, tBE] m)).costN? 0 lenv aenv
      = some { cliff := nv } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := cxCascade_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, cSE, cBE, tSE, tBE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "i" (.lit 0) (.lit (nE.eval eenv aenv))
          (Circ.CX (GExpr.add (.lit (cBE.eval eenv aenv))
                      (GExpr.mul (.lit (cSE.eval eenv aenv)) (.var "i")))
                   (GExpr.add (.lit (tBE.eval eenv aenv))
                      (GExpr.mul (.lit (tSE.eval eenv aenv)) (.var "i")))) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 1 + 2) eenv
    (Circ.call "cxCascade" [nE, cSE, cBE, tSE, tBE] m)).costN? 0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_const
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 1) hfind
    [nE, cSE, cBE, tSE, tBE] hm rfl hsub { cliff := 1 } nv (by simpa using hnE)
    (fun k => by rw [FormalRV.QParam.elab_CX]; rfl)) ?_
  simp only [Option.some_inj, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

theorem accYSwapG_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE aBE aSE yBE ySE : GExpr) (m : MapExpr) (hm : m.isId = true) (bv : Nat)
    (hbE : bitsE.eval eenv aenv = bv) :
    (elabAt cxGadgets aenv (f + 6) eenv
        (Circ.call "accYSwapG" [bitsE, aBE, aSE, yBE, ySE] m)).costN? 0 lenv aenv
      = some (accSwapCost bv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := accYSwapG_defines
  have hsub : d.body.substE (d.params.zip
      ([bitsE, aBE, aSE, yBE, ySE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "cxCascade"
            [.lit (bitsE.eval eenv aenv), .lit (aSE.eval eenv aenv),
             .lit (aBE.eval eenv aenv), .lit (ySE.eval eenv aenv), .lit (yBE.eval eenv aenv)]
            (MapExpr.gen (.var "#i")))
          (Circ.seq
            (Circ.call "cxCascade"
              [.lit (bitsE.eval eenv aenv), .lit (ySE.eval eenv aenv),
               .lit (yBE.eval eenv aenv), .lit (aSE.eval eenv aenv), .lit (aBE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))
            (Circ.call "cxCascade"
              [.lit (bitsE.eval eenv aenv), .lit (aSE.eval eenv aenv),
               .lit (aBE.eval eenv aenv), .lit (ySE.eval eenv aenv), .lit (yBE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 5 + 1) eenv
    (Circ.call "accYSwapG" [bitsE, aBE, aSE, yBE, ySE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 5) eenv hfind
        [bitsE, aBE, aSE, yBE, ySE] hm, hsub,
      show f + 5 = f + 4 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 4 = f + 3 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cxCascade_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _
      (MapExpr.gen (.var "#i")) rfl bv (by simpa using hbE))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (cxCascade_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl bv (by simpa using hbE))
      (cxCascade_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl bv (by simpa using hbE)))) ?_
  simp only [Option.some_inj, accSwapCost, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

set_option maxHeartbeats 1000000 in
theorem mulInPlaceConst_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE cstE cstInvE regE accE addE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (bv cv civ : Nat)
    (hbE : bitsE.eval eenv aenv = bv) (hcE : cstE.eval eenv aenv = cv)
    (hiE : cstInvE.eval eenv aenv = civ) :
    (elabAt cxGadgets aenv (f + 17) eenv
        (Circ.call "mulInPlaceConst" [bitsE, cstE, cstInvE, regE, accE, addE] m)).costN?
          0 lenv aenv
      = some (mulInPlaceCost bv cv civ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := mulInPlaceConst_defines
  have hsub : d.body.substE (d.params.zip
      ([bitsE, cstE, cstInvE, regE, accE, addE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "mulAccConst"
            [.lit (bitsE.eval eenv aenv), .lit (cstE.eval eenv aenv),
             .lit (regE.eval eenv aenv), .lit (accE.eval eenv aenv), .lit (addE.eval eenv aenv)]
            (MapExpr.gen (.var "#i")))
          (Circ.seq
            (Circ.call "accYSwapG"
              [.lit (bitsE.eval eenv aenv), .lit (regE.eval eenv aenv), .lit 1,
               .lit (accE.eval eenv aenv), .lit 1] (MapExpr.gen (.var "#i")))
            (Circ.call "mulAccConst"
              [.lit (bitsE.eval eenv aenv),
               GExpr.mod (GExpr.sub (GExpr.pow (.lit 2) (.lit (bitsE.eval eenv aenv)))
                   (.lit (cstInvE.eval eenv aenv)))
                 (GExpr.pow (.lit 2) (.lit (bitsE.eval eenv aenv))),
               .lit (regE.eval eenv aenv), .lit (accE.eval eenv aenv),
               .lit (addE.eval eenv aenv)] (MapExpr.gen (.var "#i")))) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 16 + 1) eenv
    (Circ.call "mulInPlaceConst" [bitsE, cstE, cstInvE, regE, accE, addE] m)).costN?
      0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 16) eenv hfind
        [bitsE, cstE, cstInvE, regE, accE, addE] hm, hsub,
      show f + 16 = f + 15 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 15 = f + 14 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (mulAccConst_elab_cost (aenv := aenv) eenv lenv (f + 1) _ _ _ _ _
      (MapExpr.gen (.var "#i")) rfl bv cv (by simpa using hbE) (by simpa using hcE))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (accYSwapG_elab_cost (aenv := aenv) eenv lenv (f + 8) _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl bv (by simpa using hbE))
      (mulAccConst_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl bv ((2 ^ bv - civ) % 2 ^ bv)
        (by simpa using hbE) (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hbE, hiE])))) ?_
  simp only [Option.some_inj, mulInPlaceCost, accSwapCost, mulAcc_rot, mulAcc_meas,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

/-! #### §19c′ THE `low`-WIDE PRICING LEMMAS — **NO NEW RULE**

The bound expression is `low` rather than `bits`; the CELL is the same `ctrlAddConst` at the same
moving constant, which is why the two families share `mulAccCell`.  The fuel is `f + 14` / `f + 17`,
identical to the full-width pair, because the descent has the same depth. -/

theorem mulAccConstLow_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE lowE cstE srcE accE addE : GExpr) (m : MapExpr) (hm : m.isId = true) (bv lv cv : Nat)
    (hbE : bitsE.eval eenv aenv = bv) (hlE : lowE.eval eenv aenv = lv)
    (hcE : cstE.eval eenv aenv = cv) :
    (elabAt cxGadgets aenv (f + 14) eenv
        (Circ.call "mulAccConstLow" [bitsE, lowE, cstE, srcE, accE, addE] m)).costN? 0 lenv aenv
      = some (mulAccConstLowCost bv cv lv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := mulAccConstLow_defines
  have hsub : d.body.substE (d.params.zip
      ([bitsE, lowE, cstE, srcE, accE, addE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "i" (.lit 0) (.lit (lowE.eval eenv aenv))
          (Circ.call "ctrlAddConst"
            [.lit (bitsE.eval eenv aenv),
             GExpr.mod (GExpr.mul (.lit (cstE.eval eenv aenv))
                 (GExpr.pow (.lit 2) (.var "i")))
               (GExpr.pow (.lit 2) (.lit (bitsE.eval eenv aenv))),
             GExpr.add (.lit (srcE.eval eenv aenv)) (.var "i"),
             .lit (accE.eval eenv aenv), .lit (addE.eval eenv aenv)]
            (MapExpr.gen (.var "#i"))) := by
    rw [hparams, hbody]; rfl
  have hcell : ∀ k : Nat,
      (elabAt cxGadgets aenv (f + 12) (("i", (GExpr.lit 0).eval eenv aenv + k) :: eenv)
        (Circ.call "ctrlAddConst"
          [.lit (bitsE.eval eenv aenv),
           GExpr.mod (GExpr.mul (.lit (cstE.eval eenv aenv)) (GExpr.pow (.lit 2) (.var "i")))
             (GExpr.pow (.lit 2) (.lit (bitsE.eval eenv aenv))),
           GExpr.add (.lit (srcE.eval eenv aenv)) (.var "i"),
           .lit (accE.eval eenv aenv), .lit (addE.eval eenv aenv)]
          (MapExpr.gen (.var "#i")))).costN? 0 lenv aenv
        = some (mulAccCell bv cv k) := by
    intro k
    exact ctrlAddConst_elab_cost (aenv := aenv) _ lenv f _ _ _ _ _
      (MapExpr.gen (.var "#i")) rfl bv ((cv * 2 ^ k) % 2 ^ bv)
      (by simpa using hbE) (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hbE, hcE])
  have hloop := FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_sum
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 12) hfind
    [bitsE, lowE, cstE, srcE, accE, addE] hm rfl hsub (mulAccCell bv cv) hcell
  rw [show ((GExpr.lit (lowE.eval eenv aenv)).eval eenv aenv
              - (GExpr.lit 0).eval eenv aenv) = lv from by simpa using hlE] at hloop
  show (elabAt cxGadgets aenv (f + 12 + 2) eenv
    (Circ.call "mulAccConstLow" [bitsE, lowE, cstE, srcE, accE, addE] m)).costN? 0 lenv aenv = _
  rw [hloop]
  rfl

set_option maxHeartbeats 1000000 in
theorem mulFromLowConst_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE lowE cstE cstInvE regE accE addE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (bv lv cv civ : Nat)
    (hbE : bitsE.eval eenv aenv = bv) (hlE : lowE.eval eenv aenv = lv)
    (hcE : cstE.eval eenv aenv = cv) (hiE : cstInvE.eval eenv aenv = civ) :
    (elabAt cxGadgets aenv (f + 17) eenv
        (Circ.call "mulFromLowConst" [bitsE, lowE, cstE, cstInvE, regE, accE, addE] m)).costN?
          0 lenv aenv
      = some (mulFromLowCost bv lv cv civ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := mulFromLowConst_defines
  have hsub : d.body.substE (d.params.zip
      ([bitsE, lowE, cstE, cstInvE, regE, accE, addE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "mulAccConstLow"
            [.lit (bitsE.eval eenv aenv), .lit (lowE.eval eenv aenv),
             .lit (cstE.eval eenv aenv), .lit (regE.eval eenv aenv),
             .lit (accE.eval eenv aenv), .lit (addE.eval eenv aenv)]
            (MapExpr.gen (.var "#i")))
          (Circ.seq
            (Circ.call "accYSwapG"
              [.lit (bitsE.eval eenv aenv), .lit (regE.eval eenv aenv), .lit 1,
               .lit (accE.eval eenv aenv), .lit 1] (MapExpr.gen (.var "#i")))
            (Circ.call "mulAccConst"
              [.lit (bitsE.eval eenv aenv),
               GExpr.mod (GExpr.sub (GExpr.pow (.lit 2) (.lit (bitsE.eval eenv aenv)))
                   (.lit (cstInvE.eval eenv aenv)))
                 (GExpr.pow (.lit 2) (.lit (bitsE.eval eenv aenv))),
               .lit (regE.eval eenv aenv), .lit (accE.eval eenv aenv),
               .lit (addE.eval eenv aenv)] (MapExpr.gen (.var "#i")))) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 16 + 1) eenv
    (Circ.call "mulFromLowConst" [bitsE, lowE, cstE, cstInvE, regE, accE, addE] m)).costN?
      0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 16) eenv hfind
        [bitsE, lowE, cstE, cstInvE, regE, accE, addE] hm, hsub,
      show f + 16 = f + 15 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 15 = f + 14 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (mulAccConstLow_elab_cost (aenv := aenv) eenv lenv (f + 1) _ _ _ _ _ _
      (MapExpr.gen (.var "#i")) rfl bv lv cv
      (by simpa using hbE) (by simpa using hlE) (by simpa using hcE))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (accYSwapG_elab_cost (aenv := aenv) eenv lenv (f + 8) _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl bv (by simpa using hbE))
      (mulAccConst_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl bv ((2 ^ bv - civ) % 2 ^ bv)
        (by simpa using hbE) (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hbE, hiE])))) ?_
  simp only [Option.some_inj, mulFromLowCost, accSwapCost, mulAccLow_rot, mulAccLow_meas,
    mulAcc_rot, mulAcc_meas, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

set_option maxHeartbeats 1000000 in
theorem cosetPrepFromZero_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE cmE nnE ninvE kE regE accE addE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (bv cmv nv niv kv : Nat)
    (hbE : bitsE.eval eenv aenv = bv) (hcmE : cmE.eval eenv aenv = cmv)
    (hnE : nnE.eval eenv aenv = nv) (hiE : ninvE.eval eenv aenv = niv)
    (hkE : kE.eval eenv aenv = kv) :
    (elabAt cxGadgets aenv (f + 20) eenv
        (Circ.call "cosetPrepFromZero" [bitsE, cmE, nnE, ninvE, kE, regE, accE, addE] m)).costN?
          0 lenv aenv
      = some (cosetPrepCost bv cmv nv niv kv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := cosetPrepFromZero_defines
  have hsub : d.body.substE (d.params.zip
      ([bitsE, cmE, nnE, ninvE, kE, regE, accE, addE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "hadamards"
            [.lit (regE.eval eenv aenv), .lit (cmE.eval eenv aenv)]
            (MapExpr.gen (.var "#i")))
          (Circ.seq
            (Circ.call "mulFromLowConst"
              [.lit (bitsE.eval eenv aenv), .lit (cmE.eval eenv aenv),
               .lit (nnE.eval eenv aenv),
               .lit (ninvE.eval eenv aenv), .lit (regE.eval eenv aenv),
               .lit (accE.eval eenv aenv), .lit (addE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))
            (Circ.call "addConstInto"
              [.lit (bitsE.eval eenv aenv), .lit (kE.eval eenv aenv),
               .lit (regE.eval eenv aenv), .lit (addE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 19 + 1) eenv
    (Circ.call "cosetPrepFromZero" [bitsE, cmE, nnE, ninvE, kE, regE, accE, addE] m)).costN?
      0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 19) eenv hfind
        [bitsE, cmE, nnE, ninvE, kE, regE, accE, addE] hm, hsub,
      show f + 19 = f + 18 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 18 = f + 17 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (hadamards_elab_cost (aenv := aenv) eenv lenv (f + 15) _ _
      (MapExpr.gen (.var "#i")) rfl cmv (by simpa using hcmE))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (mulFromLowConst_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl bv cmv nv niv
        (by simpa using hbE) (by simpa using hcmE) (by simpa using hnE) (by simpa using hiE))
      (addConstInto_elab_cost (aenv := aenv) eenv lenv (f + 5) _ _ _ _
        (MapExpr.gen (.var "#i")) rfl bv kv (by simpa using hbE) (by simpa using hkE)))) ?_
  simp only [Option.some_inj, cosetPrepCost, hadamardsCost, mulFromLowCost, ctrlAddConstCost,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

/-! ### §19d THE `define` VALUES — AND THE `Σ` MATCHED SUMMAND BY SUMMAND -/

theorem toffMulAccConst_lookup :
    cxDefs.find? (fun p => p.1 == "toffMulAccConst")
      = some ("toffMulAccConst", ⟨["b"], [],
          SExpr.mul (.var "b") (.app "toffRelocAdder" [.var "b"])⟩) := rfl

theorem toffMulInPlace_lookup :
    cxDefs.find? (fun p => p.1 == "toffMulInPlace")
      = some ("toffMulInPlace", ⟨["b"], [],
          SExpr.mul (.lit 2) (.app "toffMulAccConst" [.var "b"])⟩) := rfl

/-- ★ THE `low`-WIDE `define`s.  ⚠ `toffMulAccConstLow` multiplies `toffRelocAdder(b)` by `low`, NOT
by `b`: the loop narrows, the ADDER does not. -/
theorem toffMulAccConstLow_lookup :
    cxDefs.find? (fun p => p.1 == "toffMulAccConstLow")
      = some ("toffMulAccConstLow", ⟨["b", "low"], [],
          SExpr.mul (.var "low") (.app "toffRelocAdder" [.var "b"])⟩) := rfl

/-- ⚠⚠ THE SECOND SUMMAND IS `toffMulAccConst(b)` — full width.  A `define` that narrowed both
would be a different line, and this `rfl` is where the artifact says which one it is. -/
theorem toffMulFromLow_lookup :
    cxDefs.find? (fun p => p.1 == "toffMulFromLow")
      = some ("toffMulFromLow", ⟨["b", "low"], [],
          SExpr.add (.app "toffMulAccConstLow" [.var "b", .var "low"])
                    (.app "toffMulAccConst" [.var "b"])⟩) := rfl

/-- ⚠⚠ **TWO PARAMETERS NOW.**  `00143407` turned `toffCosetPrep(b) = 4b² + 2b` into
`toffCosetPrep(b, cmm) = 2·b·(cmm + b + 1)`; this pin is the one that failed and forced §19 to be
re-measured.  Measured on the CIRCUIT at `(bits, cm) = (3,2)/(4,2)/(5,2)/(6,3)`:
`42→36`, `72→56`, `110→80`, `156→120`. -/
theorem toffCosetPrep_lookup :
    cxDefs.find? (fun p => p.1 == "toffCosetPrep")
      = some ("toffCosetPrep", ⟨["b", "cmm"], [],
          SExpr.add (.app "toffMulFromLow" [.var "b", .var "cmm"])
                    (.app "toffRelocAdder" [.var "b"])⟩) := rfl

theorem cliffCtrlAddConst_lookup :
    cxDefs.find? (fun p => p.1 == "cliffCtrlAddConst")
      = some ("cliffCtrlAddConst", ⟨["b", "cst"], [],
          SExpr.add (.mul (.lit 2) (.app "popCount" [.var "cst", .var "b"]))
                    (.app "cliffRelocAdder" [.var "b"])⟩) := rfl

theorem cliffAddConstInto_lookup :
    cxDefs.find? (fun p => p.1 == "cliffAddConstInto")
      = some ("cliffAddConstInto", ⟨["b", "cst"], [],
          SExpr.add (.mul (.lit 2) (.app "popCount" [.var "cst", .var "b"]))
                    (.app "cliffRelocAdder" [.var "b"])⟩) := rfl

theorem cliffMulAccConst_lookup :
    cxDefs.find? (fun p => p.1 == "cliffMulAccConst")
      = some ("cliffMulAccConst", ⟨["b", "cst"], [],
          SExpr.sum "i" (.var "b")
            (.app "cliffCtrlAddConst"
              [.var "b",
               SExpr.mod (.mul (.var "cst") (.pow (.lit 2) (.var "i")))
                 (.pow (.lit 2) (.var "b"))])⟩) := rfl

theorem cliffMulInPlace_lookup :
    cxDefs.find? (fun p => p.1 == "cliffMulInPlace")
      = some ("cliffMulInPlace", ⟨["b", "cst", "cstInv"], [],
          SExpr.add
            (SExpr.add (.app "cliffMulAccConst" [.var "b", .var "cst"])
                       (.mul (.lit 3) (.var "b")))
            (.app "cliffMulAccConst"
              [.var "b",
               SExpr.mod (.sub (.pow (.lit 2) (.var "b")) (.var "cstInv"))
                 (.pow (.lit 2) (.var "b"))])⟩) := rfl

/-- ⚠ The `Σ`'s bound is `low` and the popcount's WIDTH is still `b`. -/
theorem cliffMulAccConstLow_lookup :
    cxDefs.find? (fun p => p.1 == "cliffMulAccConstLow")
      = some ("cliffMulAccConstLow", ⟨["b", "cst", "low"], [],
          SExpr.sum "i" (.var "low")
            (.app "cliffCtrlAddConst"
              [.var "b",
               SExpr.mod (.mul (.var "cst") (.pow (.lit 2) (.var "i")))
                 (.pow (.lit 2) (.var "b"))])⟩) := rfl

/-- ⚠⚠ …and the Clifford arm narrows on the SAME loop and only that one: the `3*b` swap cascade and
the second `cliffMulAccConst(b, …)` are unchanged. -/
theorem cliffMulFromLow_lookup :
    cxDefs.find? (fun p => p.1 == "cliffMulFromLow")
      = some ("cliffMulFromLow", ⟨["b", "cst", "cstInv", "low"], [],
          SExpr.add
            (SExpr.add (.app "cliffMulAccConstLow" [.var "b", .var "cst", .var "low"])
                       (.mul (.lit 3) (.var "b")))
            (.app "cliffMulAccConst"
              [.var "b",
               SExpr.mod (.sub (.pow (.lit 2) (.var "b")) (.var "cstInv"))
                 (.pow (.lit 2) (.var "b"))])⟩) := rfl

/-- ⚠⚠ THE MIDDLE TERM IS `cliffMulFromLow`, AND ITS `low` ARGUMENT IS `cmm`. -/
theorem cliffCosetPrep_lookup :
    cxDefs.find? (fun p => p.1 == "cliffCosetPrep")
      = some ("cliffCosetPrep", ⟨["b", "cmm", "nn", "ninv", "k"], [],
          SExpr.add
            (SExpr.add (.var "cmm")
              (.app "cliffMulFromLow" [.var "b", .var "nn", .var "ninv", .var "cmm"]))
            (.app "cliffAddConstInto" [.var "b", .var "k"])⟩) := rfl

/-- The `.app` arm at a FIVE-parameter `define`. -/
theorem evalF_app5_unfold (nm p q r s t : String) (bd : SExpr)
    (hlk : cxDefs.find? (fun u => u.1 == nm)
      = some (nm, { params := [p, q, r, s, t], body := bd }))
    (F : Nat) (c : Ctx) (A B C D E : SExpr) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app nm [A, B, C, D, E])
      = SExpr.evalF cxDefs F
          { c with vars := (p, SExpr.evalF cxDefs F c A)
                        :: (q, SExpr.evalF cxDefs F c B)
                        :: (r, SExpr.evalF cxDefs F c C)
                        :: (s, SExpr.evalF cxDefs F c D)
                        :: (t, SExpr.evalF cxDefs F c E) :: c.vars } bd := by
  rw [evalF_app_any cxDefs F c nm nm [A, B, C, D, E] _ hlk]; rfl

/-- The `List.range`-map sum `evalF_sum_nat` hands back IS the `Finset.range` sum the cost rail
    writes.  One induction, the same shape as §13a's `list_sum_testBit_eq_popCount`. -/
theorem list_map_sum_eq_finset_sum (g : Nat → Nat) : ∀ n,
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  intro n
  induction n with
  | zero => simp
  | succ p ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp

/-- `toffRelocAdder(A)` / `cliffRelocAdder(A)` at ARBITRARY argument — §12a's versions are pinned
    to `.var "n"` in `cxCtx`, and the mul chain calls them at `bits`. -/
theorem relocLike_value_at (nm : String) (coef : Nat) (F : Nat) (c : Ctx) (A : SExpr) (nv : Nat)
    (hlk : cxDefs.find? (fun q => q.1 == nm)
      = some (nm, { params := ["n"], body := SExpr.mul (.lit coef) (.var "n") }))
    (hA : SExpr.evalF cxDefs F c A = ((nv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app nm [A]) = ((coef * nv : ℕ) : ℂ) := by
  rw [evalF_app1_unfold nm "n" _ hlk F c A, hA]
  exact evalF_mul_nat cxDefs F _ _ _ coef nv (evalF_lit_any cxDefs F _ coef)
    (by rw [evalF_var_any]; exact look_n1p c _)

theorem toffMulAccConst_value_at (F : Nat) (c : Ctx) (A : SExpr) (bv : Nat)
    (hA : SExpr.evalF cxDefs (F + 1) c A = ((bv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 2) c (SExpr.app "toffMulAccConst" [A])
      = ((bv * (2 * bv) : ℕ) : ℂ) := by
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app1_unfold "toffMulAccConst" "b" _ toffMulAccConst_lookup (F + 1) c A, hA]
  set c1 : Ctx := { c with vars := ("b", ((bv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat cxDefs (F + 1) c1 _ _ bv (2 * bv)
    (by rw [evalF_var_any]; exact l1)
    (relocLike_value_at "toffRelocAdder" 2 F c1 (.var "b") bv toffRelocAdder_lookup
      (by rw [evalF_var_any]; exact l1))

theorem toffMulInPlace_value_at (F : Nat) (c : Ctx) (A : SExpr) (bv : Nat)
    (hA : SExpr.evalF cxDefs (F + 2) c A = ((bv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 3) c (SExpr.app "toffMulInPlace" [A])
      = ((2 * (bv * (2 * bv)) : ℕ) : ℂ) := by
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app1_unfold "toffMulInPlace" "b" _ toffMulInPlace_lookup (F + 2) c A, hA]
  set c1 : Ctx := { c with vars := ("b", ((bv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat cxDefs (F + 2) c1 _ _ 2 (bv * (2 * bv))
    (evalF_lit_any cxDefs (F + 2) c1 2)
    (toffMulAccConst_value_at F c1 (.var "b") bv (by rw [evalF_var_any]; exact l1))

theorem toffMulAccConstLow_value_at (F : Nat) (c : Ctx) (A L : SExpr) (bv lv : Nat)
    (hA : SExpr.evalF cxDefs (F + 1) c A = ((bv : ℕ) : ℂ))
    (hL : SExpr.evalF cxDefs (F + 1) c L = ((lv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 2) c (SExpr.app "toffMulAccConstLow" [A, L])
      = ((lv * (2 * bv) : ℕ) : ℂ) := by
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app2_unfold "toffMulAccConstLow" "b" "low" _ toffMulAccConstLow_lookup (F + 1) c A L,
      hA, hL]
  set c1 : Ctx :=
    { c with vars := ("b", ((bv : ℕ) : ℂ)) :: ("low", ((lv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "low" = ((lv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat cxDefs (F + 1) c1 _ _ lv (2 * bv)
    (by rw [evalF_var_any]; exact l2)
    (relocLike_value_at "toffRelocAdder" 2 F c1 (.var "b") bv toffRelocAdder_lookup
      (by rw [evalF_var_any]; exact l1))

theorem toffMulFromLow_value_at (F : Nat) (c : Ctx) (A L : SExpr) (bv lv : Nat)
    (hA : SExpr.evalF cxDefs (F + 2) c A = ((bv : ℕ) : ℂ))
    (hL : SExpr.evalF cxDefs (F + 2) c L = ((lv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 3) c (SExpr.app "toffMulFromLow" [A, L])
      = ((lv * (2 * bv) + bv * (2 * bv) : ℕ) : ℂ) := by
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app2_unfold "toffMulFromLow" "b" "low" _ toffMulFromLow_lookup (F + 2) c A L, hA, hL]
  set c1 : Ctx :=
    { c with vars := ("b", ((bv : ℕ) : ℂ)) :: ("low", ((lv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "low" = ((lv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat cxDefs (F + 2) c1 _ _ (lv * (2 * bv)) (bv * (2 * bv))
    (toffMulAccConstLow_value_at F c1 (.var "b") (.var "low") bv lv
      (by rw [evalF_var_any]; exact l1) (by rw [evalF_var_any]; exact l2))
    (toffMulAccConst_value_at F c1 (.var "b") bv (by rw [evalF_var_any]; exact l1))

/-- ⚠ **TWO ARGUMENTS NOW**, and `cmm` is load-bearing: a caller that left it off would be reading
`toffCosetPrep(b, 0)` — `specFreeName` vacuity, a smaller and FALSE number. -/
theorem toffCosetPrep_value_at (F : Nat) (c : Ctx) (A Cm : SExpr) (bv cmv : Nat)
    (hA : SExpr.evalF cxDefs (F + 3) c A = ((bv : ℕ) : ℂ))
    (hCm : SExpr.evalF cxDefs (F + 3) c Cm = ((cmv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 4) c (SExpr.app "toffCosetPrep" [A, Cm])
      = (((cmv * (2 * bv) + bv * (2 * bv)) + 2 * bv : ℕ) : ℂ) := by
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app2_unfold "toffCosetPrep" "b" "cmm" _ toffCosetPrep_lookup (F + 3) c A Cm, hA, hCm]
  set c1 : Ctx :=
    { c with vars := ("b", ((bv : ℕ) : ℂ)) :: ("cmm", ((cmv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "cmm" = ((cmv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat cxDefs (F + 3) c1 _ _ (cmv * (2 * bv) + bv * (2 * bv)) (2 * bv)
    (toffMulFromLow_value_at F c1 (.var "b") (.var "cmm") bv cmv
      (by rw [evalF_var_any]; exact l1) (by rw [evalF_var_any]; exact l2))
    (relocLike_value_at "toffRelocAdder" 2 (F + 2) c1 (.var "b") bv toffRelocAdder_lookup
      (by rw [evalF_var_any]; exact l1))

/-- ★★★ **ONE PROOF, TWO `define`s.**  `cliffCtrlAddConst` and `cliffAddConstInto` have the SAME
    body — `2·popCount(cst, b) + cliffRelocAdder(b)` — because a controlled constant-add and an
    unconditional one differ in `CX` vs `X`, not in count. -/
theorem cliffAddLike_value_at (nm : String) (F : Nat) (c : Ctx) (A B : SExpr) (bv cv : Nat)
    (hlk : cxDefs.find? (fun q => q.1 == nm)
      = some (nm, { params := ["b", "cst"],
                    body := SExpr.add (.mul (.lit 2) (.app "popCount" [.var "cst", .var "b"]))
                                      (.app "cliffRelocAdder" [.var "b"]) }))
    (hA : SExpr.evalF cxDefs (F + 2) c A = ((bv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 2) c B = ((cv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 3) c (SExpr.app nm [A, B])
      = ((2 * popCount cv bv + 4 * bv : ℕ) : ℂ) := by
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app2_unfold nm "b" "cst" _ hlk (F + 2) c A B, hA, hB]
  set c1 : Ctx :=
    { c with vars := ("b", ((bv : ℕ) : ℂ)) :: ("cst", ((cv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "cst" = ((cv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  refine evalF_add_nat cxDefs (F + 2) c1 _ _ (2 * popCount cv bv) (4 * bv) ?_ ?_
  · exact evalF_mul_nat cxDefs (F + 2) c1 _ _ 2 (popCount cv bv)
      (evalF_lit_any cxDefs (F + 2) c1 2)
      (popCount_app_value F c1 (.var "cst") (.var "b") cv bv
        (by rw [evalF_var_any]; exact l2) (by rw [evalF_var_any]; exact l1))
  · exact relocLike_value_at "cliffRelocAdder" 4 (F + 1) c1 (.var "b") bv
      cliffRelocAdder_lookup (by rw [evalF_var_any]; exact l1)

/-- ★★★★★★ **THE `Σ` OVER THE MOVING CONSTANT, EVALUATED.**  `evalF_sum_nat` reduces the parsed
    `Σ i < b . cliffCtrlAddConst(b, (cst·2^i) mod 2^b)` to a `List.range` fold, `§19d`'s pointwise
    step names its summand, and `list_map_sum_eq_finset_sum` puts it in the `Finset.range` shape the
    cost rail's `mulAccCell` sum already has.  ⚠ The two rails compute the constant DIFFERENTLY —
    `GExpr` in ℕ, `SExpr` through `toI`/`Int.emod` — and `evalF_mod_nat` is what makes them agree. -/
theorem cliffMulAccConst_value_at (F : Nat) (c : Ctx) (A B : SExpr) (bv cv : Nat)
    (hA : SExpr.evalF cxDefs (F + 3) c A = ((bv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 3) c B = ((cv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 4) c (SExpr.app "cliffMulAccConst" [A, B])
      = ((∑ i ∈ Finset.range bv, (2 * popCount ((cv * 2 ^ i) % 2 ^ bv) bv + 4 * bv) : ℕ) : ℂ) := by
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app2_unfold "cliffMulAccConst" "b" "cst" _ cliffMulAccConst_lookup (F + 3) c A B,
      hA, hB]
  set c1 : Ctx :=
    { c with vars := ("b", ((bv : ℕ) : ℂ)) :: ("cst", ((cv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "cst" = ((cv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have hshadow : ∀ (s : String) (z : ℂ), ¬ s = "i" → c1.lookupVar s = z →
      ∀ j : Nat, (c1.withVar "i" ((j : ℕ) : ℂ)).lookupVar s = z := by
    intro s z hs hz j
    have hne : ("i" == s) = false := by
      rw [beq_eq_false_iff_ne]; exact fun h => hs h.symm
    simp only [Ctx.withVar, Ctx.lookupVar, List.find?_cons, hne]
    exact hz
  rw [evalF_sum_nat cxDefs (F + 3) c1 "i" (.var "b")
      (SExpr.app "cliffCtrlAddConst"
        [.var "b", SExpr.mod (.mul (.var "cst") (.pow (.lit 2) (.var "i")))
          (.pow (.lit 2) (.var "b"))])
      bv (fun j => 2 * popCount ((cv * 2 ^ j) % 2 ^ bv) bv + 4 * bv)
      (by rw [evalF_var_any, l1]; simp [toN, toI_natCast])
      (fun j _ => by
        refine cliffAddLike_value_at "cliffCtrlAddConst" F (c1.withVar "i" ((j : ℕ) : ℂ))
          (.var "b") _ bv ((cv * 2 ^ j) % 2 ^ bv) cliffCtrlAddConst_lookup
          (by rw [evalF_var_any]; exact hshadow "b" _ (by decide) l1 j) ?_
        refine evalF_mod_nat cxDefs (F + 2) _ _ _ (cv * 2 ^ j) (2 ^ bv) (by positivity) ?_ ?_
        · exact evalF_mul_nat cxDefs (F + 2) _ _ _ cv (2 ^ j)
            (by rw [evalF_var_any]; exact hshadow "cst" _ (by decide) l2 j)
            (evalF_pow_two_var cxDefs (F + 2) _ "i" j
              (by simp [Ctx.withVar, Ctx.lookupVar]))
        · exact evalF_pow_two_var cxDefs (F + 2) _ "b" bv (hshadow "b" _ (by decide) l1 j)),
      list_map_sum_eq_finset_sum]

theorem cliffMulInPlace_value_at (F : Nat) (c : Ctx) (A B C : SExpr) (bv cv civ : Nat)
    (hA : SExpr.evalF cxDefs (F + 4) c A = ((bv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 4) c B = ((cv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 4) c C = ((civ : ℕ) : ℂ))
    (hle : civ ≤ 2 ^ bv) :
    SExpr.evalF cxDefs (F + 5) c (SExpr.app "cliffMulInPlace" [A, B, C])
      = ((((mulAccConstCost bv cv).cliff + 3 * bv)
          + (mulAccConstCost bv ((2 ^ bv - civ) % 2 ^ bv)).cliff : ℕ) : ℂ) := by
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app_any cxDefs (F + 4) c "cliffMulInPlace" "cliffMulInPlace" [A, B, C] _
        cliffMulInPlace_lookup]
  set c1 : Ctx := { c with vars :=
      (["b", "cst", "cstInv"].zip
        ([A, B, C].map (fun a => SExpr.evalF cxDefs (F + 4) c a))) ++ c.vars } with hc1
  have l1 : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hA]
  have l2 : c1.lookupVar "cst" = ((cv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hB]
  have l3 : c1.lookupVar "cstInv" = ((civ : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hC]
  simp only [mulAcc_cliff]
  refine evalF_add_nat cxDefs (F + 4) c1 _ _
    ((∑ i ∈ Finset.range bv, (2 * popCount ((cv * 2 ^ i) % 2 ^ bv) bv + 4 * bv)) + 3 * bv)
    (∑ i ∈ Finset.range bv,
      (2 * popCount ((((2 ^ bv - civ) % 2 ^ bv) * 2 ^ i) % 2 ^ bv) bv + 4 * bv)) ?_ ?_
  · refine evalF_add_nat cxDefs (F + 4) c1 _ _ _ (3 * bv)
      (cliffMulAccConst_value_at F c1 (.var "b") (.var "cst") bv cv
        (by rw [evalF_var_any]; exact l1) (by rw [evalF_var_any]; exact l2)) ?_
    exact evalF_mul_nat cxDefs (F + 4) c1 _ _ 3 bv (evalF_lit_any cxDefs (F + 4) c1 3)
      (by rw [evalF_var_any]; exact l1)
  · refine cliffMulAccConst_value_at F c1 (.var "b") _ bv ((2 ^ bv - civ) % 2 ^ bv)
      (by rw [evalF_var_any]; exact l1) ?_
    refine evalF_mod_nat cxDefs (F + 3) c1 _ _ (2 ^ bv - civ) (2 ^ bv) (by positivity) ?_ ?_
    · exact evalF_sub_nat cxDefs (F + 3) c1 _ _ (2 ^ bv) civ hle
        (evalF_pow_two_var cxDefs (F + 3) c1 "b" bv l1)
        (by rw [evalF_var_any]; exact l3)
    · exact evalF_pow_two_var cxDefs (F + 3) c1 "b" bv l1

/-- ★★★★★ **THE NARROWED `Σ` OVER A MOVING CONSTANT** — the spec-side twin of
    `mulAccConstLow_elab_cost`.  ⚠ The `Σ`'s bound is `low` and the popcount's WIDTH is still `bv`;
    getting that pair the wrong way round is exactly the transcription error the two halves would
    never catch separately. -/
theorem cliffMulAccConstLow_value_at (F : Nat) (c : Ctx) (A B L : SExpr) (bv cv lv : Nat)
    (hA : SExpr.evalF cxDefs (F + 3) c A = ((bv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 3) c B = ((cv : ℕ) : ℂ))
    (hL : SExpr.evalF cxDefs (F + 3) c L = ((lv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 4) c (SExpr.app "cliffMulAccConstLow" [A, B, L])
      = ((∑ i ∈ Finset.range lv, (2 * popCount ((cv * 2 ^ i) % 2 ^ bv) bv + 4 * bv) : ℕ) : ℂ) := by
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app3_unfold "cliffMulAccConstLow" "b" "cst" "low" _ cliffMulAccConstLow_lookup
        (F + 3) c A B L, hA, hB, hL]
  set c1 : Ctx :=
    { c with vars := ("b", ((bv : ℕ) : ℂ)) :: ("cst", ((cv : ℕ) : ℂ))
                      :: ("low", ((lv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "cst" = ((cv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "low" = ((lv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have hshadow : ∀ (s : String) (z : ℂ), ¬ s = "i" → c1.lookupVar s = z →
      ∀ j : Nat, (c1.withVar "i" ((j : ℕ) : ℂ)).lookupVar s = z := by
    intro s z hs hz j
    have hne : ("i" == s) = false := by
      rw [beq_eq_false_iff_ne]; exact fun h => hs h.symm
    simp only [Ctx.withVar, Ctx.lookupVar, List.find?_cons, hne]
    exact hz
  rw [evalF_sum_nat cxDefs (F + 3) c1 "i" (.var "low")
      (SExpr.app "cliffCtrlAddConst"
        [.var "b", SExpr.mod (.mul (.var "cst") (.pow (.lit 2) (.var "i")))
          (.pow (.lit 2) (.var "b"))])
      lv (fun j => 2 * popCount ((cv * 2 ^ j) % 2 ^ bv) bv + 4 * bv)
      (by rw [evalF_var_any, l3]; simp [toN, toI_natCast])
      (fun j _ => by
        refine cliffAddLike_value_at "cliffCtrlAddConst" F (c1.withVar "i" ((j : ℕ) : ℂ))
          (.var "b") _ bv ((cv * 2 ^ j) % 2 ^ bv) cliffCtrlAddConst_lookup
          (by rw [evalF_var_any]; exact hshadow "b" _ (by decide) l1 j) ?_
        refine evalF_mod_nat cxDefs (F + 2) _ _ _ (cv * 2 ^ j) (2 ^ bv) (by positivity) ?_ ?_
        · exact evalF_mul_nat cxDefs (F + 2) _ _ _ cv (2 ^ j)
            (by rw [evalF_var_any]; exact hshadow "cst" _ (by decide) l2 j)
            (evalF_pow_two_var cxDefs (F + 2) _ "i" j
              (by simp [Ctx.withVar, Ctx.lookupVar]))
        · exact evalF_pow_two_var cxDefs (F + 2) _ "b" bv (hshadow "b" _ (by decide) l1 j)),
      list_map_sum_eq_finset_sum]

/-- ⚠ `hle : cstInv ≤ 2^b` IS THE BLOCK'S OWN `requires cstInv < 2^bits`, for the reason
    `cliffMulInPlace_value_at` records: `SExpr.evalF` subtracts in ℂ, the circuit in ℕ (truncating).
    ⚠⚠ The SECOND summand is `cliffMulAccConst` at the FULL width `bv` — the narrowing is
    one-sided on this rail too. -/
theorem cliffMulFromLow_value_at (F : Nat) (c : Ctx) (A B C L : SExpr) (bv cv civ lv : Nat)
    (hA : SExpr.evalF cxDefs (F + 4) c A = ((bv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 4) c B = ((cv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 4) c C = ((civ : ℕ) : ℂ))
    (hL : SExpr.evalF cxDefs (F + 4) c L = ((lv : ℕ) : ℂ))
    (hle : civ ≤ 2 ^ bv) :
    SExpr.evalF cxDefs (F + 5) c (SExpr.app "cliffMulFromLow" [A, B, C, L])
      = ((((mulAccConstLowCost bv cv lv).cliff + 3 * bv)
          + (mulAccConstCost bv ((2 ^ bv - civ) % 2 ^ bv)).cliff : ℕ) : ℂ) := by
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app4_unfold "cliffMulFromLow" "b" "cst" "cstInv" "low" _ cliffMulFromLow_lookup
        (F + 4) c A B C L, hA, hB, hC, hL]
  set c1 : Ctx :=
    { c with vars := ("b", ((bv : ℕ) : ℂ)) :: ("cst", ((cv : ℕ) : ℂ))
                      :: ("cstInv", ((civ : ℕ) : ℂ)) :: ("low", ((lv : ℕ) : ℂ))
                      :: c.vars } with hc1
  have l1 : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "cst" = ((cv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "cstInv" = ((civ : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l4 : c1.lookupVar "low" = ((lv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  simp only [mulAccLow_cliff, mulAcc_cliff]
  refine evalF_add_nat cxDefs (F + 4) c1 _ _
    ((∑ i ∈ Finset.range lv, (2 * popCount ((cv * 2 ^ i) % 2 ^ bv) bv + 4 * bv)) + 3 * bv)
    (∑ i ∈ Finset.range bv,
      (2 * popCount ((((2 ^ bv - civ) % 2 ^ bv) * 2 ^ i) % 2 ^ bv) bv + 4 * bv)) ?_ ?_
  · refine evalF_add_nat cxDefs (F + 4) c1 _ _ _ (3 * bv)
      (cliffMulAccConstLow_value_at F c1 (.var "b") (.var "cst") (.var "low") bv cv lv
        (by rw [evalF_var_any]; exact l1) (by rw [evalF_var_any]; exact l2)
        (by rw [evalF_var_any]; exact l4)) ?_
    exact evalF_mul_nat cxDefs (F + 4) c1 _ _ 3 bv (evalF_lit_any cxDefs (F + 4) c1 3)
      (by rw [evalF_var_any]; exact l1)
  · refine cliffMulAccConst_value_at F c1 (.var "b") _ bv ((2 ^ bv - civ) % 2 ^ bv)
      (by rw [evalF_var_any]; exact l1) ?_
    refine evalF_mod_nat cxDefs (F + 3) c1 _ _ (2 ^ bv - civ) (2 ^ bv) (by positivity) ?_ ?_
    · exact evalF_sub_nat cxDefs (F + 3) c1 _ _ (2 ^ bv) civ hle
        (evalF_pow_two_var cxDefs (F + 3) c1 "b" bv l1)
        (by rw [evalF_var_any]; exact l3)
    · exact evalF_pow_two_var cxDefs (F + 3) c1 "b" bv l1

theorem cliffCosetPrep_value_at (F : Nat) (c : Ctx) (A B C D E : SExpr)
    (bv cmv nv niv kv : Nat)
    (hA : SExpr.evalF cxDefs (F + 5) c A = ((bv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 5) c B = ((cmv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 5) c C = ((nv : ℕ) : ℂ))
    (hD : SExpr.evalF cxDefs (F + 5) c D = ((niv : ℕ) : ℂ))
    (hE : SExpr.evalF cxDefs (F + 5) c E = ((kv : ℕ) : ℂ))
    (hle : niv ≤ 2 ^ bv) :
    SExpr.evalF cxDefs (F + 6) c (SExpr.app "cliffCosetPrep" [A, B, C, D, E])
      = (((cmv + (mulFromLowCost bv cmv nv niv).cliff)
          + (2 * popCount kv bv + 4 * bv) : ℕ) : ℂ) := by
  rw [show F + 6 = (F + 5) + 1 from rfl,
      evalF_app5_unfold "cliffCosetPrep" "b" "cmm" "nn" "ninv" "k" _ cliffCosetPrep_lookup
        (F + 5) c A B C D E, hA, hB, hC, hD, hE]
  set c1 : Ctx :=
    { c with vars := ("b", ((bv : ℕ) : ℂ)) :: ("cmm", ((cmv : ℕ) : ℂ)) :: ("nn", ((nv : ℕ) : ℂ))
              :: ("ninv", ((niv : ℕ) : ℂ)) :: ("k", ((kv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "cmm" = ((cmv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "nn" = ((nv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l4 : c1.lookupVar "ninv" = ((niv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l5 : c1.lookupVar "k" = ((kv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  refine evalF_add_nat cxDefs (F + 5) c1 _ _
    (cmv + (mulFromLowCost bv cmv nv niv).cliff) (2 * popCount kv bv + 4 * bv) ?_ ?_
  · refine evalF_add_nat cxDefs (F + 5) c1 _ _ cmv ((mulFromLowCost bv cmv nv niv).cliff)
      (by rw [evalF_var_any]; exact l2) ?_
    exact cliffMulFromLow_value_at F c1 (.var "b") (.var "nn") (.var "ninv") (.var "cmm")
      bv nv niv cmv
      (by rw [evalF_var_any]; exact l1) (by rw [evalF_var_any]; exact l3)
      (by rw [evalF_var_any]; exact l4) (by rw [evalF_var_any]; exact l2) hle
  · exact cliffAddLike_value_at "cliffAddConstInto" (F + 2) c1 (.var "b") (.var "k") bv kv
      cliffAddConstInto_lookup (by rw [evalF_var_any]; exact l1)
      (by rw [evalF_var_any]; exact l5)

/-! ### §19e THE CONTEXTS, THE PARSE PINS AND THE SPEC HALVES -/

noncomputable def cxCtxM (dim b cst cstInv : Nat) : Ctx :=
  ctxOf cxTopReq dim [("bits", b), ("cst", cst), ("cstInv", cstInv)]

theorem cxCtxM_vars (dim b cst cstInv : Nat) :
    (cxCtxM dim b cst cstInv).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("bits", ((b : ℕ) : ℂ)), ("cst", ((cst : ℕ) : ℂ))
      , ("cstInv", ((cstInv : ℕ) : ℂ)) ] := rfl

theorem look_bitsM (dim b cst cstInv : Nat) :
    (cxCtxM dim b cst cstInv).lookupVar "bits" = ((b : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxM_vars]

theorem look_cstM (dim b cst cstInv : Nat) :
    (cxCtxM dim b cst cstInv).lookupVar "cst" = ((cst : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxM_vars]

theorem look_cstInvM (dim b cst cstInv : Nat) :
    (cxCtxM dim b cst cstInv).lookupVar "cstInv" = ((cstInv : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxM_vars]

/-- ⚠⚠ **`low` IS ONE OF THE FOUR NAMES `mulFromLowConst`'s `resource` LINE READS.**  Re-using
`cxCtxM` would have evaluated `low` to `0` (`specFreeName` vacuity) and proved a column about an
EMPTY first loop — a smaller, FALSE number that no build would have flagged.
`mulFromLowConst_refutes_the_full_width_clifford` is the negative control that `low` is not
decorative. -/
noncomputable def cxCtxML (dim b low cst cstInv : Nat) : Ctx :=
  ctxOf cxTopReq dim [("bits", b), ("low", low), ("cst", cst), ("cstInv", cstInv)]

theorem cxCtxML_vars (dim b low cst cstInv : Nat) :
    (cxCtxML dim b low cst cstInv).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("bits", ((b : ℕ) : ℂ)), ("low", ((low : ℕ) : ℂ))
      , ("cst", ((cst : ℕ) : ℂ)), ("cstInv", ((cstInv : ℕ) : ℂ)) ] := rfl

theorem look_bitsML (dim b low cst cstInv : Nat) :
    (cxCtxML dim b low cst cstInv).lookupVar "bits" = ((b : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxML_vars]

theorem look_lowML (dim b low cst cstInv : Nat) :
    (cxCtxML dim b low cst cstInv).lookupVar "low" = ((low : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxML_vars]

theorem look_cstML (dim b low cst cstInv : Nat) :
    (cxCtxML dim b low cst cstInv).lookupVar "cst" = ((cst : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxML_vars]

theorem look_cstInvML (dim b low cst cstInv : Nat) :
    (cxCtxML dim b low cst cstInv).lookupVar "cstInv" = ((cstInv : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxML_vars]

noncomputable def cxCtxCP (dim b cm nn ninv k : Nat) : Ctx :=
  ctxOf cxTopReq dim [("bits", b), ("cm", cm), ("N", nn), ("Ninv", ninv), ("kOff", k)]

theorem cxCtxCP_vars (dim b cm nn ninv k : Nat) :
    (cxCtxCP dim b cm nn ninv k).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("bits", ((b : ℕ) : ℂ)), ("cm", ((cm : ℕ) : ℂ))
      , ("N", ((nn : ℕ) : ℂ)), ("Ninv", ((ninv : ℕ) : ℂ)), ("kOff", ((k : ℕ) : ℂ)) ] := rfl

theorem look_bitsCP (dim b cm nn ninv k : Nat) :
    (cxCtxCP dim b cm nn ninv k).lookupVar "bits" = ((b : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxCP_vars]

theorem look_cmCP (dim b cm nn ninv k : Nat) :
    (cxCtxCP dim b cm nn ninv k).lookupVar "cm" = ((cm : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxCP_vars]

theorem look_NCP (dim b cm nn ninv k : Nat) :
    (cxCtxCP dim b cm nn ninv k).lookupVar "N" = ((nn : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxCP_vars]

theorem look_NinvCP (dim b cm nn ninv k : Nat) :
    (cxCtxCP dim b cm nn ninv k).lookupVar "Ninv" = ((ninv : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxCP_vars]

theorem look_kOffCP (dim b cm nn ninv k : Nat) :
    (cxCtxCP dim b cm nn ninv k).lookupVar "kOff" = ((k : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxCP_vars]

/-- ⚠ SEVEN keys — `mulInPlaceConst` declares `qubits`, which `specCostOK` reads as `True`. -/
theorem mulInPlaceConst_resource_is_the_parse :
    cxMulInPlaceConstReq.resource =
      [ (ResKey.toffoli, .app "toffMulInPlace" [.var "bits"])
      , (ResKey.t, .mul (.lit 7) (.app "toffMulInPlace" [.var "bits"]))
      , (ResKey.clifford, .app "cliffMulInPlace" [.var "bits", .var "cst", .var "cstInv"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .add (.app "toffMulInPlace" [.var "bits"])
          (.app "cliffMulInPlace" [.var "bits", .var "cst", .var "cstInv"]))
      , (ResKey.qubits, .add (.mul (.lit 3) (.var "bits")) (.lit 1)) ] := rfl

/-! ⚠ The obligation is read off disk by `qparmspec_def`, exactly as `ProgramProof.lean` does for
the other 32.  `mulFromLowConst` is the 33rd `spec` in the artifact and had no binding until now. -/
qparmspec_def cxMulFromLowReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog"
  for "mulFromLowConst"

/-- ⚠ SEVEN keys, and FOUR of them mention `low`. -/
theorem mulFromLowConst_resource_is_the_parse :
    cxMulFromLowReq.resource =
      [ (ResKey.toffoli, .app "toffMulFromLow" [.var "bits", .var "low"])
      , (ResKey.t, .mul (.lit 7) (.app "toffMulFromLow" [.var "bits", .var "low"]))
      , (ResKey.clifford,
         .app "cliffMulFromLow" [.var "bits", .var "cst", .var "cstInv", .var "low"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .add (.app "toffMulFromLow" [.var "bits", .var "low"])
          (.app "cliffMulFromLow" [.var "bits", .var "cst", .var "cstInv", .var "low"]))
      , (ResKey.qubits, .add (.mul (.lit 3) (.var "bits")) (.lit 1)) ] := rfl

/-- ⚠⚠ **TWO ARGUMENTS TO `toffCosetPrep` NOW.**  `00143407` moved this line; the `rfl` is what
    stops the column silently keeping the old parse. -/
theorem cosetPrepFromZero_resource_is_the_parse :
    cxCosetPrepReq.resource =
      [ (ResKey.toffoli, .app "toffCosetPrep" [.var "bits", .var "cm"])
      , (ResKey.t, .mul (.lit 7) (.app "toffCosetPrep" [.var "bits", .var "cm"]))
      , (ResKey.clifford, .app "cliffCosetPrep"
          [.var "bits", .var "cm", .var "N", .var "Ninv", .var "kOff"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .add (.app "toffCosetPrep" [.var "bits", .var "cm"])
          (.app "cliffCosetPrep"
            [.var "bits", .var "cm", .var "N", .var "Ninv", .var "kOff"]))
      , (ResKey.qubits, .add (.mul (.lit 3) (.var "bits")) (.lit 1)) ] := rfl

/-- ★★★★★ **`mulInPlaceConst`'s `resource` COLUMN HOLDS.**  ⚠ `hle : cstInv ≤ 2^bits` IS
    LOAD-BEARING and is NOT bookkeeping: the circuit computes `2^bits − cstInv` in ℕ (truncating)
    and the line computes it in ℂ (not truncating).  The gadget's own `requires cstInv < 2^bits` is
    strictly stronger, so this is the precondition CARRIED. -/
theorem mulInPlaceConst_R_count_parsed (dim b cst cstInv : Nat) (hle : cstInv ≤ 2 ^ b) :
    specCostOK cxMulInPlaceConstReq cxDefs 64 (cxCtxM dim b cst cstInv)
      (mulInPlaceCost b cst cstInv) := by
  intro key val hmem
  rw [mulInPlaceConst_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have htoff : SExpr.evalF cxDefs 64 (cxCtxM dim b cst cstInv)
      (SExpr.app "toffMulInPlace" [.var "bits"])
        = (((mulInPlaceCost b cst cstInv).toff : ℕ) : ℂ) := by
    rw [mulInPlace_toff, show (64 : Nat) = 61 + 3 from rfl]
    exact toffMulInPlace_value_at 61 _ (.var "bits") b
      (by rw [evalF_var_any]; exact look_bitsM dim b cst cstInv)
  have hcliff : SExpr.evalF cxDefs 64 (cxCtxM dim b cst cstInv)
      (SExpr.app "cliffMulInPlace" [.var "bits", .var "cst", .var "cstInv"])
        = (((mulInPlaceCost b cst cstInv).cliff : ℕ) : ℂ) := by
    rw [show (64 : Nat) = 59 + 5 from rfl]
    exact cliffMulInPlace_value_at 59 _ (.var "bits") (.var "cst") (.var "cstInv") b cst cstInv
      (by rw [evalF_var_any]; exact look_bitsM dim b cst cstInv)
      (by rw [evalF_var_any]; exact look_cstM dim b cst cstInv)
      (by rw [evalF_var_any]; exact look_cstInvM dim b cst cstInv) hle
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (mulInPlaceCost b cst cstInv).toff) htoff
  · refine toI_of_natCast_eq (m := (mulInPlaceCost b cst cstInv).t) ?_
    rw [evalF_mul_any, evalF_lit_any, htoff, mulInPlace_t, mulInPlace_toff]
    push_cast; ring
  · exact toI_of_natCast_eq (m := (mulInPlaceCost b cst cstInv).cliff) hcliff
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial
  · trivial

/-- ★★★★★ **`mulFromLowConst`'s `resource` COLUMN HOLDS.**  ⚠ FIVE of the seven declared keys are
    the five `specCostOK` constrains (`toffoli`, `t`, `clifford`, `rot`, `meas`); `ops` and `qubits`
    read as `True` and are the two closing `trivial`s.  ⚠ `hle : cstInv ≤ 2^b` is the block's own
    `requires cstInv < 2^bits` CARRIED, for the ℕ-vs-ℂ subtraction reason §19d records. -/
theorem mulFromLowConst_R_count_parsed (dim b low cst cstInv : Nat) (hle : cstInv ≤ 2 ^ b) :
    specCostOK cxMulFromLowReq cxDefs 64 (cxCtxML dim b low cst cstInv)
      (mulFromLowCost b low cst cstInv) := by
  intro key val hmem
  rw [mulFromLowConst_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have htoff : SExpr.evalF cxDefs 64 (cxCtxML dim b low cst cstInv)
      (SExpr.app "toffMulFromLow" [.var "bits", .var "low"])
        = (((mulFromLowCost b low cst cstInv).toff : ℕ) : ℂ) := by
    rw [mulFromLow_toff, show (64 : Nat) = 61 + 3 from rfl]
    exact toffMulFromLow_value_at 61 _ (.var "bits") (.var "low") b low
      (by rw [evalF_var_any]; exact look_bitsML dim b low cst cstInv)
      (by rw [evalF_var_any]; exact look_lowML dim b low cst cstInv)
  have hcliff : SExpr.evalF cxDefs 64 (cxCtxML dim b low cst cstInv)
      (SExpr.app "cliffMulFromLow" [.var "bits", .var "cst", .var "cstInv", .var "low"])
        = (((mulFromLowCost b low cst cstInv).cliff : ℕ) : ℂ) := by
    rw [show (64 : Nat) = 59 + 5 from rfl]
    exact cliffMulFromLow_value_at 59 _ (.var "bits") (.var "cst") (.var "cstInv") (.var "low")
      b cst cstInv low
      (by rw [evalF_var_any]; exact look_bitsML dim b low cst cstInv)
      (by rw [evalF_var_any]; exact look_cstML dim b low cst cstInv)
      (by rw [evalF_var_any]; exact look_cstInvML dim b low cst cstInv)
      (by rw [evalF_var_any]; exact look_lowML dim b low cst cstInv) hle
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (mulFromLowCost b low cst cstInv).toff) htoff
  · refine toI_of_natCast_eq (m := (mulFromLowCost b low cst cstInv).t) ?_
    rw [evalF_mul_any, evalF_lit_any, htoff, mulFromLow_t, mulFromLow_toff]
    push_cast; ring
  · exact toI_of_natCast_eq (m := (mulFromLowCost b low cst cstInv).cliff) hcliff
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial
  · trivial

theorem cosetPrepFromZero_R_count_parsed (dim b cm nn ninv k : Nat) (hle : ninv ≤ 2 ^ b) :
    specCostOK cxCosetPrepReq cxDefs 64 (cxCtxCP dim b cm nn ninv k)
      (cosetPrepCost b cm nn ninv k) := by
  intro key val hmem
  rw [cosetPrepFromZero_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have htoff : SExpr.evalF cxDefs 64 (cxCtxCP dim b cm nn ninv k)
      (SExpr.app "toffCosetPrep" [.var "bits", .var "cm"])
        = (((cosetPrepCost b cm nn ninv k).toff : ℕ) : ℂ) := by
    rw [cosetPrep_toff, show (64 : Nat) = 60 + 4 from rfl]
    exact toffCosetPrep_value_at 60 _ (.var "bits") (.var "cm") b cm
      (by rw [evalF_var_any]; exact look_bitsCP dim b cm nn ninv k)
      (by rw [evalF_var_any]; exact look_cmCP dim b cm nn ninv k)
  have hcliff : SExpr.evalF cxDefs 64 (cxCtxCP dim b cm nn ninv k)
      (SExpr.app "cliffCosetPrep" [.var "bits", .var "cm", .var "N", .var "Ninv", .var "kOff"])
        = (((cosetPrepCost b cm nn ninv k).cliff : ℕ) : ℂ) := by
    rw [show (64 : Nat) = 58 + 6 from rfl]
    exact cliffCosetPrep_value_at 58 _ (.var "bits") (.var "cm") (.var "N") (.var "Ninv")
      (.var "kOff") b cm nn ninv k
      (by rw [evalF_var_any]; exact look_bitsCP dim b cm nn ninv k)
      (by rw [evalF_var_any]; exact look_cmCP dim b cm nn ninv k)
      (by rw [evalF_var_any]; exact look_NCP dim b cm nn ninv k)
      (by rw [evalF_var_any]; exact look_NinvCP dim b cm nn ninv k)
      (by rw [evalF_var_any]; exact look_kOffCP dim b cm nn ninv k) hle
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (cosetPrepCost b cm nn ninv k).toff) htoff
  · refine toI_of_natCast_eq (m := (cosetPrepCost b cm nn ninv k).t) ?_
    rw [evalF_mul_any, evalF_lit_any, htoff, cosetPrep_t, cosetPrep_toff]
    push_cast; ring
  · exact toI_of_natCast_eq (m := (cosetPrepCost b cm nn ninv k).cliff) hcliff
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial
  · trivial

/-! ### §19f THE COLUMNS, WELDED -/

theorem mulInPlaceConst_R_count_parsed_holds (dim b cst cstInv : Nat) (env : VarEnv) (off : Nat)
    (bitsE cstE cstInvE regE accE addE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hbE : bitsE.eval env [] = b) (hcE : cstE.eval env [] = cst)
    (hiE : cstInvE.eval env [] = cstInv) (hle : cstInv ≤ 2 ^ b) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 17) env
        (Circ.call "mulInPlaceConst" [bitsE, cstE, cstInvE, regE, accE, addE] m))
      cxMulInPlaceConstReq cxDefs 64 (cxCtxM dim b cst cstInv) :=
  Meaning.SpecCost.intro
    (mulInPlaceConst_elab_cost env env off bitsE cstE cstInvE regE accE addE m hm b cst cstInv
      hbE hcE hiE)
    (mulInPlaceConst_R_count_parsed dim b cst cstInv hle)

/-- ★★★★★★ **`mulFromLowConst`'s COLUMN, WELDED.**  The subject is the ELABORATED CALL at
    polymorphic fuel `off + 17`, and the obligation is the artifact's own line. -/
theorem mulFromLowConst_R_count_parsed_holds (dim b low cst cstInv : Nat) (env : VarEnv)
    (off : Nat) (bitsE lowE cstE cstInvE regE accE addE : GExpr) (m : MapExpr)
    (hm : m.isId = true)
    (hbE : bitsE.eval env [] = b) (hlE : lowE.eval env [] = low)
    (hcE : cstE.eval env [] = cst) (hiE : cstInvE.eval env [] = cstInv)
    (hle : cstInv ≤ 2 ^ b) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 17) env
        (Circ.call "mulFromLowConst" [bitsE, lowE, cstE, cstInvE, regE, accE, addE] m))
      cxMulFromLowReq cxDefs 64 (cxCtxML dim b low cst cstInv) :=
  Meaning.SpecCost.intro
    (mulFromLowConst_elab_cost env env off bitsE lowE cstE cstInvE regE accE addE m hm
      b low cst cstInv hbE hlE hcE hiE)
    (mulFromLowConst_R_count_parsed dim b low cst cstInv hle)

theorem cosetPrepFromZero_R_count_parsed_holds (dim b cm nn ninv k : Nat) (env : VarEnv)
    (off : Nat) (bitsE cmE nnE ninvE kE regE accE addE : GExpr) (m : MapExpr)
    (hm : m.isId = true)
    (hbE : bitsE.eval env [] = b) (hcmE : cmE.eval env [] = cm)
    (hnE : nnE.eval env [] = nn) (hiE : ninvE.eval env [] = ninv)
    (hkE : kE.eval env [] = k) (hle : ninv ≤ 2 ^ b) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 20) env
        (Circ.call "cosetPrepFromZero" [bitsE, cmE, nnE, ninvE, kE, regE, accE, addE] m))
      cxCosetPrepReq cxDefs 64 (cxCtxCP dim b cm nn ninv k) :=
  Meaning.SpecCost.intro
    (cosetPrepFromZero_elab_cost env env off bitsE cmE nnE ninvE kE regE accE addE m hm
      b cm nn ninv k hbE hcmE hnE hiE hkE)
    (cosetPrepFromZero_R_count_parsed dim b cm nn ninv k hle)

/-! ### §19g ⚠ ANTI-VACUITY AND THE CONTROLS

`mulInPlaceConst`'s `requires` is `0 < bits ∧ cst·cstInv mod 2^bits = 1 ∧ cstInv < 2^bits ∧
cst < 2^bits ∧ regBase + bits ≤ accBase ∧ accBase + bits ≤ addBase ∧ addBase + bits + 1 ≤ dim`.
At `bits = 3, cst = 3, cstInv = 3, regBase = 0, accBase = 4, addBase = 8, dim = 64`:
`0 < 3` ✓; `3·3 mod 8 = 1` ✓ (a GENUINE modular inverse, not a degenerate `cst = 1`);
`3 < 8` ✓; `3 < 8` ✓; `0 + 3 = 3 ≤ 4` ✓; `4 + 3 = 7 ≤ 8` ✓; `8 + 3 + 1 = 12 ≤ 64` ✓. -/

theorem mulInPlaceConst_column_is_satisfiable :
    SpecCost [("bits", 3), ("cst", 3), ("cstInv", 3)] []
      (elabAt cxGadgets [] (0 + 17) [("bits", 3), ("cst", 3), ("cstInv", 3)]
        (Circ.call "mulInPlaceConst"
          [.var "bits", .var "cst", .var "cstInv", .lit 0, .lit 4, .lit 8] MapExpr.idM))
      cxMulInPlaceConstReq cxDefs 64 (cxCtxM 64 3 3 3) :=
  mulInPlaceConst_R_count_parsed_holds 64 3 3 3 [("bits", 3), ("cst", 3), ("cstInv", 3)] 0
    (.var "bits") (.var "cst") (.var "cstInv") (.lit 0) (.lit 4) (.lit 8) MapExpr.idM
    rfl rfl rfl rfl (by norm_num)

/-- ⚠ …and `cosetPrepFromZero` at `cm = 2 < bits = 3`, so the Hadamard band is a PROPER sub-band
    of the register.  `kOff = 1 < N = 3`, `N mod 2 = 1`, `N·Ninv mod 8 = 1`. -/
theorem cosetPrepFromZero_column_is_satisfiable :
    SpecCost [("bits", 3), ("cm", 2), ("N", 3), ("Ninv", 3), ("kOff", 1)] []
      (elabAt cxGadgets [] (0 + 20) [("bits", 3), ("cm", 2), ("N", 3), ("Ninv", 3), ("kOff", 1)]
        (Circ.call "cosetPrepFromZero"
          [.var "bits", .var "cm", .var "N", .var "Ninv", .var "kOff", .lit 0, .lit 4, .lit 8]
          MapExpr.idM))
      cxCosetPrepReq cxDefs 64 (cxCtxCP 64 3 2 3 3 1) :=
  cosetPrepFromZero_R_count_parsed_holds 64 3 2 3 3 1
    [("bits", 3), ("cm", 2), ("N", 3), ("Ninv", 3), ("kOff", 1)] 0
    (.var "bits") (.var "cm") (.var "N") (.var "Ninv") (.var "kOff") (.lit 0) (.lit 4) (.lit 8)
    MapExpr.idM rfl rfl rfl rfl rfl rfl (by norm_num)

/-- ⚠ **EVERY `requires` CONJUNCT OF `mulFromLowConst`, CHECKED NUMERICALLY.**  At `bits = 3,
    low = 2, cst = 3, cstInv = 3, regBase = 0, accBase = 4, addBase = 8`, `dim = 64`:
    `0 < 3` ✓; `0 < 2` ✓; `2 ≤ 3` ✓; `3·3 % 8 = 9 % 8 = 1` ✓ (a GENUINE inverse pair, not `1·1`);
    `3 < 8` ✓; `3 < 8` ✓; `0 + 3 = 3 ≤ 4` ✓; `4 + 3 = 7 ≤ 8` ✓; `8 + 3 + 1 = 12 ≤ 64` ✓.
    ★ AND THE `∀ x < 2^low` BINDER IS INHABITED — `2^2 = 4 > 0`, so `x = 0` is admissible. -/
theorem mulFromLowConst_column_is_satisfiable :
    SpecCost [("bits", 3), ("low", 2), ("cst", 3), ("cstInv", 3)] []
      (elabAt cxGadgets [] (0 + 17) [("bits", 3), ("low", 2), ("cst", 3), ("cstInv", 3)]
        (Circ.call "mulFromLowConst"
          [.var "bits", .var "low", .var "cst", .var "cstInv", .lit 0, .lit 4, .lit 8]
          MapExpr.idM))
      cxMulFromLowReq cxDefs 64 (cxCtxML 64 3 2 3 3) :=
  mulFromLowConst_R_count_parsed_holds 64 3 2 3 3
    [("bits", 3), ("low", 2), ("cst", 3), ("cstInv", 3)] 0
    (.var "bits") (.var "low") (.var "cst") (.var "cstInv") (.lit 0) (.lit 4) (.lit 8)
    MapExpr.idM rfl rfl rfl rfl rfl (by norm_num)

/-- ⚠ …and the `requires` conjuncts themselves, as a decidable proposition rather than a comment. -/
theorem mulFromLowConst_requires_holds_at_the_witness :
    0 < 3 ∧ 0 < 2 ∧ 2 ≤ 3 ∧ (3 * 3) % 2 ^ 3 = 1 ∧ 3 < 2 ^ 3 ∧ 3 < 2 ^ 3
      ∧ 0 + 3 ≤ 4 ∧ 4 + 3 ≤ 8 ∧ 8 + 3 + 1 ≤ 64 ∧ 0 < 2 ^ 2 := by decide

/-- ⚠⚠ AND THE NUMBER IS NOT `0`, and it is SMALLER than `mulInPlaceConst`'s at the same width —
    `30` Toffoli against `36`, which is the whole content of the narrowing.  ★ Byte-for-byte the
    same vector `Audit/GidneyEkera2021/ResourceProof.lean` §16 measures for its twin. -/
theorem mulFromLowConst_circuit_costs_thirty_toffoli :
    Circ.cost? [] []
      (elabAt cxGadgets [] 17 []
        (Circ.call "mulFromLowConst"
          [.lit 3, .lit 2, .lit 3, .lit 3, .lit 0, .lit 4, .lit 8] MapExpr.idM))
      = some { t := 210, toff := 30, cliff := 85 } := rfl

theorem mulFromLowConst_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt cxGadgets [] 0 env
        (Circ.call "mulFromLowConst"
          [.lit 3, .lit 2, .lit 3, .lit 3, .lit 0, .lit 4, .lit 8] MapExpr.idM))
      = none := rfl

/-- ⚠⚠ **THE COLUMN CAN REFUSE, AND `low` IS ONE OF THE THINGS IT REFUSES ON.**  Stated at an
    ARBITRARY `Cost`, so it is about the column and not one unlucky number. -/
theorem mulFromLowConst_refutes_a_wrong_clifford (dim b low cst cstInv : Nat)
    (hle : cstInv ≤ 2 ^ b) (kc : Cost)
    (hk : kc.cliff ≠ (mulFromLowCost b low cst cstInv).cliff) :
    ¬ specCostOK cxMulFromLowReq cxDefs 64 (cxCtxML dim b low cst cstInv) kc := by
  intro h
  have hcliff : SExpr.evalF cxDefs 64 (cxCtxML dim b low cst cstInv)
      (SExpr.app "cliffMulFromLow" [.var "bits", .var "cst", .var "cstInv", .var "low"])
        = (((mulFromLowCost b low cst cstInv).cliff : ℕ) : ℂ) := by
    rw [show (64 : Nat) = 59 + 5 from rfl]
    exact cliffMulFromLow_value_at 59 _ (.var "bits") (.var "cst") (.var "cstInv") (.var "low")
      b cst cstInv low
      (by rw [evalF_var_any]; exact look_bitsML dim b low cst cstInv)
      (by rw [evalF_var_any]; exact look_cstML dim b low cst cstInv)
      (by rw [evalF_var_any]; exact look_cstInvML dim b low cst cstInv)
      (by rw [evalF_var_any]; exact look_lowML dim b low cst cstInv) hle
  have hmem : (ResKey.clifford,
      SExpr.app "cliffMulFromLow"
        [SExpr.var "bits", SExpr.var "cst", SExpr.var "cstInv", SExpr.var "low"])
      ∈ cxMulFromLowReq.resource := by
    rw [mulFromLowConst_resource_is_the_parse]; simp
  have h2 : ((kc.cliff : ℕ) : ℤ) = toI (SExpr.evalF cxDefs 64
      (cxCtxML dim b low cst cstInv)
      (SExpr.app "cliffMulFromLow"
        [SExpr.var "bits", SExpr.var "cst", SExpr.var "cstInv", SExpr.var "low"])) :=
    h _ _ hmem
  rw [← toI_of_natCast_eq (m := (mulFromLowCost b low cst cstInv).cliff) hcliff] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ AND THE CONTROL IS INHABITED — at `(3,2,3,3)` the true value is `85`, so `84` is REJECTED. -/
theorem mulFromLowConst_refutes_eightyfour :
    ¬ specCostOK cxMulFromLowReq cxDefs 64 (cxCtxML 64 3 2 3 3) { cliff := 84 } :=
  mulFromLowConst_refutes_a_wrong_clifford 64 3 2 3 3 (by norm_num) { cliff := 84 } (by decide)

/-- ⚠⚠⚠ **AND THE NARROWING IS LOAD-BEARING, PROVED AS A `¬`.**  `mulInPlaceConst`'s Clifford count
    at the same `(bits, cst, cstInv)` is `99`, `mulFromLowConst`'s at `low = 2` is `85`: a column
    that re-used the FULL-width `define` for the narrow gadget would be FALSE.  This is the negative
    control that the `low` in the `Σ` bound is not decorative — and, equivalently, that `low` really
    is BOUND in `cxCtxML` (a free `low` reads as `0` and would give `44`, not `85`). -/
theorem mulFromLowConst_refutes_the_full_width_clifford :
    ¬ specCostOK cxMulFromLowReq cxDefs 64 (cxCtxML 64 3 2 3 3)
        { cliff := (mulInPlaceCost 3 3 3).cliff } :=
  mulFromLowConst_refutes_a_wrong_clifford 64 3 2 3 3 (by norm_num)
    { cliff := (mulInPlaceCost 3 3 3).cliff } (by decide)

/-- …and the three numbers that verdict rests on, so they are not hearsay: the narrow Clifford
    count, the full-width one, and the `low = 0` reading a free name would have produced. -/
theorem mulFromLow_cliffords_at_three :
    (mulFromLowCost 3 2 3 3).cliff = 85 ∧ (mulInPlaceCost 3 3 3).cliff = 99
      ∧ (mulFromLowCost 3 0 3 3).cliff = 53
      ∧ (mulFromLowCost 3 2 3 3).toff = 30 ∧ (mulInPlaceCost 3 3 3).toff = 36 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · rw [mulFromLow_toff]
  · rw [mulInPlace_toff]

theorem mulInPlaceConst_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt cxGadgets [] 0 env
        (Circ.call "mulInPlaceConst"
          [.lit 3, .lit 3, .lit 3, .lit 0, .lit 4, .lit 8] MapExpr.idM))
      = none := rfl

theorem cosetPrepFromZero_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt cxGadgets [] 0 env
        (Circ.call "cosetPrepFromZero"
          [.lit 3, .lit 2, .lit 3, .lit 3, .lit 1, .lit 0, .lit 4, .lit 8] MapExpr.idM))
      = none := rfl

/-- ⚠⚠ THE MOVING CONSTANT REALLY MOVES, AND THE CLIFFORD COUNT REALLY DEPENDS ON IT.
    At `bits = 3, cst = 3` the three trips run at `3, 6, 4`, whose popcounts are `2, 2, 1` — NOT
    constant.  A proof that had used `cost_call_forRange_const` would have been about a circuit
    this one is not. -/
theorem the_moving_constant_moves :
    ((3 * 2 ^ 0) % 2 ^ 3, (3 * 2 ^ 1) % 2 ^ 3, (3 * 2 ^ 2) % 2 ^ 3) = (3, 6, 4)
      ∧ (popCount 3 3, popCount 6 3, popCount 4 3) = (2, 2, 1) :=
  ⟨by decide, by decide⟩

/-- …and the resulting sums are the numbers the circuit prices to at `bits = 3`:
    `mulAccConst(3,3)` is `46` Cliffords and `mulInPlaceConst(3,3,3)` is `46 + 9 + 44 = 99`. -/
theorem mul_cliffords_at_three :
    (mulAccConstCost 3 3).cliff = 46 ∧ (mulInPlaceCost 3 3 3).cliff = 99
      ∧ (mulInPlaceCost 3 3 3).toff = 36 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [mulInPlace_toff]

theorem mulInPlaceConst_at_seventeen_peels_reads_the_vector :
    Circ.cost? [] []
      (elabAt cxGadgets [] 17 []
        (Circ.call "mulInPlaceConst"
          [.lit 3, .lit 3, .lit 3, .lit 0, .lit 4, .lit 8] MapExpr.idM))
      = some { t := 252, toff := 36, cliff := 99 } := rfl

/-- ⚠⚠ **THE NUMBER MOVED WITH THE CIRCUIT.**  Before `00143407` this read
    `{ t := 294, toff := 42, cliff := 115 }`; the narrow first loop takes it to
    `{ t := 252, toff := 36, cliff := 101 }`.  `42 → 36` at `(bits, cm) = (3, 2)` is the first of
    the four widths that commit measured (`72→56`, `110→80`, `156→120` at `(4,2)/(5,2)/(6,3)`), and
    `2·b·(cm+b+1) = 2·3·6 = 36` is the new `toffCosetPrep`. -/
theorem cosetPrepFromZero_at_twenty_peels_reads_the_vector :
    Circ.cost? [] []
      (elabAt cxGadgets [] 20 []
        (Circ.call "cosetPrepFromZero"
          [.lit 3, .lit 2, .lit 3, .lit 3, .lit 1, .lit 0, .lit 4, .lit 8] MapExpr.idM))
      = some { t := 252, toff := 36, cliff := 101 } := rfl

/-- ★ …and the new closed form checked at a SECOND width, so the `cm` in the Toffoli column is a
    two-parameter fact and not one lucky point. -/
theorem cosetPrep_toff_at_two_widths :
    (cosetPrepCost 3 2 3 3 1).toff = 36 ∧ (cosetPrepCost 4 2 3 3 1).toff = 56 := by
  refine ⟨?_, ?_⟩ <;> rw [cosetPrep_toff]

end FormalRV.Audit.CainXu2026.ResourceProof

-- reparse-2026-08-29
