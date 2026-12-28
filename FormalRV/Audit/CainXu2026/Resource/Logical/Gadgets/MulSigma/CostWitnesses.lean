import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.Loops

/-!
# Cost of `mulInPlaceConst` and `cosetPrepFromZero`

The parsed definitions of the two gadgets, the cost of their circuits as closed forms, and the
pricing lemmas, at the full register width and at the width `low`. `MulSigma` matches these costs
with the printed resource lines.
-/

open FormalRV.QParamSpec.BasisCostAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.ResourceProof

-- `Binding` is the one that carries `ctxOf`; without it `cxCtx` below elaborates to an
--   `autoImplicit` and the whole file type-checks about nothing.  That is why
--   `autoImplicit` is off above — the same guard `FormalRV/Examples/MeasAdder/Gadgets.lean` sets,
--   for the same reason.
open FormalRV.QParamSpec
open FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Binding
open FormalRV.QParam.GateLang
open FormalRV.Audit.CainXu2026.ProgramProof
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisRail
  (binWeight wgt_eq_binWeight log_eq_of_pow_le draperPSum draperGSum draperCSum)

/-! ## §19 `mulInPlaceConst` and `cosetPrepFromZero` — the `Σ` over A *moving* constant

`Grover.cost_call_forRange_sum` prices the loop and `QParamEval.evalF_sum_nat` evaluates the
matching `Σ` in the `resource` line. The cell's constant is `(cst·2^i) mod 2^bits` in both sums, and
§19d matches them pointwise.

The chain.  `mulInPlaceConst → mulAccConst → ctrlAddConst → {cPrepMasked, relocAdder}` and
`accYSwapG → cxCascade`; then `cosetPrepFromZero → {hadamards, mulFromLowConst, addConstInto}`,
`mulFromLowConst → {mulAccConstLow, accYSwapG, mulAccConst}` and
`addConstInto → {cPrepConst, relocAdder}`.  Every leaf has a pricing lemma (§6b, §12e, §13f), so the
seven `*_elab_cost`s below are composition only. The parts marked `′` below are the narrow-loop
family of `mulFromLowConst`, which `cosetPrepFromZero` calls.

`mulAccConst`, `ctrlAddConst`, `addConstInto`, `cxCascade` and `accYSwapG` have no `spec`. They are
internal, like §15's nine carry-tree gadgets, and get pricing lemmas and no column.

The arithmetic is nonlinear, so `omega` does not apply. `toffMulAccConst(b)` is
`b · 2b`; the closed forms below are matched with `ring`, and every place a `Cost` field is compared
the comparison is against `(mulAccConstCost …).t` as an atom, never against an expanded product.
That is why `mulInPlaceCost` is spelled in terms of `mulAccConstCost` rather than in `b`. -/

/-! ### §19a The `*_defines` pins — `rfl` against `cxGadgets` -/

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

/-! #### §19a′ The `low`-wide family

`mulAccConstLow` / `mulFromLowConst` are a second family, not an edit to the first: `mulAccConst`
and `mulInPlaceConst` keep their full-width loops and every `mulInPlaceConst_*` theorem below is
untouched.  `cosetPrepFromZero` is the only caller that moved.

**Only the first of the two multiply-accumulates narrows**, and the artifact says so twice: the
circuit's third statement is still `mulAccConst(bits, …)` and the `define` `cliffMulFromLow` still
ends in `cliffMulAccConst(b, …)`.  A witness that narrowed both would be a different circuit; these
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

/-- The second call is `mulAccConst`, not `mulAccConstLow` — the narrowing is one-sided. -/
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

/-- The second statement is `mulFromLowConst`, and its `low` is bound to `cm`. -/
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

/-! ### §19b The cost witnesses

`mulAccConstCost` is spelled as the `Σ` `cost_call_forRange_sum` returns, field by field, so
§19c's loop step is a rewrite and not an arithmetic identity.  The closed forms it satisfies are
proved separately (`mulAcc_t`/`mulAcc_toff`), because the `toffoli` line is `b · 2b` and the
`clifford` line has no closed form: it is a popcount sum over a moving constant. -/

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

/-- `3·b`, not `3·bits` in the abstract: `accYSwapG` is three `cxCascade`s of `bits` `CX`s. -/
def accSwapCost (b : Nat) : Cost := { cliff := 3 * b }

/-- Spelled in `mulAccConstCost`, not in `b`.  Every comparison below then has
    `(mulAccConstCost …).t` as an atom and stays linear; expanded it would be `b·2b` and `omega`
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

/-! #### §19b′ The `low`-wide cost witnesses

Note the `b` in `popCount _ b` does not narrow — only the range does.  That is exactly what
`cliffMulAccConstLow`'s `Σ i < low` says, and getting the pair the wrong way round is precisely the
transcription error the circuit and spec halves would never catch separately. -/

/-- The `low`-wide twin of `mulAccConstCost`: the same cell (`mulAccCell`), a shorter range. -/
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

/-- The second summand is `mulAccConstCost`, at the full width `b`.  After `accYSwapG` the source
    register holds `cst·x mod 2^b`, which is full width; only the first loop may narrow. -/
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

/-- At `low = bits` the narrow family is the full one, so `low` is bound in the context. -/
theorem mulFromLow_at_full_width_is_mulInPlace (b cst cstInv : Nat) :
    mulFromLowCost b b cst cstInv = mulInPlaceCost b cst cstInv := by
  first
    | rfl

/-- `cosetPrepFromZero` now runs `mulFromLowConst` at `low = cm`, so `cm` enters the Toffoli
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

/-! ### §19c The pricing lemmas -/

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
      (MapExpr.gen (.var "#i")) rfl cv bv (by simpa using! hcE) (by simpa using! hbE))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (relocAdder_elab_cost (aenv := aenv) eenv lenv f _ _ _
        (MapExpr.gen (.var "#i")) rfl bv (by simpa using! hbE))
      (cPrepMasked_elab_cost (aenv := aenv) eenv lenv (f + 5) _ _ _ _
        (MapExpr.gen (.var "#i")) rfl cv bv (by simpa using! hcE) (by simpa using! hbE)))) ?_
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
      (MapExpr.gen (.var "#i")) rfl cv bv (by simpa using! hcE) (by simpa using! hbE))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (relocAdder_elab_cost (aenv := aenv) eenv lenv f _ _ _
        (MapExpr.gen (.var "#i")) rfl bv (by simpa using! hbE))
      (cPrepConst_elab_cost (aenv := aenv) eenv lenv (f + 5) _ _ _
        (MapExpr.gen (.var "#i")) rfl cv bv (by simpa using! hcE) (by simpa using! hbE)))) ?_
  simp only [Option.some_inj, ctrlAddConstCost, cPrepConstCost, relocAdderCost,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

/-- **The moving constant.**  Trip `i` runs `ctrlAddConst` at `(cst·2^i) mod 2^bits`, so the
    cell's Clifford count changes with the index and `cost_call_forRange_const` does not apply.
    `cost_call_forRange_sum` does, and the summand is `mulAccCell` — the same function §19d shows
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
      (by simpa using! hbE) (by simp [nexpr_eval, hbE, hcE])
  have hloop := FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_sum
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 12) hfind
    [bitsE, cstE, srcE, accE, addE] hm rfl hsub (mulAccCell bv cv) hcell
  rw [show ((GExpr.lit (bitsE.eval eenv aenv)).eval eenv aenv
              - (GExpr.lit 0).eval eenv aenv) = bv from by simpa using! hbE] at hloop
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
    [nE, cSE, cBE, tSE, tBE] hm rfl hsub { cliff := 1 } nv (by simpa using! hnE)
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
      (MapExpr.gen (.var "#i")) rfl bv (by simpa using! hbE))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (cxCascade_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl bv (by simpa using! hbE))
      (cxCascade_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl bv (by simpa using! hbE)))) ?_
  simp only [Option.some_inj, accSwapCost, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq,
    Cost.mk.injEq]
  and_intros <;> first | trivial | omega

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
      (MapExpr.gen (.var "#i")) rfl bv cv (by simpa using! hbE) (by simpa using! hcE))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (accYSwapG_elab_cost (aenv := aenv) eenv lenv (f + 8) _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl bv (by simpa using! hbE))
      (mulAccConst_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl bv ((2 ^ bv - civ) % 2 ^ bv)
        (by simpa using! hbE) (by simp [nexpr_eval, hbE, hiE])))) ?_
  simp only [Option.some_inj, mulInPlaceCost, accSwapCost, mulAcc_rot, mulAcc_meas,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

/-! #### §19c′ The `low`-wide pricing lemmas — no new rule

The bound expression is `low` rather than `bits`; the cell is the same `ctrlAddConst` at the same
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
      (by simpa using! hbE) (by simp [nexpr_eval, hbE, hcE])
  have hloop := FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_sum
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 12) hfind
    [bitsE, lowE, cstE, srcE, accE, addE] hm rfl hsub (mulAccCell bv cv) hcell
  rw [show ((GExpr.lit (lowE.eval eenv aenv)).eval eenv aenv
              - (GExpr.lit 0).eval eenv aenv) = lv from by simpa using! hlE] at hloop
  show (elabAt cxGadgets aenv (f + 12 + 2) eenv
    (Circ.call "mulAccConstLow" [bitsE, lowE, cstE, srcE, accE, addE] m)).costN? 0 lenv aenv = _
  rw [hloop]
  rfl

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
      (by simpa using! hbE) (by simpa using! hlE) (by simpa using! hcE))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (accYSwapG_elab_cost (aenv := aenv) eenv lenv (f + 8) _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl bv (by simpa using! hbE))
      (mulAccConst_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl bv ((2 ^ bv - civ) % 2 ^ bv)
        (by simpa using! hbE) (by simp [nexpr_eval, hbE, hiE])))) ?_
  simp only [Option.some_inj, mulFromLowCost, accSwapCost, mulAccLow_rot, mulAccLow_meas,
    mulAcc_rot, mulAcc_meas, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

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
      (MapExpr.gen (.var "#i")) rfl cmv (by simpa using! hcmE))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (mulFromLowConst_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl bv cmv nv niv
        (by simpa using! hbE) (by simpa using! hcmE) (by simpa using! hnE) (by simpa using! hiE))
      (addConstInto_elab_cost (aenv := aenv) eenv lenv (f + 5) _ _ _ _
        (MapExpr.gen (.var "#i")) rfl bv kv (by simpa using! hbE) (by simpa using! hkE)))) ?_
  simp only [Option.some_inj, cosetPrepCost, hadamardsCost, mulFromLowCost, ctrlAddConstCost,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

end FormalRV.Audit.CainXu2026.ResourceProof
