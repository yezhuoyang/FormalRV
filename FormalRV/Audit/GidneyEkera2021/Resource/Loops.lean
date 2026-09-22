/-
  FormalRV.Audit.GidneyEkera2021.Resource.Loops — §14-§18: **THE Σ COLUMNS.**

  * §14 `mulInPlaceConst` — the first POPCOUNT-Σ, and the first six-level call descent.  Ends with
        §14j, the RETRACTION of the `cosetPrepFromZero` column.
  * §15 `unaryQROMSegCoh` — the first genuinely RECURSIVE column in this tree.
  * §16 `mulFromLowConst` — the narrow-loop family, the column §14j said was missing.
  * §17 `cosetPrepFromZero` — the retracted column, RE-CLOSED against the current artifact.
  * §18 `gIdealIQFT` — two nested varying-cell loops, and the first `rot` column in this lane.

  Split out of `GidneyEkera2021/ResourceProof.lean` on 2026-08-26; content byte-identical.

  ⚠ §14j's retraction text is load-bearing and is preserved verbatim: it is the record of a column
  that was asserted, refuted, and then re-closed by §17 against a MOVED artifact.
-/
import FormalRV.Audit.GidneyEkera2021.Resource.Status
open FormalRV.QParamSpec.BasisCostAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.ResourceProof

-- ⚠ `Binding` carries `ctxOf`; without it `geCtx` below elaborates to an `autoImplicit` and the
--   whole file type-checks about nothing.  That is why `autoImplicit` is OFF above.
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

/-! ## §14 ★★★★★★ `mulInPlaceConst` — THE FIRST **POPCOUNT-Σ** COLUMN IN THIS LANE, AND THE FIRST
    SIX-LEVEL CALL DESCENT

⚠⚠ §10.5 RECORDS THIS UNIT AS ONE OF THE TEN OPEN, GROUPED WITH `cosetPrepFromZero` UNDER
"composite".  That grouping is by SYMPTOM.  The CAUSE here is two things at once, and neither is a
missing rule:

  1. **the descent is six levels deep** —
     `mulInPlaceConst → mulAccConst → ctrlAddConst → {cPrepMasked, relocAdder → relocMajChain →
     cuccaroMAJ}` — one level deeper than §11's four, and
  2. **the loop cell's cost depends on the trip index through a POPCOUNT of a constant that MOVES
     WITH THE INDEX**: trip `i` prepares the constant `(cst·2^i) mod 2^bits`, whose Hamming weight
     is a different number at every `i`.  `cost_unrollAsc_const` cannot see it; `cost_unrollAsc_sum`
     can, and `Grover.sum_bitmask` is what turns the `if testBit … then 1 else 0` cell into `popcN`.

★ THE PRECEDENT IS `FormalRV/Arithmetic/Corpus/CorpusArithResourceCuccaro.lean` §1/§4
(`popc_value_gen`, `ccPrepC_cost_G`) and this section copies its two shapes.  ⚠ IT IS **NOT**
IMPORTED, and could not be: the Cuccaro corpus declares `popc(n, x)` while `60_GE2021.prog`
declares `popCount(x, n)` — the SAME function with its arguments the other way round — so the
`hlk` hypothesis of `popc_value_gen` is unmeetable here.  `popCount_value` below is the same
recipe re-spent at this lane's argument order, which is a transcription cost and is said rather
than hidden.

## ★★ THE NUMBER, MEASURED BEFORE ANYTHING WAS PROVED

At `bits = 3, cst = 3, cstInv = 3` (a genuine inverse pair: `3·3 = 9 ≡ 1 mod 8`) the elaborated
circuit prices to `{ t := 252, toff := 36, cliff := 99 }`, and the parsed `resource` block
evaluates to the same three numbers:

  * `toffMulInPlace(3) = 2·(3·(2·3)) = 36`, `t = 7·36 = 252`;
  * `cliffMulInPlace(3,3,3) = cliffMulAccConst(3,3) + 9 + cliffMulAccConst(3,5)`
    `= (16+16+14) + 9 + (16+14+14) = 46 + 9 + 44 = 99`.

**THE SPEC LINE WAS NOT ADJUSTED TO FIT A PROOF** — it is the artifact as shipped, and the
agreement is what §14g pins.

## ⚠ `Circ.cost?` PRICES BY CONSTRUCTOR, SO ONLY `bits`, `cst` AND `cstInv` ARE CONSTRAINED

`regBase`, `accBase` and `addBase` are universally quantified in every lemma below.  That is
measured content and not laxity: no wire index can move the vector.  The `requires` conjuncts that
separate the three registers are the SPEC half's business (`specTriple`), not this column's. -/

/-! ### §14a THE CONTEXT — `bits`, `cst`, `cstInv`

⚠ `mulInPlaceConst`'s `resource` line reads its OWN parameter names.  A context missing `cstInv`
would evaluate that name to `0` (`specFreeName` vacuity) and `cliffMulInPlace` would silently be a
column about `(2^bits − 0) % 2^bits = 0`, i.e. about a popcount of ZERO. -/
noncomputable def geCtxMul (dim bits cst cstInv : Nat) : Ctx :=
  ctxOf geTopReq dim [("bits", bits), ("cst", cst), ("cstInv", cstInv)]

theorem geCtxMul_vars (dim bits cst cstInv : Nat) :
    (geCtxMul dim bits cst cstInv).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("bits", ((bits : ℕ) : ℂ)), ("cst", ((cst : ℕ) : ℂ)),
       ("cstInv", ((cstInv : ℕ) : ℂ))] := rfl

theorem look_mbits (dim bits cst cstInv : Nat) :
    (geCtxMul dim bits cst cstInv).lookupVar "bits" = ((bits : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxMul_vars]

theorem look_mcst (dim bits cst cstInv : Nat) :
    (geCtxMul dim bits cst cstInv).lookupVar "cst" = ((cst : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxMul_vars]

theorem look_mcstInv (dim bits cst cstInv : Nat) :
    (geCtxMul dim bits cst cstInv).lookupVar "cstInv" = ((cstInv : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxMul_vars]

/-! ### §14b THE `*_defines` PINS — `rfl` AGAINST `geGadgets`

⚠ Every one of these was `#eval`'d off the artifact before it was written down.  `@ id()` parses to
`MapExpr.gen (.var "#i")`, not `MapExpr.idM`, which is why the call arms below say so. -/

theorem cPrepMasked_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "cPrepMasked" = some d
      ∧ d.params = ["ctrlIdx", "addBase", "cst", "n"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0) (.var "n")
            (Circ.ite (GPred.testBit (.var "cst") (.var "i"))
              (Circ.CX (.var "ctrlIdx") (GExpr.add (.var "addBase") (.var "i")))
              Circ.skip) :=
  ⟨_, rfl, rfl, rfl⟩

theorem cPrepConst_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "cPrepConst" = some d
      ∧ d.params = ["addBase", "cst", "n"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0) (.var "n")
            (Circ.ite (GPred.testBit (.var "cst") (.var "i"))
              (Circ.X (GExpr.add (.var "addBase") (.var "i")))
              Circ.skip) :=
  ⟨_, rfl, rfl, rfl⟩

theorem cxCascade_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "cxCascade" = some d
      ∧ d.params = ["n", "cStride", "cBase", "tStride", "tBase"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0) (.var "n")
            (Circ.CX (GExpr.add (.var "cBase") (GExpr.mul (.var "cStride") (.var "i")))
                     (GExpr.add (.var "tBase") (GExpr.mul (.var "tStride") (.var "i")))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem accYSwapG_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "accYSwapG" = some d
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

theorem ctrlAddConst_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "ctrlAddConst" = some d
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
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "addConstInto" = some d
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
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "mulAccConst" = some d
      ∧ d.params = ["bits", "cst", "srcBase", "accBase", "addBase"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0) (.var "bits")
            (Circ.call "ctrlAddConst"
              [.var "bits",
               GExpr.mod (GExpr.mul (.var "cst") (GExpr.pow (.lit 2) (.var "i")))
                         (GExpr.pow (.lit 2) (.var "bits")),
               GExpr.add (.var "srcBase") (.var "i"),
               .var "accBase", .var "addBase"]
              (MapExpr.gen (.var "#i"))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem mulInPlaceConst_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "mulInPlaceConst" = some d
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

-- ⚠⚠⚠ RETRACTED 2026-08-25 — see §14j.  `60_GE2021.prog` moved under this column at commit
-- 50b5e466 and every line below is FALSE against the artifact as it now parses.
-- theorem cosetPrepFromZero_defines :
--     ∃ d : GadgetDef, GadgetEnv.find geGadgets "cosetPrepFromZero" = some d
--       ∧ d.params = ["bits", "cm", "N", "Ninv", "k", "regBase", "accBase", "addBase"]
--       ∧ d.body =
--           Circ.seq
--             (Circ.call "hadamards" [.var "regBase", .var "cm"] (MapExpr.gen (.var "#i")))
--             (Circ.seq
--               (Circ.call "mulInPlaceConst"
--                 [.var "bits", .var "N", .var "Ninv", .var "regBase", .var "accBase",
--                  .var "addBase"]
--                 (MapExpr.gen (.var "#i")))
--               (Circ.call "addConstInto"
--                 [.var "bits", .var "k", .var "regBase", .var "addBase"]
--                 (MapExpr.gen (.var "#i")))) :=
--   ⟨_, rfl, rfl, rfl⟩

/-! ### §14c THE COST WITNESSES — read off the FROZEN leaf costs, and SPELLED to match the spec

⚠ THE SPELLING IS LOAD-BEARING, and §11f already paid for learning it: `toff` is written
`2 * (bits * (2 * bits))` and NOT `4 * bits^2` because that is the ORDER the `define` chain
`toffMulInPlace → toffMulAccConst → toffRelocAdder` evaluates in. -/

/-- one `CX` per SET bit of `cst` in the low `n` positions — the bitmask loop. -/
def cPrepCost (cst n : Nat) : Cost := { cliff := FormalRV.QParamSpec.BasisCostAlgebra.popcN cst n }

def cxCascadeCost (n : Nat) : Cost := { cliff := n }

def accYSwapCost (n : Nat) : Cost := { cliff := 3 * n }

/-- `cPrepMasked ⨾ relocAdder ⨾ cPrepMasked` — the mask is paid TWICE, which is where the
    `2 * popCount` in `cliffCtrlAddConst` comes from. -/
def ctrlAddConstCost (bits cst : Nat) : Cost :=
  { t := 14 * bits, toff := 2 * bits,
    cliff := 2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN cst bits + 4 * bits }

/-- ★★ **THE NON-CONSTANT CELL, AS A ℕ.**  Trip `i` prepares `(cst·2^i) mod 2^bits`, so the
    Clifford count of `mulAccConst` is a Σ over a popcount whose ARGUMENT moves with the index.
    This is exactly the `.prog`'s `cliffMulAccConst`, spelled in ℕ. -/
def mulAccCliffN (bits cst : Nat) : Nat :=
  ∑ i ∈ Finset.range bits,
    (2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN ((cst * 2 ^ i) % 2 ^ bits) bits + 4 * bits)

def mulAccConstCost (bits cst : Nat) : Cost :=
  { t := 7 * (bits * (2 * bits)), toff := bits * (2 * bits), cliff := mulAccCliffN bits cst }

def mulInPlaceCliffN (bits cst cstInv : Nat) : Nat :=
  mulAccCliffN bits cst + 3 * bits + mulAccCliffN bits ((2 ^ bits - cstInv) % 2 ^ bits)

def mulInPlaceCost (bits cst cstInv : Nat) : Cost :=
  { t := 7 * (2 * (bits * (2 * bits))), toff := 2 * (bits * (2 * bits)),
    cliff := mulInPlaceCliffN bits cst cstInv }

def addConstIntoCost (bits cst : Nat) : Cost :=
  { t := 14 * bits, toff := 2 * bits,
    cliff := 2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN cst bits + 4 * bits }

def cosetPrepCost (bits cm nn ninv kk : Nat) : Cost :=
  { t := 7 * (2 * (bits * (2 * bits)) + 2 * bits),
    toff := 2 * (bits * (2 * bits)) + 2 * bits,
    cliff := cm + mulInPlaceCliffN bits nn ninv
             + (2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN kk bits + 4 * bits) }

/-! ### §14d THE PRICING LEMMAS — on the ELABORATED CALL, six levels down

★ Each is stated at TWO environments (`eenv` for elaboration, `lenv` for pricing) exactly as §11's
family is, which is what lets the loop rules instantiate them directly — the hole
`CostEnvCongr.costN?_env_congr` was built to patch does not open here. -/

/-- ★★★★ **THE BITMASK LEAF.**  `elabAt` decides `(cst >> i) % 2 = 1` at ELABORATION time, so cell
`i` is EITHER a `CX` OR `Circ.skip` — a VARYING cell.  `cost_unrollAsc_const` genuinely does not
apply: at `cst = 5` cell `0` costs a Clifford and cell `1` costs nothing.  `sum_bitmask` is the
arithmetic that turns the componentwise answer into `popcN`. -/
theorem cPrepMasked_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (ctrlE addBaseE cstE nE : GExpr) (m : MapExpr) (hm : m.isId = true) (cstv nv : Nat)
    (hcst : cstE.eval eenv aenv = cstv) (hnE : nE.eval eenv aenv = nv) :
    (elabAt geGadgets aenv (f + 4) eenv
        (Circ.call "cPrepMasked" [ctrlE, addBaseE, cstE, nE] m)).costN? 0 lenv aenv
      = some (cPrepCost cstv nv) := by
  subst hcst; subst hnE
  obtain ⟨d, hfind, hparams, hbody⟩ := cPrepMasked_defines
  have hsub : d.body.substE (d.params.zip
      ([ctrlE, addBaseE, cstE, nE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "i" (.lit 0) (.lit (nE.eval eenv aenv))
          (Circ.ite (GPred.testBit (.lit (cstE.eval eenv aenv)) (.var "i"))
            (Circ.CX (.lit (ctrlE.eval eenv aenv))
                     (GExpr.add (.lit (addBaseE.eval eenv aenv)) (.var "i")))
            Circ.skip) := by
    rw [hparams, hbody]; rfl
  have hcell : ∀ k : Nat,
      (elabAt geGadgets aenv (f + 2) (("i", (0 : Nat) + k) :: eenv)
        (Circ.ite (GPred.testBit (.lit (cstE.eval eenv aenv)) (.var "i"))
          (Circ.CX (.lit (ctrlE.eval eenv aenv))
                   (GExpr.add (.lit (addBaseE.eval eenv aenv)) (.var "i")))
          Circ.skip)).costN? 0 lenv aenv
      = some ({ cliff := if Nat.testBit (cstE.eval eenv aenv) k then 1 else 0 } : Cost) := by
    intro k
    rw [Nat.zero_add]
    by_cases h : Nat.testBit (cstE.eval eenv aenv) k
    · rw [if_pos h,
        FormalRV.QParam.elab_ite_true (genv := geGadgets) (aenv := aenv) (f := f + 1)
          (env := (("i", k) :: eenv))
          (show (GPred.testBit (GExpr.lit (cstE.eval eenv aenv)) (GExpr.var "i")).eval
              (("i", k) :: eenv) aenv = true from h) _ _]
      rfl
    · rw [if_neg h,
        FormalRV.QParam.elab_ite_false (genv := geGadgets) (aenv := aenv) (f := f + 1)
          (env := (("i", k) :: eenv))
          (show (GPred.testBit (GExpr.lit (cstE.eval eenv aenv)) (GExpr.var "i")).eval
              (("i", k) :: eenv) aenv = false from by simpa using h) _ _]
      rfl
  show (elabAt geGadgets aenv (f + 2 + 2) eenv
    (Circ.call "cPrepMasked" [ctrlE, addBaseE, cstE, nE] m)).costN? 0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_sum
    (genv := geGadgets) (aenv := aenv) eenv lenv (f + 2) hfind
    [ctrlE, addBaseE, cstE, nE] hm rfl hsub
    (fun k => ({ cliff := if Nat.testBit (cstE.eval eenv aenv) k then 1 else 0 } : Cost))
    hcell) ?_
  have htrip : (GExpr.lit (nE.eval eenv aenv)).eval eenv aenv
      - (GExpr.lit 0).eval eenv aenv = nE.eval eenv aenv := by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  rw [htrip]
  simp only [Option.some_inj, cPrepCost, Cost.mk.injEq]
  refine ⟨by simp, by simp, ?_, by simp, by simp⟩
  simpa using
    FormalRV.QParamSpec.BasisCostAlgebra.sum_bitmask (cstE.eval eenv aenv) 1 (nE.eval eenv aenv)

/-- ★ The SAME loop with `X` instead of `CX` — `addConstInto`'s constant is not controlled.
    ⚠ The two leaves are separate theorems on purpose: they price the same but they are different
    circuits, and a shared lemma would have had to quantify over the gate constructor. -/
theorem cPrepConst_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (addBaseE cstE nE : GExpr) (m : MapExpr) (hm : m.isId = true) (cstv nv : Nat)
    (hcst : cstE.eval eenv aenv = cstv) (hnE : nE.eval eenv aenv = nv) :
    (elabAt geGadgets aenv (f + 4) eenv
        (Circ.call "cPrepConst" [addBaseE, cstE, nE] m)).costN? 0 lenv aenv
      = some (cPrepCost cstv nv) := by
  subst hcst; subst hnE
  obtain ⟨d, hfind, hparams, hbody⟩ := cPrepConst_defines
  have hsub : d.body.substE (d.params.zip
      ([addBaseE, cstE, nE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "i" (.lit 0) (.lit (nE.eval eenv aenv))
          (Circ.ite (GPred.testBit (.lit (cstE.eval eenv aenv)) (.var "i"))
            (Circ.X (GExpr.add (.lit (addBaseE.eval eenv aenv)) (.var "i")))
            Circ.skip) := by
    rw [hparams, hbody]; rfl
  have hcell : ∀ k : Nat,
      (elabAt geGadgets aenv (f + 2) (("i", (0 : Nat) + k) :: eenv)
        (Circ.ite (GPred.testBit (.lit (cstE.eval eenv aenv)) (.var "i"))
          (Circ.X (GExpr.add (.lit (addBaseE.eval eenv aenv)) (.var "i")))
          Circ.skip)).costN? 0 lenv aenv
      = some ({ cliff := if Nat.testBit (cstE.eval eenv aenv) k then 1 else 0 } : Cost) := by
    intro k
    rw [Nat.zero_add]
    by_cases h : Nat.testBit (cstE.eval eenv aenv) k
    · rw [if_pos h,
        FormalRV.QParam.elab_ite_true (genv := geGadgets) (aenv := aenv) (f := f + 1)
          (env := (("i", k) :: eenv))
          (show (GPred.testBit (GExpr.lit (cstE.eval eenv aenv)) (GExpr.var "i")).eval
              (("i", k) :: eenv) aenv = true from h) _ _]
      rfl
    · rw [if_neg h,
        FormalRV.QParam.elab_ite_false (genv := geGadgets) (aenv := aenv) (f := f + 1)
          (env := (("i", k) :: eenv))
          (show (GPred.testBit (GExpr.lit (cstE.eval eenv aenv)) (GExpr.var "i")).eval
              (("i", k) :: eenv) aenv = false from by simpa using h) _ _]
      rfl
  show (elabAt geGadgets aenv (f + 2 + 2) eenv
    (Circ.call "cPrepConst" [addBaseE, cstE, nE] m)).costN? 0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_sum
    (genv := geGadgets) (aenv := aenv) eenv lenv (f + 2) hfind
    [addBaseE, cstE, nE] hm rfl hsub
    (fun k => ({ cliff := if Nat.testBit (cstE.eval eenv aenv) k then 1 else 0 } : Cost))
    hcell) ?_
  have htrip : (GExpr.lit (nE.eval eenv aenv)).eval eenv aenv
      - (GExpr.lit 0).eval eenv aenv = nE.eval eenv aenv := by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  rw [htrip]
  simp only [Option.some_inj, cPrepCost, Cost.mk.injEq]
  refine ⟨by simp, by simp, ?_, by simp, by simp⟩
  simpa using
    FormalRV.QParamSpec.BasisCostAlgebra.sum_bitmask (cstE.eval eenv aenv) 1 (nE.eval eenv aenv)

theorem cxCascade_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE cStrideE cBaseE tStrideE tBaseE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv : Nat)
    (hnE : nE.eval eenv aenv = nv) :
    (elabAt geGadgets aenv (f + 3) eenv
        (Circ.call "cxCascade" [nE, cStrideE, cBaseE, tStrideE, tBaseE] m)).costN? 0 lenv aenv
      = some (cxCascadeCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := cxCascade_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, cStrideE, cBaseE, tStrideE, tBaseE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "i" (.lit 0) (.lit (nE.eval eenv aenv))
          (Circ.CX (GExpr.add (.lit (cBaseE.eval eenv aenv))
                     (GExpr.mul (.lit (cStrideE.eval eenv aenv)) (.var "i")))
                   (GExpr.add (.lit (tBaseE.eval eenv aenv))
                     (GExpr.mul (.lit (tStrideE.eval eenv aenv)) (.var "i")))) := by
    rw [hparams, hbody]; rfl
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_const
    (genv := geGadgets) (aenv := aenv) eenv lenv (f + 1) hfind
    [nE, cStrideE, cBaseE, tStrideE, tBaseE] hm rfl hsub ({ cliff := 1 } : Cost) nv
    (by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hnE) (fun k => rfl)) ?_
  simp only [Option.some_inj, cxCascadeCost, Cost.mk.injEq]
  and_intros <;> omega

theorem accYSwapG_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE aBaseE aStrideE yBaseE yStrideE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv : Nat)
    (hnE : bitsE.eval eenv aenv = nv) :
    (elabAt geGadgets aenv (f + 6) eenv
        (Circ.call "accYSwapG" [bitsE, aBaseE, aStrideE, yBaseE, yStrideE] m)).costN? 0 lenv aenv
      = some (accYSwapCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := accYSwapG_defines
  have hsub : d.body.substE (d.params.zip
      ([bitsE, aBaseE, aStrideE, yBaseE, yStrideE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "cxCascade"
            [.lit (bitsE.eval eenv aenv), .lit (aStrideE.eval eenv aenv),
             .lit (aBaseE.eval eenv aenv), .lit (yStrideE.eval eenv aenv),
             .lit (yBaseE.eval eenv aenv)]
            (MapExpr.gen (.var "#i")))
          (Circ.seq
            (Circ.call "cxCascade"
              [.lit (bitsE.eval eenv aenv), .lit (yStrideE.eval eenv aenv),
               .lit (yBaseE.eval eenv aenv), .lit (aStrideE.eval eenv aenv),
               .lit (aBaseE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))
            (Circ.call "cxCascade"
              [.lit (bitsE.eval eenv aenv), .lit (aStrideE.eval eenv aenv),
               .lit (aBaseE.eval eenv aenv), .lit (yStrideE.eval eenv aenv),
               .lit (yBaseE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 5 + 1) eenv
    (Circ.call "accYSwapG" [bitsE, aBaseE, aStrideE, yBaseE, yStrideE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 5) eenv hfind
        [bitsE, aBaseE, aStrideE, yBaseE, yStrideE] hm, hsub,
      show f + 5 = f + 4 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 4 = f + 3 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cxCascade_elab_cost eenv lenv (f + 1) _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl nv
      (by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hnE))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (cxCascade_elab_cost eenv lenv f _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl nv
        (by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hnE))
      (cxCascade_elab_cost eenv lenv f _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl nv
        (by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hnE)))) ?_
  simp only [Option.some_inj, accYSwapCost, cxCascadeCost,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

/-- ★★★★★ **THE SIXTH LEVEL.**  `ctrlAddConst` is where the popcount leaf and §11's four-level
`relocAdder` meet; everything above it is a loop over this vector. -/
theorem ctrlAddConst_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE cstE ctrlIdxE accBaseE addBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (bits cst : Nat)
    (hbits : bitsE.eval eenv aenv = bits) (hcst : cstE.eval eenv aenv = cst) :
    (elabAt geGadgets aenv (f + 12) eenv
        (Circ.call "ctrlAddConst" [bitsE, cstE, ctrlIdxE, accBaseE, addBaseE] m)).costN?
        0 lenv aenv
      = some (ctrlAddConstCost bits cst) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := ctrlAddConst_defines
  have hsub : d.body.substE (d.params.zip
      ([bitsE, cstE, ctrlIdxE, accBaseE, addBaseE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "cPrepMasked"
            [.lit (ctrlIdxE.eval eenv aenv), .lit (addBaseE.eval eenv aenv),
             .lit (cstE.eval eenv aenv), .lit (bitsE.eval eenv aenv)]
            (MapExpr.gen (.var "#i")))
          (Circ.seq
            (Circ.call "relocAdder"
              [.lit (bitsE.eval eenv aenv), .lit (accBaseE.eval eenv aenv),
               .lit (addBaseE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))
            (Circ.call "cPrepMasked"
              [.lit (ctrlIdxE.eval eenv aenv), .lit (addBaseE.eval eenv aenv),
               .lit (cstE.eval eenv aenv), .lit (bitsE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 11 + 1) eenv
    (Circ.call "ctrlAddConst" [bitsE, cstE, ctrlIdxE, accBaseE, addBaseE] m)).costN?
      0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 11) eenv hfind
        [bitsE, cstE, ctrlIdxE, accBaseE, addBaseE] hm, hsub,
      show f + 11 = f + 10 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 10 = f + 9 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cPrepMasked_elab_cost eenv lenv (f + 6) _ _ _ _ (MapExpr.gen (.var "#i")) rfl cst bits
      (by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hcst) (by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hbits))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (relocAdder_elab_cost eenv lenv f _ _ _ (MapExpr.gen (.var "#i")) rfl bits
        (by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hbits))
      (cPrepMasked_elab_cost eenv lenv (f + 5) _ _ _ _ (MapExpr.gen (.var "#i")) rfl cst bits
        (by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hcst) (by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hbits)))) ?_
  simp only [Option.some_inj, ctrlAddConstCost, cPrepCost, relocAdderCost,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

/-- The same three-part body with `cPrepConst` — `addConstInto`'s constant is not controlled. -/
theorem addConstInto_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE cstE accBaseE addBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (bits cst : Nat)
    (hbits : bitsE.eval eenv aenv = bits) (hcst : cstE.eval eenv aenv = cst) :
    (elabAt geGadgets aenv (f + 12) eenv
        (Circ.call "addConstInto" [bitsE, cstE, accBaseE, addBaseE] m)).costN? 0 lenv aenv
      = some (addConstIntoCost bits cst) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := addConstInto_defines
  have hsub : d.body.substE (d.params.zip
      ([bitsE, cstE, accBaseE, addBaseE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "cPrepConst"
            [.lit (addBaseE.eval eenv aenv), .lit (cstE.eval eenv aenv),
             .lit (bitsE.eval eenv aenv)]
            (MapExpr.gen (.var "#i")))
          (Circ.seq
            (Circ.call "relocAdder"
              [.lit (bitsE.eval eenv aenv), .lit (accBaseE.eval eenv aenv),
               .lit (addBaseE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))
            (Circ.call "cPrepConst"
              [.lit (addBaseE.eval eenv aenv), .lit (cstE.eval eenv aenv),
               .lit (bitsE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 11 + 1) eenv
    (Circ.call "addConstInto" [bitsE, cstE, accBaseE, addBaseE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 11) eenv hfind
        [bitsE, cstE, accBaseE, addBaseE] hm, hsub,
      show f + 11 = f + 10 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 10 = f + 9 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cPrepConst_elab_cost eenv lenv (f + 6) _ _ _ (MapExpr.gen (.var "#i")) rfl cst bits
      (by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hcst) (by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hbits))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (relocAdder_elab_cost eenv lenv f _ _ _ (MapExpr.gen (.var "#i")) rfl bits
        (by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hbits))
      (cPrepConst_elab_cost eenv lenv (f + 5) _ _ _ (MapExpr.gen (.var "#i")) rfl cst bits
        (by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hcst) (by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hbits)))) ?_
  simp only [Option.some_inj, addConstIntoCost, cPrepCost, relocAdderCost,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

/-- ★★★★★★ **THE VARYING-CELL LOOP.**  Trip `i` calls `ctrlAddConst` at the constant
`(cst·2^i) mod 2^bits`, so `cost_unrollAsc_const` cannot apply and `cost_call_forRange_sum` is what
walks it. -/
theorem mulAccConst_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE cstE srcBaseE accBaseE addBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (bits cst : Nat)
    (hbits : bitsE.eval eenv aenv = bits) (hcst : cstE.eval eenv aenv = cst) :
    (elabAt geGadgets aenv (f + 14) eenv
        (Circ.call "mulAccConst" [bitsE, cstE, srcBaseE, accBaseE, addBaseE] m)).costN?
        0 lenv aenv
      = some (mulAccConstCost bits cst) := by
  subst hbits; subst hcst
  obtain ⟨d, hfind, hparams, hbody⟩ := mulAccConst_defines
  have hsub : d.body.substE (d.params.zip
      ([bitsE, cstE, srcBaseE, accBaseE, addBaseE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "i" (.lit 0) (.lit (bitsE.eval eenv aenv))
          (Circ.call "ctrlAddConst"
            [.lit (bitsE.eval eenv aenv),
             GExpr.mod (GExpr.mul (.lit (cstE.eval eenv aenv))
                                  (GExpr.pow (.lit 2) (.var "i")))
                       (GExpr.pow (.lit 2) (.lit (bitsE.eval eenv aenv))),
             GExpr.add (.lit (srcBaseE.eval eenv aenv)) (.var "i"),
             .lit (accBaseE.eval eenv aenv), .lit (addBaseE.eval eenv aenv)]
            (MapExpr.gen (.var "#i"))) := by
    rw [hparams, hbody]; rfl
  have hcell : ∀ k : Nat,
      (elabAt geGadgets aenv (f + 12) (("i", (0 : Nat) + k) :: eenv)
        (Circ.call "ctrlAddConst"
          [.lit (bitsE.eval eenv aenv),
           GExpr.mod (GExpr.mul (.lit (cstE.eval eenv aenv))
                                (GExpr.pow (.lit 2) (.var "i")))
                     (GExpr.pow (.lit 2) (.lit (bitsE.eval eenv aenv))),
           GExpr.add (.lit (srcBaseE.eval eenv aenv)) (.var "i"),
           .lit (accBaseE.eval eenv aenv), .lit (addBaseE.eval eenv aenv)]
          (MapExpr.gen (.var "#i")))).costN? 0 lenv aenv
      = some (ctrlAddConstCost (bitsE.eval eenv aenv)
                ((cstE.eval eenv aenv * 2 ^ k) % 2 ^ (bitsE.eval eenv aenv))) := by
    intro k
    rw [Nat.zero_add]
    exact ctrlAddConst_elab_cost (("i", k) :: eenv) lenv f _ _ _ _ _
      (MapExpr.gen (.var "#i")) rfl _ _ rfl rfl
  show (elabAt geGadgets aenv (f + 12 + 2) eenv
    (Circ.call "mulAccConst" [bitsE, cstE, srcBaseE, accBaseE, addBaseE] m)).costN?
      0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_sum
    (genv := geGadgets) (aenv := aenv) eenv lenv (f + 12) hfind
    [bitsE, cstE, srcBaseE, accBaseE, addBaseE] hm rfl hsub
    (fun k => ctrlAddConstCost (bitsE.eval eenv aenv)
                ((cstE.eval eenv aenv * 2 ^ k) % 2 ^ (bitsE.eval eenv aenv))) hcell) ?_
  have htrip : (GExpr.lit (bitsE.eval eenv aenv)).eval eenv aenv
      - (GExpr.lit 0).eval eenv aenv = bitsE.eval eenv aenv := by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  rw [htrip]
  simp only [Option.some_inj, mulAccConstCost, mulAccCliffN, ctrlAddConstCost, Cost.mk.injEq]
  and_intros <;>
    first
      | (rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring)
      | rfl
      | trivial
      | simp

theorem mulInPlaceConst_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE cstE cstInvE regBaseE accBaseE addBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (bits cst cstInv : Nat)
    (hbits : bitsE.eval eenv aenv = bits) (hcst : cstE.eval eenv aenv = cst)
    (hcstInv : cstInvE.eval eenv aenv = cstInv) :
    (elabAt geGadgets aenv (f + 17) eenv
        (Circ.call "mulInPlaceConst"
          [bitsE, cstE, cstInvE, regBaseE, accBaseE, addBaseE] m)).costN? 0 lenv aenv
      = some (mulInPlaceCost bits cst cstInv) := by
  subst hbits; subst hcst; subst hcstInv
  obtain ⟨d, hfind, hparams, hbody⟩ := mulInPlaceConst_defines
  have hsub : d.body.substE (d.params.zip
      ([bitsE, cstE, cstInvE, regBaseE, accBaseE, addBaseE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "mulAccConst"
            [.lit (bitsE.eval eenv aenv), .lit (cstE.eval eenv aenv),
             .lit (regBaseE.eval eenv aenv), .lit (accBaseE.eval eenv aenv),
             .lit (addBaseE.eval eenv aenv)]
            (MapExpr.gen (.var "#i")))
          (Circ.seq
            (Circ.call "accYSwapG"
              [.lit (bitsE.eval eenv aenv), .lit (regBaseE.eval eenv aenv), .lit 1,
               .lit (accBaseE.eval eenv aenv), .lit 1]
              (MapExpr.gen (.var "#i")))
            (Circ.call "mulAccConst"
              [.lit (bitsE.eval eenv aenv),
               GExpr.mod (GExpr.sub (GExpr.pow (.lit 2) (.lit (bitsE.eval eenv aenv)))
                                    (.lit (cstInvE.eval eenv aenv)))
                         (GExpr.pow (.lit 2) (.lit (bitsE.eval eenv aenv))),
               .lit (regBaseE.eval eenv aenv), .lit (accBaseE.eval eenv aenv),
               .lit (addBaseE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 16 + 1) eenv
    (Circ.call "mulInPlaceConst"
      [bitsE, cstE, cstInvE, regBaseE, accBaseE, addBaseE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 16) eenv hfind
        [bitsE, cstE, cstInvE, regBaseE, accBaseE, addBaseE] hm, hsub,
      show f + 16 = f + 15 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 15 = f + 14 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (mulAccConst_elab_cost eenv lenv (f + 1) _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl
      (bitsE.eval eenv aenv) (cstE.eval eenv aenv)
      (by first | rfl | simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]) (by first | rfl | simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (accYSwapG_elab_cost eenv lenv (f + 8) _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl
        (bitsE.eval eenv aenv) (by first | rfl | simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]))
      (mulAccConst_elab_cost eenv lenv f _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl
        (bitsE.eval eenv aenv)
        ((2 ^ bitsE.eval eenv aenv - cstInvE.eval eenv aenv) % 2 ^ bitsE.eval eenv aenv)
        (by first | rfl | simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand])
        (by first | rfl | simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand])))) ?_
  simp only [Option.some_inj, mulInPlaceCost, mulInPlaceCliffN, mulAccConstCost, accYSwapCost,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega | ring | simp

-- ⚠⚠⚠ RETRACTED 2026-08-25 — see §14j.  `60_GE2021.prog` moved under this column at commit
-- 50b5e466 and every line below is FALSE against the artifact as it now parses.
-- theorem cosetPrepFromZero_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
--     (bitsE cmE nnE ninvE kE regBaseE accBaseE addBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
--     (bits cm nn ninv kv : Nat)
--     (hbits : bitsE.eval eenv aenv = bits) (hcm : cmE.eval eenv aenv = cm)
--     (hnn : nnE.eval eenv aenv = nn) (hni : ninvE.eval eenv aenv = ninv)
--     (hk : kE.eval eenv aenv = kv) :
--     (elabAt geGadgets aenv (f + 20) eenv
--         (Circ.call "cosetPrepFromZero"
--           [bitsE, cmE, nnE, ninvE, kE, regBaseE, accBaseE, addBaseE] m)).costN? 0 lenv aenv
--       = some (cosetPrepCost bits cm nn ninv kv) := by
--   subst hbits; subst hcm; subst hnn; subst hni; subst hk
--   obtain ⟨d, hfind, hparams, hbody⟩ := cosetPrepFromZero_defines
--   have hsub : d.body.substE (d.params.zip
--       ([bitsE, cmE, nnE, ninvE, kE, regBaseE, accBaseE, addBaseE].map
--         (fun e => GExpr.lit (e.eval eenv aenv))))
--       = Circ.seq
--           (Circ.call "hadamards"
--             [.lit (regBaseE.eval eenv aenv), .lit (cmE.eval eenv aenv)]
--             (MapExpr.gen (.var "#i")))
--           (Circ.seq
--             (Circ.call "mulInPlaceConst"
--               [.lit (bitsE.eval eenv aenv), .lit (nnE.eval eenv aenv),
--                .lit (ninvE.eval eenv aenv), .lit (regBaseE.eval eenv aenv),
--                .lit (accBaseE.eval eenv aenv), .lit (addBaseE.eval eenv aenv)]
--               (MapExpr.gen (.var "#i")))
--             (Circ.call "addConstInto"
--               [.lit (bitsE.eval eenv aenv), .lit (kE.eval eenv aenv),
--                .lit (regBaseE.eval eenv aenv), .lit (addBaseE.eval eenv aenv)]
--               (MapExpr.gen (.var "#i")))) := by
--     rw [hparams, hbody]; rfl
--   show (elabAt geGadgets aenv (f + 19 + 1) eenv
--     (Circ.call "cosetPrepFromZero"
--       [bitsE, cmE, nnE, ninvE, kE, regBaseE, accBaseE, addBaseE] m)).costN? 0 lenv aenv = _
--   rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 19) eenv hfind
--         [bitsE, cmE, nnE, ninvE, kE, regBaseE, accBaseE, addBaseE] hm, hsub,
--       show f + 19 = f + 18 + 1 from rfl, FormalRV.QParam.elab_seq,
--       show f + 18 = f + 17 + 1 from rfl, FormalRV.QParam.elab_seq]
--   refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
--     (hadamards_elab_cost eenv lenv (f + 15) _ _ (MapExpr.gen (.var "#i")) rfl
--       (cmE.eval eenv aenv) (by first | rfl | simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]))
--     (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
--       (mulInPlaceConst_elab_cost eenv lenv f _ _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl
--         (bitsE.eval eenv aenv) (nnE.eval eenv aenv) (ninvE.eval eenv aenv)
--         (by first | rfl | simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]) (by first | rfl | simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand])
--         (by first | rfl | simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]))
--       (addConstInto_elab_cost eenv lenv (f + 5) _ _ _ _ (MapExpr.gen (.var "#i")) rfl
--         (bitsE.eval eenv aenv) (kE.eval eenv aenv)
--         (by first | rfl | simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]) (by first | rfl | simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand])))) ?_
--   simp only [Option.some_inj, cosetPrepCost, hadamardsCost, mulInPlaceCost, mulInPlaceCliffN,
--     addConstIntoCost, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
--   and_intros <;> first | trivial | omega | ring | simp





/-! ### §14e THE SPEC HALF — nine `define`s, and the Σ that reads a POPCOUNT

⚠⚠ `de := []` IS A TRUE CLAIM ABOUT `0`.  Every lookup below is `rfl` against `geDefs`, the real
`DefEnv` the parser produced, and a `.prog` edit breaks the `rfl` rather than silently rebinding.

⚠ THE FUEL BOOKKEEPING IS THE WHOLE DIFFICULTY.  `cliffCosetPrep` reaches `bit` through SIX
`.app` levels (`cliffCosetPrep → cliffMulInPlace → cliffMulAccConst → cliffCtrlAddConst →
popCount → bit`); a lemma stated one unit short bottoms out INSIDE the `Σ` and reads `0` at every
summand — a well-typed FALSE claim, silently.  Each lemma below therefore names its own `F + k`. -/

theorem popCount_lookup :
    geDefs.find? (fun p => p.1 == "popCount")
      = some ("popCount",
              { params := ["x", "n"],
                body := SExpr.sum "i" (.var "n") (.app "bit" [.var "x", .var "i"]) }) := rfl

theorem toffMulAccConst_lookup :
    geDefs.find? (fun p => p.1 == "toffMulAccConst")
      = some ("toffMulAccConst",
              { params := ["bits"],
                body := SExpr.mul (.var "bits") (.app "toffRelocAdder" [.var "bits"]) }) := rfl

theorem toffMulInPlace_lookup :
    geDefs.find? (fun p => p.1 == "toffMulInPlace")
      = some ("toffMulInPlace",
              { params := ["bits"],
                body := SExpr.mul (.lit 2) (.app "toffMulAccConst" [.var "bits"]) }) := rfl

-- ⚠⚠⚠ RETRACTED 2026-08-25 — see §14j.  `60_GE2021.prog` moved under this column at commit
-- 50b5e466 and every line below is FALSE against the artifact as it now parses.
-- theorem toffCosetPrep_lookup :
--     geDefs.find? (fun p => p.1 == "toffCosetPrep")
--       = some ("toffCosetPrep",
--               { params := ["bits"],
--                 body := SExpr.add (.app "toffMulInPlace" [.var "bits"])
--                                   (.app "toffRelocAdder" [.var "bits"]) }) := rfl

theorem cliffCtrlAddConst_lookup :
    geDefs.find? (fun p => p.1 == "cliffCtrlAddConst")
      = some ("cliffCtrlAddConst",
              { params := ["bits", "cst"],
                body := SExpr.add (.mul (.lit 2) (.app "popCount" [.var "cst", .var "bits"]))
                                  (.app "cliffRelocAdder" [.var "bits"]) }) := rfl

theorem cliffAddConstInto_lookup :
    geDefs.find? (fun p => p.1 == "cliffAddConstInto")
      = some ("cliffAddConstInto",
              { params := ["bits", "cst"],
                body := SExpr.add (.mul (.lit 2) (.app "popCount" [.var "cst", .var "bits"]))
                                  (.app "cliffRelocAdder" [.var "bits"]) }) := rfl

theorem cliffMulAccConst_lookup :
    geDefs.find? (fun p => p.1 == "cliffMulAccConst")
      = some ("cliffMulAccConst",
              { params := ["bits", "cst"],
                body := SExpr.sum "i" (.var "bits")
                          (.app "cliffCtrlAddConst"
                            [.var "bits",
                             .mod (.mul (.var "cst") (.pow (.lit 2) (.var "i")))
                                  (.pow (.lit 2) (.var "bits"))]) }) := rfl

theorem cliffMulInPlace_lookup :
    geDefs.find? (fun p => p.1 == "cliffMulInPlace")
      = some ("cliffMulInPlace",
              { params := ["bits", "cst", "cstInv"],
                body := SExpr.add
                          (.add (.app "cliffMulAccConst" [.var "bits", .var "cst"])
                                (.mul (.lit 3) (.var "bits")))
                          (.app "cliffMulAccConst"
                            [.var "bits",
                             .mod (.sub (.pow (.lit 2) (.var "bits")) (.var "cstInv"))
                                  (.pow (.lit 2) (.var "bits"))]) }) := rfl

-- ⚠⚠⚠ RETRACTED 2026-08-25 — see §14j.  `60_GE2021.prog` moved under this column at commit
-- 50b5e466 and every line below is FALSE against the artifact as it now parses.
-- theorem cliffCosetPrep_lookup :
--     geDefs.find? (fun p => p.1 == "cliffCosetPrep")
--       = some ("cliffCosetPrep",
--               { params := ["bits", "cm", "N", "Ninv", "k"],
--                 body := SExpr.add
--                           (.add (.var "cm")
--                                 (.app "cliffMulInPlace" [.var "bits", .var "N", .var "Ninv"]))
--                           (.app "cliffAddConstInto" [.var "bits", .var "k"]) }) := rfl

/-- The `.app` arm at a FIVE-parameter `define` — `cliffCosetPrep` is the only one in this file. -/
theorem evalF_app5_unfold (nm p1 p2 p3 p4 p5 : String) (bd : SExpr)
    (hlk : geDefs.find? (fun q => q.1 == nm)
      = some (nm, { params := [p1, p2, p3, p4, p5], body := bd }))
    (F : Nat) (c : Ctx) (A B C D E : SExpr) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app nm [A, B, C, D, E])
      = SExpr.evalF geDefs F
          { c with vars := (p1, SExpr.evalF geDefs F c A)
                            :: (p2, SExpr.evalF geDefs F c B)
                            :: (p3, SExpr.evalF geDefs F c C)
                            :: (p4, SExpr.evalF geDefs F c D)
                            :: (p5, SExpr.evalF geDefs F c E) :: c.vars } bd := by
  conv_lhs => rw [SExpr.evalF]
  rw [hlk]; rfl

/-- ★★★★★★ **`popCount(X, N)` READS AS `popcN`.**

⚠ THE ARGUMENT ORDER IS THE OPPOSITE OF THE CUCCARO LANE'S `popc(n, x)`, which is exactly why
`CorpusArithResourceCuccaro.popc_value_gen` cannot be reused: its `hlk` hypothesis pins
`params := ["n","x"]` and this artifact says `["x","n"]`.  The recipe is the same; the lemma is
not.  ⚠ THE FUEL IS `F+2`: one unit enters `popCount`, a second enters `bit`. -/
theorem popCount_value (F : Nat) (c : Ctx) (X N : SExpr) (xv nv : Nat)
    (hX : ∀ f, SExpr.evalF geDefs f c X = ((xv : ℕ) : ℂ))
    (hN : ∀ f, SExpr.evalF geDefs f c N = ((nv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 2) c (SExpr.app "popCount" [X, N])
      = ((FormalRV.QParamSpec.BasisCostAlgebra.popcN xv nv : ℕ) : ℂ) := by
  rw [evalF_app2_unfold "popCount" "x" "n" _ popCount_lookup (F + 1) c X N,
      hX (F + 1), hN (F + 1)]
  set c1 : Ctx :=
    { c with vars := ("x", ((xv : ℕ) : ℂ)) :: ("n", ((nv : ℕ) : ℂ)) :: c.vars } with hc1
  have l2 : c1.lookupVar "n" = ((nv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  refine (evalF_sum_nat geDefs (F + 1) c1 "i" (.var "n") _ nv
      (fun j => if xv.testBit j then 1 else 0) ?_ ?_).trans ?_
  · rw [evalF_var_any, l2]; simp only [toN, toI_natCast, Int.toNat_natCast]
  · intro j _
    set c2 : Ctx := c1.withVar "i" ((j : ℕ) : ℂ) with hc2
    have m1 : c2.lookupVar "x" = ((xv : ℕ) : ℂ) := by
      rw [hc2, hc1]; simp [Ctx.withVar, Ctx.lookupVar]
    have m2 : c2.lookupVar "i" = ((j : ℕ) : ℂ) := by
      rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
    exact evalF_bit_call F c2 _ _ xv j
      (by rw [evalF_var_any]; exact m1) (by rw [evalF_var_any]; exact m2)
  · rw [list_map_sum_range]; rfl

/-- ⚠⚠ ANTI-VACUITY — the chain COMPUTES, and it computes the right thing: `popCount(5, 3) = 2`,
    not `3` and not `0`.  A value lemma no instance can meet proves nothing. -/
theorem popCount_value_is_satisfiable (F : Nat) (c : Ctx) :
    SExpr.evalF geDefs (F + 2) c (SExpr.app "popCount" [.lit 5, .lit 3]) = ((2 : Nat) : ℂ) := by
  rw [popCount_value F c (.lit 5) (.lit 3) 5 3
        (fun _ => evalF_lit_any _ _ _ 5) (fun _ => evalF_lit_any _ _ _ 3),
      show FormalRV.QParamSpec.BasisCostAlgebra.popcN 5 3 = 2 from by decide]

/-- `2·n` and `4·n` — the two one-parameter adder `define`s, parametric in the coefficient. -/
theorem relocAdder_coef_value (F : Nat) (c : Ctx) (nm : String) (coef : Nat) (A : SExpr) (av : Nat)
    (hlk : geDefs.find? (fun q => q.1 == nm)
      = some (nm, { params := ["n"], body := SExpr.mul (.lit coef) (.var "n") }))
    (hA : ∀ f, SExpr.evalF geDefs f c A = ((av : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app nm [A]) = ((coef * av : ℕ) : ℂ) := by
  rw [evalF_app1_unfold nm "n" _ hlk F c A, hA F]
  set c1 : Ctx := { c with vars := ("n", ((av : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "n" = ((av : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat geDefs F c1 _ _ coef av (evalF_lit_any geDefs F c1 coef)
    (by rw [evalF_var_any]; exact l1)

theorem toffMulAccConst_value (F : Nat) (c : Ctx) (B : SExpr) (bits : Nat)
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 2) c (SExpr.app "toffMulAccConst" [B])
      = ((bits * (2 * bits) : ℕ) : ℂ) := by
  rw [evalF_app1_unfold "toffMulAccConst" "bits" _ toffMulAccConst_lookup (F + 1) c B, hB (F + 1)]
  set c1 : Ctx := { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat geDefs (F + 1) c1 _ _ bits (2 * bits) (l1 (F + 1))
    (relocAdder_coef_value F c1 "toffRelocAdder" 2 _ bits toffRelocAdder_lookup l1)

theorem toffMulInPlace_value (F : Nat) (c : Ctx) (B : SExpr) (bits : Nat)
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app "toffMulInPlace" [B])
      = ((2 * (bits * (2 * bits)) : ℕ) : ℂ) := by
  rw [evalF_app1_unfold "toffMulInPlace" "bits" _ toffMulInPlace_lookup (F + 2) c B, hB (F + 2)]
  set c1 : Ctx := { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat geDefs (F + 2) c1 _ _ 2 (bits * (2 * bits))
    (evalF_lit_any geDefs (F + 2) c1 2) (toffMulAccConst_value F c1 _ bits l1)

-- ⚠⚠⚠ RETRACTED 2026-08-25 — see §14j.  `60_GE2021.prog` moved under this column at commit
-- 50b5e466 and every line below is FALSE against the artifact as it now parses.
-- theorem toffCosetPrep_value (F : Nat) (c : Ctx) (B : SExpr) (bits : Nat)
--     (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ)) :
--     SExpr.evalF geDefs (F + 4) c (SExpr.app "toffCosetPrep" [B])
--       = ((2 * (bits * (2 * bits)) + 2 * bits : ℕ) : ℂ) := by
--   rw [evalF_app1_unfold "toffCosetPrep" "bits" _ toffCosetPrep_lookup (F + 3) c B, hB (F + 3)]
--   set c1 : Ctx := { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: c.vars } with hc1
--   have l1 : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((bits : ℕ) : ℂ) := by
--     intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
--   exact evalF_add_nat geDefs (F + 3) c1 _ _ (2 * (bits * (2 * bits))) (2 * bits)
--     (toffMulInPlace_value F c1 _ bits l1)
--     (relocAdder_coef_value (F + 2) c1 "toffRelocAdder" 2 _ bits toffRelocAdder_lookup l1)

/-- `cliffCtrlAddConst` and `cliffAddConstInto` have IDENTICAL bodies, so one lemma serves both —
    and saying so is a finding about the artifact, not a shortcut. -/
theorem cliffCtrlAdd_shape_value (F : Nat) (c : Ctx) (nm : String) (B Cst : SExpr)
    (bits cst : Nat)
    (hlk : geDefs.find? (fun q => q.1 == nm)
      = some (nm, { params := ["bits", "cst"],
                    body := SExpr.add (.mul (.lit 2) (.app "popCount" [.var "cst", .var "bits"]))
                                      (.app "cliffRelocAdder" [.var "bits"]) }))
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ))
    (hC : ∀ f, SExpr.evalF geDefs f c Cst = ((cst : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app nm [B, Cst])
      = ((2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN cst bits + 4 * bits : ℕ) : ℂ) := by
  rw [evalF_app2_unfold nm "bits" "cst" _ hlk (F + 2) c B Cst, hB (F + 2), hC (F + 2)]
  set c1 : Ctx :=
    { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("cst", ((cst : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have l2 : ∀ f, SExpr.evalF geDefs f c1 (.var "cst") = ((cst : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat geDefs (F + 2) c1 _ _
    (2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN cst bits) (4 * bits)
    (evalF_mul_nat geDefs (F + 2) c1 _ _ 2 (FormalRV.QParamSpec.BasisCostAlgebra.popcN cst bits)
      (evalF_lit_any geDefs (F + 2) c1 2)
      (popCount_value F c1 _ _ cst bits l2 l1))
    (relocAdder_coef_value (F + 1) c1 "cliffRelocAdder" 4 _ bits cliffRelocAdder_lookup l1)

/-- ★★★★★★ **THE Σ OVER A MOVING CONSTANT.**  This is the spec-side twin of
`mulAccConst_elab_cost`: the summand's SECOND argument depends on the binder, so the two sides meet
only because both are a `Finset.range` sum of the same ℕ-valued function. -/
theorem cliffMulAccConst_value (F : Nat) (c : Ctx) (B Cst : SExpr) (bits cst : Nat)
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ))
    (hC : ∀ f, SExpr.evalF geDefs f c Cst = ((cst : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 4) c (SExpr.app "cliffMulAccConst" [B, Cst])
      = ((mulAccCliffN bits cst : ℕ) : ℂ) := by
  rw [evalF_app2_unfold "cliffMulAccConst" "bits" "cst" _ cliffMulAccConst_lookup (F + 3) c B Cst,
      hB (F + 3), hC (F + 3)]
  set c1 : Ctx :=
    { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("cst", ((cst : ℕ) : ℂ)) :: c.vars } with hc1
  have lb : c1.lookupVar "bits" = ((bits : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  refine (evalF_sum_nat geDefs (F + 3) c1 "i" (.var "bits") _ bits
      (fun j => 2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN ((cst * 2 ^ j) % 2 ^ bits) bits + 4 * bits)
      ?_ ?_).trans ?_
  · rw [evalF_var_any, lb]; simp only [toN, toI_natCast, Int.toNat_natCast]
  · intro j _
    set c2 : Ctx := c1.withVar "i" ((j : ℕ) : ℂ) with hc2
    have mb : ∀ f, SExpr.evalF geDefs f c2 (.var "bits") = ((bits : ℕ) : ℂ) := by
      intro f; rw [evalF_var_any, hc2, hc1]; simp [Ctx.withVar, Ctx.lookupVar]
    have mbv : c2.lookupVar "bits" = ((bits : ℕ) : ℂ) := by
      rw [hc2, hc1]; simp [Ctx.withVar, Ctx.lookupVar]
    have mc : ∀ f, SExpr.evalF geDefs f c2 (.var "cst") = ((cst : ℕ) : ℂ) := by
      intro f; rw [evalF_var_any, hc2, hc1]; simp [Ctx.withVar, Ctx.lookupVar]
    have mi : c2.lookupVar "i" = ((j : ℕ) : ℂ) := by
      rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
    have harg : ∀ f, SExpr.evalF geDefs f c2
        (.mod (.mul (.var "cst") (.pow (.lit 2) (.var "i"))) (.pow (.lit 2) (.var "bits")))
        = (((cst * 2 ^ j) % 2 ^ bits : ℕ) : ℂ) := by
      intro f
      exact evalF_mod_nat geDefs f c2 _ _ (cst * 2 ^ j) (2 ^ bits) (by positivity)
        (evalF_mul_nat geDefs f c2 _ _ cst (2 ^ j) (mc f)
          (evalF_pow_two_var geDefs f c2 "i" j mi))
        (evalF_pow_two_var geDefs f c2 "bits" bits mbv)
    exact cliffCtrlAdd_shape_value F c2 "cliffCtrlAddConst" _ _ bits ((cst * 2 ^ j) % 2 ^ bits)
      cliffCtrlAddConst_lookup mb harg
  · rw [list_map_sum_range]; rfl

/-- ⚠ `hle : cstInv ≤ 2^bits` IS LOAD-BEARING AND IT IS THE BLOCK'S OWN `requires`.
`SExpr.evalF` subtracts in ℂ and ℕ truncates at zero, so without it the two disagree on exactly
the inputs `mulInPlaceConst`'s `requires cstInv < 2^bits` is there to exclude.  Stated, not
hypothesised away. -/
theorem cliffMulInPlace_value (F : Nat) (c : Ctx) (B Cst CstInv : SExpr)
    (bits cst cstInv : Nat) (hle : cstInv ≤ 2 ^ bits)
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ))
    (hC : ∀ f, SExpr.evalF geDefs f c Cst = ((cst : ℕ) : ℂ))
    (hI : ∀ f, SExpr.evalF geDefs f c CstInv = ((cstInv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 5) c (SExpr.app "cliffMulInPlace" [B, Cst, CstInv])
      = ((mulInPlaceCliffN bits cst cstInv : ℕ) : ℂ) := by
  rw [evalF_app3_unfold "cliffMulInPlace" "bits" "cst" "cstInv" _ cliffMulInPlace_lookup (F + 4)
        c B Cst CstInv, hB (F + 4), hC (F + 4), hI (F + 4)]
  set c1 : Ctx :=
    { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("cst", ((cst : ℕ) : ℂ))
                      :: ("cstInv", ((cstInv : ℕ) : ℂ)) :: c.vars } with hc1
  have lb : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lbv : c1.lookupVar "bits" = ((bits : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lc : ∀ f, SExpr.evalF geDefs f c1 (.var "cst") = ((cst : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have li : ∀ f, SExpr.evalF geDefs f c1 (.var "cstInv") = ((cstInv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have harg : ∀ f, SExpr.evalF geDefs f c1
      (.mod (.sub (.pow (.lit 2) (.var "bits")) (.var "cstInv")) (.pow (.lit 2) (.var "bits")))
      = (((2 ^ bits - cstInv) % 2 ^ bits : ℕ) : ℂ) := by
    intro f
    exact evalF_mod_nat geDefs f c1 _ _ (2 ^ bits - cstInv) (2 ^ bits) (by positivity)
      (evalF_sub_nat geDefs f c1 _ _ (2 ^ bits) cstInv hle
        (evalF_pow_two_var geDefs f c1 "bits" bits lbv) (li f))
      (evalF_pow_two_var geDefs f c1 "bits" bits lbv)
  show SExpr.evalF geDefs (F + 4) c1 _ = _
  refine evalF_add_nat geDefs (F + 4) c1 _ _
    (mulAccCliffN bits cst + 3 * bits) (mulAccCliffN bits ((2 ^ bits - cstInv) % 2 ^ bits))
    (evalF_add_nat geDefs (F + 4) c1 _ _ (mulAccCliffN bits cst) (3 * bits)
      (cliffMulAccConst_value F c1 _ _ bits cst lb lc)
      (evalF_mul_nat geDefs (F + 4) c1 _ _ 3 bits (evalF_lit_any geDefs (F + 4) c1 3)
        (lb (F + 4))))
    (cliffMulAccConst_value F c1 _ _ bits ((2 ^ bits - cstInv) % 2 ^ bits) lb harg)

-- ⚠⚠⚠ RETRACTED 2026-08-25 — see §14j.  `60_GE2021.prog` moved under this column at commit
-- 50b5e466 and every line below is FALSE against the artifact as it now parses.
-- theorem cliffCosetPrep_value (F : Nat) (c : Ctx) (B Cm Nn Ninv K : SExpr)
--     (bits cm nn ninv kv : Nat) (hle : ninv ≤ 2 ^ bits)
--     (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ))
--     (hcm : ∀ f, SExpr.evalF geDefs f c Cm = ((cm : ℕ) : ℂ))
--     (hn : ∀ f, SExpr.evalF geDefs f c Nn = ((nn : ℕ) : ℂ))
--     (hi : ∀ f, SExpr.evalF geDefs f c Ninv = ((ninv : ℕ) : ℂ))
--     (hk : ∀ f, SExpr.evalF geDefs f c K = ((kv : ℕ) : ℂ)) :
--     SExpr.evalF geDefs (F + 6) c (SExpr.app "cliffCosetPrep" [B, Cm, Nn, Ninv, K])
--       = ((cm + mulInPlaceCliffN bits nn ninv
--           + (2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN kv bits + 4 * bits) : ℕ) : ℂ) := by
--   rw [evalF_app5_unfold "cliffCosetPrep" "bits" "cm" "N" "Ninv" "k" _ cliffCosetPrep_lookup (F + 5)
--         c B Cm Nn Ninv K, hB (F + 5), hcm (F + 5), hn (F + 5), hi (F + 5), hk (F + 5)]
--   set c1 : Ctx :=
--     { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("cm", ((cm : ℕ) : ℂ))
--                       :: ("N", ((nn : ℕ) : ℂ)) :: ("Ninv", ((ninv : ℕ) : ℂ))
--                       :: ("k", ((kv : ℕ) : ℂ)) :: c.vars } with hc1
--   have lb : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((bits : ℕ) : ℂ) := by
--     intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
--   have lcm : ∀ f, SExpr.evalF geDefs f c1 (.var "cm") = ((cm : ℕ) : ℂ) := by
--     intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
--   have ln : ∀ f, SExpr.evalF geDefs f c1 (.var "N") = ((nn : ℕ) : ℂ) := by
--     intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
--   have li : ∀ f, SExpr.evalF geDefs f c1 (.var "Ninv") = ((ninv : ℕ) : ℂ) := by
--     intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
--   have lk : ∀ f, SExpr.evalF geDefs f c1 (.var "k") = ((kv : ℕ) : ℂ) := by
--     intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
--   show SExpr.evalF geDefs (F + 5) c1 _ = _
--   refine evalF_add_nat geDefs (F + 5) c1 _ _
--     (cm + mulInPlaceCliffN bits nn ninv)
--     (2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN kv bits + 4 * bits)
--     (evalF_add_nat geDefs (F + 5) c1 _ _ cm (mulInPlaceCliffN bits nn ninv)
--       (lcm (F + 5))
--       (cliffMulInPlace_value F c1 _ _ _ bits nn ninv hle lb ln li))
--     (cliffCtrlAdd_shape_value (F + 2) c1 "cliffAddConstInto" _ _ bits kv
--       cliffAddConstInto_lookup lb lk)

/-! ### §14f THE PARSE PINS AND THE COLUMNS

⚠ SIX entries each — neither block declares `depth`, `width` or `ops`, and both DO declare
`qubits`, which `specCostOK` reads as `True`.  The `rcases` chains are six long accordingly. -/

theorem mulInPlaceConst_resource_is_the_parse :
    geMulReq.resource =
      [ (ResKey.toffoli, .app "toffMulInPlace" [.var "bits"])
      , (ResKey.t, .mul (.lit 7) (.app "toffMulInPlace" [.var "bits"]))
      , (ResKey.clifford, .app "cliffMulInPlace" [.var "bits", .var "cst", .var "cstInv"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.qubits, .add (.mul (.lit 3) (.var "bits")) (.lit 1)) ] := rfl

-- ⚠⚠⚠ RETRACTED 2026-08-25 — see §14j.  `60_GE2021.prog` moved under this column at commit
-- 50b5e466 and every line below is FALSE against the artifact as it now parses.
-- theorem cosetPrepFromZero_resource_is_the_parse :
--     geCosetReq.resource =
--       [ (ResKey.toffoli, .app "toffCosetPrep" [.var "bits"])
--       , (ResKey.t, .mul (.lit 7) (.app "toffCosetPrep" [.var "bits"]))
--       , (ResKey.clifford,
--          .app "cliffCosetPrep" [.var "bits", .var "cm", .var "N", .var "Ninv", .var "k"])
--       , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
--       , (ResKey.qubits, .add (.mul (.lit 3) (.var "bits")) (.lit 1)) ] := rfl

theorem mulInPlaceConst_R_count_parsed (dim bits cst cstInv : Nat) (hle : cstInv ≤ 2 ^ bits) :
    specCostOK geMulReq geDefs 64 (geCtxMul dim bits cst cstInv)
      (mulInPlaceCost bits cst cstInv) := by
  have lb : ∀ f, SExpr.evalF geDefs f (geCtxMul dim bits cst cstInv) (.var "bits")
      = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_mbits dim bits cst cstInv
  have lc : ∀ f, SExpr.evalF geDefs f (geCtxMul dim bits cst cstInv) (.var "cst")
      = ((cst : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_mcst dim bits cst cstInv
  have li : ∀ f, SExpr.evalF geDefs f (geCtxMul dim bits cst cstInv) (.var "cstInv")
      = ((cstInv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_mcstInv dim bits cst cstInv
  have htoff : SExpr.evalF geDefs 64 (geCtxMul dim bits cst cstInv)
      (SExpr.app "toffMulInPlace" [.var "bits"]) = ((2 * (bits * (2 * bits)) : ℕ) : ℂ) :=
    toffMulInPlace_value 61 _ _ bits lb
  have hcliff : SExpr.evalF geDefs 64 (geCtxMul dim bits cst cstInv)
      (SExpr.app "cliffMulInPlace" [.var "bits", .var "cst", .var "cstInv"])
      = ((mulInPlaceCliffN bits cst cstInv : ℕ) : ℂ) :=
    cliffMulInPlace_value 59 _ _ _ _ bits cst cstInv hle lb lc li
  intro key val hmem
  rw [mulInPlaceConst_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 2 * (bits * (2 * bits))) htoff
  · refine toI_of_natCast_eq (m := 7 * (2 * (bits * (2 * bits)))) ?_
    rw [evalF_mul', evalF_lit', htoff]; push_cast; ring
  · exact toI_of_natCast_eq (m := mulInPlaceCliffN bits cst cstInv) hcliff
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ⚠ THE CONTEXT IS `geCtxMul`, NOT `geCtxCoset`: `cosetPrepFromZero`'s own names are
`bits, cm, N, Ninv, k`, so it gets its OWN five-name context.  A shared one would read `N` as `0`
and prove a column about `popcN 0 bits = 0`. -/
noncomputable def geCtxCoset (dim bits cm nn ninv kv : Nat) : Ctx :=
  ctxOf geTopReq dim [("bits", bits), ("cm", cm), ("N", nn), ("Ninv", ninv), ("k", kv)]

theorem geCtxCoset_vars (dim bits cm nn ninv kv : Nat) :
    (geCtxCoset dim bits cm nn ninv kv).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("bits", ((bits : ℕ) : ℂ)), ("cm", ((cm : ℕ) : ℂ)),
       ("N", ((nn : ℕ) : ℂ)), ("Ninv", ((ninv : ℕ) : ℂ)), ("k", ((kv : ℕ) : ℂ))] := rfl

-- ⚠⚠⚠ RETRACTED 2026-08-25 — see §14j.  `60_GE2021.prog` moved under this column at commit
-- 50b5e466 and every line below is FALSE against the artifact as it now parses.
-- theorem cosetPrepFromZero_R_count_parsed (dim bits cm nn ninv kv : Nat)
--     (hle : ninv ≤ 2 ^ bits) :
--     specCostOK geCosetReq geDefs 64 (geCtxCoset dim bits cm nn ninv kv)
--       (cosetPrepCost bits cm nn ninv kv) := by
--   have lb : ∀ f, SExpr.evalF geDefs f (geCtxCoset dim bits cm nn ninv kv) (.var "bits")
--       = ((bits : ℕ) : ℂ) := by
--     intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxCoset_vars]
--   have lcm : ∀ f, SExpr.evalF geDefs f (geCtxCoset dim bits cm nn ninv kv) (.var "cm")
--       = ((cm : ℕ) : ℂ) := by
--     intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxCoset_vars]
--   have ln : ∀ f, SExpr.evalF geDefs f (geCtxCoset dim bits cm nn ninv kv) (.var "N")
--       = ((nn : ℕ) : ℂ) := by
--     intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxCoset_vars]
--   have li : ∀ f, SExpr.evalF geDefs f (geCtxCoset dim bits cm nn ninv kv) (.var "Ninv")
--       = ((ninv : ℕ) : ℂ) := by
--     intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxCoset_vars]
--   have lk : ∀ f, SExpr.evalF geDefs f (geCtxCoset dim bits cm nn ninv kv) (.var "k")
--       = ((kv : ℕ) : ℂ) := by
--     intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxCoset_vars]
--   have htoff : SExpr.evalF geDefs 64 (geCtxCoset dim bits cm nn ninv kv)
--       (SExpr.app "toffCosetPrep" [.var "bits"])
--       = ((2 * (bits * (2 * bits)) + 2 * bits : ℕ) : ℂ) :=
--     toffCosetPrep_value 60 _ _ bits lb
--   have hcliff : SExpr.evalF geDefs 64 (geCtxCoset dim bits cm nn ninv kv)
--       (SExpr.app "cliffCosetPrep" [.var "bits", .var "cm", .var "N", .var "Ninv", .var "k"])
--       = ((cm + mulInPlaceCliffN bits nn ninv
--           + (2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN kv bits + 4 * bits) : ℕ) : ℂ) :=
--     cliffCosetPrep_value 58 _ _ _ _ _ _ bits cm nn ninv kv hle lb lcm ln li lk
--   intro key val hmem
--   rw [cosetPrepFromZero_resource_is_the_parse] at hmem
--   simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
--   rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
--   · exact toI_of_natCast_eq (m := 2 * (bits * (2 * bits)) + 2 * bits) htoff
--   · refine toI_of_natCast_eq (m := 7 * (2 * (bits * (2 * bits)) + 2 * bits)) ?_
--     rw [evalF_mul', evalF_lit', htoff]; push_cast; ring
--   · exact toI_of_natCast_eq
--       (m := cm + mulInPlaceCliffN bits nn ninv
--             + (2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN kv bits + 4 * bits)) hcliff
--   · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
--   · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
--   · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-! ### §14g ★★★★★★ THE COLUMNS, WELDED

⚠⚠ The `∃` inside `SpecCost` is what makes these say something: `Circ.cost?` is `none` on any
surviving `.call`, so `some` here says NO `.call` survived the elaboration. -/

theorem mulInPlaceConst_R_count_parsed_holds (dim bits cst cstInv : Nat)
    (hle : cstInv ≤ 2 ^ bits) (env : VarEnv) (off : Nat)
    (bitsE cstE cstInvE regBaseE accBaseE addBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hbits : bitsE.eval env [] = bits) (hcst : cstE.eval env [] = cst)
    (hcstInv : cstInvE.eval env [] = cstInv) :
    SpecCost env []
      (elabAt geGadgets [] (off + 17) env
        (Circ.call "mulInPlaceConst" [bitsE, cstE, cstInvE, regBaseE, accBaseE, addBaseE] m))
      geMulReq geDefs 64 (geCtxMul dim bits cst cstInv) :=
  Meaning.SpecCost.intro
    (mulInPlaceConst_elab_cost env env off bitsE cstE cstInvE regBaseE accBaseE addBaseE m hm
      bits cst cstInv hbits hcst hcstInv)
    (mulInPlaceConst_R_count_parsed dim bits cst cstInv hle)

-- ⚠⚠⚠ RETRACTED 2026-08-25 — see §14j.  `60_GE2021.prog` moved under this column at commit
-- 50b5e466 and every line below is FALSE against the artifact as it now parses.
-- theorem cosetPrepFromZero_R_count_parsed_holds (dim bits cm nn ninv kv : Nat)
--     (hle : ninv ≤ 2 ^ bits) (env : VarEnv) (off : Nat)
--     (bitsE cmE nnE ninvE kE regBaseE accBaseE addBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
--     (hbits : bitsE.eval env [] = bits) (hcm : cmE.eval env [] = cm)
--     (hnn : nnE.eval env [] = nn) (hni : ninvE.eval env [] = ninv) (hk : kE.eval env [] = kv) :
--     SpecCost env []
--       (elabAt geGadgets [] (off + 20) env
--         (Circ.call "cosetPrepFromZero"
--           [bitsE, cmE, nnE, ninvE, kE, regBaseE, accBaseE, addBaseE] m))
--       geCosetReq geDefs 64 (geCtxCoset dim bits cm nn ninv kv) :=
--   Meaning.SpecCost.intro
--     (cosetPrepFromZero_elab_cost env env off bitsE cmE nnE ninvE kE regBaseE accBaseE addBaseE m hm
--       bits cm nn ninv kv hbits hcm hnn hni hk)
--     (cosetPrepFromZero_R_count_parsed dim bits cm nn ninv kv hle)

/-! ### §14h ⚠ ANTI-VACUITY — AT A POINT BOTH BLOCKS' OWN `requires` ADMIT

⚠⚠ AN UNSATISFIABLE `requires` PASSES EVERY GATE.  The witnesses below are checked conjunct by
conjunct, NUMERICALLY, with non-overlapping registers:

`mulInPlaceConst` at `bits = 3, cst = 3, cstInv = 3, regBase = 0, accBase = 3, addBase = 6`:
`0 < 3` ✓; `3·3 % 8 = 1` ✓ (a GENUINE inverse pair, not `1·1`); `3 < 8` ✓; `3 < 8` ✓;
`0 + 3 ≤ 3` ✓; `3 + 3 ≤ 6` ✓; `6 + 3 + 1 = 10 ≤ dim = 64` ✓.

`cosetPrepFromZero` at `bits = 3, cm = 2, N = 5, Ninv = 5, k = 1`:
`0 < 2` ✓; `2 ≤ 3` ✓; `1 < 5` ✓; `5 % 2 = 1` ✓; `5·5 % 8 = 25 % 8 = 1` ✓; `5 < 8` ✓; `5 < 8` ✓;
and the same three register separations. -/

theorem mulInPlaceConst_column_is_satisfiable :
    SpecCost [] []
      (elabAt geGadgets [] (0 + 17) []
        (Circ.call "mulInPlaceConst"
          [.lit 3, .lit 3, .lit 3, .lit 0, .lit 3, .lit 6] MapExpr.idM))
      geMulReq geDefs 64 (geCtxMul 64 3 3 3) :=
  mulInPlaceConst_R_count_parsed_holds 64 3 3 3 (by norm_num) [] 0
    (.lit 3) (.lit 3) (.lit 3) (.lit 0) (.lit 3) (.lit 6) MapExpr.idM rfl rfl rfl rfl

-- ⚠⚠⚠ RETRACTED 2026-08-25 — see §14j.  `60_GE2021.prog` moved under this column at commit
-- 50b5e466 and every line below is FALSE against the artifact as it now parses.
-- theorem cosetPrepFromZero_column_is_satisfiable :
--     SpecCost [] []
--       (elabAt geGadgets [] (0 + 20) []
--         (Circ.call "cosetPrepFromZero"
--           [.lit 3, .lit 2, .lit 5, .lit 5, .lit 1, .lit 0, .lit 3, .lit 6] MapExpr.idM))
--       geCosetReq geDefs 64 (geCtxCoset 64 3 2 5 5 1) :=
--   cosetPrepFromZero_R_count_parsed_holds 64 3 2 5 5 1 (by norm_num) [] 0
--     (.lit 3) (.lit 2) (.lit 5) (.lit 5) (.lit 1) (.lit 0) (.lit 3) (.lit 6) MapExpr.idM rfl
--     rfl rfl rfl rfl rfl

/-- ⚠⚠ AND THE NUMBER IS NOT `0`.  `36` Toffoli, `252` T and `99` Clifford at `bits = 3` — the
    three numbers §14's preamble quotes, computed by the elaborator off the artifact. -/
theorem mulInPlaceConst_circuit_costs_thirtysix_toffoli :
    Circ.cost? [] []
      (elabAt geGadgets [] 30 []
        (Circ.call "mulInPlaceConst"
          [.lit 3, .lit 3, .lit 3, .lit 0, .lit 3, .lit 6] MapExpr.idM))
      = some { t := 252, toff := 36, cliff := 99 } := rfl

/-- ⚠⚠ **RE-MEASURED 2026-08-25 AND THE NUMBER MOVED.**  This line used to read
`{ t := 294, toff := 42, cliff := 115 }` and was named `…_fortytwo_toffoli`.  Commit `50b5e466`
replaced `mulInPlaceConst` by `mulFromLowConst` inside `cosetPrepFromZero`, so the circuit is a
different circuit and it costs `36` Toffolis, not `42`.  ★ The `rfl` is the only reason this was
caught: a `Circ.cost?` pin against the ARTIFACT moves when the artifact does — which is exactly what
`cosetPrepFromZero`'s `resource` column (now retracted, §14j) failed to do, because its olean was
never invalidated. -/
theorem cosetPrepFromZero_circuit_costs_thirtysix_toffoli :
    Circ.cost? [] []
      (elabAt geGadgets [] 30 []
        (Circ.call "cosetPrepFromZero"
          [.lit 3, .lit 2, .lit 5, .lit 5, .lit 1, .lit 0, .lit 3, .lit 6] MapExpr.idM))
      = some { t := 252, toff := 36, cliff := 101 } := rfl

/-! ### §14i ⚠⚠ THE NEGATIVE CONTROLS -/

theorem mulInPlaceConst_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (Circ.call "mulInPlaceConst"
        [.lit 3, .lit 3, .lit 3, .lit 0, .lit 3, .lit 6] MapExpr.idM) = none := rfl

theorem cosetPrepFromZero_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (Circ.call "cosetPrepFromZero"
        [.lit 3, .lit 2, .lit 5, .lit 5, .lit 1, .lit 0, .lit 3, .lit 6] MapExpr.idM)
      = none := rfl

/-- ⚠⚠ **THE COLUMN CAN REFUSE, AND THE POPCOUNT IS WHAT IT REFUSES ON.**  Stated at an ARBITRARY
`Cost`, so it is about the COLUMN and not about one unlucky number.  ★ This is what separates a
column that reads the constant `cst` from one blind to it: `cliffMulInPlace` genuinely depends on
the multiplier's Hamming-weight profile, and a cost that gets it wrong is rejected. -/
theorem mulInPlaceConst_refutes_a_wrong_clifford (dim bits cst cstInv : Nat)
    (hle : cstInv ≤ 2 ^ bits) (kc : Cost) (hk : kc.cliff ≠ mulInPlaceCliffN bits cst cstInv) :
    ¬ specCostOK geMulReq geDefs 64 (geCtxMul dim bits cst cstInv) kc := by
  intro h
  have lb : ∀ f, SExpr.evalF geDefs f (geCtxMul dim bits cst cstInv) (.var "bits")
      = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_mbits dim bits cst cstInv
  have lc : ∀ f, SExpr.evalF geDefs f (geCtxMul dim bits cst cstInv) (.var "cst")
      = ((cst : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_mcst dim bits cst cstInv
  have li : ∀ f, SExpr.evalF geDefs f (geCtxMul dim bits cst cstInv) (.var "cstInv")
      = ((cstInv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_mcstInv dim bits cst cstInv
  have hcliff : SExpr.evalF geDefs 64 (geCtxMul dim bits cst cstInv)
      (SExpr.app "cliffMulInPlace" [.var "bits", .var "cst", .var "cstInv"])
      = ((mulInPlaceCliffN bits cst cstInv : ℕ) : ℂ) :=
    cliffMulInPlace_value 59 _ _ _ _ bits cst cstInv hle lb lc li
  have hmem : (ResKey.clifford,
      SExpr.app "cliffMulInPlace" [SExpr.var "bits", SExpr.var "cst", SExpr.var "cstInv"])
      ∈ geMulReq.resource := by
    rw [mulInPlaceConst_resource_is_the_parse]; simp
  have h2 : ((kc.cliff : ℕ) : ℤ) = toI (SExpr.evalF geDefs 64 (geCtxMul dim bits cst cstInv)
      (SExpr.app "cliffMulInPlace" [SExpr.var "bits", SExpr.var "cst", SExpr.var "cstInv"])) :=
    h _ _ hmem
  rw [← toI_of_natCast_eq (m := mulInPlaceCliffN bits cst cstInv) hcliff] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ AND THE CONTROL IS INHABITED — at `bits = 3, cst = 3, cstInv = 3` the true value is `99`,
    so a `Cost` claiming `98` is REJECTED.  Without this the refutation above could be vacuous. -/
theorem mulInPlaceConst_refutes_ninetyeight :
    ¬ specCostOK geMulReq geDefs 64 (geCtxMul 64 3 3 3) { cliff := 98 } :=
  mulInPlaceConst_refutes_a_wrong_clifford 64 3 3 3 (by norm_num) { cliff := 98 }
    (by
      first
        | decide
        | norm_num [mulInPlaceCliffN, mulAccCliffN,
            FormalRV.QParamSpec.BasisCostAlgebra.popcN, Finset.sum_range_succ])



/-! ### §14j ⚠⚠⚠ **THE `cosetPrepFromZero` COLUMN IS RETRACTED — 2026-08-25**

**IT WAS NOT DISPROVED.  ITS SUBJECT CIRCUIT CEASED TO EXIST.**  Commit `50b5e466` rewrote
`cosetPrepFromZero` to call `mulFromLowConst` (a new gadget that runs `mulAccConstLow` over the low
`cm` wires, then `accYSwapG`, then the full-width `mulAccConst`) instead of `mulInPlaceConst`, and
took `60_GE2021.prog` from 33 gadgets to 35.  The ten declarations below are commented out, verbatim
and in place, because deleting them would erase the evidence of what was claimed.

## ⚠⚠ HOW IT WENT UNDETECTED, WHICH IS THE PART WORTH KEEPING

`lake` does not track `.prog` files, so the commit that moved the artifact did not invalidate this
module's olean.  The file kept reporting `Build completed successfully` against a CACHED parse.  The
next edit to THIS file — §15's, about the QROM and touching nothing in §14 — forced the re-parse,
and FIVE `rfl` pins failed at once:

  `geGadgets_count` (33 -> 35) · `cosetPrepFromZero_defines` · `toffCosetPrep_lookup` ·
  `cliffCosetPrep_lookup` · `cosetPrepFromZero_resource_is_the_parse`

★ **THE PINS ARE WHAT SAID IT.**  A column whose obligation is `rfl` AGAINST THE PARSE cannot stay
true about a stale circuit once anything forces a rebuild — which is exactly the property the
`*_defines` / `*_lookup` / `*_is_the_parse` discipline is for.  ⚠ It is also the argument for this
file's REBUILD MARKER, which `50b5e466` did not bump.

## ★ WHAT WOULD RE-CLOSE IT, MEASURED

The `resource` line moved too: `toffCosetPrep` now takes `(bits, cm)`, and the descent gains a
level.  What is missing is `mulAccConstLow_elab_cost` (the `mulAccConst` proof at a `low`-bounded
loop), `mulFromLowConst_elab_cost`, and the four `define` values `toffMulAccConstLow`,
`cliffMulAccConstLow`, `toffMulFromLow`, `cliffMulFromLow`.  ⚠ NO NEW RULE — §14's own
`mulAccConst_elab_cost`, `accYSwapG_elab_cost` and `popCount_value` are the shapes needed.  The
concrete circuit now costs `{ t := 252, toff := 36, cliff := 101 }` at
`(bits, cm, N, Ninv, k) = (3, 2, 5, 5, 1)`, which
`cosetPrepFromZero_circuit_costs_thirtysix_toffoli` pins live. -/

-- §14 — the popcount-Σ and the six-level descent (2026-08-25)
#print axioms cPrepMasked_defines
#print axioms cPrepConst_defines
#print axioms cxCascade_defines
#print axioms accYSwapG_defines
#print axioms ctrlAddConst_defines
#print axioms addConstInto_defines
#print axioms mulAccConst_defines
#print axioms mulInPlaceConst_defines
#print axioms cPrepMasked_elab_cost
#print axioms cxCascade_elab_cost
#print axioms accYSwapG_elab_cost
#print axioms ctrlAddConst_elab_cost
#print axioms addConstInto_elab_cost
#print axioms mulAccConst_elab_cost
#print axioms mulInPlaceConst_elab_cost
#print axioms popCount_value
#print axioms popCount_value_is_satisfiable
#print axioms cliffMulAccConst_value
#print axioms cliffMulInPlace_value
#print axioms mulInPlaceConst_R_count_parsed
#print axioms mulInPlaceConst_R_count_parsed_holds
#print axioms mulInPlaceConst_column_is_satisfiable
#print axioms mulInPlaceConst_circuit_costs_thirtysix_toffoli
#print axioms cosetPrepFromZero_circuit_costs_thirtysix_toffoli
#print axioms mulInPlaceConst_refutes_a_wrong_clifford
#print axioms mulInPlaceConst_refutes_ninetyeight

/-! ## §15 ★★★★★★ `unaryQROMSegCoh` — THE FIRST **GENUINELY RECURSIVE** COLUMN IN THIS TREE, AND
    THE RETRACTION OF "IT CANNOT BE STATED"

⚠⚠⚠ **§10.4 SAYS THIS UNIT IS BLOCKED, AND THE REASON IT GIVES IS WRONG.**  It reads: *"It is
genuinely RECURSIVE, so it is fuel-bounded: a `∀ d` claim at a FIXED fuel is FALSE past that fuel,
and no loop rule applies because there is no loop."*  Both halves of that sentence are true and the
conclusion drawn from them is not.  **THE FUEL DOES NOT HAVE TO BE FIXED.**  `elabAt`'s fuel is an
ordinary `Nat` argument, so the column can be stated at fuel `f + 6·d + 14` — a FUNCTION of the
recursion depth — and then proved by induction on `d` with `f` generalised.  No loop rule is needed
because the induction IS the recursion; `elabAt`'s own `call` rule is the peel.

★ THE SIX IS MEASURED, NOT CHOSEN.  One level of the body spends `call`(1) + `ite`(1) + seven `seq`s,
and the two recursive calls sit at `+10` and `+8` above the residual fuel `h`.  So the DEEPER call is
reached at `f + 6·(d−1) + 14` — the induction hypothesis at the SAME `f` — while the shallower one is
reached at `f + 6·d + 10 = (f+2) + 6·(d−1) + 14`, the hypothesis at `f + 2`.  Generalising `f` inside
the induction is what makes both instantiations legal, and it is the whole trick.

## ★★ WHAT THE TREE ACTUALLY COSTS, AND WHY THE ARRAY-Σ IS NOT A SECOND PROBLEM

`2^d − 1` internal nodes, each `CCX ; CX ; CX ; H ; measure ; when(H;CX;H;X)` =
`{ toff := 1, t := 7, cliff := 7, meas := 1 }`, and `2^d` leaves.  The leaf at recursion base `b`
runs `for j < W: if bit(T[tOff+b], W−1−j) then CX`, i.e. exactly the POPCOUNT of the low `W` bits of
`T[tOff+b]`.  The recursion visits bases `b` and `b + 2^(d−1)`, so the leaf bases enumerate
`base .. base + 2^d − 1` and the tree total is `Σ_{a<2^d} popcount_W (T[tOff+base+a])` — the
`.prog`'s own `cliffQROM` Σ, and `qromLeafSum_succ` is the `Finset.sum_range_add` split that proves
it.

⚠ `Finset.sum_range_reflect` is load-bearing: the `resource` line indexes bits by `j`, the CIRCUIT by
`W − 1 − j`.  Those agree only as SUMS, and at a table that is not bit-symmetric they are not
term-equal.

⚠ So the ARRAY-Σ half of this unit is `evalF_sum_nat`'s `.idx` arm exactly as §13 spent it; the
`clifford` key is the only one that reads `T`, and it needed no rule §13 did not already have.  The
blocker was never the array. -/

/-- `X + d − 1`, the ancilla/address wire an internal node touches. -/
private def wm1 (x : GExpr) (dd : GExpr) : GExpr := GExpr.sub (GExpr.add x dd) (.lit 1)

/-- `cb + 2^d − 2`, the record slot an internal node measures into. -/
private def slotE (cb dd : GExpr) : GExpr :=
  GExpr.sub (GExpr.add cb (GExpr.pow (.lit 2) dd)) (.lit 2)

/-- `posWire(posBase, posStride, segLen, segStride, i)` as the BODY spells it — inline, because a
`define` may not appear in a gadget body. -/
private def posE (posBase segStride posStride segLen jE : GExpr) : GExpr :=
  GExpr.add (GExpr.add posBase (GExpr.mul segStride (GExpr.div jE segLen)))
            (GExpr.mul posStride (GExpr.mod jE segLen))

/-- ★★★ THE BODY PIN — `rfl` against `geGadgets`.  ⚠ The recursive calls carry
`MapExpr.gen (GExpr.var "#i")`, which is what `@ id()` parses to; `isId` accepts it, which is why
`elab_call_idM` applies to the callee as well as to the caller. -/
theorem unaryQROMSegCoh_defines :
    ∃ dd : GadgetDef, GadgetEnv.find geGadgets "unaryQROMSegCoh" = some dd
      ∧ dd.params = ["d", "W", "addrBase", "ancBase", "posBase", "posStride", "segLen",
                     "segStride", "ctrl", "base", "tOff", "cb"]
      ∧ dd.body =
        Circ.ite (GPred.nonzero (.var "d"))
          (Circ.CCX (.var "ctrl") (wm1 (.var "addrBase") (.var "d"))
                                  (wm1 (.var "ancBase") (.var "d"))
           ⨾ Circ.call "unaryQROMSegCoh"
              [GExpr.sub (.var "d") (.lit 1), .var "W", .var "addrBase", .var "ancBase",
               .var "posBase", .var "posStride", .var "segLen", .var "segStride",
               wm1 (.var "ancBase") (.var "d"),
               GExpr.add (.var "base") (GExpr.pow (.lit 2) (GExpr.sub (.var "d") (.lit 1))),
               .var "tOff", .var "cb"]
              (MapExpr.gen (GExpr.var "#i"))
           ⨾ Circ.CX (.var "ctrl") (wm1 (.var "ancBase") (.var "d"))
           ⨾ Circ.call "unaryQROMSegCoh"
              [GExpr.sub (.var "d") (.lit 1), .var "W", .var "addrBase", .var "ancBase",
               .var "posBase", .var "posStride", .var "segLen", .var "segStride",
               wm1 (.var "ancBase") (.var "d"), .var "base", .var "tOff",
               GExpr.sub (GExpr.add (.var "cb")
                 (GExpr.pow (.lit 2) (GExpr.sub (.var "d") (.lit 1)))) (.lit 1)]
              (MapExpr.gen (GExpr.var "#i"))
           ⨾ Circ.CX (.var "ctrl") (wm1 (.var "ancBase") (.var "d"))
           ⨾ Circ.H (wm1 (.var "ancBase") (.var "d"))
           ⨾ Circ.measure (wm1 (.var "ancBase") (.var "d")) (slotE (.var "cb") (.var "d"))
           ⨾ Circ.cif (slotE (.var "cb") (.var "d"))
               (Circ.H (wm1 (.var "addrBase") (.var "d"))
                ⨾ Circ.CX (.var "ctrl") (wm1 (.var "addrBase") (.var "d"))
                ⨾ Circ.H (wm1 (.var "addrBase") (.var "d"))
                ⨾ Circ.X (wm1 (.var "ancBase") (.var "d"))))
          (Circ.forRange "j" (.lit 0) (.var "W")
            (Circ.ite (GPred.testBit (GExpr.idx "T" (GExpr.add (.var "tOff") (.var "base")))
                        (GExpr.sub (GExpr.sub (.var "W") (.lit 1)) (.var "j")))
              (Circ.CX (.var "ctrl")
                (posE (.var "posBase") (.var "segStride") (.var "posStride") (.var "segLen")
                  (GExpr.sub (GExpr.sub (.var "W") (.lit 1)) (.var "j"))))
              Circ.skip)) :=
  ⟨_, rfl, rfl, rfl⟩

/-- The body with every parameter substituted to a literal — what `elab_call_idM` hands back. -/
private def qromSub (dv Wv ab nb pb ps sl ss ct bs tf cb : Nat) : Circ :=
  Circ.ite (GPred.nonzero (.lit dv))
    (Circ.CCX (.lit ct) (wm1 (.lit ab) (.lit dv)) (wm1 (.lit nb) (.lit dv))
     ⨾ Circ.call "unaryQROMSegCoh"
        [GExpr.sub (.lit dv) (.lit 1), .lit Wv, .lit ab, .lit nb, .lit pb, .lit ps, .lit sl,
         .lit ss, wm1 (.lit nb) (.lit dv),
         GExpr.add (.lit bs) (GExpr.pow (.lit 2) (GExpr.sub (.lit dv) (.lit 1))),
         .lit tf, .lit cb]
        (MapExpr.gen (GExpr.var "#i"))
     ⨾ Circ.CX (.lit ct) (wm1 (.lit nb) (.lit dv))
     ⨾ Circ.call "unaryQROMSegCoh"
        [GExpr.sub (.lit dv) (.lit 1), .lit Wv, .lit ab, .lit nb, .lit pb, .lit ps, .lit sl,
         .lit ss, wm1 (.lit nb) (.lit dv), .lit bs, .lit tf,
         GExpr.sub (GExpr.add (.lit cb) (GExpr.pow (.lit 2) (GExpr.sub (.lit dv) (.lit 1))))
           (.lit 1)]
        (MapExpr.gen (GExpr.var "#i"))
     ⨾ Circ.CX (.lit ct) (wm1 (.lit nb) (.lit dv))
     ⨾ Circ.H (wm1 (.lit nb) (.lit dv))
     ⨾ Circ.measure (wm1 (.lit nb) (.lit dv)) (slotE (.lit cb) (.lit dv))
     ⨾ Circ.cif (slotE (.lit cb) (.lit dv))
         (Circ.H (wm1 (.lit ab) (.lit dv))
          ⨾ Circ.CX (.lit ct) (wm1 (.lit ab) (.lit dv))
          ⨾ Circ.H (wm1 (.lit ab) (.lit dv))
          ⨾ Circ.X (wm1 (.lit nb) (.lit dv))))
    (Circ.forRange "j" (.lit 0) (.lit Wv)
      (Circ.ite (GPred.testBit (GExpr.idx "T" (GExpr.add (.lit tf) (.lit bs)))
                  (GExpr.sub (GExpr.sub (.lit Wv) (.lit 1)) (.var "j")))
        (Circ.CX (.lit ct)
          (posE (.lit pb) (.lit ss) (.lit ps) (.lit sl)
            (GExpr.sub (GExpr.sub (.lit Wv) (.lit 1)) (.var "j"))))
        Circ.skip))

theorem qrom_subst {aenv : ArrEnv} (eenv : VarEnv)
    (dE WE addrE ancE pbE psE slE ssE ctE basE offE cbE : GExpr) :
    ∀ dd : GadgetDef, GadgetEnv.find geGadgets "unaryQROMSegCoh" = some dd →
      dd.body.substE (dd.params.zip
        ([dE, WE, addrE, ancE, pbE, psE, slE, ssE, ctE, basE, offE, cbE].map
          (fun e => GExpr.lit (e.eval eenv aenv))))
      = qromSub (dE.eval eenv aenv) (WE.eval eenv aenv) (addrE.eval eenv aenv)
          (ancE.eval eenv aenv) (pbE.eval eenv aenv) (psE.eval eenv aenv)
          (slE.eval eenv aenv) (ssE.eval eenv aenv) (ctE.eval eenv aenv)
          (basE.eval eenv aenv) (offE.eval eenv aenv) (cbE.eval eenv aenv) := by
  intro dd hfind
  obtain ⟨dd', hfind', hparams, hbody⟩ := unaryQROMSegCoh_defines
  rw [hfind'] at hfind
  cases hfind
  rw [hparams, hbody]
  rfl

/-- popcount of the low `W` bits — what one QROM leaf emits, one `CX` per set bit. -/
def popW (Wv x : Nat) : Nat := ∑ j ∈ Finset.range Wv, (if x.testBit j then 1 else 0)

/-- the tree's leaf contribution: the `.prog`'s `Σ a < 2^d . Σ j < W . bit(T[tOff+base+a], j)`. -/
def qromLeafSum (Wv tOff : Nat) (tb : Nat → Nat) (base dv : Nat) : Nat :=
  ∑ a ∈ Finset.range (2 ^ dv), popW Wv (tb (tOff + base + a))

/-- the cost witness, spelled to match `toffQROM` / `measQROM` / `cliffQROM`. -/
def qromCost (Wv tOff : Nat) (tb : Nat → Nat) (base dv : Nat) : Cost :=
  { t := 7 * (2 ^ dv - 1), toff := 2 ^ dv - 1,
    cliff := 7 * (2 ^ dv - 1) + qromLeafSum Wv tOff tb base dv, meas := 2 ^ dv - 1 }

set_option maxHeartbeats 1000000 in
/-- ★ **THE LEAF.**  ⚠ The `resource` line indexes bits by `j`, the CIRCUIT by `W − 1 − j`;
`Finset.sum_range_reflect` is the whole of the reconciliation. -/
theorem qrom_leaf_cost {aenv : ArrEnv} (tb : Nat → Nat)
    (hT : aenv.find? (fun p => p.1 == "T") = some ("T", tb))
    (Wv base tOff f : Nat) (eenv lenv : VarEnv) (ab nb pb ps sl ss ct cb : Nat) :
    (elabAt geGadgets aenv (f + 12) eenv (qromSub 0 Wv ab nb pb ps sl ss ct base tOff cb)).costN?
        0 lenv aenv
      = some (qromCost Wv tOff tb base 0) := by
  simp only [qromSub]
  rw [show f + 12 = f + 11 + 1 from rfl, FormalRV.QParam.elab_ite,
      show (GPred.nonzero (GExpr.lit 0)).eval eenv aenv = false from rfl]
  simp only [Bool.false_eq_true, if_false]
  rw [show f + 11 = f + 10 + 1 from rfl, FormalRV.QParam.elab_forRange]
  have hcell : ∀ k, (elabAt geGadgets aenv (f + 10)
      (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv)
      (Circ.ite (GPred.testBit (GExpr.idx "T" (GExpr.add (.lit tOff) (.lit base)))
                  (GExpr.sub (GExpr.sub (.lit Wv) (.lit 1)) (.var "j")))
        (Circ.CX (.lit ct)
          (posE (.lit pb) (.lit ss) (.lit ps) (.lit sl)
            (GExpr.sub (GExpr.sub (.lit Wv) (.lit 1)) (.var "j"))))
        Circ.skip)).costN? 0 lenv aenv
      = some ({ cliff := if (tb (tOff + base)).testBit (Wv - 1 - k) then 1 else 0 } : Cost) := by
    intro k
    rw [show f + 10 = f + 9 + 1 from rfl, FormalRV.QParam.elab_ite]
    have hp : (GPred.testBit (GExpr.idx "T" (GExpr.add (.lit tOff) (.lit base)))
                (GExpr.sub (GExpr.sub (.lit Wv) (.lit 1)) (.var "j"))).eval
        (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv
        = (tb (tOff + base)).testBit (Wv - 1 - k) := by
      simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hT]
    rw [hp]
    by_cases hb : (tb (tOff + base)).testBit (Wv - 1 - k) = true
    · rw [if_pos hb]; simp only [hb, if_true]; rfl
    · rw [if_neg hb]; simp only [hb, Bool.false_eq_true, if_false]; rfl
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_sum lenv aenv 0
    (fun k => ({ cliff := if (tb (tOff + base)).testBit (Wv - 1 - k) then 1 else 0 } : Cost))
    hcell _) ?_
  simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, Nat.sub_zero, Option.some_inj, qromCost, qromLeafSum, Cost.mk.injEq]
  refine ⟨by simp, by simp, ?_, by simp, by simp⟩
  simp only [pow_zero, Nat.sub_self, Nat.mul_zero, Nat.zero_add, Finset.sum_range_one,
    Nat.add_zero, popW]
  exact Finset.sum_range_reflect (fun j => if (tb (tOff + base)).testBit j then 1 else 0) Wv

set_option maxHeartbeats 1000000 in
/-- ★★★ **THE INTERNAL NODE**, at ABSTRACT sub-call costs.  The fuel offsets `+10` and `+8` are the
measured positions of the two recursive calls inside the body; every other summand is `rfl`. -/
theorem qrom_node_cost {aenv : ArrEnv} (h : Nat) (eenv lenv : VarEnv)
    (dv Wv ab nb pb ps sl ss ct bs tf cb : Nat) (hdv : dv ≠ 0) (c1 c2 : Cost)
    (hc1 : (elabAt geGadgets aenv (h + 10) eenv
        (Circ.call "unaryQROMSegCoh"
          [GExpr.sub (.lit dv) (.lit 1), .lit Wv, .lit ab, .lit nb, .lit pb, .lit ps, .lit sl,
           .lit ss, wm1 (.lit nb) (.lit dv),
           GExpr.add (.lit bs) (GExpr.pow (.lit 2) (GExpr.sub (.lit dv) (.lit 1))),
           .lit tf, .lit cb] (MapExpr.gen (GExpr.var "#i")))).costN? 0 lenv aenv = some c1)
    (hc2 : (elabAt geGadgets aenv (h + 8) eenv
        (Circ.call "unaryQROMSegCoh"
          [GExpr.sub (.lit dv) (.lit 1), .lit Wv, .lit ab, .lit nb, .lit pb, .lit ps, .lit sl,
           .lit ss, wm1 (.lit nb) (.lit dv), .lit bs, .lit tf,
           GExpr.sub (GExpr.add (.lit cb) (GExpr.pow (.lit 2) (GExpr.sub (.lit dv) (.lit 1))))
             (.lit 1)] (MapExpr.gen (GExpr.var "#i")))).costN? 0 lenv aenv = some c2) :
    (elabAt geGadgets aenv (h + 13) eenv
        (qromSub dv Wv ab nb pb ps sl ss ct bs tf cb)).costN? 0 lenv aenv
      = some { t := 7 + (c1.t + c2.t), toff := 1 + (c1.toff + c2.toff),
               cliff := 7 + (c1.cliff + c2.cliff), rot := c1.rot + c2.rot,
               meas := 1 + (c1.meas + c2.meas) } := by
  have hpred : (GPred.nonzero (GExpr.lit dv)).eval eenv aenv = true := by
    simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hdv]
  simp only [qromSub]
  rw [show h + 13 = h + 12 + 1 from rfl, FormalRV.QParam.elab_ite, hpred]
  simp only [if_true]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ t := 7, toff := 1 } : Cost)) rfl
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := c1) hc1
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
        (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := c2) hc2
          (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
            (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
              (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ meas := 1 } : Cost)) rfl
                (show (elabAt geGadgets aenv (h + 5) eenv
                    (Circ.cif (slotE (.lit cb) (.lit dv))
                      (Circ.H (wm1 (.lit ab) (.lit dv))
                       ⨾ Circ.CX (.lit ct) (wm1 (.lit ab) (.lit dv))
                       ⨾ Circ.H (wm1 (.lit ab) (.lit dv))
                       ⨾ Circ.X (wm1 (.lit nb) (.lit dv))))).costN? 0 lenv aenv
                  = some ({ cliff := 4 } : Cost) from rfl)))))))) ?_
  simp only [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Option.some_inj, Cost.mk.injEq]
  and_intros <;> omega

/-- ★★ The leaf bases of a depth-`d+1` tree are the depth-`d` bases at `base` together with those at
`base + 2^d` — `Finset.sum_range_add` and nothing else. -/
theorem qromLeafSum_succ (Wv tOff : Nat) (tb : Nat → Nat) (base dv : Nat) :
    qromLeafSum Wv tOff tb base (dv + 1)
      = qromLeafSum Wv tOff tb base dv + qromLeafSum Wv tOff tb (base + 2 ^ dv) dv := by
  unfold qromLeafSum
  rw [show (2 : Nat) ^ (dv + 1) = 2 ^ dv + 2 ^ dv by ring, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro a _
  have he : tOff + base + (2 ^ dv + a) = tOff + (base + 2 ^ dv) + a := by omega
  rw [he]

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **THE RECURSIVE COLUMN'S CIRCUIT HALF, AT EVERY `d`.**  The fuel is `f + 6·d + 14` and
`f` is generalised inside the induction — that pair is exactly what §10.4 said could not be had. -/
theorem unaryQROM_elab_cost {aenv : ArrEnv} (tb : Nat → Nat)
    (hT : aenv.find? (fun p => p.1 == "T") = some ("T", tb)) (Wv : Nat) :
    ∀ (dv base tOff f : Nat) (eenv lenv : VarEnv)
      (dE WE addrE ancE pbE psE slE ssE ctE basE offE cbE : GExpr)
      (m : MapExpr), m.isId = true →
      dE.eval eenv aenv = dv → WE.eval eenv aenv = Wv →
      basE.eval eenv aenv = base → offE.eval eenv aenv = tOff →
      (elabAt geGadgets aenv (f + 6 * dv + 14) eenv
          (Circ.call "unaryQROMSegCoh"
            [dE, WE, addrE, ancE, pbE, psE, slE, ssE, ctE, basE, offE, cbE] m)).costN?
          0 lenv aenv
        = some (qromCost Wv tOff tb base dv) := by
  intro dv
  induction dv with
  | zero =>
      intro base tOff f eenv lenv dE WE addrE ancE pbE psE slE ssE ctE basE offE cbE m hm
        hd hW hb hoff
      obtain ⟨dd, hfind, _, _⟩ := unaryQROMSegCoh_defines
      have hsub := qrom_subst (aenv := aenv) eenv dE WE addrE ancE pbE psE slE ssE ctE basE offE
        cbE dd hfind
      show (elabAt geGadgets aenv (f + 13 + 1) eenv _).costN? 0 lenv aenv = _
      rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 13) eenv hfind _ hm, hsub,
          hd, hW, hb, hoff]
      exact qrom_leaf_cost tb hT Wv base tOff (f + 1) eenv lenv _ _ _ _ _ _ _ _
  | succ dv' ih =>
      intro base tOff f eenv lenv dE WE addrE ancE pbE psE slE ssE ctE basE offE cbE m hm
        hd hW hb hoff
      obtain ⟨dd, hfind, _, _⟩ := unaryQROMSegCoh_defines
      have hsub := qrom_subst (aenv := aenv) eenv dE WE addrE ancE pbE psE slE ssE ctE basE offE
        cbE dd hfind
      show (elabAt geGadgets aenv (f + 6 * (dv' + 1) + 13 + 1) eenv _).costN? 0 lenv aenv = _
      rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 6 * (dv' + 1) + 13) eenv hfind _ hm,
          hsub, hd, hW, hb, hoff,
          show f + 6 * (dv' + 1) + 13 = (f + 6 * dv' + 6) + 13 by ring]
      have hc1 := ih (base + 2 ^ dv') tOff (f + 2) eenv lenv
        (GExpr.sub (.lit (dv' + 1)) (.lit 1)) (.lit Wv) (.lit (addrE.eval eenv aenv))
        (.lit (ancE.eval eenv aenv)) (.lit (pbE.eval eenv aenv)) (.lit (psE.eval eenv aenv))
        (.lit (slE.eval eenv aenv)) (.lit (ssE.eval eenv aenv))
        (wm1 (.lit (ancE.eval eenv aenv)) (.lit (dv' + 1)))
        (GExpr.add (.lit base) (GExpr.pow (.lit 2) (GExpr.sub (.lit (dv' + 1)) (.lit 1))))
        (.lit tOff) (.lit (cbE.eval eenv aenv)) (MapExpr.gen (GExpr.var "#i")) rfl rfl rfl rfl rfl
      have hc2 := ih base tOff f eenv lenv
        (GExpr.sub (.lit (dv' + 1)) (.lit 1)) (.lit Wv) (.lit (addrE.eval eenv aenv))
        (.lit (ancE.eval eenv aenv)) (.lit (pbE.eval eenv aenv)) (.lit (psE.eval eenv aenv))
        (.lit (slE.eval eenv aenv)) (.lit (ssE.eval eenv aenv))
        (wm1 (.lit (ancE.eval eenv aenv)) (.lit (dv' + 1)))
        (.lit base) (.lit tOff)
        (GExpr.sub (GExpr.add (.lit (cbE.eval eenv aenv))
          (GExpr.pow (.lit 2) (GExpr.sub (.lit (dv' + 1)) (.lit 1)))) (.lit 1))
        (MapExpr.gen (GExpr.var "#i")) rfl rfl rfl rfl rfl
      rw [show (f + 2) + 6 * dv' + 14 = (f + 6 * dv' + 6) + 10 by ring] at hc1
      rw [show f + 6 * dv' + 14 = (f + 6 * dv' + 6) + 8 by ring] at hc2
      refine Eq.trans (qrom_node_cost (f + 6 * dv' + 6) eenv lenv (dv' + 1) Wv _ _ _ _ _ _ _
        base tOff _ (by omega) _ _ hc1 hc2) ?_
      have hp : 1 ≤ 2 ^ dv' := Nat.one_le_two_pow
      have hpp : (2 : Nat) ^ (dv' + 1) = 2 ^ dv' + 2 ^ dv' := by ring
      simp only [qromCost, qromLeafSum_succ, Option.some_inj, Cost.mk.injEq, hpp]
      and_intros <;> first | trivial | omega

-- §15 — the recursive column, circuit half (2026-08-25)
#print axioms unaryQROMSegCoh_defines
#print axioms qrom_subst
#print axioms qrom_leaf_cost
#print axioms qrom_node_cost
#print axioms qromLeafSum_succ
#print axioms unaryQROM_elab_cost

/-! ### §15a THE SPEC HALF — `toffQROM` / `measQROM` / `cliffQROM`, and the ARRAY-Σ over `T`

⚠ THE CONTEXT CARRIES `arrs`, for the reason §13 spells out: `ctxOf` alone leaves `Ctx.arrs = []`,
`lookupArr` returns the constant `0`, the `Σ` collapses and the column would assert
`clifford = 7·(2^d − 1)` — a SMALLER, FALSE number that no build would flag.
`unaryQROMSegCoh_refutes_a_table_blind_cost` is the check that the `Σ` is load-bearing. -/

/-- …and at a FOUR-parameter `define`.  `cliffQROM(d, W, base, tOff)` is this file's first. -/
theorem evalF_app4_unfold (nm p1 p2 p3 p4 : String) (bd : SExpr)
    (hlk : geDefs.find? (fun q => q.1 == nm)
      = some (nm, { params := [p1, p2, p3, p4], body := bd }))
    (F : Nat) (c : Ctx) (A B C D : SExpr) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app nm [A, B, C, D])
      = SExpr.evalF geDefs F
          { c with vars := (p1, SExpr.evalF geDefs F c A)
                            :: (p2, SExpr.evalF geDefs F c B)
                            :: (p3, SExpr.evalF geDefs F c C)
                            :: (p4, SExpr.evalF geDefs F c D) :: c.vars } bd := by
  conv_lhs => rw [SExpr.evalF]
  rw [hlk]; rfl

noncomputable def geCtxQ (dim dv Wv base tOff : Nat) (tb : Nat → Nat) : Ctx :=
  { ctxOf geTopReq dim [("d", dv), ("W", Wv), ("base", base), ("tOff", tOff)] with
    arrs := [("T", fun j => ((tb j : ℕ) : ℂ))] }

theorem geCtxQ_vars (dim dv Wv base tOff : Nat) (tb : Nat → Nat) :
    (geCtxQ dim dv Wv base tOff tb).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("d", ((dv : ℕ) : ℂ)), ("W", ((Wv : ℕ) : ℂ)),
       ("base", ((base : ℕ) : ℂ)), ("tOff", ((tOff : ℕ) : ℂ))] := rfl

theorem lookQ_d (dim dv Wv base tOff : Nat) (tb : Nat → Nat) :
    (geCtxQ dim dv Wv base tOff tb).lookupVar "d" = ((dv : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxQ_vars]

theorem lookQ_W (dim dv Wv base tOff : Nat) (tb : Nat → Nat) :
    (geCtxQ dim dv Wv base tOff tb).lookupVar "W" = ((Wv : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxQ_vars]

theorem lookQ_base (dim dv Wv base tOff : Nat) (tb : Nat → Nat) :
    (geCtxQ dim dv Wv base tOff tb).lookupVar "base" = ((base : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxQ_vars]

theorem lookQ_tOff (dim dv Wv base tOff : Nat) (tb : Nat → Nat) :
    (geCtxQ dim dv Wv base tOff tb).lookupVar "tOff" = ((tOff : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxQ_vars]

theorem geCtxQ_lookupT (dim dv Wv base tOff : Nat) (tb : Nat → Nat) (j : Nat) :
    (geCtxQ dim dv Wv base tOff tb).lookupArr "T" j = ((tb j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, geCtxQ]

theorem toffQROM_lookup :
    geDefs.find? (fun p => p.1 == "toffQROM")
      = some ("toffQROM",
              { params := ["d"], body := SExpr.sub (.pow (.lit 2) (.var "d")) (.lit 1) }) := rfl

theorem measQROM_lookup :
    geDefs.find? (fun p => p.1 == "measQROM")
      = some ("measQROM",
              { params := ["d"], body := SExpr.sub (.pow (.lit 2) (.var "d")) (.lit 1) }) := rfl

theorem cliffQROM_lookup :
    geDefs.find? (fun p => p.1 == "cliffQROM")
      = some ("cliffQROM",
              { params := ["d", "W", "base", "tOff"],
                body := SExpr.add
                  (.mul (.lit 7) (.sub (.pow (.lit 2) (.var "d")) (.lit 1)))
                  (.sum "a" (.pow (.lit 2) (.var "d"))
                    (.sum "j" (.var "W")
                      (.app "bit"
                        [.idx "T" (.add (.add (.var "tOff") (.var "base")) (.var "a")),
                         .var "j"]))) }) := rfl

theorem unaryQROMSegCoh_resource_is_the_parse :
    geQROMReq.resource =
      [ (ResKey.toffoli, .app "toffQROM" [.var "d"])
      , (ResKey.t, .mul (.lit 7) (.app "toffQROM" [.var "d"]))
      , (ResKey.clifford,
         .app "cliffQROM" [.var "d", .var "W", .var "base", .var "tOff"])
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measQROM" [.var "d"]) ] := rfl

theorem toffQROM_value (dim dv Wv base tOff : Nat) (tb : Nat → Nat) :
    SExpr.evalF geDefs 64 (geCtxQ dim dv Wv base tOff tb) (SExpr.app "toffQROM" [.var "d"])
      = (((2 ^ dv - 1 : Nat)) : ℂ) := by
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app1_unfold "toffQROM" "d" _ toffQROM_lookup 63
        (geCtxQ dim dv Wv base tOff tb) (.var "d")]
  rw [evalF_var_any, lookQ_d]
  set c1 : Ctx := { geCtxQ dim dv Wv base tOff tb with
    vars := ("d", ((dv : Nat) : ℂ)) :: (geCtxQ dim dv Wv base tOff tb).vars } with hc1
  have l1 : c1.lookupVar "d" = ((dv : Nat) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_sub_nat geDefs 63 c1 _ _ (2 ^ dv) 1 Nat.one_le_two_pow
    (evalF_pow_two_var geDefs 63 c1 "d" dv l1) (evalF_lit_any geDefs 63 c1 1)

theorem measQROM_value (dim dv Wv base tOff : Nat) (tb : Nat → Nat) :
    SExpr.evalF geDefs 64 (geCtxQ dim dv Wv base tOff tb) (SExpr.app "measQROM" [.var "d"])
      = (((2 ^ dv - 1 : Nat)) : ℂ) := by
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app1_unfold "measQROM" "d" _ measQROM_lookup 63
        (geCtxQ dim dv Wv base tOff tb) (.var "d")]
  rw [evalF_var_any, lookQ_d]
  set c1 : Ctx := { geCtxQ dim dv Wv base tOff tb with
    vars := ("d", ((dv : Nat) : ℂ)) :: (geCtxQ dim dv Wv base tOff tb).vars } with hc1
  have l1 : c1.lookupVar "d" = ((dv : Nat) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_sub_nat geDefs 63 c1 _ _ (2 ^ dv) 1 Nat.one_le_two_pow
    (evalF_pow_two_var geDefs 63 c1 "d" dv l1) (evalF_lit_any geDefs 63 c1 1)

set_option maxHeartbeats 1000000 in
/-- ★★★★★ **THE ARRAY-Σ, TWO LEVELS DEEP, OVER A `T` READ.**  Same recipe as §13's `czMasked_value`;
the extra `.app` level and the three-term index `tOff + base + a` are the only differences. -/
theorem cliffQROM_value (dim dv Wv base tOff : Nat) (tb : Nat → Nat) :
    SExpr.evalF geDefs 64 (geCtxQ dim dv Wv base tOff tb)
        (SExpr.app "cliffQROM" [.var "d", .var "W", .var "base", .var "tOff"])
      = ((7 * (2 ^ dv - 1) + qromLeafSum Wv tOff tb base dv : Nat) : ℂ) := by
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app4_unfold "cliffQROM" "d" "W" "base" "tOff" _ cliffQROM_lookup 63
        (geCtxQ dim dv Wv base tOff tb) (.var "d") (.var "W") (.var "base") (.var "tOff")]
  rw [evalF_var_any, evalF_var_any, evalF_var_any, evalF_var_any,
      lookQ_d, lookQ_W, lookQ_base, lookQ_tOff]
  set c1 : Ctx := { geCtxQ dim dv Wv base tOff tb with
    vars := ("d", ((dv : Nat) : ℂ)) :: ("W", ((Wv : Nat) : ℂ)) :: ("base", ((base : Nat) : ℂ))
              :: ("tOff", ((tOff : Nat) : ℂ)) :: (geCtxQ dim dv Wv base tOff tb).vars } with hc1
  have l1 : c1.lookupVar "d" = ((dv : Nat) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "W" = ((Wv : Nat) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "base" = ((base : Nat) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l4 : c1.lookupVar "tOff" = ((tOff : Nat) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have larr : ∀ j, c1.lookupArr "T" j = ((tb j : ℕ) : ℂ) := by
    intro j; rw [hc1]; exact geCtxQ_lookupT dim dv Wv base tOff tb j
  have hleft : SExpr.evalF geDefs 63 c1 (.mul (.lit 7) (.sub (.pow (.lit 2) (.var "d")) (.lit 1)))
      = ((7 * (2 ^ dv - 1) : Nat) : ℂ) :=
    evalF_mul_nat geDefs 63 c1 _ _ 7 (2 ^ dv - 1) (evalF_lit_any geDefs 63 c1 7)
      (evalF_sub_nat geDefs 63 c1 _ _ (2 ^ dv) 1 Nat.one_le_two_pow
        (evalF_pow_two_var geDefs 63 c1 "d" dv l1) (evalF_lit_any geDefs 63 c1 1))
  have hright : SExpr.evalF geDefs 63 c1
      (.sum "a" (.pow (.lit 2) (.var "d"))
        (.sum "j" (.var "W")
          (.app "bit" [.idx "T" (.add (.add (.var "tOff") (.var "base")) (.var "a")), .var "j"])))
      = ((qromLeafSum Wv tOff tb base dv : Nat) : ℂ) := by
    refine (evalF_sum_nat geDefs 63 c1 "a" (.pow (.lit 2) (.var "d")) _ (2 ^ dv)
        (fun a => popW Wv (tb (tOff + base + a))) ?_ ?_).trans ?_
    · rw [evalF_pow_two_var geDefs 63 c1 "d" dv l1]
      simp only [toN, toI_natCast, Int.toNat_natCast]
    · intro a _
      set c2 : Ctx := c1.withVar "a" ((a : ℕ) : ℂ) with hc2
      have m2 : c2.lookupVar "W" = ((Wv : Nat) : ℂ) := by
        have h : c2.lookupVar "W" = c1.lookupVar "W" := by
          rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
        rw [h, l2]
      have m3 : c2.lookupVar "base" = ((base : Nat) : ℂ) := by
        have h : c2.lookupVar "base" = c1.lookupVar "base" := by
          rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
        rw [h, l3]
      have m4 : c2.lookupVar "tOff" = ((tOff : Nat) : ℂ) := by
        have h : c2.lookupVar "tOff" = c1.lookupVar "tOff" := by
          rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
        rw [h, l4]
      have ma : c2.lookupVar "a" = ((a : ℕ) : ℂ) := by
        rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
      have marr : ∀ i, c2.lookupArr "T" i = ((tb i : ℕ) : ℂ) := by
        intro i; rw [hc2]; show c1.lookupArr "T" i = _; exact larr i
      refine (evalF_sum_nat geDefs 63 c2 "j" (.var "W") _ Wv
          (fun j => if (tb (tOff + base + a)).testBit j then 1 else 0) ?_ ?_).trans ?_
      · rw [evalF_var_any, m2]
        simp only [toN, toI_natCast, Int.toNat_natCast]
      · intro i _
        set c3 : Ctx := c2.withVar "j" ((i : ℕ) : ℂ) with hc3
        have n3 : c3.lookupVar "j" = ((i : ℕ) : ℂ) := by
          rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
        have nT : c3.lookupVar "tOff" = ((tOff : Nat) : ℂ) := by
          have h : c3.lookupVar "tOff" = c2.lookupVar "tOff" := by
            rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
          rw [h, m4]
        have nB : c3.lookupVar "base" = ((base : Nat) : ℂ) := by
          have h : c3.lookupVar "base" = c2.lookupVar "base" := by
            rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
          rw [h, m3]
        have nA : c3.lookupVar "a" = ((a : ℕ) : ℂ) := by
          have h : c3.lookupVar "a" = c2.lookupVar "a" := by
            rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
          rw [h, ma]
        have narr : ∀ u, c3.lookupArr "T" u = ((tb u : ℕ) : ℂ) := by
          intro u; rw [hc3]; show c2.lookupArr "T" u = _; exact marr u
        refine evalF_bit_call 62 c3 _ _ (tb (tOff + base + a)) i ?_ ?_
        · rw [evalF_idx_any]
          have hidx : SExpr.evalF geDefs 62 c3 (.add (.add (.var "tOff") (.var "base")) (.var "a"))
              = ((tOff + base + a : ℕ) : ℂ) :=
            evalF_add_nat geDefs 62 c3 _ _ (tOff + base) a
              (evalF_add_nat geDefs 62 c3 _ _ tOff base
                (by rw [evalF_var_any]; exact nT) (by rw [evalF_var_any]; exact nB))
              (by rw [evalF_var_any]; exact nA)
          rw [hidx]
          simp only [toN, toI_natCast, Int.toNat_natCast]
          exact narr (tOff + base + a)
        · rw [evalF_var_any]; exact n3
      · rw [list_map_sum_range]; rfl
    · rw [list_map_sum_range]; rfl
  exact evalF_add_nat geDefs 63 c1 _ _ (7 * (2 ^ dv - 1)) (qromLeafSum Wv tOff tb base dv)
    hleft hright

/-- ★★★★ **`unaryQROMSegCoh`'s `resource` COLUMN HOLDS.**  All FIVE declared keys are among the five
`specCostOK` constrains, so — unlike `gRunwayAdd` — nothing here reads as `True`. -/
theorem unaryQROMSegCoh_R_count_parsed (dim dv Wv base tOff : Nat) (tb : Nat → Nat) :
    specCostOK geQROMReq geDefs 64 (geCtxQ dim dv Wv base tOff tb)
      (qromCost Wv tOff tb base dv) := by
  intro key val hmem
  rw [unaryQROMSegCoh_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 2 ^ dv - 1) (toffQROM_value dim dv Wv base tOff tb)
  · refine toI_of_natCast_eq (m := 7 * (2 ^ dv - 1)) ?_
    rw [evalF_mul', evalF_lit', toffQROM_value dim dv Wv base tOff tb]
    show _ = ((7 * (2 ^ dv - 1) : Nat) : ℂ)
    push_cast; ring
  · exact toI_of_natCast_eq (m := 7 * (2 ^ dv - 1) + qromLeafSum Wv tOff tb base dv)
      (cliffQROM_value dim dv Wv base tOff tb)
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 2 ^ dv - 1) (measQROM_value dim dv Wv base tOff tb)

/-! ### §15b ★★★★★★ THE COLUMN, WELDED -/

/-- ★★★★★★ **`unaryQROMSegCoh`'s COLUMN, AT EVERY RECURSION DEPTH.**  ⚠ The fuel is `off + 6·d + 14`,
not a numeral: a recursive unit's elaboration cost is a FUNCTION of its depth and the `SpecCost`
statement says so. -/
theorem unaryQROMSegCoh_R_count_parsed_holds (dim dv Wv base tOff : Nat) (tb : Nat → Nat)
    (env : VarEnv) (off : Nat)
    (dE WE addrE ancE pbE psE slE ssE ctE basE offE cbE : GExpr)
    (m : MapExpr) (hm : m.isId = true)
    (hd : dE.eval env [("T", tb)] = dv) (hW : WE.eval env [("T", tb)] = Wv)
    (hb : basE.eval env [("T", tb)] = base) (ho : offE.eval env [("T", tb)] = tOff) :
    SpecCost env [("T", tb)]
      (elabAt geGadgets [("T", tb)] (off + 6 * dv + 14) env
        (Circ.call "unaryQROMSegCoh"
          [dE, WE, addrE, ancE, pbE, psE, slE, ssE, ctE, basE, offE, cbE] m))
      geQROMReq geDefs 64 (geCtxQ dim dv Wv base tOff tb) :=
  Meaning.SpecCost.intro
    (unaryQROM_elab_cost tb rfl Wv dv base tOff off env env
      dE WE addrE ancE pbE psE slE ssE ctE basE offE cbE m hm hd hW hb ho)
    (unaryQROMSegCoh_R_count_parsed dim dv Wv base tOff tb)

/-! ### §15c ⚠ ANTI-VACUITY AND THE NEGATIVE CONTROLS

★ The witness table is `fun j => (7·j + 3) % 8`, which is NOT bit-symmetric — so the
`W − 1 − j` / `j` reconciliation of §15's leaf is doing work rather than holding by accident. -/

/-- A depth-2 QROM over a 3-bit window at table offset 5: `{ t := 21, toff := 3, cliff := 28,
meas := 3 }`, computed by the elaborator off the artifact. -/
theorem unaryQROMSegCoh_circuit_costs_three_toffoli :
    Circ.cost? [] [("T", fun j => (7 * j + 3) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8)] 40 []
        (Circ.call "unaryQROMSegCoh"
          [.lit 2, .lit 3, .lit 0, .lit 4, .lit 20, .lit 1, .lit 2, .lit 3, .lit 30, .lit 5,
           .lit 0, .lit 0] MapExpr.idM))
      = some { t := 21, toff := 3, cliff := 28, meas := 3 } := rfl

theorem unaryQROMSegCoh_column_is_satisfiable :
    SpecCost [] [("T", fun j => (7 * j + 3) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8)] (0 + 6 * 2 + 14) []
        (Circ.call "unaryQROMSegCoh"
          [.lit 2, .lit 3, .lit 0, .lit 4, .lit 20, .lit 1, .lit 2, .lit 3, .lit 30, .lit 5,
           .lit 0, .lit 0] MapExpr.idM))
      geQROMReq geDefs 64 (geCtxQ 64 2 3 5 0 (fun j => (7 * j + 3) % 8)) :=
  unaryQROMSegCoh_R_count_parsed_holds 64 2 3 5 0 (fun j => (7 * j + 3) % 8) [] 0
    (.lit 2) (.lit 3) (.lit 0) (.lit 4) (.lit 20) (.lit 1) (.lit 2) (.lit 3) (.lit 30) (.lit 5)
    (.lit 0) (.lit 0) MapExpr.idM rfl rfl rfl rfl rfl

/-- ⚠⚠ **AT ZERO FUEL THE CALL SURVIVES AND `Circ.cost?` REFUSES.**  This is what makes the `∃`
inside `SpecCost` load-bearing on THIS unit's own subject term. -/
theorem unaryQROMSegCoh_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env [("T", fun j => (7 * j + 3) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8)] 0 env
        (Circ.call "unaryQROMSegCoh"
          [.lit 2, .lit 3, .lit 0, .lit 4, .lit 20, .lit 1, .lit 2, .lit 3, .lit 30, .lit 5,
           .lit 0, .lit 0] MapExpr.idM))
      = none := rfl

/-- ⚠⚠ **A TABLE-BLIND COST IS REFUTED BY THIS VERY COLUMN.**  Had `geCtxQ` been `ctxOf` alone, the
`Σ` would have read every `T[…]` as `0` and the `clifford` key would have come out
`7·(2^d − 1)` — which this says is FALSE whenever the table has a set bit in the window. -/
theorem unaryQROMSegCoh_refutes_a_table_blind_cost (dim dv Wv base tOff : Nat) (tb : Nat → Nat)
    (hnz : qromLeafSum Wv tOff tb base dv ≠ 0) :
    ¬ specCostOK geQROMReq geDefs 64 (geCtxQ dim dv Wv base tOff tb)
        { qromCost Wv tOff tb base dv with cliff := 7 * (2 ^ dv - 1) } := by
  intro h
  have hgood := unaryQROMSegCoh_R_count_parsed dim dv Wv base tOff tb
  have hmem : (ResKey.clifford,
      (SExpr.app "cliffQROM" [.var "d", .var "W", .var "base", .var "tOff"]))
        ∈ geQROMReq.resource := by
    rw [unaryQROMSegCoh_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hgood _ _ hmem
  dsimp only at h1 h2
  rw [← h1] at h2
  simp only [qromCost] at h2
  omega

-- §15a/b/c — the recursive column, spec half and weld (2026-08-25)
#print axioms evalF_app4_unfold
#print axioms toffQROM_value
#print axioms measQROM_value
#print axioms cliffQROM_value
#print axioms unaryQROMSegCoh_resource_is_the_parse
#print axioms unaryQROMSegCoh_R_count_parsed
#print axioms unaryQROMSegCoh_R_count_parsed_holds
#print axioms unaryQROMSegCoh_column_is_satisfiable
#print axioms unaryQROMSegCoh_circuit_costs_three_toffoli
#print axioms unaryQROMSegCoh_unelaborated_call_refuses_to_price
#print axioms unaryQROMSegCoh_refutes_a_table_blind_cost

/-! ## §16 ★★★★★★ `mulFromLowConst` — THE NARROW-LOOP FAMILY, AND THE COLUMN §14j SAID WAS MISSING

★ `50b5e466` added a SECOND multiply-accumulate family (`mulAccConstLow` / `mulFromLowConst`) whose
first loop runs to `low` rather than to `bits`, because `cosetPrepFromZero` feeds it a register that
holds `x < 2^cm`.  §14j named exactly what was missing to price it: `mulAccConstLow_elab_cost`,
`mulFromLowConst_elab_cost`, and the four `define` values `toffMulAccConstLow`,
`cliffMulAccConstLow`, `toffMulFromLow`, `cliffMulFromLow`.  This section is those six and nothing
else — **NO NEW RULE**; the fuel is `f + 17`, the SAME as `mulInPlaceConst`, because the descent has
the same depth.

⚠⚠ ONLY THE **FIRST** LOOP NARROWS, and the artifact says so in two places at once: the circuit's
second statement is still `mulAccConst(bits, …)` and the `define` `cliffMulFromLow` still ends in
`cliffMulAccConst(bits, …)`.  A witness that narrowed both would be a DIFFERENT circuit; this column
prices the one that is shipped.

★ THE NUMBER, MEASURED BEFORE ANYTHING WAS PROVED.  At `bits = 3, low = 2, cst = 3, cstInv = 3`
(a genuine inverse pair, `3·3 = 9 ≡ 1 mod 8`) the elaborated circuit prices to
`{ t := 210, toff := 30, cliff := 85 }`:
  * `toffMulFromLow(3,2) = 2·(2·3) + 3·(2·3) = 12 + 18 = 30`, `t = 7·30 = 210`;
  * `cliffMulFromLow(3,3,3,2) = (16+16) + 9 + (16+14+14) = 32 + 9 + 44 = 85`.
`mulFromLowConst_circuit_costs_thirty_toffoli` pins it live. -/

/-! ### §16a THE CONTEXT — FOUR NAMES, AND `low` IS ONE OF THEM

⚠ `mulFromLowConst`'s `resource` line reads `bits`, `low`, `cst` and `cstInv`.  Reusing `geCtxMul`
would have evaluated `low` to `0` (`specFreeName` vacuity) and proved a column about an EMPTY first
loop — a smaller, false number that no build would have flagged. -/
noncomputable def geCtxMulLow (dim bits low cst cstInv : Nat) : Ctx :=
  ctxOf geTopReq dim [("bits", bits), ("low", low), ("cst", cst), ("cstInv", cstInv)]

theorem geCtxMulLow_vars (dim bits low cst cstInv : Nat) :
    (geCtxMulLow dim bits low cst cstInv).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("bits", ((bits : ℕ) : ℂ)), ("low", ((low : ℕ) : ℂ)),
       ("cst", ((cst : ℕ) : ℂ)), ("cstInv", ((cstInv : ℕ) : ℂ))] := rfl

theorem look_lbits (dim bits low cst cstInv : Nat) :
    (geCtxMulLow dim bits low cst cstInv).lookupVar "bits" = ((bits : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxMulLow_vars]

theorem look_llow (dim bits low cst cstInv : Nat) :
    (geCtxMulLow dim bits low cst cstInv).lookupVar "low" = ((low : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxMulLow_vars]

theorem look_lcst (dim bits low cst cstInv : Nat) :
    (geCtxMulLow dim bits low cst cstInv).lookupVar "cst" = ((cst : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxMulLow_vars]

theorem look_lcstInv (dim bits low cst cstInv : Nat) :
    (geCtxMulLow dim bits low cst cstInv).lookupVar "cstInv" = ((cstInv : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxMulLow_vars]

/-! ### §16b THE `*_defines` PINS — `rfl` AGAINST `geGadgets` -/

theorem mulAccConstLow_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "mulAccConstLow" = some d
      ∧ d.params = ["bits", "low", "cst", "srcBase", "accBase", "addBase"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0) (.var "low")
            (Circ.call "ctrlAddConst"
              [.var "bits",
               GExpr.mod (GExpr.mul (.var "cst") (GExpr.pow (.lit 2) (.var "i")))
                         (GExpr.pow (.lit 2) (.var "bits")),
               GExpr.add (.var "srcBase") (.var "i"),
               .var "accBase", .var "addBase"]
              (MapExpr.gen (.var "#i"))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ⚠ THE SECOND CALL IS `mulAccConst`, NOT `mulAccConstLow` — the narrowing is ONE-SIDED and this
`rfl` pin is where the artifact says so. -/
theorem mulFromLowConst_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "mulFromLowConst" = some d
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

/-! ### §16c THE COST WITNESSES

⚠ SPELLED TO MATCH THE `define` CHAIN'S EVALUATION ORDER, as §14c's note demands: `toff` is
`low * (2 * bits) + bits * (2 * bits)` and NOT `(low + bits) * 2 * bits`. -/

/-- the `low`-wide twin of `mulAccCliffN`.  ⚠ Note the `bits` in `popcN _ bits` does NOT narrow —
only the RANGE does; that is exactly what `cliffMulAccConstLow`'s `Σ i < low` says. -/
def mulAccLowCliffN (bits cst low : Nat) : Nat :=
  ∑ i ∈ Finset.range low,
    (2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN ((cst * 2 ^ i) % 2 ^ bits) bits + 4 * bits)

def mulAccConstLowCost (bits low cst : Nat) : Cost :=
  { t := 7 * (low * (2 * bits)), toff := low * (2 * bits), cliff := mulAccLowCliffN bits cst low }

def mulFromLowCliffN (bits cst cstInv low : Nat) : Nat :=
  mulAccLowCliffN bits cst low + 3 * bits + mulAccCliffN bits ((2 ^ bits - cstInv) % 2 ^ bits)

def mulFromLowCost (bits low cst cstInv : Nat) : Cost :=
  { t := 7 * (low * (2 * bits) + bits * (2 * bits)),
    toff := low * (2 * bits) + bits * (2 * bits),
    cliff := mulFromLowCliffN bits cst cstInv low }

/-! ### §16d THE PRICING LEMMAS -/

/-- ★★★★★ **THE NARROW VARYING-CELL LOOP.**  Identical to `mulAccConst_elab_cost` except that the
bound expression is `low`; the CELL is the same `ctrlAddConst` at the same moving constant, which is
why the two families share `ctrlAddConstCost`. -/
theorem mulAccConstLow_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE lowE cstE srcBaseE accBaseE addBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (bits low cst : Nat)
    (hbits : bitsE.eval eenv aenv = bits) (hlow : lowE.eval eenv aenv = low)
    (hcst : cstE.eval eenv aenv = cst) :
    (elabAt geGadgets aenv (f + 14) eenv
        (Circ.call "mulAccConstLow" [bitsE, lowE, cstE, srcBaseE, accBaseE, addBaseE] m)).costN?
        0 lenv aenv
      = some (mulAccConstLowCost bits low cst) := by
  subst hbits; subst hlow; subst hcst
  obtain ⟨d, hfind, hparams, hbody⟩ := mulAccConstLow_defines
  have hsub : d.body.substE (d.params.zip
      ([bitsE, lowE, cstE, srcBaseE, accBaseE, addBaseE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "i" (.lit 0) (.lit (lowE.eval eenv aenv))
          (Circ.call "ctrlAddConst"
            [.lit (bitsE.eval eenv aenv),
             GExpr.mod (GExpr.mul (.lit (cstE.eval eenv aenv))
                                  (GExpr.pow (.lit 2) (.var "i")))
                       (GExpr.pow (.lit 2) (.lit (bitsE.eval eenv aenv))),
             GExpr.add (.lit (srcBaseE.eval eenv aenv)) (.var "i"),
             .lit (accBaseE.eval eenv aenv), .lit (addBaseE.eval eenv aenv)]
            (MapExpr.gen (.var "#i"))) := by
    rw [hparams, hbody]; rfl
  have hcell : ∀ k : Nat,
      (elabAt geGadgets aenv (f + 12) (("i", (0 : Nat) + k) :: eenv)
        (Circ.call "ctrlAddConst"
          [.lit (bitsE.eval eenv aenv),
           GExpr.mod (GExpr.mul (.lit (cstE.eval eenv aenv))
                                (GExpr.pow (.lit 2) (.var "i")))
                     (GExpr.pow (.lit 2) (.lit (bitsE.eval eenv aenv))),
           GExpr.add (.lit (srcBaseE.eval eenv aenv)) (.var "i"),
           .lit (accBaseE.eval eenv aenv), .lit (addBaseE.eval eenv aenv)]
          (MapExpr.gen (.var "#i")))).costN? 0 lenv aenv
      = some (ctrlAddConstCost (bitsE.eval eenv aenv)
                ((cstE.eval eenv aenv * 2 ^ k) % 2 ^ (bitsE.eval eenv aenv))) := by
    intro k
    rw [Nat.zero_add]
    exact ctrlAddConst_elab_cost (("i", k) :: eenv) lenv f _ _ _ _ _
      (MapExpr.gen (.var "#i")) rfl _ _ rfl rfl
  show (elabAt geGadgets aenv (f + 12 + 2) eenv
    (Circ.call "mulAccConstLow" [bitsE, lowE, cstE, srcBaseE, accBaseE, addBaseE] m)).costN?
      0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_sum
    (genv := geGadgets) (aenv := aenv) eenv lenv (f + 12) hfind
    [bitsE, lowE, cstE, srcBaseE, accBaseE, addBaseE] hm rfl hsub
    (fun k => ctrlAddConstCost (bitsE.eval eenv aenv)
                ((cstE.eval eenv aenv * 2 ^ k) % 2 ^ (bitsE.eval eenv aenv))) hcell) ?_
  have htrip : (GExpr.lit (lowE.eval eenv aenv)).eval eenv aenv
      - (GExpr.lit 0).eval eenv aenv = lowE.eval eenv aenv := by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  rw [htrip]
  simp only [Option.some_inj, mulAccConstLowCost, mulAccLowCliffN, ctrlAddConstCost, Cost.mk.injEq]
  and_intros <;>
    first
      | (rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring)
      | rfl
      | trivial
      | simp

theorem mulFromLowConst_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE lowE cstE cstInvE regBaseE accBaseE addBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (bits low cst cstInv : Nat)
    (hbits : bitsE.eval eenv aenv = bits) (hlow : lowE.eval eenv aenv = low)
    (hcst : cstE.eval eenv aenv = cst) (hcstInv : cstInvE.eval eenv aenv = cstInv) :
    (elabAt geGadgets aenv (f + 17) eenv
        (Circ.call "mulFromLowConst"
          [bitsE, lowE, cstE, cstInvE, regBaseE, accBaseE, addBaseE] m)).costN? 0 lenv aenv
      = some (mulFromLowCost bits low cst cstInv) := by
  subst hbits; subst hlow; subst hcst; subst hcstInv
  obtain ⟨d, hfind, hparams, hbody⟩ := mulFromLowConst_defines
  have hsub : d.body.substE (d.params.zip
      ([bitsE, lowE, cstE, cstInvE, regBaseE, accBaseE, addBaseE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "mulAccConstLow"
            [.lit (bitsE.eval eenv aenv), .lit (lowE.eval eenv aenv),
             .lit (cstE.eval eenv aenv), .lit (regBaseE.eval eenv aenv),
             .lit (accBaseE.eval eenv aenv), .lit (addBaseE.eval eenv aenv)]
            (MapExpr.gen (.var "#i")))
          (Circ.seq
            (Circ.call "accYSwapG"
              [.lit (bitsE.eval eenv aenv), .lit (regBaseE.eval eenv aenv), .lit 1,
               .lit (accBaseE.eval eenv aenv), .lit 1]
              (MapExpr.gen (.var "#i")))
            (Circ.call "mulAccConst"
              [.lit (bitsE.eval eenv aenv),
               GExpr.mod (GExpr.sub (GExpr.pow (.lit 2) (.lit (bitsE.eval eenv aenv)))
                                    (.lit (cstInvE.eval eenv aenv)))
                         (GExpr.pow (.lit 2) (.lit (bitsE.eval eenv aenv))),
               .lit (regBaseE.eval eenv aenv), .lit (accBaseE.eval eenv aenv),
               .lit (addBaseE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 16 + 1) eenv
    (Circ.call "mulFromLowConst"
      [bitsE, lowE, cstE, cstInvE, regBaseE, accBaseE, addBaseE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 16) eenv hfind
        [bitsE, lowE, cstE, cstInvE, regBaseE, accBaseE, addBaseE] hm, hsub,
      show f + 16 = f + 15 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 15 = f + 14 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (mulAccConstLow_elab_cost eenv lenv (f + 1) _ _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl
      (bitsE.eval eenv aenv) (lowE.eval eenv aenv) (cstE.eval eenv aenv)
      (by first | rfl | simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]) (by first | rfl | simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand])
      (by first | rfl | simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (accYSwapG_elab_cost eenv lenv (f + 8) _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl
        (bitsE.eval eenv aenv) (by first | rfl | simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]))
      (mulAccConst_elab_cost eenv lenv f _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl
        (bitsE.eval eenv aenv)
        ((2 ^ bitsE.eval eenv aenv - cstInvE.eval eenv aenv) % 2 ^ bitsE.eval eenv aenv)
        (by first | rfl | simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand])
        (by first | rfl | simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand])))) ?_
  simp only [Option.some_inj, mulFromLowCost, mulFromLowCliffN, mulAccConstLowCost,
    mulAccConstCost, accYSwapCost, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega | ring | simp

/-! ### §16e THE SPEC HALF — four `define`s, and the Σ that narrows -/

theorem toffMulAccConstLow_lookup :
    geDefs.find? (fun p => p.1 == "toffMulAccConstLow")
      = some ("toffMulAccConstLow",
              { params := ["bits", "low"],
                body := SExpr.mul (.var "low") (.app "toffRelocAdder" [.var "bits"]) }) := rfl

theorem toffMulFromLow_lookup :
    geDefs.find? (fun p => p.1 == "toffMulFromLow")
      = some ("toffMulFromLow",
              { params := ["bits", "low"],
                body := SExpr.add (.app "toffMulAccConstLow" [.var "bits", .var "low"])
                                  (.app "toffMulAccConst" [.var "bits"]) }) := rfl

theorem cliffMulAccConstLow_lookup :
    geDefs.find? (fun p => p.1 == "cliffMulAccConstLow")
      = some ("cliffMulAccConstLow",
              { params := ["bits", "cst", "low"],
                body := SExpr.sum "i" (.var "low")
                          (.app "cliffCtrlAddConst"
                            [.var "bits",
                             .mod (.mul (.var "cst") (.pow (.lit 2) (.var "i")))
                                  (.pow (.lit 2) (.var "bits"))]) }) := rfl

theorem cliffMulFromLow_lookup :
    geDefs.find? (fun p => p.1 == "cliffMulFromLow")
      = some ("cliffMulFromLow",
              { params := ["bits", "cst", "cstInv", "low"],
                body := SExpr.add
                          (.add (.app "cliffMulAccConstLow"
                                  [.var "bits", .var "cst", .var "low"])
                                (.mul (.lit 3) (.var "bits")))
                          (.app "cliffMulAccConst"
                            [.var "bits",
                             .mod (.sub (.pow (.lit 2) (.var "bits")) (.var "cstInv"))
                                  (.pow (.lit 2) (.var "bits"))]) }) := rfl

theorem toffMulAccConstLow_value (F : Nat) (c : Ctx) (B L : SExpr) (bits low : Nat)
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ))
    (hL : ∀ f, SExpr.evalF geDefs f c L = ((low : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 2) c (SExpr.app "toffMulAccConstLow" [B, L])
      = ((low * (2 * bits) : ℕ) : ℂ) := by
  rw [evalF_app2_unfold "toffMulAccConstLow" "bits" "low" _ toffMulAccConstLow_lookup (F + 1)
        c B L, hB (F + 1), hL (F + 1)]
  set c1 : Ctx :=
    { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("low", ((low : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have l2 : ∀ f, SExpr.evalF geDefs f c1 (.var "low") = ((low : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat geDefs (F + 1) c1 _ _ low (2 * bits) (l2 (F + 1))
    (relocAdder_coef_value F c1 "toffRelocAdder" 2 _ bits toffRelocAdder_lookup l1)

theorem toffMulFromLow_value (F : Nat) (c : Ctx) (B L : SExpr) (bits low : Nat)
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ))
    (hL : ∀ f, SExpr.evalF geDefs f c L = ((low : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app "toffMulFromLow" [B, L])
      = ((low * (2 * bits) + bits * (2 * bits) : ℕ) : ℂ) := by
  rw [evalF_app2_unfold "toffMulFromLow" "bits" "low" _ toffMulFromLow_lookup (F + 2) c B L,
      hB (F + 2), hL (F + 2)]
  set c1 : Ctx :=
    { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("low", ((low : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have l2 : ∀ f, SExpr.evalF geDefs f c1 (.var "low") = ((low : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat geDefs (F + 2) c1 _ _ (low * (2 * bits)) (bits * (2 * bits))
    (toffMulAccConstLow_value F c1 _ _ bits low l1 l2)
    (toffMulAccConst_value F c1 _ bits l1)

/-- ★★★★★ **THE NARROWED Σ OVER A MOVING CONSTANT** — the spec-side twin of
`mulAccConstLow_elab_cost`.  ⚠ The `Σ`'s bound is `low` and the popcount's WIDTH is still `bits`;
getting that pair the wrong way round is precisely the transcription error the two halves would
never catch separately. -/
theorem cliffMulAccConstLow_value (F : Nat) (c : Ctx) (B Cst L : SExpr) (bits cst low : Nat)
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ))
    (hC : ∀ f, SExpr.evalF geDefs f c Cst = ((cst : ℕ) : ℂ))
    (hL : ∀ f, SExpr.evalF geDefs f c L = ((low : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 4) c (SExpr.app "cliffMulAccConstLow" [B, Cst, L])
      = ((mulAccLowCliffN bits cst low : ℕ) : ℂ) := by
  rw [evalF_app3_unfold "cliffMulAccConstLow" "bits" "cst" "low" _ cliffMulAccConstLow_lookup
        (F + 3) c B Cst L, hB (F + 3), hC (F + 3), hL (F + 3)]
  set c1 : Ctx :=
    { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("cst", ((cst : ℕ) : ℂ))
                      :: ("low", ((low : ℕ) : ℂ)) :: c.vars } with hc1
  have ll : c1.lookupVar "low" = ((low : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  refine (evalF_sum_nat geDefs (F + 3) c1 "i" (.var "low") _ low
      (fun j => 2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN ((cst * 2 ^ j) % 2 ^ bits) bits + 4 * bits)
      ?_ ?_).trans ?_
  · rw [evalF_var_any, ll]; simp only [toN, toI_natCast, Int.toNat_natCast]
  · intro j _
    set c2 : Ctx := c1.withVar "i" ((j : ℕ) : ℂ) with hc2
    have mb : ∀ f, SExpr.evalF geDefs f c2 (.var "bits") = ((bits : ℕ) : ℂ) := by
      intro f; rw [evalF_var_any, hc2, hc1]; simp [Ctx.withVar, Ctx.lookupVar]
    have mbv : c2.lookupVar "bits" = ((bits : ℕ) : ℂ) := by
      rw [hc2, hc1]; simp [Ctx.withVar, Ctx.lookupVar]
    have mc : ∀ f, SExpr.evalF geDefs f c2 (.var "cst") = ((cst : ℕ) : ℂ) := by
      intro f; rw [evalF_var_any, hc2, hc1]; simp [Ctx.withVar, Ctx.lookupVar]
    have mi : c2.lookupVar "i" = ((j : ℕ) : ℂ) := by
      rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
    have harg : ∀ f, SExpr.evalF geDefs f c2
        (.mod (.mul (.var "cst") (.pow (.lit 2) (.var "i"))) (.pow (.lit 2) (.var "bits")))
        = (((cst * 2 ^ j) % 2 ^ bits : ℕ) : ℂ) := by
      intro f
      exact evalF_mod_nat geDefs f c2 _ _ (cst * 2 ^ j) (2 ^ bits) (by positivity)
        (evalF_mul_nat geDefs f c2 _ _ cst (2 ^ j) (mc f)
          (evalF_pow_two_var geDefs f c2 "i" j mi))
        (evalF_pow_two_var geDefs f c2 "bits" bits mbv)
    exact cliffCtrlAdd_shape_value F c2 "cliffCtrlAddConst" _ _ bits ((cst * 2 ^ j) % 2 ^ bits)
      cliffCtrlAddConst_lookup mb harg
  · rw [list_map_sum_range]; rfl

/-- ⚠ `hle : cstInv ≤ 2^bits` IS THE BLOCK'S OWN `requires cstInv < 2^bits`, for the reason
`cliffMulInPlace_value` records: `SExpr.evalF` subtracts in ℂ, ℕ truncates at zero. -/
theorem cliffMulFromLow_value (F : Nat) (c : Ctx) (B Cst CstInv L : SExpr)
    (bits cst cstInv low : Nat) (hle : cstInv ≤ 2 ^ bits)
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ))
    (hC : ∀ f, SExpr.evalF geDefs f c Cst = ((cst : ℕ) : ℂ))
    (hI : ∀ f, SExpr.evalF geDefs f c CstInv = ((cstInv : ℕ) : ℂ))
    (hL : ∀ f, SExpr.evalF geDefs f c L = ((low : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 5) c (SExpr.app "cliffMulFromLow" [B, Cst, CstInv, L])
      = ((mulFromLowCliffN bits cst cstInv low : ℕ) : ℂ) := by
  rw [evalF_app4_unfold "cliffMulFromLow" "bits" "cst" "cstInv" "low" _ cliffMulFromLow_lookup
        (F + 4) c B Cst CstInv L, hB (F + 4), hC (F + 4), hI (F + 4), hL (F + 4)]
  set c1 : Ctx :=
    { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("cst", ((cst : ℕ) : ℂ))
                      :: ("cstInv", ((cstInv : ℕ) : ℂ)) :: ("low", ((low : ℕ) : ℂ))
                      :: c.vars } with hc1
  have lb : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lbv : c1.lookupVar "bits" = ((bits : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lc : ∀ f, SExpr.evalF geDefs f c1 (.var "cst") = ((cst : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have li : ∀ f, SExpr.evalF geDefs f c1 (.var "cstInv") = ((cstInv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have ll : ∀ f, SExpr.evalF geDefs f c1 (.var "low") = ((low : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have harg : ∀ f, SExpr.evalF geDefs f c1
      (.mod (.sub (.pow (.lit 2) (.var "bits")) (.var "cstInv")) (.pow (.lit 2) (.var "bits")))
      = (((2 ^ bits - cstInv) % 2 ^ bits : ℕ) : ℂ) := by
    intro f
    exact evalF_mod_nat geDefs f c1 _ _ (2 ^ bits - cstInv) (2 ^ bits) (by positivity)
      (evalF_sub_nat geDefs f c1 _ _ (2 ^ bits) cstInv hle
        (evalF_pow_two_var geDefs f c1 "bits" bits lbv) (li f))
      (evalF_pow_two_var geDefs f c1 "bits" bits lbv)
  show SExpr.evalF geDefs (F + 4) c1 _ = _
  refine evalF_add_nat geDefs (F + 4) c1 _ _
    (mulAccLowCliffN bits cst low + 3 * bits)
    (mulAccCliffN bits ((2 ^ bits - cstInv) % 2 ^ bits))
    (evalF_add_nat geDefs (F + 4) c1 _ _ (mulAccLowCliffN bits cst low) (3 * bits)
      (cliffMulAccConstLow_value F c1 _ _ _ bits cst low lb lc ll)
      (evalF_mul_nat geDefs (F + 4) c1 _ _ 3 bits (evalF_lit_any geDefs (F + 4) c1 3)
        (lb (F + 4))))
    (cliffMulAccConst_value F c1 _ _ bits ((2 ^ bits - cstInv) % 2 ^ bits) lb harg)

/-! ### §16f THE PARSE PIN AND THE COLUMN -/

theorem mulFromLowConst_resource_is_the_parse :
    geMulLowReq.resource =
      [ (ResKey.toffoli, .app "toffMulFromLow" [.var "bits", .var "low"])
      , (ResKey.t, .mul (.lit 7) (.app "toffMulFromLow" [.var "bits", .var "low"]))
      , (ResKey.clifford,
         .app "cliffMulFromLow" [.var "bits", .var "cst", .var "cstInv", .var "low"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.qubits, .add (.mul (.lit 3) (.var "bits")) (.lit 1)) ] := rfl

/-- ★★★★ **`mulFromLowConst`'s `resource` COLUMN HOLDS.**  ⚠ FOUR of the six declared keys are among
the five `specCostOK` constrains (`toffoli`, `t`, `clifford`, `rot`, `meas` — all five of those, in
fact); `qubits` reads as `True` and is the last `trivial`. -/
theorem mulFromLowConst_R_count_parsed (dim bits low cst cstInv : Nat)
    (hle : cstInv ≤ 2 ^ bits) :
    specCostOK geMulLowReq geDefs 64 (geCtxMulLow dim bits low cst cstInv)
      (mulFromLowCost bits low cst cstInv) := by
  have lb : ∀ f, SExpr.evalF geDefs f (geCtxMulLow dim bits low cst cstInv) (.var "bits")
      = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_lbits dim bits low cst cstInv
  have ll : ∀ f, SExpr.evalF geDefs f (geCtxMulLow dim bits low cst cstInv) (.var "low")
      = ((low : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_llow dim bits low cst cstInv
  have lc : ∀ f, SExpr.evalF geDefs f (geCtxMulLow dim bits low cst cstInv) (.var "cst")
      = ((cst : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_lcst dim bits low cst cstInv
  have li : ∀ f, SExpr.evalF geDefs f (geCtxMulLow dim bits low cst cstInv) (.var "cstInv")
      = ((cstInv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_lcstInv dim bits low cst cstInv
  have htoff : SExpr.evalF geDefs 64 (geCtxMulLow dim bits low cst cstInv)
      (SExpr.app "toffMulFromLow" [.var "bits", .var "low"])
      = ((low * (2 * bits) + bits * (2 * bits) : ℕ) : ℂ) :=
    toffMulFromLow_value 61 _ _ _ bits low lb ll
  have hcliff : SExpr.evalF geDefs 64 (geCtxMulLow dim bits low cst cstInv)
      (SExpr.app "cliffMulFromLow" [.var "bits", .var "cst", .var "cstInv", .var "low"])
      = ((mulFromLowCliffN bits cst cstInv low : ℕ) : ℂ) :=
    cliffMulFromLow_value 59 _ _ _ _ _ bits cst cstInv low hle lb lc li ll
  intro key val hmem
  rw [mulFromLowConst_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := low * (2 * bits) + bits * (2 * bits)) htoff
  · refine toI_of_natCast_eq (m := 7 * (low * (2 * bits) + bits * (2 * bits))) ?_
    rw [evalF_mul', evalF_lit', htoff]; push_cast; ring
  · exact toI_of_natCast_eq (m := mulFromLowCliffN bits cst cstInv low) hcliff
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ★★★★★★ **`mulFromLowConst`'s COLUMN, WELDED.** -/
theorem mulFromLowConst_R_count_parsed_holds (dim bits low cst cstInv : Nat)
    (hle : cstInv ≤ 2 ^ bits) (env : VarEnv) (off : Nat)
    (bitsE lowE cstE cstInvE regBaseE accBaseE addBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hbits : bitsE.eval env [] = bits) (hlow : lowE.eval env [] = low)
    (hcst : cstE.eval env [] = cst) (hcstInv : cstInvE.eval env [] = cstInv) :
    SpecCost env []
      (elabAt geGadgets [] (off + 17) env
        (Circ.call "mulFromLowConst"
          [bitsE, lowE, cstE, cstInvE, regBaseE, accBaseE, addBaseE] m))
      geMulLowReq geDefs 64 (geCtxMulLow dim bits low cst cstInv) :=
  Meaning.SpecCost.intro
    (mulFromLowConst_elab_cost env env off bitsE lowE cstE cstInvE regBaseE accBaseE addBaseE m hm
      bits low cst cstInv hbits hlow hcst hcstInv)
    (mulFromLowConst_R_count_parsed dim bits low cst cstInv hle)

/-! ### §16g ⚠ ANTI-VACUITY — EVERY `requires` CONJUNCT CHECKED NUMERICALLY

`mulFromLowConst` at `bits = 3, low = 2, cst = 3, cstInv = 3, regBase = 0, accBase = 3,
addBase = 6`, `dim = 64`:
`0 < 3` ✓; `0 < 2` ✓; `2 ≤ 3` ✓; `3·3 % 8 = 9 % 8 = 1` ✓ (a GENUINE inverse pair, not `1·1`);
`3 < 8` ✓; `3 < 8` ✓; `0 + 3 ≤ 3` ✓; `3 + 3 ≤ 6` ✓; `6 + 3 + 1 = 10 ≤ 64` ✓.
★ AND THE `∀ x < 2^low` BINDER IS INHABITED — `2^2 = 4 > 0`, so `x = 0` is admissible; `low = bits`
recovers `mulInPlaceConst`'s statement, which is the sense in which the narrower `requires` is a
RE-DERIVATION and not a dodge. -/

theorem mulFromLowConst_column_is_satisfiable :
    SpecCost [] []
      (elabAt geGadgets [] (0 + 17) []
        (Circ.call "mulFromLowConst"
          [.lit 3, .lit 2, .lit 3, .lit 3, .lit 0, .lit 3, .lit 6] MapExpr.idM))
      geMulLowReq geDefs 64 (geCtxMulLow 64 3 2 3 3) :=
  mulFromLowConst_R_count_parsed_holds 64 3 2 3 3 (by norm_num) [] 0
    (.lit 3) (.lit 2) (.lit 3) (.lit 3) (.lit 0) (.lit 3) (.lit 6) MapExpr.idM rfl rfl rfl rfl rfl

/-- ⚠⚠ AND THE NUMBER IS NOT `0`, and it is SMALLER than `mulInPlaceConst`'s at the same width —
`30` Toffoli against `36`, which is the whole content of the narrowing. -/
theorem mulFromLowConst_circuit_costs_thirty_toffoli :
    Circ.cost? [] []
      (elabAt geGadgets [] 30 []
        (Circ.call "mulFromLowConst"
          [.lit 3, .lit 2, .lit 3, .lit 3, .lit 0, .lit 3, .lit 6] MapExpr.idM))
      = some { t := 210, toff := 30, cliff := 85 } := rfl

theorem mulFromLowConst_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (Circ.call "mulFromLowConst"
        [.lit 3, .lit 2, .lit 3, .lit 3, .lit 0, .lit 3, .lit 6] MapExpr.idM) = none := rfl

/-- ⚠⚠ **THE COLUMN CAN REFUSE, AND `low` IS ONE OF THE THINGS IT REFUSES ON.**  Stated at an
ARBITRARY `Cost`, so it is about the column and not one unlucky number. -/
theorem mulFromLowConst_refutes_a_wrong_clifford (dim bits low cst cstInv : Nat)
    (hle : cstInv ≤ 2 ^ bits) (kc : Cost)
    (hk : kc.cliff ≠ mulFromLowCliffN bits cst cstInv low) :
    ¬ specCostOK geMulLowReq geDefs 64 (geCtxMulLow dim bits low cst cstInv) kc := by
  intro h
  have lb : ∀ f, SExpr.evalF geDefs f (geCtxMulLow dim bits low cst cstInv) (.var "bits")
      = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_lbits dim bits low cst cstInv
  have ll : ∀ f, SExpr.evalF geDefs f (geCtxMulLow dim bits low cst cstInv) (.var "low")
      = ((low : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_llow dim bits low cst cstInv
  have lc : ∀ f, SExpr.evalF geDefs f (geCtxMulLow dim bits low cst cstInv) (.var "cst")
      = ((cst : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_lcst dim bits low cst cstInv
  have li : ∀ f, SExpr.evalF geDefs f (geCtxMulLow dim bits low cst cstInv) (.var "cstInv")
      = ((cstInv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_lcstInv dim bits low cst cstInv
  have hcliff : SExpr.evalF geDefs 64 (geCtxMulLow dim bits low cst cstInv)
      (SExpr.app "cliffMulFromLow" [.var "bits", .var "cst", .var "cstInv", .var "low"])
      = ((mulFromLowCliffN bits cst cstInv low : ℕ) : ℂ) :=
    cliffMulFromLow_value 59 _ _ _ _ _ bits cst cstInv low hle lb lc li ll
  have hmem : (ResKey.clifford,
      SExpr.app "cliffMulFromLow"
        [SExpr.var "bits", SExpr.var "cst", SExpr.var "cstInv", SExpr.var "low"])
      ∈ geMulLowReq.resource := by
    rw [mulFromLowConst_resource_is_the_parse]; simp
  have h2 : ((kc.cliff : ℕ) : ℤ) = toI (SExpr.evalF geDefs 64
      (geCtxMulLow dim bits low cst cstInv)
      (SExpr.app "cliffMulFromLow"
        [SExpr.var "bits", SExpr.var "cst", SExpr.var "cstInv", SExpr.var "low"])) :=
    h _ _ hmem
  rw [← toI_of_natCast_eq (m := mulFromLowCliffN bits cst cstInv low) hcliff] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ AND THE CONTROL IS INHABITED — at `(3,2,3,3)` the true value is `85`, so `84` is REJECTED. -/
theorem mulFromLowConst_refutes_eightyfour :
    ¬ specCostOK geMulLowReq geDefs 64 (geCtxMulLow 64 3 2 3 3) { cliff := 84 } :=
  mulFromLowConst_refutes_a_wrong_clifford 64 3 2 3 3 (by norm_num) { cliff := 84 }
    (by
      first
        | decide
        | norm_num [mulFromLowCliffN, mulAccLowCliffN, mulAccCliffN,
            FormalRV.QParamSpec.BasisCostAlgebra.popcN, Finset.sum_range_succ])

/-- ⚠⚠⚠ **AND THE NARROWING IS LOAD-BEARING, PROVED AS A `¬`.**  `mulInPlaceConst`'s Clifford count
at the same `(bits, cst, cstInv)` is `99`, `mulFromLowConst`'s at `low = 2` is `85`: a column that
re-used the FULL-width `define` for the narrow gadget would be FALSE.  This is the negative control
that the `low` in the `Σ` bound is not decorative. -/
theorem mulFromLowConst_refutes_the_full_width_clifford :
    ¬ specCostOK geMulLowReq geDefs 64 (geCtxMulLow 64 3 2 3 3)
        { cliff := mulInPlaceCliffN 3 3 3 } :=
  mulFromLowConst_refutes_a_wrong_clifford 64 3 2 3 3 (by norm_num)
    { cliff := mulInPlaceCliffN 3 3 3 }
    (by
      first
        | decide
        | norm_num [mulInPlaceCliffN, mulFromLowCliffN, mulAccLowCliffN, mulAccCliffN,
            FormalRV.QParamSpec.BasisCostAlgebra.popcN, Finset.sum_range_succ])

-- §16 — the narrow-loop family (2026-08-25)
#print axioms mulAccConstLow_defines
#print axioms mulFromLowConst_defines
#print axioms mulAccConstLow_elab_cost
#print axioms mulFromLowConst_elab_cost
#print axioms toffMulAccConstLow_value
#print axioms toffMulFromLow_value
#print axioms cliffMulAccConstLow_value
#print axioms cliffMulFromLow_value
#print axioms mulFromLowConst_resource_is_the_parse
#print axioms mulFromLowConst_R_count_parsed
#print axioms mulFromLowConst_R_count_parsed_holds
#print axioms mulFromLowConst_column_is_satisfiable
#print axioms mulFromLowConst_circuit_costs_thirty_toffoli
#print axioms mulFromLowConst_unelaborated_call_refuses_to_price
#print axioms mulFromLowConst_refutes_a_wrong_clifford
#print axioms mulFromLowConst_refutes_eightyfour
#print axioms mulFromLowConst_refutes_the_full_width_clifford

/-! ## §17 ✅ `cosetPrepFromZero` — **THE RETRACTED COLUMN, RE-CLOSED AGAINST THE CURRENT ARTIFACT**

§14j retracted this column on 2026-08-25 because commit `50b5e466` replaced `mulInPlaceConst` by
`mulFromLowConst` inside the gadget: the subject CIRCUIT ceased to exist, and five `rfl` pins failed
at once as soon as anything forced a re-parse.  §16 supplies the four `define` values and the two
pricing lemmas §14j named as missing, so the column is re-stated here **about the circuit that is
actually shipped** — the commented-out §14 declarations are left in place as the record of what was
claimed about the old one.

⚠ THE `resource` LINE MOVED TOO: `toffCosetPrep` now takes `(bits, cm)` and `cliffCosetPrep`
delegates to `cliffMulFromLow`.  Both lookups below are `rfl` against the CURRENT parse. -/

theorem cosetPrepFromZero_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "cosetPrepFromZero" = some d
      ∧ d.params = ["bits", "cm", "N", "Ninv", "k", "regBase", "accBase", "addBase"]
      ∧ d.body =
          Circ.seq
            (Circ.call "hadamards" [.var "regBase", .var "cm"] (MapExpr.gen (.var "#i")))
            (Circ.seq
              (Circ.call "mulFromLowConst"
                [.var "bits", .var "cm", .var "N", .var "Ninv", .var "regBase", .var "accBase",
                 .var "addBase"]
                (MapExpr.gen (.var "#i")))
              (Circ.call "addConstInto"
                [.var "bits", .var "k", .var "regBase", .var "addBase"]
                (MapExpr.gen (.var "#i")))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ⚠ SPELLED IN THE `define` CHAIN'S ORDER: `toffCosetPrep(bits, cm) = toffMulFromLow(bits, cm)
    + toffRelocAdder(bits)`, i.e. `(cm·(2·bits) + bits·(2·bits)) + 2·bits`. -/
def cosetPrepLowCost (bits cm nn ninv kk : Nat) : Cost :=
  { t := 7 * (cm * (2 * bits) + bits * (2 * bits) + 2 * bits),
    toff := cm * (2 * bits) + bits * (2 * bits) + 2 * bits,
    cliff := cm + mulFromLowCliffN bits nn ninv cm
             + (2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN kk bits + 4 * bits) }

/-- ★ THE FUEL IS STILL `f + 20`.  `mulFromLowConst` costs the same `+17` as the `mulInPlaceConst`
it replaced — the descent gained a `define` level on the SPEC side, not a call level on the CIRCUIT
side, and saying which is which is the point. -/
theorem cosetPrepFromZero_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE cmE nnE ninvE kE regBaseE accBaseE addBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (bits cm nn ninv kv : Nat)
    (hbits : bitsE.eval eenv aenv = bits) (hcm : cmE.eval eenv aenv = cm)
    (hnn : nnE.eval eenv aenv = nn) (hni : ninvE.eval eenv aenv = ninv)
    (hk : kE.eval eenv aenv = kv) :
    (elabAt geGadgets aenv (f + 20) eenv
        (Circ.call "cosetPrepFromZero"
          [bitsE, cmE, nnE, ninvE, kE, regBaseE, accBaseE, addBaseE] m)).costN? 0 lenv aenv
      = some (cosetPrepLowCost bits cm nn ninv kv) := by
  subst hbits; subst hcm; subst hnn; subst hni; subst hk
  obtain ⟨d, hfind, hparams, hbody⟩ := cosetPrepFromZero_defines
  have hsub : d.body.substE (d.params.zip
      ([bitsE, cmE, nnE, ninvE, kE, regBaseE, accBaseE, addBaseE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "hadamards"
            [.lit (regBaseE.eval eenv aenv), .lit (cmE.eval eenv aenv)]
            (MapExpr.gen (.var "#i")))
          (Circ.seq
            (Circ.call "mulFromLowConst"
              [.lit (bitsE.eval eenv aenv), .lit (cmE.eval eenv aenv),
               .lit (nnE.eval eenv aenv), .lit (ninvE.eval eenv aenv),
               .lit (regBaseE.eval eenv aenv), .lit (accBaseE.eval eenv aenv),
               .lit (addBaseE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))
            (Circ.call "addConstInto"
              [.lit (bitsE.eval eenv aenv), .lit (kE.eval eenv aenv),
               .lit (regBaseE.eval eenv aenv), .lit (addBaseE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 19 + 1) eenv
    (Circ.call "cosetPrepFromZero"
      [bitsE, cmE, nnE, ninvE, kE, regBaseE, accBaseE, addBaseE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 19) eenv hfind
        [bitsE, cmE, nnE, ninvE, kE, regBaseE, accBaseE, addBaseE] hm, hsub,
      show f + 19 = f + 18 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 18 = f + 17 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (hadamards_elab_cost eenv lenv (f + 15) _ _ (MapExpr.gen (.var "#i")) rfl
      (cmE.eval eenv aenv) (by first | rfl | simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (mulFromLowConst_elab_cost eenv lenv f _ _ _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl
        (bitsE.eval eenv aenv) (cmE.eval eenv aenv) (nnE.eval eenv aenv) (ninvE.eval eenv aenv)
        (by first | rfl | simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]) (by first | rfl | simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand])
        (by first | rfl | simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]) (by first | rfl | simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]))
      (addConstInto_elab_cost eenv lenv (f + 5) _ _ _ _ (MapExpr.gen (.var "#i")) rfl
        (bitsE.eval eenv aenv) (kE.eval eenv aenv)
        (by first | rfl | simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]) (by first | rfl | simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand])))) ?_
  simp only [Option.some_inj, cosetPrepLowCost, hadamardsCost, mulFromLowCost, mulFromLowCliffN,
    addConstIntoCost, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega | ring | simp

/-! ### §17b THE SPEC HALF — the two `define`s that MOVED -/

theorem toffCosetPrep_lookup :
    geDefs.find? (fun p => p.1 == "toffCosetPrep")
      = some ("toffCosetPrep",
              { params := ["bits", "cm"],
                body := SExpr.add (.app "toffMulFromLow" [.var "bits", .var "cm"])
                                  (.app "toffRelocAdder" [.var "bits"]) }) := rfl

theorem cliffCosetPrep_lookup :
    geDefs.find? (fun p => p.1 == "cliffCosetPrep")
      = some ("cliffCosetPrep",
              { params := ["bits", "cm", "N", "Ninv", "k"],
                body := SExpr.add
                          (.add (.var "cm")
                                (.app "cliffMulFromLow"
                                  [.var "bits", .var "N", .var "Ninv", .var "cm"]))
                          (.app "cliffAddConstInto" [.var "bits", .var "k"]) }) := rfl

theorem toffCosetPrep_value (F : Nat) (c : Ctx) (B Cm : SExpr) (bits cm : Nat)
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ))
    (hcm : ∀ f, SExpr.evalF geDefs f c Cm = ((cm : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 4) c (SExpr.app "toffCosetPrep" [B, Cm])
      = ((cm * (2 * bits) + bits * (2 * bits) + 2 * bits : ℕ) : ℂ) := by
  rw [evalF_app2_unfold "toffCosetPrep" "bits" "cm" _ toffCosetPrep_lookup (F + 3) c B Cm,
      hB (F + 3), hcm (F + 3)]
  set c1 : Ctx :=
    { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("cm", ((cm : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have l2 : ∀ f, SExpr.evalF geDefs f c1 (.var "cm") = ((cm : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat geDefs (F + 3) c1 _ _
    (cm * (2 * bits) + bits * (2 * bits)) (2 * bits)
    (toffMulFromLow_value F c1 _ _ bits cm l1 l2)
    (relocAdder_coef_value (F + 2) c1 "toffRelocAdder" 2 _ bits toffRelocAdder_lookup l1)

theorem cliffCosetPrep_value (F : Nat) (c : Ctx) (B Cm Nn Ninv K : SExpr)
    (bits cm nn ninv kv : Nat) (hle : ninv ≤ 2 ^ bits)
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ))
    (hcm : ∀ f, SExpr.evalF geDefs f c Cm = ((cm : ℕ) : ℂ))
    (hn : ∀ f, SExpr.evalF geDefs f c Nn = ((nn : ℕ) : ℂ))
    (hi : ∀ f, SExpr.evalF geDefs f c Ninv = ((ninv : ℕ) : ℂ))
    (hk : ∀ f, SExpr.evalF geDefs f c K = ((kv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 6) c (SExpr.app "cliffCosetPrep" [B, Cm, Nn, Ninv, K])
      = ((cm + mulFromLowCliffN bits nn ninv cm
          + (2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN kv bits + 4 * bits) : ℕ) : ℂ) := by
  rw [evalF_app5_unfold "cliffCosetPrep" "bits" "cm" "N" "Ninv" "k" _ cliffCosetPrep_lookup (F + 5)
        c B Cm Nn Ninv K, hB (F + 5), hcm (F + 5), hn (F + 5), hi (F + 5), hk (F + 5)]
  set c1 : Ctx :=
    { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("cm", ((cm : ℕ) : ℂ))
                      :: ("N", ((nn : ℕ) : ℂ)) :: ("Ninv", ((ninv : ℕ) : ℂ))
                      :: ("k", ((kv : ℕ) : ℂ)) :: c.vars } with hc1
  have lb : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lcm : ∀ f, SExpr.evalF geDefs f c1 (.var "cm") = ((cm : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have ln : ∀ f, SExpr.evalF geDefs f c1 (.var "N") = ((nn : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have li : ∀ f, SExpr.evalF geDefs f c1 (.var "Ninv") = ((ninv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lk : ∀ f, SExpr.evalF geDefs f c1 (.var "k") = ((kv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  show SExpr.evalF geDefs (F + 5) c1 _ = _
  refine evalF_add_nat geDefs (F + 5) c1 _ _
    (cm + mulFromLowCliffN bits nn ninv cm)
    (2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN kv bits + 4 * bits)
    (evalF_add_nat geDefs (F + 5) c1 _ _ cm (mulFromLowCliffN bits nn ninv cm)
      (lcm (F + 5))
      (cliffMulFromLow_value F c1 _ _ _ _ bits nn ninv cm hle lb ln li lcm))
    (cliffCtrlAdd_shape_value (F + 2) c1 "cliffAddConstInto" _ _ bits kv
      cliffAddConstInto_lookup lb lk)

/-! ### §17c THE PARSE PIN AND THE COLUMN -/

theorem cosetPrepFromZero_resource_is_the_parse :
    geCosetReq.resource =
      [ (ResKey.toffoli, .app "toffCosetPrep" [.var "bits", .var "cm"])
      , (ResKey.t, .mul (.lit 7) (.app "toffCosetPrep" [.var "bits", .var "cm"]))
      , (ResKey.clifford,
         .app "cliffCosetPrep" [.var "bits", .var "cm", .var "N", .var "Ninv", .var "k"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.qubits, .add (.mul (.lit 3) (.var "bits")) (.lit 1)) ] := rfl

theorem cosetPrepFromZero_R_count_parsed (dim bits cm nn ninv kv : Nat)
    (hle : ninv ≤ 2 ^ bits) :
    specCostOK geCosetReq geDefs 64 (geCtxCoset dim bits cm nn ninv kv)
      (cosetPrepLowCost bits cm nn ninv kv) := by
  have lb : ∀ f, SExpr.evalF geDefs f (geCtxCoset dim bits cm nn ninv kv) (.var "bits")
      = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxCoset_vars]
  have lcm : ∀ f, SExpr.evalF geDefs f (geCtxCoset dim bits cm nn ninv kv) (.var "cm")
      = ((cm : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxCoset_vars]
  have ln : ∀ f, SExpr.evalF geDefs f (geCtxCoset dim bits cm nn ninv kv) (.var "N")
      = ((nn : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxCoset_vars]
  have li : ∀ f, SExpr.evalF geDefs f (geCtxCoset dim bits cm nn ninv kv) (.var "Ninv")
      = ((ninv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxCoset_vars]
  have lk : ∀ f, SExpr.evalF geDefs f (geCtxCoset dim bits cm nn ninv kv) (.var "k")
      = ((kv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxCoset_vars]
  have htoff : SExpr.evalF geDefs 64 (geCtxCoset dim bits cm nn ninv kv)
      (SExpr.app "toffCosetPrep" [.var "bits", .var "cm"])
      = ((cm * (2 * bits) + bits * (2 * bits) + 2 * bits : ℕ) : ℂ) :=
    toffCosetPrep_value 60 _ _ _ bits cm lb lcm
  have hcliff : SExpr.evalF geDefs 64 (geCtxCoset dim bits cm nn ninv kv)
      (SExpr.app "cliffCosetPrep" [.var "bits", .var "cm", .var "N", .var "Ninv", .var "k"])
      = ((cm + mulFromLowCliffN bits nn ninv cm
          + (2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN kv bits + 4 * bits) : ℕ) : ℂ) :=
    cliffCosetPrep_value 58 _ _ _ _ _ _ bits cm nn ninv kv hle lb lcm ln li lk
  intro key val hmem
  rw [cosetPrepFromZero_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := cm * (2 * bits) + bits * (2 * bits) + 2 * bits) htoff
  · refine toI_of_natCast_eq
      (m := 7 * (cm * (2 * bits) + bits * (2 * bits) + 2 * bits)) ?_
    rw [evalF_mul', evalF_lit', htoff]; push_cast; ring
  · exact toI_of_natCast_eq
      (m := cm + mulFromLowCliffN bits nn ninv cm
              + (2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN kv bits + 4 * bits)) hcliff
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

theorem cosetPrepFromZero_R_count_parsed_holds (dim bits cm nn ninv kv : Nat)
    (hle : ninv ≤ 2 ^ bits) (env : VarEnv) (off : Nat)
    (bitsE cmE nnE ninvE kE regBaseE accBaseE addBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hbits : bitsE.eval env [] = bits) (hcm : cmE.eval env [] = cm)
    (hnn : nnE.eval env [] = nn) (hni : ninvE.eval env [] = ninv) (hk : kE.eval env [] = kv) :
    SpecCost env []
      (elabAt geGadgets [] (off + 20) env
        (Circ.call "cosetPrepFromZero"
          [bitsE, cmE, nnE, ninvE, kE, regBaseE, accBaseE, addBaseE] m))
      geCosetReq geDefs 64 (geCtxCoset dim bits cm nn ninv kv) :=
  Meaning.SpecCost.intro
    (cosetPrepFromZero_elab_cost env env off bitsE cmE nnE ninvE kE regBaseE accBaseE addBaseE m hm
      bits cm nn ninv kv hbits hcm hnn hni hk)
    (cosetPrepFromZero_R_count_parsed dim bits cm nn ninv kv hle)

/-! ### §17d ⚠ ANTI-VACUITY — EVERY `requires` CONJUNCT CHECKED NUMERICALLY

`cosetPrepFromZero` at `bits = 3, cm = 2, N = 5, Ninv = 5, k = 1, regBase = 0, accBase = 3,
addBase = 6`, `dim = 64`:
`0 < 2` ✓; `2 ≤ 3` ✓; `1 < 5` ✓; `5 % 2 = 1` ✓; `5·5 % 8 = 25 % 8 = 1` ✓; `5 < 8` ✓; `5 < 8` ✓;
`0 + 3 ≤ 3` ✓; `3 + 3 ≤ 6` ✓; `6 + 3 + 1 = 10 ≤ 64` ✓.  **EVERY conjunct of the block's own
`requires`, at the same point the live `Circ.cost?` pin measures.** -/

theorem cosetPrepFromZero_column_is_satisfiable :
    SpecCost [] []
      (elabAt geGadgets [] (0 + 20) []
        (Circ.call "cosetPrepFromZero"
          [.lit 3, .lit 2, .lit 5, .lit 5, .lit 1, .lit 0, .lit 3, .lit 6] MapExpr.idM))
      geCosetReq geDefs 64 (geCtxCoset 64 3 2 5 5 1) :=
  cosetPrepFromZero_R_count_parsed_holds 64 3 2 5 5 1 (by norm_num) [] 0
    (.lit 3) (.lit 2) (.lit 5) (.lit 5) (.lit 1) (.lit 0) (.lit 3) (.lit 6) MapExpr.idM rfl
    rfl rfl rfl rfl rfl

-- §17 — the re-closed coset-prep column (2026-08-25)
#print axioms cosetPrepFromZero_defines
#print axioms cosetPrepFromZero_elab_cost
#print axioms toffCosetPrep_lookup
#print axioms cliffCosetPrep_lookup
#print axioms toffCosetPrep_value
#print axioms cliffCosetPrep_value
#print axioms cosetPrepFromZero_resource_is_the_parse
#print axioms cosetPrepFromZero_R_count_parsed
#print axioms cosetPrepFromZero_R_count_parsed_holds
#print axioms cosetPrepFromZero_column_is_satisfiable

/-! ## §18 ★★★★★★ `gIdealIQFT` — TWO NESTED VARYING-CELL LOOPS, AND THE FIRST `rot` COLUMN IN THIS
    LANE

⚠⚠ §10.5 RECORDED THIS UNIT AS "the one INDEPENDENT remainder" and named its blocker as SHAPE:
*"its inner loop is `for (m·wExp//nA)·nA ≤ u < m·wExp + i`, a `forRange` whose LOWER bound is
non-zero AND depends on the outer binder, and whose CELL costs `{cliff := 2, t := 2}` at `d = 1` and
`{cliff := 2, rot := 2}` at `d ≥ 2`."*  ★ **EVERY CLAUSE OF THAT IS TRUE AND NONE OF IT IS A
BLOCKER.**  `Grover.cost_unrollAsc_sum` is indexed by the trip number `k`, not by the loop variable,
so a non-zero lower bound is simply an offset inside the cell's own arithmetic; and the case split
is `crzCost`'s, not a new rule's.  The work §10.5 said "was not attempted" is the ARITHMETIC below,
and it is four `Finset` lemmas.

## ★★ THE LADDER, AND WHY THE THREE `define`s ARE THE LINES THEY ARE

Trip `k` of the inner loop sits at `u = lo + k` and its `Rz` index is `d = (m·wExp + i) − u
= L − k`, where `L = ladderLen(wExp, nA, m, i)` is the trip count.  So the angle indices enumerate
`L, L−1, …, 1` — **never `0`** — and `crzCost` splits them in exactly one place:

  * `crzCost 1 = rzCost 2 + rzCost 2 + {cliff := 2} = { t := 2, cliff := 2 }`  (T-class)
  * `crzCost (j+2) = rzCost (j+3) + rzCost (j+3) + {cliff := 2} = { rot := 2, cliff := 2 }`

⇒ per inner loop: `t = 2·min(L,1)` (exactly one trip is at `d = 1`, and none if `L = 0`),
`rot = 2·(L−1)`, `cliff = 2·L`; plus the outer trip's own `H` at `{cliff := 1}`.  Summing over
`i < wExp` gives `tIdealRead`, `rotIdealRead` and `cliffIdealRead = wExp + 2·Σ L` **verbatim** —
the `wExp` in the `clifford` line is the `H` column, which is the sort of thing that only becomes
visible when the two halves are proved equal rather than eyeballed.

⚠ `max(L−1, 0)` IS NOT `evalF_sub_nat`.  At `L = 0` the spec side subtracts in ℂ and gets `−1`; the
`max` is what rescues it, and ℕ-monus agrees only AFTER the `max` is taken.  `evalF_max_sub_one`
below is that step, and it is stated at an ARBITRARY sub-expression rather than assumed away with a
`1 ≤ L` hypothesis that the block's `requires` does not supply (at `i = 0, m·wExp % nA = 0` the
length genuinely IS zero).

## ★ THE NUMBERS, MEASURED BEFORE ANYTHING WAS PROVED

`(wExp, expWire, numMults, nA) = (4, 0, 2, 4)` prices to `{ t := 12, cliff := 32, rot := 12 }`,
which is `Σ_m {tIdealRead, cliffIdealRead, rotIdealRead}` exactly.
`gIdealIQFT_circuit_costs_twelve_rotations` pins it live. -/

/-! ### §18a THE TWO MISSING ℕ BRIDGES — `min` AND A `max` OVER A ℂ SUBTRACTION

⚠ These belong in `QParamSpec/QParamEval.lean` beside `evalF_add_nat`/`evalF_sub_nat`, and are
stated HERE only because this pass owns one file.  **They are general — nothing in either mentions
GE2021** except the `geDefs` instantiation.  Reported as a rail request rather than added behind a
sibling's back. -/

private theorem evalF_min_one (F : Nat) (c : Ctx) (A : SExpr) (av : Nat)
    (hA : SExpr.evalF geDefs F c A = ((av : ℕ) : ℂ)) :
    SExpr.evalF geDefs F c (.min A (.lit 1)) = ((min av 1 : ℕ) : ℂ) := by
  rw [evalF_min_any, hA, evalF_lit_any]
  have hre : (((av : ℕ) : ℂ)).re = (av : ℝ) := by simp
  have hre1 : (((1 : ℕ) : ℂ)).re = (1 : ℝ) := by simp
  rw [hre, hre1]
  by_cases h : av ≤ 1
  · have hr : (av : ℝ) ≤ 1 := by exact_mod_cast h
    rw [if_pos hr, Nat.min_eq_left h]
  · have hr : ¬ ((av : ℝ) ≤ 1) := by
      intro hc; exact h (by exact_mod_cast hc)
    rw [if_neg hr, show min av 1 = 1 from by omega]

/-- ★★ **`max(A − 1, 0)` IS ℕ-MONUS — AND THE `max` IS WHAT MAKES IT SO.**  Without the `max` the
    two sides genuinely disagree at `A = 0` (ℂ gives `−1`, ℕ gives `0`); with it they agree at
    EVERY `A`, so no side condition is needed and none is invented. -/
private theorem evalF_max_sub_one (F : Nat) (c : Ctx) (A : SExpr) (av : Nat)
    (hA : SExpr.evalF geDefs F c A = ((av : ℕ) : ℂ)) :
    SExpr.evalF geDefs F c (.max (.sub A (.lit 1)) (.lit 0)) = ((av - 1 : ℕ) : ℂ) := by
  rw [evalF_max_any, evalF_sub_any, hA, evalF_lit_any, evalF_lit_any]
  have hre : ((((av : ℕ) : ℂ) - (((1 : ℕ) : ℂ)))).re = (av : ℝ) - 1 := by simp
  have hre0 : (((0 : ℕ) : ℂ)).re = (0 : ℝ) := by simp
  rw [hre, hre0]
  by_cases h : av ≤ 1
  · have hr : (av : ℝ) - 1 ≤ 0 := by
      have : (av : ℝ) ≤ 1 := by exact_mod_cast h
      linarith
    rw [if_pos hr, show av - 1 = 0 from by omega]
  · have h1 : 1 ≤ av := by omega
    have hr : ¬ ((av : ℝ) - 1 ≤ 0) := by
      intro hc
      have : (av : ℝ) ≤ 1 := by linarith
      exact h (by exact_mod_cast this)
    rw [if_neg hr, Nat.cast_sub h1]

/-! ### §18b THE `crzCost` LADDER — the case split, and its four sums

⚠ THE LEAF PRICES ARE QUOTED, NOT INVENTED, and neither moves: `crzCost 0 = { cliff := 3 }` is
frozen (and unreachable here — the ladder never emits index `0`), `rzCost 2 = { t := 1 }`,
`rzCost k = { rot := 1 }` for `k ≥ 3`. -/

private theorem crzCost_one : crzCost 1 = ({ t := 2, cliff := 2 } : Cost) := rfl

private theorem crzCost_ge_two (j : Nat) : crzCost (j + 2) = ({ rot := 2, cliff := 2 } : Cost) :=
  rfl

/-- ⚠ THE PROJECTIONS ARE SEPARATE LEMMAS ON PURPOSE: `omega` does not reduce a structure
projection, so `rw [crzCost_ge_two]` alone leaves `({rot := 2, cliff := 2} : Cost).t` as an opaque
atom and the arithmetic silently stops being provable. -/
private theorem crzCost_one_t : (crzCost 1).t = 2 := rfl
private theorem crzCost_one_rot : (crzCost 1).rot = 0 := rfl
private theorem crzCost_one_cliff : (crzCost 1).cliff = 2 := rfl
private theorem crzCost_ge_two_t (j : Nat) : (crzCost (j + 2)).t = 0 := rfl
private theorem crzCost_ge_two_rot (j : Nat) : (crzCost (j + 2)).rot = 2 := rfl
private theorem crzCost_ge_two_cliff (j : Nat) : (crzCost (j + 2)).cliff = 2 := rfl

/-- ★ A tiny leaf: an elaborated `ctrl q (Rz t k)` at ground indices is `crzCost k` and nothing
    else.  Stated so the ladder proof never has to unfold `Circ.costN?` by hand. -/
private theorem cost_ctrl_Rz_lit (lenv : VarEnv) (aenv : ArrEnv) (a b c : Nat) :
    (Circ.ctrl (GExpr.lit a) (Circ.Rz (GExpr.lit b) (GExpr.lit c))).costN? 0 lenv aenv
      = some (crzCost c) := rfl

/-- ★ **THE REFLECTION.**  The summand's index is `L − k`, which runs DOWN; every sum below is
    stated at `j + 1`, which runs UP.  `Finset.sum_range_reflect` is the whole of the bridge —
    exactly as §15's leaf needed it for `W − 1 − j`. -/
private theorem ladder_reflect (g : Nat → Nat) (L : Nat) :
    ∑ k ∈ Finset.range L, g (L - k) = ∑ j ∈ Finset.range L, g (j + 1) := by
  have h := Finset.sum_range_reflect (fun j => g (j + 1)) L
  rw [← h]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  simp only [Finset.mem_range] at hj
  congr 1
  omega

private theorem crz_t_sum (L : Nat) :
    ∑ j ∈ Finset.range L, (crzCost (j + 1)).t = 2 * min L 1 := by
  induction L with
  | zero => simp
  | succ L' ih =>
      rw [Finset.sum_range_succ, ih]
      cases L' with
      | zero => decide
      | succ L'' =>
          rw [show L'' + 1 + 1 = L'' + 2 from rfl, crzCost_ge_two_t]
          omega

private theorem crz_rot_sum (L : Nat) :
    ∑ j ∈ Finset.range L, (crzCost (j + 1)).rot = 2 * (L - 1) := by
  induction L with
  | zero => simp
  | succ L' ih =>
      rw [Finset.sum_range_succ, ih]
      cases L' with
      | zero => decide
      | succ L'' =>
          rw [show L'' + 1 + 1 = L'' + 2 from rfl, crzCost_ge_two_rot]
          omega

private theorem crz_cliff_sum (L : Nat) :
    ∑ j ∈ Finset.range L, (crzCost (j + 1)).cliff = 2 * L := by
  induction L with
  | zero => simp
  | succ L' ih =>
      rw [Finset.sum_range_succ, ih]
      cases L' with
      | zero => decide
      | succ L'' =>
          rw [show L'' + 1 + 1 = L'' + 2 from rfl, crzCost_ge_two_cliff]
          omega

private theorem crz_toff_sum (L : Nat) :
    ∑ j ∈ Finset.range L, (crzCost (j + 1)).toff = 0 := by
  refine Finset.sum_eq_zero (fun j _ => ?_)
  cases j with
  | zero => decide
  | succ j' => rw [show j' + 1 + 1 = j' + 2 from rfl, crzCost_ge_two]

private theorem crz_meas_sum (L : Nat) :
    ∑ j ∈ Finset.range L, (crzCost (j + 1)).meas = 0 := by
  refine Finset.sum_eq_zero (fun j _ => ?_)
  cases j with
  | zero => decide
  | succ j' => rw [show j' + 1 + 1 = j' + 2 from rfl, crzCost_ge_two]

/-! ### §18c THE `*_defines` PINS AND THE COST WITNESSES -/

theorem gIdealIQFTRead_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "gIdealIQFTRead" = some d
      ∧ d.params = ["wExp", "expWire", "m", "nA"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0) (.var "wExp")
            (Circ.seq
              (Circ.forRange "u"
                (GExpr.mul (GExpr.div (GExpr.mul (.var "m") (.var "wExp")) (.var "nA"))
                           (.var "nA"))
                (GExpr.add (GExpr.mul (.var "m") (.var "wExp")) (.var "i"))
                (Circ.ctrl (GExpr.add (.var "expWire") (.var "u"))
                  (Circ.Rz
                    (GExpr.add (GExpr.add (.var "expWire")
                                          (GExpr.mul (.var "m") (.var "wExp"))) (.var "i"))
                    (GExpr.sub (GExpr.add (GExpr.mul (.var "m") (.var "wExp")) (.var "i"))
                               (.var "u")))))
              (Circ.H (GExpr.add (GExpr.add (.var "expWire")
                                            (GExpr.mul (.var "m") (.var "wExp"))) (.var "i")))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gIdealIQFT_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "gIdealIQFT" = some d
      ∧ d.params = ["wExp", "expWire", "numMults", "nA"]
      ∧ d.body =
          Circ.forRange "m" (.lit 0) (.var "numMults")
            (Circ.call "gIdealIQFTRead"
              [.var "wExp", .var "expWire", .var "m", .var "nA"]
              (MapExpr.gen (.var "#i"))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- `ladderLen(wExp, nA, m, i)` in ℕ — the inner loop's trip count. -/
def ladderLenN (wExp nA mv i : Nat) : Nat := mv * wExp + i - mv * wExp / nA * nA

/-- one outer trip: an inner ladder of `L` controlled rotations plus one `H`. -/
def idealReadCost (wExp nA mv : Nat) : Cost :=
  { t := 2 * ∑ i ∈ Finset.range wExp, min (ladderLenN wExp nA mv i) 1,
    rot := 2 * ∑ i ∈ Finset.range wExp, (ladderLenN wExp nA mv i - 1),
    cliff := wExp + 2 * ∑ i ∈ Finset.range wExp, ladderLenN wExp nA mv i }

def idealIQFTCost (wExp nA numMults : Nat) : Cost :=
  { t := ∑ mv ∈ Finset.range numMults, (idealReadCost wExp nA mv).t,
    rot := ∑ mv ∈ Finset.range numMults, (idealReadCost wExp nA mv).rot,
    cliff := ∑ mv ∈ Finset.range numMults, (idealReadCost wExp nA mv).cliff }

/-! ### §18d THE PRICING LEMMAS -/

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **THE NESTED VARYING-CELL LOOP.**  The inner `forRange`'s lower bound reads the OUTER
binder, and `cost_unrollAsc_sum` does not care: it is indexed by the trip NUMBER. -/
theorem gIdealIQFTRead_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (wExpE expWireE mE nAE : GExpr) (mp : MapExpr) (hmp : mp.isId = true)
    (wExp nA mv : Nat)
    (hw : wExpE.eval eenv aenv = wExp) (hmv : mE.eval eenv aenv = mv)
    (hn : nAE.eval eenv aenv = nA) :
    (elabAt geGadgets aenv (f + 6) eenv
        (Circ.call "gIdealIQFTRead" [wExpE, expWireE, mE, nAE] mp)).costN? 0 lenv aenv
      = some (idealReadCost wExp nA mv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gIdealIQFTRead_defines
  have hsub : d.body.substE (d.params.zip
      ([wExpE, expWireE, mE, nAE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "i" (.lit 0) (.lit wExp)
          (Circ.seq
            (Circ.forRange "u"
              (GExpr.mul (GExpr.div (GExpr.mul (.lit mv) (.lit wExp)) (.lit nA)) (.lit nA))
              (GExpr.add (GExpr.mul (.lit mv) (.lit wExp)) (.var "i"))
              (Circ.ctrl (GExpr.add (.lit (expWireE.eval eenv aenv)) (.var "u"))
                (Circ.Rz
                  (GExpr.add (GExpr.add (.lit (expWireE.eval eenv aenv))
                                        (GExpr.mul (.lit mv) (.lit wExp))) (.var "i"))
                  (GExpr.sub (GExpr.add (GExpr.mul (.lit mv) (.lit wExp)) (.var "i"))
                             (.var "u")))))
            (Circ.H (GExpr.add (GExpr.add (.lit (expWireE.eval eenv aenv))
                                          (GExpr.mul (.lit mv) (.lit wExp))) (.var "i")))) := by
    rw [hparams, hbody, ← hw, ← hmv, ← hn]; rfl
  have hcell : ∀ k : Nat,
      (elabAt geGadgets aenv (f + 4) (("i", (0 : Nat) + k) :: eenv)
        (Circ.seq
          (Circ.forRange "u"
            (GExpr.mul (GExpr.div (GExpr.mul (.lit mv) (.lit wExp)) (.lit nA)) (.lit nA))
            (GExpr.add (GExpr.mul (.lit mv) (.lit wExp)) (.var "i"))
            (Circ.ctrl (GExpr.add (.lit (expWireE.eval eenv aenv)) (.var "u"))
              (Circ.Rz
                (GExpr.add (GExpr.add (.lit (expWireE.eval eenv aenv))
                                      (GExpr.mul (.lit mv) (.lit wExp))) (.var "i"))
                (GExpr.sub (GExpr.add (GExpr.mul (.lit mv) (.lit wExp)) (.var "i"))
                           (.var "u")))))
          (Circ.H (GExpr.add (GExpr.add (.lit (expWireE.eval eenv aenv))
                                        (GExpr.mul (.lit mv) (.lit wExp)))
                             (.var "i"))))).costN? 0 lenv aenv
      = some ({ t := 2 * min (ladderLenN wExp nA mv k) 1,
                rot := 2 * (ladderLenN wExp nA mv k - 1),
                cliff := 2 * ladderLenN wExp nA mv k + 1 } : Cost) := by
    intro k
    have hL : (GExpr.add (GExpr.mul (GExpr.lit mv) (GExpr.lit wExp)) (GExpr.var "i")).eval
          (("i", (0 : Nat) + k) :: eenv) aenv
        - (GExpr.mul (GExpr.div (GExpr.mul (GExpr.lit mv) (GExpr.lit wExp)) (GExpr.lit nA))
            (GExpr.lit nA)).eval (("i", (0 : Nat) + k) :: eenv) aenv
        = ladderLenN wExp nA mv k := by
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, ladderLenN]
    have hinner : ∀ k2 : Nat,
        (elabAt geGadgets aenv (f + 2)
          (("u", (GExpr.mul (GExpr.div (GExpr.mul (GExpr.lit mv) (GExpr.lit wExp))
                    (GExpr.lit nA)) (GExpr.lit nA)).eval (("i", (0 : Nat) + k) :: eenv) aenv + k2)
            :: ("i", (0 : Nat) + k) :: eenv)
          (Circ.ctrl (GExpr.add (.lit (expWireE.eval eenv aenv)) (.var "u"))
            (Circ.Rz
              (GExpr.add (GExpr.add (.lit (expWireE.eval eenv aenv))
                                    (GExpr.mul (.lit mv) (.lit wExp))) (.var "i"))
              (GExpr.sub (GExpr.add (GExpr.mul (.lit mv) (.lit wExp)) (.var "i"))
                         (.var "u"))))).costN? 0 lenv aenv
        = some (crzCost (ladderLenN wExp nA mv k - k2)) := by
      intro k2
      rw [show f + 2 = f + 1 + 1 from rfl, FormalRV.QParam.elab_ctrl,
          FormalRV.QParam.elab_Rz, cost_ctrl_Rz_lit]
      congr 2
      simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, ladderLenN]
      all_goals omega
    rw [show f + 4 = f + 3 + 1 from rfl, FormalRV.QParam.elab_seq]
    refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (x := ({ t := 2 * min (ladderLenN wExp nA mv k) 1,
               rot := 2 * (ladderLenN wExp nA mv k - 1),
               cliff := 2 * ladderLenN wExp nA mv k } : Cost)) ?_
      (show (elabAt geGadgets aenv (f + 3) (("i", (0 : Nat) + k) :: eenv)
          (Circ.H (GExpr.add (GExpr.add (.lit (expWireE.eval eenv aenv))
                                        (GExpr.mul (.lit mv) (.lit wExp)))
                             (.var "i")))).costN? 0 lenv aenv
        = some ({ cliff := 1 } : Cost) from rfl)) ?_
    · rw [show f + 3 = f + 2 + 1 from rfl, FormalRV.QParam.elab_forRange, hL]
      refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_sum lenv aenv 0
        (fun k2 => crzCost (ladderLenN wExp nA mv k - k2)) hinner _) ?_
      simp only [Option.some_inj, Cost.mk.injEq,
        ladder_reflect (fun j => (crzCost j).t),
        ladder_reflect (fun j => (crzCost j).toff),
        ladder_reflect (fun j => (crzCost j).cliff),
        ladder_reflect (fun j => (crzCost j).rot),
        ladder_reflect (fun j => (crzCost j).meas)]
      exact ⟨crz_t_sum _, crz_toff_sum _, crz_cliff_sum _, crz_rot_sum _, crz_meas_sum _⟩
    · simp only [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Option.some_inj, Cost.mk.injEq]
      and_intros <;> first | rfl | omega | simp
  show (elabAt geGadgets aenv (f + 4 + 2) eenv
    (Circ.call "gIdealIQFTRead" [wExpE, expWireE, mE, nAE] mp)).costN? 0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_sum
    (genv := geGadgets) (aenv := aenv) eenv lenv (f + 4) hfind
    [wExpE, expWireE, mE, nAE] hmp rfl hsub
    (fun k => ({ t := 2 * min (ladderLenN wExp nA mv k) 1,
                 rot := 2 * (ladderLenN wExp nA mv k - 1),
                 cliff := 2 * ladderLenN wExp nA mv k + 1 } : Cost)) hcell) ?_
  have htrip : (GExpr.lit wExp).eval eenv aenv - (GExpr.lit 0).eval eenv aenv = wExp := by
    simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  rw [htrip]
  simp only [Option.some_inj, idealReadCost, Cost.mk.injEq]
  and_intros <;>
    first
      | (trivial; done)
      | (simp; done)
      | (rw [Finset.mul_sum]; done)
      | (rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
             Nat.mul_one, Finset.mul_sum]; omega)

set_option maxHeartbeats 1000000 in
theorem gIdealIQFT_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (wExpE expWireE numMultsE nAE : GExpr) (mp : MapExpr) (hmp : mp.isId = true)
    (wExp nA numMults : Nat)
    (hw : wExpE.eval eenv aenv = wExp) (hnm : numMultsE.eval eenv aenv = numMults)
    (hn : nAE.eval eenv aenv = nA) :
    (elabAt geGadgets aenv (f + 8) eenv
        (Circ.call "gIdealIQFT" [wExpE, expWireE, numMultsE, nAE] mp)).costN? 0 lenv aenv
      = some (idealIQFTCost wExp nA numMults) := by
  subst hw; subst hnm; subst hn
  obtain ⟨d, hfind, hparams, hbody⟩ := gIdealIQFT_defines
  have hsub : d.body.substE (d.params.zip
      ([wExpE, expWireE, numMultsE, nAE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "m" (.lit 0) (.lit (numMultsE.eval eenv aenv))
          (Circ.call "gIdealIQFTRead"
            [.lit (wExpE.eval eenv aenv), .lit (expWireE.eval eenv aenv), .var "m",
             .lit (nAE.eval eenv aenv)]
            (MapExpr.gen (.var "#i"))) := by
    rw [hparams, hbody]; rfl
  have hcell : ∀ k : Nat,
      (elabAt geGadgets aenv (f + 6) (("m", (0 : Nat) + k) :: eenv)
        (Circ.call "gIdealIQFTRead"
          [.lit (wExpE.eval eenv aenv), .lit (expWireE.eval eenv aenv), .var "m",
           .lit (nAE.eval eenv aenv)]
          (MapExpr.gen (.var "#i")))).costN? 0 lenv aenv
      = some (idealReadCost (wExpE.eval eenv aenv) (nAE.eval eenv aenv) k) := by
    intro k
    rw [Nat.zero_add]
    exact gIdealIQFTRead_elab_cost (("m", k) :: eenv) lenv f _ _ _ _
      (MapExpr.gen (.var "#i")) rfl _ _ _ rfl rfl rfl
  show (elabAt geGadgets aenv (f + 6 + 2) eenv
    (Circ.call "gIdealIQFT" [wExpE, expWireE, numMultsE, nAE] mp)).costN? 0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_sum
    (genv := geGadgets) (aenv := aenv) eenv lenv (f + 6) hfind
    [wExpE, expWireE, numMultsE, nAE] hmp rfl hsub
    (fun k => idealReadCost (wExpE.eval eenv aenv) (nAE.eval eenv aenv) k) hcell) ?_
  have htrip : (GExpr.lit (numMultsE.eval eenv aenv)).eval eenv aenv
      - (GExpr.lit 0).eval eenv aenv = numMultsE.eval eenv aenv := by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  rw [htrip]
  simp only [Option.some_inj, idealIQFTCost, idealReadCost, Cost.mk.injEq]
  and_intros <;> first | (trivial; done) | (rfl; done) | (simp; done)

/-! ### §18e THE SPEC HALF — `ladderLen`, and the three `Σ`s over it -/

theorem ladderLen_lookup :
    geDefs.find? (fun p => p.1 == "ladderLen")
      = some ("ladderLen",
              { params := ["wExp", "nA", "m", "i"],
                body := SExpr.sub
                          (.add (.mul (.var "m") (.var "wExp")) (.var "i"))
                          (.mul (.fdiv (.mul (.var "m") (.var "wExp")) (.var "nA"))
                                (.var "nA")) }) := rfl

theorem tIdealRead_lookup :
    geDefs.find? (fun p => p.1 == "tIdealRead")
      = some ("tIdealRead",
              { params := ["wExp", "nA", "m"],
                body := SExpr.mul (.lit 2)
                          (.sum "i" (.var "wExp")
                            (.min (.app "ladderLen"
                                    [.var "wExp", .var "nA", .var "m", .var "i"])
                                  (.lit 1))) }) := rfl

theorem rotIdealRead_lookup :
    geDefs.find? (fun p => p.1 == "rotIdealRead")
      = some ("rotIdealRead",
              { params := ["wExp", "nA", "m"],
                body := SExpr.mul (.lit 2)
                          (.sum "i" (.var "wExp")
                            (.max (.sub (.app "ladderLen"
                                          [.var "wExp", .var "nA", .var "m", .var "i"])
                                        (.lit 1))
                                  (.lit 0))) }) := rfl

theorem cliffIdealRead_lookup :
    geDefs.find? (fun p => p.1 == "cliffIdealRead")
      = some ("cliffIdealRead",
              { params := ["wExp", "nA", "m"],
                body := SExpr.add (.var "wExp")
                          (.mul (.lit 2)
                            (.sum "i" (.var "wExp")
                              (.app "ladderLen"
                                [.var "wExp", .var "nA", .var "m", .var "i"]))) }) := rfl

/-- ⚠ THE `hle` FOR THE `.sub` IS FREE, AND SAYING SO IS THE POINT: `(x / nA) * nA ≤ x` is
`Nat.div_mul_le_self`, so no `requires` conjunct is consumed and the value lemma holds at EVERY
`(wExp, nA, m, i)` — including `nA = 0`, where `evalF_fdiv_nat` and `Nat./` agree on `0`. -/
theorem ladderLen_value (F : Nat) (c : Ctx) (WE NE ME IE : SExpr) (wExp nA mv i : Nat)
    (hW : ∀ f, SExpr.evalF geDefs f c WE = ((wExp : ℕ) : ℂ))
    (hN : ∀ f, SExpr.evalF geDefs f c NE = ((nA : ℕ) : ℂ))
    (hM : ∀ f, SExpr.evalF geDefs f c ME = ((mv : ℕ) : ℂ))
    (hI : ∀ f, SExpr.evalF geDefs f c IE = ((i : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app "ladderLen" [WE, NE, ME, IE])
      = ((ladderLenN wExp nA mv i : ℕ) : ℂ) := by
  rw [evalF_app4_unfold "ladderLen" "wExp" "nA" "m" "i" _ ladderLen_lookup F c WE NE ME IE,
      hW F, hN F, hM F, hI F]
  set c1 : Ctx :=
    { c with vars := ("wExp", ((wExp : ℕ) : ℂ)) :: ("nA", ((nA : ℕ) : ℂ))
                      :: ("m", ((mv : ℕ) : ℂ)) :: ("i", ((i : ℕ) : ℂ)) :: c.vars } with hc1
  have lw : ∀ f, SExpr.evalF geDefs f c1 (.var "wExp") = ((wExp : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have ln : ∀ f, SExpr.evalF geDefs f c1 (.var "nA") = ((nA : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lm : ∀ f, SExpr.evalF geDefs f c1 (.var "m") = ((mv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lii : ∀ f, SExpr.evalF geDefs f c1 (.var "i") = ((i : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have hle : mv * wExp / nA * nA ≤ mv * wExp + i :=
    le_trans (Nat.div_mul_le_self _ _) (Nat.le_add_right _ _)
  exact evalF_sub_nat geDefs F c1 _ _ (mv * wExp + i) (mv * wExp / nA * nA) hle
    (evalF_add_nat geDefs F c1 _ _ (mv * wExp) i
      (evalF_mul_nat geDefs F c1 _ _ mv wExp (lm F) (lw F)) (lii F))
    (evalF_mul_nat geDefs F c1 _ _ (mv * wExp / nA) nA
      (evalF_fdiv_nat geDefs F c1 _ _ (mv * wExp) nA
        (evalF_mul_nat geDefs F c1 _ _ mv wExp (lm F) (lw F)) (ln F))
      (ln F))

set_option maxHeartbeats 1000000 in
/-- The three `Σ`-over-`ladderLen` value lemmas, one shape.  ⚠ The three bodies differ ONLY in the
summand wrapper (`min _ 1`, `max (_ − 1) 0`, bare), which is exactly the difference between the `t`,
`rot` and `clifford` keys. -/
theorem ladderSum_value (F : Nat) (c : Ctx) (wExp nA mv : Nat)
    (lw : ∀ f, SExpr.evalF geDefs f c (.var "wExp") = ((wExp : ℕ) : ℂ))
    (ln : ∀ f, SExpr.evalF geDefs f c (.var "nA") = ((nA : ℕ) : ℂ))
    (lm : ∀ f, SExpr.evalF geDefs f c (.var "m") = ((mv : ℕ) : ℂ))
    (lwv : c.lookupVar "wExp" = ((wExp : ℕ) : ℂ))
    (wrap : SExpr → SExpr) (g : Nat → Nat)
    (hwrap : ∀ (c' : Ctx) (A : SExpr) (av : Nat),
      SExpr.evalF geDefs (F + 1) c' A = ((av : ℕ) : ℂ) →
        SExpr.evalF geDefs (F + 1) c' (wrap A) = ((g av : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 1) c
        (.sum "i" (.var "wExp")
          (wrap (.app "ladderLen" [.var "wExp", .var "nA", .var "m", .var "i"])))
      = ((∑ i ∈ Finset.range wExp, g (ladderLenN wExp nA mv i) : ℕ) : ℂ) := by
  refine (evalF_sum_nat geDefs (F + 1) c "i" (.var "wExp") _ wExp
      (fun j => g (ladderLenN wExp nA mv j)) ?_ ?_).trans ?_
  · rw [evalF_var_any, lwv]; simp only [toN, toI_natCast, Int.toNat_natCast]
  · intro j _
    set c2 : Ctx := c.withVar "i" ((j : ℕ) : ℂ) with hc2
    have mw : ∀ f, SExpr.evalF geDefs f c2 (.var "wExp") = ((wExp : ℕ) : ℂ) := by
      intro f; rw [evalF_var_any, hc2]
      have : (c.withVar "i" ((j : ℕ) : ℂ)).lookupVar "wExp" = c.lookupVar "wExp" := by
        simp [Ctx.withVar, Ctx.lookupVar]
      rw [this, ← evalF_var_any geDefs f c "wExp", lw f]
    have mn : ∀ f, SExpr.evalF geDefs f c2 (.var "nA") = ((nA : ℕ) : ℂ) := by
      intro f; rw [evalF_var_any, hc2]
      have : (c.withVar "i" ((j : ℕ) : ℂ)).lookupVar "nA" = c.lookupVar "nA" := by
        simp [Ctx.withVar, Ctx.lookupVar]
      rw [this, ← evalF_var_any geDefs f c "nA", ln f]
    have mm : ∀ f, SExpr.evalF geDefs f c2 (.var "m") = ((mv : ℕ) : ℂ) := by
      intro f; rw [evalF_var_any, hc2]
      have : (c.withVar "i" ((j : ℕ) : ℂ)).lookupVar "m" = c.lookupVar "m" := by
        simp [Ctx.withVar, Ctx.lookupVar]
      rw [this, ← evalF_var_any geDefs f c "m", lm f]
    have mi : ∀ f, SExpr.evalF geDefs f c2 (.var "i") = ((j : ℕ) : ℂ) := by
      intro f; rw [evalF_var_any, hc2]; simp [Ctx.withVar, Ctx.lookupVar]
    exact hwrap c2 _ (ladderLenN wExp nA mv j)
      (ladderLen_value F c2 _ _ _ _ wExp nA mv j mw mn mm mi)
  · rw [list_map_sum_range]

theorem tIdealRead_value (F : Nat) (c : Ctx) (WE NE ME : SExpr) (wExp nA mv : Nat)
    (hW : ∀ f, SExpr.evalF geDefs f c WE = ((wExp : ℕ) : ℂ))
    (hN : ∀ f, SExpr.evalF geDefs f c NE = ((nA : ℕ) : ℂ))
    (hM : ∀ f, SExpr.evalF geDefs f c ME = ((mv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app "tIdealRead" [WE, NE, ME])
      = ((2 * ∑ i ∈ Finset.range wExp, min (ladderLenN wExp nA mv i) 1 : ℕ) : ℂ) := by
  rw [evalF_app3_unfold "tIdealRead" "wExp" "nA" "m" _ tIdealRead_lookup (F + 2) c WE NE ME,
      hW (F + 2), hN (F + 2), hM (F + 2)]
  set c1 : Ctx :=
    { c with vars := ("wExp", ((wExp : ℕ) : ℂ)) :: ("nA", ((nA : ℕ) : ℂ))
                      :: ("m", ((mv : ℕ) : ℂ)) :: c.vars } with hc1
  have lw : ∀ f, SExpr.evalF geDefs f c1 (.var "wExp") = ((wExp : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have ln : ∀ f, SExpr.evalF geDefs f c1 (.var "nA") = ((nA : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lm : ∀ f, SExpr.evalF geDefs f c1 (.var "m") = ((mv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lwv : c1.lookupVar "wExp" = ((wExp : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat geDefs (F + 2) c1 _ _ 2
    (∑ i ∈ Finset.range wExp, min (ladderLenN wExp nA mv i) 1)
    (evalF_lit_any geDefs (F + 2) c1 2)
    (ladderSum_value (F + 1) c1 wExp nA mv lw ln lm lwv
      (fun A => .min A (.lit 1)) (fun x => min x 1)
      (fun c' A av h => evalF_min_one (F + 2) c' A av h))

theorem rotIdealRead_value (F : Nat) (c : Ctx) (WE NE ME : SExpr) (wExp nA mv : Nat)
    (hW : ∀ f, SExpr.evalF geDefs f c WE = ((wExp : ℕ) : ℂ))
    (hN : ∀ f, SExpr.evalF geDefs f c NE = ((nA : ℕ) : ℂ))
    (hM : ∀ f, SExpr.evalF geDefs f c ME = ((mv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app "rotIdealRead" [WE, NE, ME])
      = ((2 * ∑ i ∈ Finset.range wExp, (ladderLenN wExp nA mv i - 1) : ℕ) : ℂ) := by
  rw [evalF_app3_unfold "rotIdealRead" "wExp" "nA" "m" _ rotIdealRead_lookup (F + 2) c WE NE ME,
      hW (F + 2), hN (F + 2), hM (F + 2)]
  set c1 : Ctx :=
    { c with vars := ("wExp", ((wExp : ℕ) : ℂ)) :: ("nA", ((nA : ℕ) : ℂ))
                      :: ("m", ((mv : ℕ) : ℂ)) :: c.vars } with hc1
  have lw : ∀ f, SExpr.evalF geDefs f c1 (.var "wExp") = ((wExp : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have ln : ∀ f, SExpr.evalF geDefs f c1 (.var "nA") = ((nA : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lm : ∀ f, SExpr.evalF geDefs f c1 (.var "m") = ((mv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lwv : c1.lookupVar "wExp" = ((wExp : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat geDefs (F + 2) c1 _ _ 2
    (∑ i ∈ Finset.range wExp, (ladderLenN wExp nA mv i - 1))
    (evalF_lit_any geDefs (F + 2) c1 2)
    (ladderSum_value (F + 1) c1 wExp nA mv lw ln lm lwv
      (fun A => .max (.sub A (.lit 1)) (.lit 0)) (fun x => x - 1)
      (fun c' A av h => evalF_max_sub_one (F + 2) c' A av h))

theorem cliffIdealRead_value (F : Nat) (c : Ctx) (WE NE ME : SExpr) (wExp nA mv : Nat)
    (hW : ∀ f, SExpr.evalF geDefs f c WE = ((wExp : ℕ) : ℂ))
    (hN : ∀ f, SExpr.evalF geDefs f c NE = ((nA : ℕ) : ℂ))
    (hM : ∀ f, SExpr.evalF geDefs f c ME = ((mv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app "cliffIdealRead" [WE, NE, ME])
      = ((wExp + 2 * ∑ i ∈ Finset.range wExp, ladderLenN wExp nA mv i : ℕ) : ℂ) := by
  rw [evalF_app3_unfold "cliffIdealRead" "wExp" "nA" "m" _ cliffIdealRead_lookup (F + 2)
        c WE NE ME, hW (F + 2), hN (F + 2), hM (F + 2)]
  set c1 : Ctx :=
    { c with vars := ("wExp", ((wExp : ℕ) : ℂ)) :: ("nA", ((nA : ℕ) : ℂ))
                      :: ("m", ((mv : ℕ) : ℂ)) :: c.vars } with hc1
  have lw : ∀ f, SExpr.evalF geDefs f c1 (.var "wExp") = ((wExp : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have ln : ∀ f, SExpr.evalF geDefs f c1 (.var "nA") = ((nA : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lm : ∀ f, SExpr.evalF geDefs f c1 (.var "m") = ((mv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lwv : c1.lookupVar "wExp" = ((wExp : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat geDefs (F + 2) c1 _ _ wExp
    (2 * ∑ i ∈ Finset.range wExp, ladderLenN wExp nA mv i)
    (lw (F + 2))
    (evalF_mul_nat geDefs (F + 2) c1 _ _ 2
      (∑ i ∈ Finset.range wExp, ladderLenN wExp nA mv i)
      (evalF_lit_any geDefs (F + 2) c1 2)
      (ladderSum_value (F + 1) c1 wExp nA mv lw ln lm lwv (fun A => A) (fun x => x)
        (fun _ _ _ h => h)))

/-! ### §18f THE CONTEXT, THE PARSE PIN AND THE COLUMN -/

/-- ⚠ `gIdealIQFT`'s `resource` line reads `numMults`, `wExp` and `nA`.  A context missing `nA`
would divide by `0` inside `ladderLen` and prove a column about `L = m·wExp + i` — LARGER, not
smaller, so an "it would read as zero" heuristic would not have caught it. -/
noncomputable def geCtxIQ (dim wExp nA numMults : Nat) : Ctx :=
  ctxOf geTopReq dim [("wExp", wExp), ("nA", nA), ("numMults", numMults)]

theorem geCtxIQ_vars (dim wExp nA numMults : Nat) :
    (geCtxIQ dim wExp nA numMults).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("wExp", ((wExp : ℕ) : ℂ)), ("nA", ((nA : ℕ) : ℂ)),
       ("numMults", ((numMults : ℕ) : ℂ))] := rfl

theorem gIdealIQFT_resource_is_the_parse :
    geIQFTReq.resource =
      [ (ResKey.toffoli, .lit 0)
      , (ResKey.t, .sum "m" (.var "numMults")
                     (.app "tIdealRead" [.var "wExp", .var "nA", .var "m"]))
      , (ResKey.clifford, .sum "m" (.var "numMults")
                            (.app "cliffIdealRead" [.var "wExp", .var "nA", .var "m"]))
      , (ResKey.rot, .sum "m" (.var "numMults")
                       (.app "rotIdealRead" [.var "wExp", .var "nA", .var "m"]))
      , (ResKey.meas, .lit 0)
      , (ResKey.qubits, .mul (.var "numMults") (.var "wExp")) ] := rfl

set_option maxHeartbeats 1000000 in
/-- ★★★★ **`gIdealIQFT`'s `resource` COLUMN HOLDS** — and it is this file's FIRST column whose `rot`
key is not `0`. -/
theorem gIdealIQFT_R_count_parsed (dim wExp nA numMults : Nat) :
    specCostOK geIQFTReq geDefs 64 (geCtxIQ dim wExp nA numMults)
      (idealIQFTCost wExp nA numMults) := by
  have lw : ∀ f, SExpr.evalF geDefs f (geCtxIQ dim wExp nA numMults) (.var "wExp")
      = ((wExp : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxIQ_vars]
  have ln : ∀ f, SExpr.evalF geDefs f (geCtxIQ dim wExp nA numMults) (.var "nA")
      = ((nA : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxIQ_vars]
  have lnm : (geCtxIQ dim wExp nA numMults).lookupVar "numMults" = ((numMults : ℕ) : ℂ) := by
    simp [Ctx.lookupVar, geCtxIQ_vars]
  -- one recipe for all three Σ-over-m keys
  have hsum : ∀ (nm : String) (h : Nat → Nat),
      (∀ (c' : Ctx) (mv : Nat),
        (∀ f, SExpr.evalF geDefs f c' (.var "wExp") = ((wExp : ℕ) : ℂ)) →
        (∀ f, SExpr.evalF geDefs f c' (.var "nA") = ((nA : ℕ) : ℂ)) →
        (∀ f, SExpr.evalF geDefs f c' (.var "m") = ((mv : ℕ) : ℂ)) →
        SExpr.evalF geDefs 64 c' (SExpr.app nm [.var "wExp", .var "nA", .var "m"])
          = ((h mv : ℕ) : ℂ)) →
      SExpr.evalF geDefs 64 (geCtxIQ dim wExp nA numMults)
          (.sum "m" (.var "numMults") (.app nm [.var "wExp", .var "nA", .var "m"]))
        = ((∑ mv ∈ Finset.range numMults, h mv : ℕ) : ℂ) := by
    intro nm h hval
    refine (evalF_sum_nat geDefs 64 (geCtxIQ dim wExp nA numMults) "m" (.var "numMults") _
        numMults h ?_ ?_).trans ?_
    · rw [evalF_var_any, lnm]; simp only [toN, toI_natCast, Int.toNat_natCast]
    · intro j _
      set c2 : Ctx := (geCtxIQ dim wExp nA numMults).withVar "m" ((j : ℕ) : ℂ) with hc2
      have mw : ∀ f, SExpr.evalF geDefs f c2 (.var "wExp") = ((wExp : ℕ) : ℂ) := by
        intro f; rw [evalF_var_any, hc2]; simp [Ctx.withVar, Ctx.lookupVar, geCtxIQ_vars]
      have mn : ∀ f, SExpr.evalF geDefs f c2 (.var "nA") = ((nA : ℕ) : ℂ) := by
        intro f; rw [evalF_var_any, hc2]; simp [Ctx.withVar, Ctx.lookupVar, geCtxIQ_vars]
      have mm : ∀ f, SExpr.evalF geDefs f c2 (.var "m") = ((j : ℕ) : ℂ) := by
        intro f; rw [evalF_var_any, hc2]; simp [Ctx.withVar, Ctx.lookupVar]
      exact hval c2 j mw mn mm
    · rw [list_map_sum_range]
  intro key val hmem
  rw [gIdealIQFT_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · refine toI_of_natCast_eq
      (m := ∑ mv ∈ Finset.range numMults, (idealReadCost wExp nA mv).t) ?_
    exact hsum "tIdealRead" (fun mv => (idealReadCost wExp nA mv).t)
      (fun c' mv hw hn hm => tIdealRead_value 61 c' _ _ _ wExp nA mv hw hn hm)
  · refine toI_of_natCast_eq
      (m := ∑ mv ∈ Finset.range numMults, (idealReadCost wExp nA mv).cliff) ?_
    exact hsum "cliffIdealRead" (fun mv => (idealReadCost wExp nA mv).cliff)
      (fun c' mv hw hn hm => cliffIdealRead_value 61 c' _ _ _ wExp nA mv hw hn hm)
  · refine toI_of_natCast_eq
      (m := ∑ mv ∈ Finset.range numMults, (idealReadCost wExp nA mv).rot) ?_
    exact hsum "rotIdealRead" (fun mv => (idealReadCost wExp nA mv).rot)
      (fun c' mv hw hn hm => rotIdealRead_value 61 c' _ _ _ wExp nA mv hw hn hm)
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ★★★★★★ **`gIdealIQFT`'s COLUMN, WELDED.** -/
theorem gIdealIQFT_R_count_parsed_holds (dim wExp nA numMults : Nat) (env : VarEnv) (off : Nat)
    (wExpE expWireE numMultsE nAE : GExpr) (mp : MapExpr) (hmp : mp.isId = true)
    (hw : wExpE.eval env [] = wExp) (hnm : numMultsE.eval env [] = numMults)
    (hn : nAE.eval env [] = nA) :
    SpecCost env []
      (elabAt geGadgets [] (off + 8) env
        (Circ.call "gIdealIQFT" [wExpE, expWireE, numMultsE, nAE] mp))
      geIQFTReq geDefs 64 (geCtxIQ dim wExp nA numMults) :=
  Meaning.SpecCost.intro
    (gIdealIQFT_elab_cost env env off wExpE expWireE numMultsE nAE mp hmp wExp nA numMults
      hw hnm hn)
    (gIdealIQFT_R_count_parsed dim wExp nA numMults)

/-! ### §18g ⚠ ANTI-VACUITY — EVERY `requires` CONJUNCT CHECKED NUMERICALLY

`gIdealIQFT` at `wExp = 4, expWire = 0, numMults = 2, nA = 4`, `dim = 64`:
`0 < nA = 4` ✓; `0 < wExp = 4` ✓; `0 < numMults·wExp − nA = 8 − 4 = 4` ✓; `nA % wExp = 4 % 4 = 0` ✓;
`numMults·wExp − nA = 4 ≤ nA = 4` ✓; `expWire + numMults·wExp = 0 + 8 = 8 ≤ dim = 64` ✓.
★ AND THE POINT IS NOT VACUOUS EITHER: at this witness the `rot` key is `12`, not `0`, so the
column is about a circuit that genuinely contains synthesised rotations. -/

theorem gIdealIQFT_column_is_satisfiable :
    SpecCost [] []
      (elabAt geGadgets [] (0 + 8) []
        (Circ.call "gIdealIQFT" [.lit 4, .lit 0, .lit 2, .lit 4] MapExpr.idM))
      geIQFTReq geDefs 64 (geCtxIQ 64 4 4 2) :=
  gIdealIQFT_R_count_parsed_holds 64 4 4 2 [] 0
    (.lit 4) (.lit 0) (.lit 2) (.lit 4) MapExpr.idM rfl rfl rfl rfl

/-- ⚠⚠ AND THE NUMBERS ARE NOT `0`.  `{ t := 12, cliff := 32, rot := 12 }` — the pair §10.5 measured
    on 2026-08-25 and could not then prove. -/
theorem gIdealIQFT_circuit_costs_twelve_rotations :
    Circ.cost? [] []
      (elabAt geGadgets [] 20 []
        (Circ.call "gIdealIQFT" [.lit 4, .lit 0, .lit 2, .lit 4] MapExpr.idM))
      = some { t := 12, cliff := 32, rot := 12 } := rfl

/-- ★ THE SECOND WIDTH, so the agreement is not a coincidence at one point:
    `(wExp, expWire, numMults, nA) = (2, 0, 3, 2)` gives `{ t := 6, cliff := 12 }` and `rot = 0` —
    at `wExp = 2` every ladder is one rung long, so there is nothing to synthesise. -/
theorem gIdealIQFT_circuit_costs_six_t_at_width_two :
    Circ.cost? [] []
      (elabAt geGadgets [] 20 []
        (Circ.call "gIdealIQFT" [.lit 2, .lit 0, .lit 3, .lit 2] MapExpr.idM))
      = some { t := 6, cliff := 12 } := rfl

theorem gIdealIQFT_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (Circ.call "gIdealIQFT" [.lit 4, .lit 0, .lit 2, .lit 4] MapExpr.idM) = none := rfl

/-- ⚠⚠ **THE COLUMN CAN REFUSE, AND THE LADDER IS WHAT IT REFUSES ON.**  Stated at an ARBITRARY
`Cost`: a witness whose `rot` is not the Σ over `rotIdealRead` is rejected, which is what separates
a column that reads the ladder LENGTHS from one that only counts gates. -/
theorem gIdealIQFT_refutes_a_wrong_rot (dim wExp nA numMults : Nat) (kc : Cost)
    (hk : kc.rot ≠ ∑ mv ∈ Finset.range numMults, (idealReadCost wExp nA mv).rot) :
    ¬ specCostOK geIQFTReq geDefs 64 (geCtxIQ dim wExp nA numMults) kc := by
  intro h
  have hgood := gIdealIQFT_R_count_parsed dim wExp nA numMults
  have hmem : (ResKey.rot,
      SExpr.sum "m" (.var "numMults")
        (SExpr.app "rotIdealRead" [.var "wExp", .var "nA", .var "m"]))
      ∈ geIQFTReq.resource := by
    rw [gIdealIQFT_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hgood _ _ hmem
  dsimp only at h1 h2
  rw [← h1] at h2
  simp only [idealIQFTCost] at h2
  exact hk (by exact_mod_cast h2.symm)

/-- ⚠ AND THE CONTROL IS INHABITED — at `(4, 4, 2)` the true `rot` is `12`, so `11` is REJECTED. -/
theorem gIdealIQFT_refutes_eleven_rotations :
    ¬ specCostOK geIQFTReq geDefs 64 (geCtxIQ 64 4 4 2) { rot := 11 } :=
  gIdealIQFT_refutes_a_wrong_rot 64 4 4 2 { rot := 11 } (by decide)

-- §18 — the two nested varying-cell loops, and the first `rot` column (2026-08-25)
#print axioms evalF_min_one
#print axioms evalF_max_sub_one
#print axioms ladder_reflect
#print axioms crz_t_sum
#print axioms crz_rot_sum
#print axioms crz_cliff_sum
#print axioms gIdealIQFTRead_defines
#print axioms gIdealIQFT_defines
#print axioms gIdealIQFTRead_elab_cost
#print axioms gIdealIQFT_elab_cost
#print axioms ladderLen_value
#print axioms ladderSum_value
#print axioms tIdealRead_value
#print axioms rotIdealRead_value
#print axioms cliffIdealRead_value
#print axioms gIdealIQFT_resource_is_the_parse
#print axioms gIdealIQFT_R_count_parsed
#print axioms gIdealIQFT_R_count_parsed_holds
#print axioms gIdealIQFT_column_is_satisfiable
#print axioms gIdealIQFT_circuit_costs_twelve_rotations
#print axioms gIdealIQFT_circuit_costs_six_t_at_width_two
#print axioms gIdealIQFT_unelaborated_call_refuses_to_price
#print axioms gIdealIQFT_refutes_a_wrong_rot
#print axioms gIdealIQFT_refutes_eleven_rotations

end FormalRV.Audit.GidneyEkera2021.ResourceProof

-- reparse-2026-08-29
