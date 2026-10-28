import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Status

/-!
# GidneyEkera2021 resource proof: `mulInPlaceConst`, the circuit half

The column of `mulInPlaceConst`, whose descent is six levels deep (`mulInPlaceConst →
mulAccConst → ctrlAddConst → {cPrepMasked, relocAdder → relocMajChain → cuccaroMAJ}`) and whose
loop cell depends on the trip index through the popcount of `(cst·2^i) mod 2^bits`. The context
(`geCtxMul`), the `*_defines` pins against `geGadgets`, the cost witnesses read off the frozen leaf
costs (`mulAccConstCost`, `mulInPlaceCost`, ...), and the pricing lemmas on the elaborated call
(`cPrepMasked_elab_cost`, ..., `mulAccConst_elab_cost`, `mulInPlaceConst_elab_cost`). Only `bits`,
`cst` and `cstInv` are constrained: no wire index moves the vector.
-/

open FormalRV.QParamSpec.BasisCostAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.ResourceProof

-- `Binding` carries `ctxOf`; without it `geCtx` would elaborate to an auto-bound implicit and
-- the theorems would be about nothing, which is why `autoImplicit` is off.
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

/-! ## §14 `mulInPlaceConst` — the first popcount-Σ column in this lane, and the first
    six-level call descent

§10.5 RECORDS THIS UNIT AS ONE OF THE TEN OPEN, GROUPED WITH `cosetPrepFromZero` UNDER
"composite".  That grouping is by SYMPTOM.  The CAUSE here is two things at once, and neither is a
missing rule:

  1. **the descent is six levels deep** —
     `mulInPlaceConst → mulAccConst → ctrlAddConst → {cPrepMasked, relocAdder → relocMajChain →
     cuccaroMAJ}` — one level deeper than §11's four, and
  2. **the loop cell's cost depends on the trip index through a POPCOUNT of a constant that MOVES
     WITH THE INDEX**: trip `i` prepares the constant `(cst·2^i) mod 2^bits`, whose Hamming weight
     is a different number at every `i`.  `cost_unrollAsc_const` cannot see it; `cost_unrollAsc_sum`
     can, and `Grover.sum_bitmask` is what turns the `if testBit … then 1 else 0` cell into `popcN`.

THE PRECEDENT IS `FormalRV/Arithmetic/Corpus/CorpusArithResourceCuccaro.lean` §1/§4
(`popc_value_gen`, `ccPrepC_cost_G`) and this section copies its two shapes.  IT IS **NOT**
IMPORTED, and could not be: the Cuccaro corpus declares `popc(n, x)` while `GE2021.prog`
declares `popCount(x, n)` — the SAME function with its arguments the other way round — so the
`hlk` hypothesis of `popc_value_gen` is unmeetable here.  `popCount_value` below is the same
recipe re-spent at this lane's argument order, which is a transcription cost and is said rather
than hidden.

## THE NUMBER, MEASURED BEFORE ANYTHING WAS PROVED

At `bits = 3, cst = 3, cstInv = 3` (a genuine inverse pair: `3·3 = 9 ≡ 1 mod 8`) the elaborated
circuit prices to `{ t := 252, toff := 36, cliff := 99 }`, and the parsed `resource` block
evaluates to the same three numbers:

  * `toffMulInPlace(3) = 2·(3·(2·3)) = 36`, `t = 7·36 = 252`;
  * `cliffMulInPlace(3,3,3) = cliffMulAccConst(3,3) + 9 + cliffMulAccConst(3,5)`
    `= (16+16+14) + 9 + (16+14+14) = 46 + 9 + 44 = 99`.

**THE SPEC LINE WAS NOT ADJUSTED TO FIT A PROOF** — it is the artifact as shipped, and the
agreement is what §14g pins.

## `Circ.cost?` PRICES BY CONSTRUCTOR, SO ONLY `bits`, `cst` AND `cstInv` ARE CONSTRAINED

`regBase`, `accBase` and `addBase` are universally quantified in every lemma below.  That is
measured content and not laxity: no wire index can move the vector.  The `requires` conjuncts that
separate the three registers are the SPEC half's business (`specTriple`), not this column's. -/

/-! ### §14a The context — `bits`, `cst`, `cstInv`

`mulInPlaceConst`'s `resource` line reads its OWN parameter names.  A context missing `cstInv`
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

/-! ### §14b The `*_defines` pins — `rfl` against `geGadgets`

Every one of these was `#eval`'d off the artifact before it was written down.  `@ id()` parses to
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

-- Commented out, see §14j: stated for a `cosetPrepFromZero` that calls `mulInPlaceConst`; the
-- artifact's `cosetPrepFromZero` calls `mulFromLowConst`, and this does not hold for it.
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

/-! ### §14c The cost witnesses — read off the frozen leaf costs, and spelled to match the spec

THE SPELLING IS LOAD-BEARING, and §11f already paid for learning it: `toff` is written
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

/-- **THE NON-CONSTANT CELL, AS A ℕ.**  Trip `i` prepares `(cst·2^i) mod 2^bits`, so the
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

/-! ### §14d The pricing lemmas — on the elaborated call, six levels down

Each is stated at TWO environments (`eenv` for elaboration, `lenv` for pricing) exactly as §11's
family is, which is what lets the loop rules instantiate them directly — the hole
`CostEnvCongr.costN?_env_congr` was built to patch does not open here. -/

/-- **THE BITMASK LEAF.**  `elabAt` decides `(cst >> i) % 2 = 1` at ELABORATION time, so cell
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
      - (GExpr.lit 0).eval eenv aenv = nE.eval eenv aenv := by simp [nexpr_eval]
  rw [htrip]
  simp only [Option.some_inj, cPrepCost, Cost.mk.injEq]
  refine ⟨by simp, by simp, ?_, by simp, by simp⟩
  simpa using
    FormalRV.QParamSpec.BasisCostAlgebra.sum_bitmask (cstE.eval eenv aenv) 1 (nE.eval eenv aenv)

/-- The SAME loop with `X` instead of `CX` — `addConstInto`'s constant is not controlled.
    The two leaves are separate theorems on purpose: they price the same but they are different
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
      - (GExpr.lit 0).eval eenv aenv = nE.eval eenv aenv := by simp [nexpr_eval]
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
    (by simpa [nexpr_eval] using hnE) (fun k => rfl)) ?_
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
      (by simpa [nexpr_eval] using hnE))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (cxCascade_elab_cost eenv lenv f _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl nv
        (by simpa [nexpr_eval] using hnE))
      (cxCascade_elab_cost eenv lenv f _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl nv
        (by simpa [nexpr_eval] using hnE)))) ?_
  simp only [Option.some_inj, accYSwapCost, cxCascadeCost,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

/-- **THE SIXTH LEVEL.**  `ctrlAddConst` is where the popcount leaf and §11's four-level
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
      (by simpa [nexpr_eval] using hcst) (by simpa [nexpr_eval] using hbits))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (relocAdder_elab_cost eenv lenv f _ _ _ (MapExpr.gen (.var "#i")) rfl bits
        (by simpa [nexpr_eval] using hbits))
      (cPrepMasked_elab_cost eenv lenv (f + 5) _ _ _ _ (MapExpr.gen (.var "#i")) rfl cst bits
        (by simpa [nexpr_eval] using hcst) (by simpa [nexpr_eval] using hbits)))) ?_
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
      (by simpa [nexpr_eval] using hcst) (by simpa [nexpr_eval] using hbits))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (relocAdder_elab_cost eenv lenv f _ _ _ (MapExpr.gen (.var "#i")) rfl bits
        (by simpa [nexpr_eval] using hbits))
      (cPrepConst_elab_cost eenv lenv (f + 5) _ _ _ (MapExpr.gen (.var "#i")) rfl cst bits
        (by simpa [nexpr_eval] using hcst) (by simpa [nexpr_eval] using hbits)))) ?_
  simp only [Option.some_inj, addConstIntoCost, cPrepCost, relocAdderCost,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

/-- **THE VARYING-CELL LOOP.**  Trip `i` calls `ctrlAddConst` at the constant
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
      - (GExpr.lit 0).eval eenv aenv = bitsE.eval eenv aenv := by simp [nexpr_eval]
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
      (by first | rfl | simp [nexpr_eval]) (by first | rfl | simp [nexpr_eval]))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (accYSwapG_elab_cost eenv lenv (f + 8) _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl
        (bitsE.eval eenv aenv) (by first | rfl | simp [nexpr_eval]))
      (mulAccConst_elab_cost eenv lenv f _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl
        (bitsE.eval eenv aenv)
        ((2 ^ bitsE.eval eenv aenv - cstInvE.eval eenv aenv) % 2 ^ bitsE.eval eenv aenv)
        (by first | rfl | simp [nexpr_eval])
        (by first | rfl | simp [nexpr_eval])))) ?_
  simp only [Option.some_inj, mulInPlaceCost, mulInPlaceCliffN, mulAccConstCost, accYSwapCost,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega | ring | simp

-- Commented out, see §14j: stated for a `cosetPrepFromZero` that calls `mulInPlaceConst`; the
-- artifact's `cosetPrepFromZero` calls `mulFromLowConst`, and this does not hold for it.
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
--       (cmE.eval eenv aenv) (by first | rfl | simp [nexpr_eval]))
--     (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
--       (mulInPlaceConst_elab_cost eenv lenv f _ _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl
--         (bitsE.eval eenv aenv) (nnE.eval eenv aenv) (ninvE.eval eenv aenv)
--         (by first | rfl | simp [nexpr_eval]) (by first | rfl | simp [nexpr_eval])
--         (by first | rfl | simp [nexpr_eval]))
--       (addConstInto_elab_cost eenv lenv (f + 5) _ _ _ _ (MapExpr.gen (.var "#i")) rfl
--         (bitsE.eval eenv aenv) (kE.eval eenv aenv)
--         (by first | rfl | simp [nexpr_eval]) (by first | rfl | simp [nexpr_eval])))) ?_
--   simp only [Option.some_inj, cosetPrepCost, hadamardsCost, mulInPlaceCost, mulInPlaceCliffN,
--     addConstIntoCost, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
--   and_intros <;> first | trivial | omega | ring | simp

end FormalRV.Audit.GidneyEkera2021.ResourceProof
