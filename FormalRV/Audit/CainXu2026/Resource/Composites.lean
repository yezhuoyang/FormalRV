/-
  FormalRV.Audit.CainXu2026.Resource.Composites — §11-§13: **THE FIRST MEASURING COLUMN AND THE
  FIRST MULTI-LEVEL DESCENTS.**

  * §11 `cxExpMeasure` — the first MEASURING column; its parse pin declares SEVEN keys (no `depth`,
        no `toffdepth`, no `width`), which is why its `rcases` chain is not nine long.
  * §12 `relocAdder` — the first composite column, and the first `define`-valued line.
  * §13 `cPrepConst` / `cPrepMasked` — the first DATA-DEPENDENT columns.

  Split out of `CainXu2026/ResourceProof.lean` on 2026-08-26; content byte-identical.
-/
import FormalRV.Audit.CainXu2026.Resource.Leaves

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

/-! ## §11 ★★★★ **THE FIRST MEASURING COLUMN — `cxExpMeasure`**

⚠⚠ **THE CONTEXT CHANGES HERE, AND IT HAS TO.**  Every column in §4–§9 reads a `resource` line
written in `n` alone, so `cxCtx dim n` sufficed.  `cxExpMeasure`'s line is written in `numMults`
and `wExp` — the gadget's OWN parameters — and `ctxOf`'s environment argument is exactly where a
lane supplies them.  A column stated in `cxCtx dim n` would evaluate both to `0` (an unbound name
reads as `0`, `QParamExpr.lean:92`) and would then be a true statement about `2·0·0 = 0`.  ⇒ the
new context below is not cosmetic; it is what stops the column being vacuous.

⚠ AND THIS IS THE ONE GADGET IN THE FILE THAT OWNS RECORDS (`c: cb + numMults*wExp`), so §1's
caveat about `ctxOf`'s `rbase` finally has a subject.  It STILL does not bite: `specCostOK` reads
only the `resource` list, `cxExpMeasure`'s `resource` contains no `c[…]` band, and the `Space.c`
band is never touched.  The `outcomes` column — which DOES read `c[cb, cb + numMults*wExp)` — is
**not proved here**, and `gadget-slot-base-is-added-twice-by-the-spec-reader` must be re-read before
anyone states it.

★ NOTHING NEW IS DERIVED.  `Grover.cost_call_forRange_const` again; the only difference from §7 is
that the CELL is four constructors deep (`seq → {measure, cif → seq → {CX, X}}`) rather than a
single leaf, so the cell fuel is `f + 4` and the peel is spelled out with `elab_seq` /
`elab_measure` / `elab_cif` / `elab_CX` / `elab_X` instead of `fun k => rfl`. -/

/-- The `resource` context for a block written in `numMults` and `wExp`.  ⚠ Same `cxTopReq` as
    `cxCtx`, for the same reason: `ctxOf` reads `rbase` off the block it is given, and `rbase` is
    not read by `specCostOK`. -/
noncomputable def cxCtxEM (dim numMults wExp : Nat) : Ctx :=
  ctxOf cxTopReq dim [("numMults", numMults), ("wExp", wExp)]

theorem cxCtxEM_vars (dim numMults wExp : Nat) :
    (cxCtxEM dim numMults wExp).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("numMults", ((numMults : ℕ) : ℂ))
      , ("wExp", ((wExp : ℕ) : ℂ)) ] := rfl

theorem look_numMults (dim numMults wExp : Nat) :
    (cxCtxEM dim numMults wExp).lookupVar "numMults" = ((numMults : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxEM_vars]

theorem look_wExp (dim numMults wExp : Nat) :
    (cxCtxEM dim numMults wExp).lookupVar "wExp" = ((wExp : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxEM_vars]

/-! ### §11a THE PARSE PIN — SEVEN keys (no `depth`, no `toffdepth`, no `width`) -/

theorem cxExpMeasure_resource_is_the_parse :
    cxExpMeasureReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0)
      , (ResKey.clifford, .mul (.mul (.lit 2) (.var "numMults")) (.var "wExp"))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .mul (.var "numMults") (.var "wExp"))
      , (ResKey.ops, .mul (.mul (.lit 3) (.var "numMults")) (.var "wExp"))
      , (ResKey.qubits, .mul (.mul (.lit 2) (.var "numMults")) (.var "wExp")) ] := rfl

/-- One trip is `measure` (`{ meas := 1 }`, `GateLang.lean:2007`) then a `cif` whose body is
    `CX ⨾ X` (`{ cliff := 2 }`; the `cif` arm costs its BODY at zero accumulated controls). -/
def expMeasureCost (numMults wExp : Nat) : Cost :=
  { cliff := 2 * (numMults * wExp), meas := numMults * wExp }

/-! ### §11b THE SPEC HALF -/

theorem cxExpMeasure_R_count_parsed (dim numMults wExp : Nat) :
    specCostOK cxExpMeasureReq cxDefs 64 (cxCtxEM dim numMults wExp)
      (expMeasureCost numMults wExp) := by
  intro key val hmem
  rw [cxExpMeasure_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', expMeasureCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', expMeasureCost])
  · refine toI_of_natCast_eq (m := 2 * (numMults * wExp)) ?_
    simp only [evalF_mul', evalF_var', evalF_lit', look_numMults, look_wExp, expMeasureCost]
    push_cast; ring
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', expMeasureCost])
  · refine toI_of_natCast_eq (m := numMults * wExp) ?_
    simp only [evalF_mul', evalF_var', look_numMults, look_wExp, expMeasureCost]
    push_cast; ring
  · trivial   -- ops    : not constrained by `specCostOK`
  · trivial   -- qubits : ditto

/-! ### §11c THE `*_defines` PIN — `rfl` against `cxGadgets`
(`scripts/ProbeCainXuLeaves.lean`; ⚠ the `when c[cb + g]:` block parses to `Circ.cif`, and the
loop bound `numMults*wExp` keeps that ORDER — `wExp*numMults` would not close by `rfl`.) -/

theorem cxExpMeasure_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "cxExpMeasure" = some d
      ∧ d.params = ["wExp", "expWire", "recBase", "numMults", "cb"]
      ∧ d.body =
          Circ.forRange "g" (.lit 0) (GExpr.mul (.var "numMults") (.var "wExp"))
            (Circ.seq
              (Circ.measure (GExpr.add (.var "expWire") (.var "g"))
                            (GExpr.add (.var "cb") (.var "g")))
              (Circ.cif (GExpr.add (.var "cb") (.var "g"))
                (Circ.seq
                  (Circ.CX (GExpr.add (.var "expWire") (.var "g"))
                           (GExpr.add (.var "recBase") (.var "g")))
                  (Circ.X (GExpr.add (.var "expWire") (.var "g")))))) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §11d THE PRICING LEMMA — fuel `f + 6`, because the CELL is four constructors deep -/

/-- ★★★★ **`cxExpMeasure`'s ELABORATED CALL COSTS `{ cliff := 2·numMults·wExp,
    meas := numMults·wExp }`.**  ⚠ TWO argument evaluations are constrained, not one: the trip
    count is a PRODUCT of two parameters, which is the first time in this file a column's number
    depends on more than one of the gadget's own arguments. -/
theorem cxExpMeasure_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (wExpE expWireE recBaseE numMultsE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (wv nv : Nat)
    (hwE : wExpE.eval eenv aenv = wv) (hnE : numMultsE.eval eenv aenv = nv) :
    (elabAt cxGadgets aenv (f + 6) eenv
        (Circ.call "cxExpMeasure" [wExpE, expWireE, recBaseE, numMultsE, cbE] m)).costN? 0 lenv aenv
      = some (expMeasureCost nv wv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := cxExpMeasure_defines
  have hsub : d.body.substE (d.params.zip
      ([wExpE, expWireE, recBaseE, numMultsE, cbE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "g" (.lit 0)
          (GExpr.mul (.lit (numMultsE.eval eenv aenv)) (.lit (wExpE.eval eenv aenv)))
          (Circ.seq
            (Circ.measure (GExpr.add (.lit (expWireE.eval eenv aenv)) (.var "g"))
                          (GExpr.add (.lit (cbE.eval eenv aenv)) (.var "g")))
            (Circ.cif (GExpr.add (.lit (cbE.eval eenv aenv)) (.var "g"))
              (Circ.seq
                (Circ.CX (GExpr.add (.lit (expWireE.eval eenv aenv)) (.var "g"))
                         (GExpr.add (.lit (recBaseE.eval eenv aenv)) (.var "g")))
                (Circ.X (GExpr.add (.lit (expWireE.eval eenv aenv)) (.var "g")))))) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 4 + 2) eenv
    (Circ.call "cxExpMeasure" [wExpE, expWireE, recBaseE, numMultsE, cbE] m)).costN? 0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_const
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 4) hfind
    [wExpE, expWireE, recBaseE, numMultsE, cbE] hm rfl hsub
    { cliff := 2, meas := 1 } (nv * wv)
    (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hwE, hnE])
    (fun k => by
      rw [show f + 4 = f + 3 + 1 from rfl, FormalRV.QParam.elab_seq,
          show f + 3 = f + 2 + 1 from rfl, FormalRV.QParam.elab_measure,
          FormalRV.QParam.elab_cif, show f + 2 = f + 1 + 1 from rfl,
          FormalRV.QParam.elab_seq, FormalRV.QParam.elab_CX, FormalRV.QParam.elab_X]
      rfl)) ?_
  simp only [Option.some_inj, expMeasureCost, Cost.mk.injEq]
  and_intros <;> omega

/-! ### §11e THE COLUMN, WELDED -/

theorem cxExpMeasure_R_count_parsed_holds (dim numMults wExp : Nat) (env : VarEnv) (off : Nat)
    (wExpE expWireE recBaseE numMultsE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hwE : wExpE.eval env [] = wExp) (hnE : numMultsE.eval env [] = numMults) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 6) env
        (Circ.call "cxExpMeasure" [wExpE, expWireE, recBaseE, numMultsE, cbE] m))
      cxExpMeasureReq cxDefs 64 (cxCtxEM dim numMults wExp) :=
  Meaning.SpecCost.intro
    (cxExpMeasure_elab_cost env env off wExpE expWireE recBaseE numMultsE cbE m hm wExp numMults
      hwE hnE)
    (cxExpMeasure_R_count_parsed dim numMults wExp)

/-! ### §11f ⚠ ANTI-VACUITY — at a point `cxExpMeasure`'s OWN `requires` admits

`requires 0 < numMults*wExp ∧ expWire + numMults*wExp ≤ recBase ∧ recBase + numMults*wExp ≤ dim`.
At `wExp = 2`, `numMults = 3`, `expWire = 0`, `recBase = 8`, `dim = 64`: `0 < 6` ✓,
`0 + 6 = 6 ≤ 8` ✓, `8 + 6 = 14 ≤ 64` ✓.  Every conjunct checked numerically, which is the
discipline `unsatisfiable-hypothesis-passes-every-gate` asks for. -/

theorem cxExpMeasure_column_is_satisfiable :
    SpecCost [("wExp", 2), ("numMults", 3)] []
      (elabAt cxGadgets [] (0 + 6) [("wExp", 2), ("numMults", 3)]
        (Circ.call "cxExpMeasure"
          [.var "wExp", .lit 0, .lit 8, .var "numMults", .lit 32] MapExpr.idM))
      cxExpMeasureReq cxDefs 64 (cxCtxEM 64 3 2) :=
  cxExpMeasure_R_count_parsed_holds 64 3 2 [("wExp", 2), ("numMults", 3)] 0
    (.var "wExp") (.lit 0) (.lit 8) (.var "numMults") (.lit 32) MapExpr.idM rfl rfl rfl

/-- ⚠⚠ THE NEGATIVE CONTROL — the un-elaborated call refuses to price, so §11e's `∃` is evidence
    that no `.call` survived. -/
theorem cxExpMeasure_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt cxGadgets [] 0 env
        (Circ.call "cxExpMeasure" [.lit 2, .lit 0, .lit 8, .lit 3, .lit 0] MapExpr.idM))
      = none := rfl

/-! ## §12 ★★★★★ **`relocAdder` — THE FIRST COMPOSITE COLUMN, AND THE FIRST `define`-VALUED LINE**

★ Three firsts, and each is the reason this column was worth doing before the QCLA composites:

1. **THE OBLIGATION IS WRITTEN IN `define`s.**  `toffoli: toffRelocAdder(n)`, not `2*n`.  §4–§11
   all read `resource` lines built from `SExpr` arithmetic alone; this one has to go through
   `SExpr.evalF`'s `.app` arm, which is the ONLY fuel-consuming arm and the one that returns `0`
   BOTH when the name is missing and when the fuel runs out (`QParamExpr.lean:443`).  ⚠ A column
   proved against `de := []` would be a true statement about the constant `0` — that is
   `prog-defines-never-reach-lean`, already paid for once — so the recipe is `Corpus/Rail.lean`
   §3's: a `rfl` lookup pin, then `conv_lhs => rw [SExpr.evalF]`.  ⚠ `rfl` reduces the `find?`;
   `simp`/`decide` do NOT, because `"a" == "b"` is `Bool`-valued.
2. **THE CELL IS AN `ite` WHOSE TWO ARMS ARE DIFFERENT CIRCUITS WITH THE SAME COST.**
   `relocMajChain`'s `k = 0` trip places the carry-in at `addBase + n` and every other trip at
   `addBase + k − 1`; the predicate is therefore NOT decided here at all —
   `Core.Ledger.elab_ite_any` reads the branch when both arms read the same, and that is exactly
   the situation.  ⚠ It would be wrong to `decide` it: the cell's cost is constant, the cell is not.
3. **THE BODY IS A `⨾` OF TWO GADGET CALLS**, so `Grover.cost_seq` finally does what
   `SpecCost.seq` does on the spec side — and `relocMajChain` / `relocUmaChainRev` ship with **no
   `spec` block at all**, which is why their costs appear below as pricing lemmas and NOT as
   columns.  There is nothing to prove about them; do not invent blocks.

⚠⚠ **THIS IS OUR COUNT, NOT DRAPER's, AND NOT CAIN–XU's EITHER.**  `relocAdder` is the Cuccaro
ripple adder relocated so the carry-in sits at the TOP of the addend register; `log-adder.tex`
quotes nothing for it (it is the adder Draper's QCLA replaces), and Cain–Xu's own text quotes only
the runway totals.  The line is `toffRelocAdder(n) = 2n` / `cliffRelocAdder(n) = 4n`, i.e. `n`
`cuccaroMAJ`s plus `n` `cuccaroUMA`s at `{ t := 7, toff := 1, cliff := 2 }` each — a consistency
column, and it is labelled as such. -/

/-! ### §12a THE `define` LOOKUPS AND THEIR VALUES

⚠ `rfl` against `cxDefs`, the `qparmspec_defs` constant for THIS file — never `[]`. -/

theorem toffRelocAdder_lookup :
    cxDefs.find? (fun p => p.1 == "toffRelocAdder")
      = some ("toffRelocAdder", { params := ["n"], body := SExpr.mul (.lit 2) (.var "n") }) := rfl

theorem cliffRelocAdder_lookup :
    cxDefs.find? (fun p => p.1 == "cliffRelocAdder")
      = some ("cliffRelocAdder", { params := ["n"], body := SExpr.mul (.lit 4) (.var "n") }) := rfl

/-- ★ `QParamEval.evalF_app_any` at a ONE-parameter `define`, with the callee context in CONS form
    (`(p, v) :: caller.vars`) rather than `([p].zip [v]) ++ caller.vars`.  ⚠ It is a COROLLARY, not
    a second unfolding rule: the `.app` arm of `SExpr.evalF` is walked once, in `QParamEval`. -/
theorem evalF_app1_unfold (nm p : String) (bd : SExpr)
    (hlk : cxDefs.find? (fun q => q.1 == nm) = some (nm, { params := [p], body := bd }))
    (F : Nat) (c : Ctx) (A : SExpr) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app nm [A])
      = SExpr.evalF cxDefs F { c with vars := (p, SExpr.evalF cxDefs F c A) :: c.vars } bd := by
  rw [evalF_app_any cxDefs F c nm nm [A] _ hlk]; rfl

/-- ⚠ The parameter's binding SHADOWS the caller's: the callee context is
    `("n", value) :: caller.vars`, so the body's `n` is the ARGUMENT, not whatever `n` the caller
    happened to have.  Reading it off is one `simp [Ctx.lookupVar]` and is spelled out once. -/
private theorem look_n_shadowed (dim n : Nat) :
    ({ cxCtx dim n with vars := ("n", ((n : ℕ) : ℂ)) :: (cxCtx dim n).vars } : Ctx).lookupVar "n"
      = ((n : ℕ) : ℂ) := by simp [Ctx.lookupVar]

/-- `toffRelocAdder(n)` reads as `2n` — `n` MAJ Toffolis plus `n` UMA Toffolis. -/
theorem toffRelocAdder_value (dim n : Nat) :
    SExpr.evalF cxDefs 64 (cxCtx dim n) (SExpr.app "toffRelocAdder" [.var "n"])
      = ((2 * n : Nat) : ℂ) := by
  have hv : SExpr.evalF cxDefs 63 (cxCtx dim n) (SExpr.var "n") = ((n : ℕ) : ℂ) := by
    simp only [SExpr.evalF]; exact look_n dim n
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app1_unfold "toffRelocAdder" "n" _ toffRelocAdder_lookup 63 (cxCtx dim n) (.var "n"),
      hv]
  simp only [SExpr.evalF, look_n_shadowed]
  push_cast; ring

/-- `cliffRelocAdder(n)` reads as `4n` — two Cliffords per MAJ and two per UMA. -/
theorem cliffRelocAdder_value (dim n : Nat) :
    SExpr.evalF cxDefs 64 (cxCtx dim n) (SExpr.app "cliffRelocAdder" [.var "n"])
      = ((4 * n : Nat) : ℂ) := by
  have hv : SExpr.evalF cxDefs 63 (cxCtx dim n) (SExpr.var "n") = ((n : ℕ) : ℂ) := by
    simp only [SExpr.evalF]; exact look_n dim n
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app1_unfold "cliffRelocAdder" "n" _ cliffRelocAdder_lookup 63 (cxCtx dim n) (.var "n"),
      hv]
  simp only [SExpr.evalF, look_n_shadowed]
  push_cast; ring

/-! ### §12b THE PARSE PIN AND THE COST WITNESS -/

theorem relocAdder_resource_is_the_parse :
    cxRelocAdderReq.resource =
      [ (ResKey.toffoli, .app "toffRelocAdder" [.var "n"])
      , (ResKey.t, .mul (.lit 7) (.app "toffRelocAdder" [.var "n"]))
      , (ResKey.clifford, .app "cliffRelocAdder" [.var "n"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .add (.app "toffRelocAdder" [.var "n"])
                          (.app "cliffRelocAdder" [.var "n"]))
      , (ResKey.qubits, .add (.mul (.lit 2) (.var "n")) (.lit 1)) ] := rfl

/-- `n` trips of `cuccaroMAJ`, each `{ t := 7, toff := 1, cliff := 2 }` (§9b). -/
def majChainCost (n : Nat) : Cost := { t := 7 * n, toff := n, cliff := 2 * n }
/-- `n` trips of `cuccaroUMA` — the same vector, a different circuit. -/
def umaChainCost (n : Nat) : Cost := { t := 7 * n, toff := n, cliff := 2 * n }
/-- The two chains in sequence. -/
def relocAdderCost (n : Nat) : Cost := { t := 14 * n, toff := 2 * n, cliff := 4 * n }

/-! ### §12c THE SPEC HALF — the first one that spends §12a -/

theorem relocAdder_R_count_parsed (dim n : Nat) :
    specCostOK cxRelocAdderReq cxDefs 64 (cxCtx dim n) (relocAdderCost n) := by
  intro key val hmem
  rw [relocAdder_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 2 * n) (by rw [toffRelocAdder_value])
  · refine toI_of_natCast_eq (m := 14 * n) ?_
    simp only [evalF_mul', evalF_lit', toffRelocAdder_value]
    push_cast; ring
  · exact toI_of_natCast_eq (m := 4 * n) (by rw [cliffRelocAdder_value])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial   -- ops    : not constrained by `specCostOK`
  · trivial   -- qubits : ditto

/-! ### §12d THE `*_defines` PINS — `rfl` against `cxGadgets`

⚠ THE PLACEMENT IS `MapExpr.gen (.var "#i")`, NOT `MapExpr.idM`.  `@ id()` in a `.prog` body
parses to the GENERATOR form; the two are different terms with the same `isId`, and writing
`MapExpr.idM` here would not close by `rfl`.  Measured (`scripts/ProbeCainXuLeaves.lean`).

⚠ AND THE `k = 0` ARM IS A DIFFERENT CIRCUIT: it carries in from `addBase + n`, the relocated
carry wire, while every other trip carries in from `addBase + k − 1`.  That is the whole point of
`relocAdder` and it is why §12e reads the branch rather than deciding it. -/

theorem relocMajChain_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "relocMajChain" = some d
      ∧ d.params = ["n", "accBase", "addBase"]
      ∧ d.body =
          Circ.forRange "k" (.lit 0) (.var "n")
            (Circ.ite (GPred.isZero (.var "k"))
              (Circ.call "cuccaroMAJ"
                [GExpr.add (.var "addBase") (.var "n"), .var "accBase", .var "addBase"]
                (MapExpr.gen (.var "#i")))
              (Circ.call "cuccaroMAJ"
                [GExpr.sub (GExpr.add (.var "addBase") (.var "k")) (.lit 1),
                 GExpr.add (.var "accBase") (.var "k"),
                 GExpr.add (.var "addBase") (.var "k")]
                (MapExpr.gen (.var "#i")))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem relocUmaChainRev_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "relocUmaChainRev" = some d
      ∧ d.params = ["n", "accBase", "addBase"]
      ∧ d.body =
          Circ.forRange "k" (.lit 0) (.var "n")
            (Circ.ite (GPred.isZero (GExpr.sub (GExpr.sub (.var "n") (.lit 1)) (.var "k")))
              (Circ.call "cuccaroUMA"
                [GExpr.add (.var "addBase") (.var "n"), .var "accBase", .var "addBase"]
                (MapExpr.gen (.var "#i")))
              (Circ.call "cuccaroUMA"
                [GExpr.sub (GExpr.sub (GExpr.add (.var "addBase") (.var "n")) (.lit 2)) (.var "k"),
                 GExpr.sub (GExpr.sub (GExpr.add (.var "accBase") (.var "n")) (.lit 1)) (.var "k"),
                 GExpr.sub (GExpr.sub (GExpr.add (.var "addBase") (.var "n")) (.lit 1)) (.var "k")]
                (MapExpr.gen (.var "#i")))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem relocAdder_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "relocAdder" = some d
      ∧ d.params = ["n", "accBase", "addBase"]
      ∧ d.body =
          Circ.seq
            (Circ.call "relocMajChain" [.var "n", .var "accBase", .var "addBase"]
              (MapExpr.gen (.var "#i")))
            (Circ.call "relocUmaChainRev" [.var "n", .var "accBase", .var "addBase"]
              (MapExpr.gen (.var "#i"))) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §12e THE PRICING LEMMAS — `Ledger.elab_ite_any` over §9e's Cuccaro pair

★ NOTHING NEW.  `Grover.cost_call_forRange_const` supplies the loop, `Core.Ledger.elab_ite_any`
supplies the branch (it is the `Q := fun c => c.costN? 0 lenv aenv = some majCost` instance) and
`cuccaroMAJ_elab_cost` / `cuccaroUMA_elab_cost` supply the arms — all three already in the tree.
The fuel bookkeeping is the only arithmetic: the arms want `f + 4` (§9e), the branch adds one and
the loop adds two, so the chain's call is at `f + 7` and `relocAdder`'s at `f + 9`. -/

theorem relocMajChain_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE accE addE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv : Nat)
    (hnE : nE.eval eenv aenv = nv) :
    (elabAt cxGadgets aenv (f + 7) eenv
        (Circ.call "relocMajChain" [nE, accE, addE] m)).costN? 0 lenv aenv
      = some (majChainCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := relocMajChain_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, accE, addE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "k" (.lit 0) (.lit (nE.eval eenv aenv))
          (Circ.ite (GPred.isZero (.var "k"))
            (Circ.call "cuccaroMAJ"
              [GExpr.add (.lit (addE.eval eenv aenv)) (.lit (nE.eval eenv aenv)),
               .lit (accE.eval eenv aenv), .lit (addE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))
            (Circ.call "cuccaroMAJ"
              [GExpr.sub (GExpr.add (.lit (addE.eval eenv aenv)) (.var "k")) (.lit 1),
               GExpr.add (.lit (accE.eval eenv aenv)) (.var "k"),
               GExpr.add (.lit (addE.eval eenv aenv)) (.var "k")]
              (MapExpr.gen (.var "#i")))) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 5 + 2) eenv
    (Circ.call "relocMajChain" [nE, accE, addE] m)).costN? 0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_const
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 5) hfind
    [nE, accE, addE] hm rfl hsub majCost nv (by simpa using hnE)
    (fun k =>
      FormalRV.QParamSpec.Core.Ledger.elab_ite_any
        (Q := fun c => c.costN? 0 lenv aenv = some majCost)
        cxGadgets aenv (f + 4) _ _ _ _
        (cuccaroMAJ_elab_cost _ lenv f _ _ _ (MapExpr.gen (.var "#i")) rfl)
        (cuccaroMAJ_elab_cost _ lenv f _ _ _ (MapExpr.gen (.var "#i")) rfl))) ?_
  simp only [Option.some_inj, majChainCost, majCost, Cost.mk.injEq]
  and_intros <;> omega

theorem relocUmaChainRev_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE accE addE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv : Nat)
    (hnE : nE.eval eenv aenv = nv) :
    (elabAt cxGadgets aenv (f + 7) eenv
        (Circ.call "relocUmaChainRev" [nE, accE, addE] m)).costN? 0 lenv aenv
      = some (umaChainCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := relocUmaChainRev_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, accE, addE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "k" (.lit 0) (.lit (nE.eval eenv aenv))
          (Circ.ite (GPred.isZero
              (GExpr.sub (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 1)) (.var "k")))
            (Circ.call "cuccaroUMA"
              [GExpr.add (.lit (addE.eval eenv aenv)) (.lit (nE.eval eenv aenv)),
               .lit (accE.eval eenv aenv), .lit (addE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))
            (Circ.call "cuccaroUMA"
              [GExpr.sub (GExpr.sub (GExpr.add (.lit (addE.eval eenv aenv))
                  (.lit (nE.eval eenv aenv))) (.lit 2)) (.var "k"),
               GExpr.sub (GExpr.sub (GExpr.add (.lit (accE.eval eenv aenv))
                  (.lit (nE.eval eenv aenv))) (.lit 1)) (.var "k"),
               GExpr.sub (GExpr.sub (GExpr.add (.lit (addE.eval eenv aenv))
                  (.lit (nE.eval eenv aenv))) (.lit 1)) (.var "k")]
              (MapExpr.gen (.var "#i")))) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 5 + 2) eenv
    (Circ.call "relocUmaChainRev" [nE, accE, addE] m)).costN? 0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_const
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 5) hfind
    [nE, accE, addE] hm rfl hsub umaCost nv (by simpa using hnE)
    (fun k =>
      FormalRV.QParamSpec.Core.Ledger.elab_ite_any
        (Q := fun c => c.costN? 0 lenv aenv = some umaCost)
        cxGadgets aenv (f + 4) _ _ _ _
        (cuccaroUMA_elab_cost _ lenv f _ _ _ (MapExpr.gen (.var "#i")) rfl)
        (cuccaroUMA_elab_cost _ lenv f _ _ _ (MapExpr.gen (.var "#i")) rfl))) ?_
  simp only [Option.some_inj, umaChainCost, umaCost, Cost.mk.injEq]
  and_intros <;> omega

/-- ★★★★ **`relocAdder`'s ELABORATED CALL COSTS `{ t := 14n, toff := 2n, cliff := 4n }`.**
    `Grover.cost_seq` over the two chains; ⚠ `Cost.add` does NOT unfold in `simp only` —
    `Grover.cost_add_eq` is the tree's lemma for it (`Grover.lean:1767`, `rfl`). -/
theorem relocAdder_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE accE addE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv : Nat)
    (hnE : nE.eval eenv aenv = nv) :
    (elabAt cxGadgets aenv (f + 9) eenv
        (Circ.call "relocAdder" [nE, accE, addE] m)).costN? 0 lenv aenv
      = some (relocAdderCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := relocAdder_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, accE, addE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "relocMajChain"
            [.lit (nE.eval eenv aenv), .lit (accE.eval eenv aenv), .lit (addE.eval eenv aenv)]
            (MapExpr.gen (.var "#i")))
          (Circ.call "relocUmaChainRev"
            [.lit (nE.eval eenv aenv), .lit (accE.eval eenv aenv), .lit (addE.eval eenv aenv)]
            (MapExpr.gen (.var "#i"))) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 8 + 1) eenv
    (Circ.call "relocAdder" [nE, accE, addE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 8) eenv hfind [nE, accE, addE] hm, hsub,
      show f + 8 = f + 7 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (relocMajChain_elab_cost eenv lenv f _ _ _ (MapExpr.gen (.var "#i")) rfl nv (by simpa using hnE))
    (relocUmaChainRev_elab_cost eenv lenv f _ _ _ (MapExpr.gen (.var "#i")) rfl nv
      (by simpa using hnE))) ?_
  simp only [Option.some_inj, relocAdderCost, majChainCost, umaChainCost,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  -- ⚠ `rot` and `meas` are `0 = 0` on both sides, which `simp` has already closed to `True`;
  --   `omega` REFUSES a `True` goal, so the split needs `trivial` as well.
  and_intros <;> first | trivial | omega

/-! ### §12f THE COLUMN, WELDED -/

theorem relocAdder_R_count_parsed_holds (dim n : Nat) (env : VarEnv) (off : Nat)
    (nE accE addE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 9) env (Circ.call "relocAdder" [nE, accE, addE] m))
      cxRelocAdderReq cxDefs 64 (cxCtx dim n) :=
  Meaning.SpecCost.intro
    (relocAdder_elab_cost env env off nE accE addE m hm n hnE)
    (relocAdder_R_count_parsed dim n)

/-! ### §12g ⚠ ANTI-VACUITY — at a point `relocAdder`'s OWN `requires` admits

`requires 0 < n ∧ accBase + n ≤ addBase ∧ addBase + n + 1 ≤ dim`.  At `n = 5`, `accBase = 0`,
`addBase = 8`, `dim = 64`: `0 < 5` ✓, `0 + 5 = 5 ≤ 8` ✓, `8 + 5 + 1 = 14 ≤ 64` ✓. -/

theorem relocAdder_column_is_satisfiable :
    SpecCost [("n", 5)] []
      (elabAt cxGadgets [] (0 + 9) [("n", 5)]
        (Circ.call "relocAdder" [.var "n", .lit 0, .lit 8] MapExpr.idM))
      cxRelocAdderReq cxDefs 64 (cxCtx 64 5) :=
  relocAdder_R_count_parsed_holds 64 5 [("n", 5)] 0 (.var "n") (.lit 0) (.lit 8) MapExpr.idM rfl rfl

/-! ### §12h ⚠⚠ THE NEGATIVE CONTROLS

★ The first is the usual one.  ⚠ The SECOND is specific to this section and is the reason §12a
exists: `SExpr.evalF` at the EMPTY `DefEnv` reads `toffRelocAdder(n)` as `0`, silently — so a
column that had been stated with `de := []` would have been proving `0 = 0` while looking
identical.  Measured here rather than asserted. -/

theorem relocAdder_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt cxGadgets [] 0 env (Circ.call "relocAdder" [.var "n", .lit 0, .lit 8] MapExpr.idM))
      = none := rfl

theorem toffRelocAdder_at_empty_defenv_reads_zero (dim n : Nat) :
    SExpr.evalF [] 64 (cxCtx dim n) (SExpr.app "toffRelocAdder" [.var "n"]) = 0 := by
  conv_lhs => rw [show (64 : Nat) = 63 + 1 from rfl, SExpr.evalF]
  rfl

/-! ## §13 ★★★★★ **`cPrepConst` AND `cPrepMasked` — THE FIRST DATA-DEPENDENT COLUMNS**

⚠⚠ **THE CELL'S COST IS NOT CONSTANT, AND NO `requires` CAN MAKE IT SO.**  Both bodies are
`for 0 ≤ i < n: if (cst >> i) % 2 = 1: <one gate>`, so trip `i` costs one Clifford or nothing
depending on a BIT OF A COMPILE-TIME CONSTANT.  `Grover.cost_unrollAsc_const`'s hypothesis
`∀ k, … = some c` is unsatisfiable here (`Grover.lean` §13.2b ships the counterexample at `C = 5`),
so this is the file's first consumer of **`Grover.cost_call_forRange_sum`** — the VARYING-cell rule.

★ AND THE PARSED LINE AGREES BY CONSTRUCTION, NOT BY LUCK: it is `popCount(cst, n)`, a `define`
whose body is `Σ i < n . bit(x, i)`.  The circuit rail produces `∑_{k<n} (if testBit cst k then 1
else 0)` and the spec rail produces `QParamEval.popCount cst n`; §13a is the bridge, and it is one
induction with `popCount_succ` — the two rails were WRITTEN to be the same function.

⚠⚠ **TWO `define`s DEEP, SO THE FUEL MATTERS TWICE.**  `popCount` calls `bit`, and `.app` is the
only fuel-consuming arm of `SExpr.evalF`: at fuel `1` the inner `bit` would read as `0` and the
whole column would silently claim `clifford = 0`.  The block's fuel is `64`, which is `62 + 2`;
§13a carries that arithmetic explicitly rather than hiding it in a numeral.

⚠ THE CIRCUIT RAIL HAS ITS OWN FUEL TRAP AND IT IS MEASURED IN §13g: at TWO peels the loop is
unrolled but the `ite` is not yet resolved, and `Circ.costN?` then evaluates the predicate in the
COST walk's environment where `i` is unbound — reading `i = 0` for every trip and returning `n`
instead of `popCount(cst, n)`.  ⇒ `f + 4` is not decoration.

★★ NEITHER COLUMN IS DRAPER's OR CAIN–XU's: constant-preparation is stated in both papers only as
"XOR in the constant", and `popCount(cst, n)` is OUR count.  Labelled as ours. -/

/-! ### §13a THE `define` CHAIN — `popCount` OVER `bit`, AND THE ℕ IT READS TO -/

theorem popCount_lookup :
    cxDefs.find? (fun p => p.1 == "popCount")
      = some ("popCount",
          { params := ["x", "n"]
          , body := SExpr.sum "i" (.var "n") (SExpr.app "bit" [.var "x", .var "i"]) }) := rfl

theorem bit_lookup :
    cxDefs.find? (fun p => p.1 == "bit")
      = some ("bit",
          { params := ["e", "k"]
          , body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }) := rfl

/-- `bit(E, K)` reads as `0`/`1` — `QParamEval.evalF_bit_any` under one `.app` peel. -/
theorem bit_app_value (F : Nat) (c : Ctx) (E K : SExpr) (sv i : Nat)
    (hE : SExpr.evalF cxDefs F c E = ((sv : ℕ) : ℂ))
    (hK : SExpr.evalF cxDefs F c K = ((i : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app "bit" [E, K])
      = ((if sv.testBit i then 1 else 0 : ℕ) : ℂ) := by
  rw [evalF_app_any cxDefs F c "bit" "bit" [E, K] _ bit_lookup]
  refine evalF_bit_any cxDefs F _ "e" "k" sv i ?_ ?_
  · simp [Ctx.lookupVar, hE]
  · simp [Ctx.lookupVar, hK]

/-- ★★★ **THE BRIDGE: the circuit rail's `Finset.range` sum IS `QParamEval.popCount`.**
    One induction, on `popCount_succ`; nothing about bits is re-proved. -/
theorem sum_range_testBit_eq_popCount (s : Nat) : ∀ m,
    (∑ k ∈ Finset.range m, (if s.testBit k then 1 else 0)) = popCount s m := by
  intro m
  induction m with
  | zero => simp [popCount]
  | succ p ih => rw [Finset.sum_range_succ, ih, popCount_succ]

/-- …and the LIST form, which is the shape `QParamEval.evalF_sum_nat` hands back. -/
theorem list_sum_testBit_eq_popCount (s : Nat) : ∀ m,
    ((List.range m).map (fun j => if s.testBit j then 1 else 0)).sum = popCount s m := by
  intro m
  induction m with
  | zero => simp [popCount]
  | succ p ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, popCount_succ]
      simp

/-- ★★★★★ **`popCount(X, N)` READS AS `popCount cstv nv`.**  ⚠ Fuel `F + 2`, not `F + 1`: the
    body's summand is itself a `define` call. -/
theorem popCount_app_value (F : Nat) (c : Ctx) (X N : SExpr) (cstv nv : Nat)
    (hX : SExpr.evalF cxDefs (F + 1) c X = ((cstv : ℕ) : ℂ))
    (hN : SExpr.evalF cxDefs (F + 1) c N = ((nv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 2) c (SExpr.app "popCount" [X, N])
      = ((popCount cstv nv : ℕ) : ℂ) := by
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app_any cxDefs (F + 1) c "popCount" "popCount" [X, N] _ popCount_lookup]
  set c1 : Ctx := { c with vars :=
      (["x", "n"].zip ([X, N].map (fun a => SExpr.evalF cxDefs (F + 1) c a))) ++ c.vars } with hc1
  have hx1 : c1.lookupVar "x" = ((cstv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hX]
  have hn1 : c1.lookupVar "n" = ((nv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hN]
  -- ⚠ the `Σ` binds `i` at the FRONT of `vars`, so `x` and `n` must be looked up PAST it.
  have hshadow : ∀ (s : String) (z : ℂ), ¬ s = "i" → c1.lookupVar s = z →
      ∀ j : Nat, (c1.withVar "i" ((j : ℕ) : ℂ)).lookupVar s = z := by
    intro s z hs hz j
    have hne : ("i" == s) = false := by
      rw [beq_eq_false_iff_ne]; exact fun h => hs h.symm
    simp only [Ctx.withVar, Ctx.lookupVar, List.find?_cons, hne]
    exact hz
  rw [evalF_sum_nat cxDefs (F + 1) c1 "i" (.var "n") (SExpr.app "bit" [.var "x", .var "i"]) nv
      (fun j => if cstv.testBit j then 1 else 0)
      (by rw [evalF_var_any, hn1]; simp [toN, toI_natCast])
      (fun j _ =>
        bit_app_value F (c1.withVar "i" ((j : ℕ) : ℂ)) (.var "x") (.var "i") cstv j
          (by rw [evalF_var_any]; exact hshadow "x" _ (by decide) hx1 j)
          (by rw [evalF_var_any]; simp [Ctx.withVar, Ctx.lookupVar])),
      list_sum_testBit_eq_popCount]

/-! ### §13b THE CONTEXT — bound to `cst` and `n`, the two names the line mentions -/

noncomputable def cxCtxC (dim cst n : Nat) : Ctx :=
  ctxOf cxTopReq dim [("cst", cst), ("n", n)]

theorem cxCtxC_vars (dim cst n : Nat) :
    (cxCtxC dim cst n).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("cst", ((cst : ℕ) : ℂ)), ("n", ((n : ℕ) : ℂ)) ] := rfl

theorem look_cst (dim cst n : Nat) :
    (cxCtxC dim cst n).lookupVar "cst" = ((cst : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxC_vars]

theorem look_nC (dim cst n : Nat) :
    (cxCtxC dim cst n).lookupVar "n" = ((n : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxC_vars]

/-- The `resource` line's `popCount(cst, n)`, at the block's own fuel `64 = 62 + 2`. -/
theorem popCount_cst_n_value (dim cst n : Nat) :
    SExpr.evalF cxDefs 64 (cxCtxC dim cst n) (SExpr.app "popCount" [.var "cst", .var "n"])
      = ((popCount cst n : ℕ) : ℂ) := by
  rw [show (64 : Nat) = 62 + 2 from rfl]
  exact popCount_app_value 62 (cxCtxC dim cst n) (.var "cst") (.var "n") cst n
    (by rw [evalF_var_any]; exact look_cst dim cst n)
    (by rw [evalF_var_any]; exact look_nC dim cst n)

/-! ### §13c THE PARSE PINS AND THE COST WITNESSES — SIX keys each -/

theorem cPrepConst_resource_is_the_parse :
    cxPrepConstReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0)
      , (ResKey.clifford, .app "popCount" [.var "cst", .var "n"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .app "popCount" [.var "cst", .var "n"]) ] := rfl

theorem cPrepMasked_resource_is_the_parse :
    cxPrepMaskedReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0)
      , (ResKey.clifford, .app "popCount" [.var "cst", .var "n"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .app "popCount" [.var "cst", .var "n"]) ] := rfl

/-- One `X` per SET bit of `cst` below `n`. -/
def cPrepConstCost (cst n : Nat) : Cost := { cliff := popCount cst n }
/-- One `CX` per SET bit — the same vector, a controlled circuit. -/
def cPrepMaskedCost (cst n : Nat) : Cost := { cliff := popCount cst n }

/-! ### §13d THE SPEC HALVES -/

theorem cPrepConst_R_count_parsed (dim cst n : Nat) :
    specCostOK cxPrepConstReq cxDefs 64 (cxCtxC dim cst n) (cPrepConstCost cst n) := by
  intro key val hmem
  rw [cPrepConst_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := popCount cst n) (popCount_cst_n_value dim cst n)
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial   -- ops : not constrained by `specCostOK`

theorem cPrepMasked_R_count_parsed (dim cst n : Nat) :
    specCostOK cxPrepMaskedReq cxDefs 64 (cxCtxC dim cst n) (cPrepMaskedCost cst n) := by
  intro key val hmem
  rw [cPrepMasked_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := popCount cst n) (popCount_cst_n_value dim cst n)
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial

/-! ### §13e THE `*_defines` PINS — ⚠ the `else` arm is `Circ.skip`, so the loop really does have a
FREE trip; that is what makes the cell varying rather than absent. -/

theorem cPrepConst_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "cPrepConst" = some d
      ∧ d.params = ["addBase", "cst", "n"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0) (.var "n")
            (Circ.ite (GPred.testBit (.var "cst") (.var "i"))
              (Circ.X (GExpr.add (.var "addBase") (.var "i")))
              Circ.skip) :=
  ⟨_, rfl, rfl, rfl⟩

theorem cPrepMasked_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "cPrepMasked" = some d
      ∧ d.params = ["ctrlIdx", "addBase", "cst", "n"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0) (.var "n")
            (Circ.ite (GPred.testBit (.var "cst") (.var "i"))
              (Circ.CX (.var "ctrlIdx") (GExpr.add (.var "addBase") (.var "i")))
              Circ.skip) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §13f THE PRICING LEMMAS — `Grover.cost_call_forRange_sum`, the VARYING-cell rule -/

/-- The bitmask cell's cost family: one Clifford where the bit is set, nothing where it is not. -/
def maskCell (cst : Nat) (k : Nat) : Cost := if cst.testBit k then { cliff := 1 } else {}

theorem cPrepConst_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (addBaseE cstE nE : GExpr) (m : MapExpr) (hm : m.isId = true) (cstv nv : Nat)
    (hcE : cstE.eval eenv aenv = cstv) (hnE : nE.eval eenv aenv = nv) :
    (elabAt cxGadgets aenv (f + 4) eenv
        (Circ.call "cPrepConst" [addBaseE, cstE, nE] m)).costN? 0 lenv aenv
      = some (cPrepConstCost cstv nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := cPrepConst_defines
  have hsub : d.body.substE (d.params.zip
      ([addBaseE, cstE, nE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "i" (.lit 0) (.lit (nE.eval eenv aenv))
          (Circ.ite (GPred.testBit (.lit (cstE.eval eenv aenv)) (.var "i"))
            (Circ.X (GExpr.add (.lit (addBaseE.eval eenv aenv)) (.var "i")))
            Circ.skip) := by
    rw [hparams, hbody]; rfl
  have hcell : ∀ k : Nat,
      (elabAt cxGadgets aenv (f + 2) (("i", (GExpr.lit 0).eval eenv aenv + k) :: eenv)
        (Circ.ite (GPred.testBit (.lit (cstE.eval eenv aenv)) (.var "i"))
          (Circ.X (GExpr.add (.lit (addBaseE.eval eenv aenv)) (.var "i")))
          Circ.skip)).costN? 0 lenv aenv
        = some (maskCell cstv k) := by
    intro k
    by_cases hb : cstv.testBit k
    · have hp : (GPred.testBit (GExpr.lit (cstE.eval eenv aenv)) (GExpr.var "i")).eval
          (("i", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv = true := by
        simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hcE, hb]
      rw [show f + 2 = f + 1 + 1 from rfl,
          FormalRV.QParam.elab_ite_true cxGadgets aenv (f + 1) _ hp,
          FormalRV.QParam.elab_X, maskCell, if_pos hb]
      rfl
    · have hp : (GPred.testBit (GExpr.lit (cstE.eval eenv aenv)) (GExpr.var "i")).eval
          (("i", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv = false := by
        simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hcE, hb]
      rw [show f + 2 = f + 1 + 1 from rfl,
          FormalRV.QParam.elab_ite_false cxGadgets aenv (f + 1) _ hp,
          FormalRV.QParam.elab_skip, maskCell, if_neg hb]
      rfl
  have hloop := FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_sum
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 2) hfind
    [addBaseE, cstE, nE] hm rfl hsub (maskCell cstv) hcell
  rw [show ((GExpr.lit (nE.eval eenv aenv)).eval eenv aenv
              - (GExpr.lit 0).eval eenv aenv) = nv from by simpa using hnE] at hloop
  show (elabAt cxGadgets aenv (f + 2 + 2) eenv
    (Circ.call "cPrepConst" [addBaseE, cstE, nE] m)).costN? 0 lenv aenv = _
  rw [hloop]
  simp only [Option.some_inj, cPrepConstCost, Cost.mk.injEq, maskCell, apply_ite Cost.t,
    apply_ite Cost.toff, apply_ite Cost.cliff, apply_ite Cost.rot, apply_ite Cost.meas]
  refine ⟨by simp, by simp, ?_, by simp, by simp⟩
  simpa using sum_range_testBit_eq_popCount cstv nv

theorem cPrepMasked_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (ctrlE addBaseE cstE nE : GExpr) (m : MapExpr) (hm : m.isId = true) (cstv nv : Nat)
    (hcE : cstE.eval eenv aenv = cstv) (hnE : nE.eval eenv aenv = nv) :
    (elabAt cxGadgets aenv (f + 4) eenv
        (Circ.call "cPrepMasked" [ctrlE, addBaseE, cstE, nE] m)).costN? 0 lenv aenv
      = some (cPrepMaskedCost cstv nv) := by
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
      (elabAt cxGadgets aenv (f + 2) (("i", (GExpr.lit 0).eval eenv aenv + k) :: eenv)
        (Circ.ite (GPred.testBit (.lit (cstE.eval eenv aenv)) (.var "i"))
          (Circ.CX (.lit (ctrlE.eval eenv aenv))
                   (GExpr.add (.lit (addBaseE.eval eenv aenv)) (.var "i")))
          Circ.skip)).costN? 0 lenv aenv
        = some (maskCell cstv k) := by
    intro k
    by_cases hb : cstv.testBit k
    · have hp : (GPred.testBit (GExpr.lit (cstE.eval eenv aenv)) (GExpr.var "i")).eval
          (("i", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv = true := by
        simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hcE, hb]
      rw [show f + 2 = f + 1 + 1 from rfl,
          FormalRV.QParam.elab_ite_true cxGadgets aenv (f + 1) _ hp,
          FormalRV.QParam.elab_CX, maskCell, if_pos hb]
      rfl
    · have hp : (GPred.testBit (GExpr.lit (cstE.eval eenv aenv)) (GExpr.var "i")).eval
          (("i", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv = false := by
        simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hcE, hb]
      rw [show f + 2 = f + 1 + 1 from rfl,
          FormalRV.QParam.elab_ite_false cxGadgets aenv (f + 1) _ hp,
          FormalRV.QParam.elab_skip, maskCell, if_neg hb]
      rfl
  have hloop := FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_sum
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 2) hfind
    [ctrlE, addBaseE, cstE, nE] hm rfl hsub (maskCell cstv) hcell
  rw [show ((GExpr.lit (nE.eval eenv aenv)).eval eenv aenv
              - (GExpr.lit 0).eval eenv aenv) = nv from by simpa using hnE] at hloop
  show (elabAt cxGadgets aenv (f + 2 + 2) eenv
    (Circ.call "cPrepMasked" [ctrlE, addBaseE, cstE, nE] m)).costN? 0 lenv aenv = _
  rw [hloop]
  simp only [Option.some_inj, cPrepMaskedCost, Cost.mk.injEq, maskCell, apply_ite Cost.t,
    apply_ite Cost.toff, apply_ite Cost.cliff, apply_ite Cost.rot, apply_ite Cost.meas]
  refine ⟨by simp, by simp, ?_, by simp, by simp⟩
  simpa using sum_range_testBit_eq_popCount cstv nv

/-! ### §13g THE COLUMNS, WELDED -/

theorem cPrepConst_R_count_parsed_holds (dim cst n : Nat) (env : VarEnv) (off : Nat)
    (addBaseE cstE nE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hcE : cstE.eval env [] = cst) (hnE : nE.eval env [] = n) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 4) env (Circ.call "cPrepConst" [addBaseE, cstE, nE] m))
      cxPrepConstReq cxDefs 64 (cxCtxC dim cst n) :=
  Meaning.SpecCost.intro
    (cPrepConst_elab_cost env env off addBaseE cstE nE m hm cst n hcE hnE)
    (cPrepConst_R_count_parsed dim cst n)

theorem cPrepMasked_R_count_parsed_holds (dim cst n : Nat) (env : VarEnv) (off : Nat)
    (ctrlE addBaseE cstE nE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hcE : cstE.eval env [] = cst) (hnE : nE.eval env [] = n) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 4) env
        (Circ.call "cPrepMasked" [ctrlE, addBaseE, cstE, nE] m))
      cxPrepMaskedReq cxDefs 64 (cxCtxC dim cst n) :=
  Meaning.SpecCost.intro
    (cPrepMasked_elab_cost env env off ctrlE addBaseE cstE nE m hm cst n hcE hnE)
    (cPrepMasked_R_count_parsed dim cst n)

/-! ### §13h ⚠ ANTI-VACUITY, AND ⚠⚠ THE FUEL CONTROL THAT MAKES `f + 4` REAL

`cPrepConst`'s `requires` is `addBase + n ≤ dim`; `cPrepMasked` adds
`(∀ i < n . ctrlIdx ≠ addBase + i) ∧ ctrlIdx < dim`.  At `addBase = 8`, `n = 5`, `dim = 64`,
`ctrlIdx = 0`: `8 + 5 = 13 ≤ 64` ✓, and `0 ∉ {8,…,12}` ✓, `0 < 64` ✓.

★ THE CONSTANT IS `cst = 13 = 0b01101`, whose popcount over 5 bits is **3, not 5 and not 0** — so
the column is known to be about a number that neither degenerate reading produces. -/

theorem cPrepConst_column_is_satisfiable :
    SpecCost [("n", 5)] []
      (elabAt cxGadgets [] (0 + 4) [("n", 5)]
        (Circ.call "cPrepConst" [.lit 8, .lit 13, .var "n"] MapExpr.idM))
      cxPrepConstReq cxDefs 64 (cxCtxC 64 13 5) :=
  cPrepConst_R_count_parsed_holds 64 13 5 [("n", 5)] 0 (.lit 8) (.lit 13) (.var "n")
    MapExpr.idM rfl rfl rfl

theorem cPrepMasked_column_is_satisfiable :
    SpecCost [("n", 5)] []
      (elabAt cxGadgets [] (0 + 4) [("n", 5)]
        (Circ.call "cPrepMasked" [.lit 0, .lit 8, .lit 13, .var "n"] MapExpr.idM))
      cxPrepMaskedReq cxDefs 64 (cxCtxC 64 13 5) :=
  cPrepMasked_R_count_parsed_holds 64 13 5 [("n", 5)] 0 (.lit 0) (.lit 8) (.lit 13) (.var "n")
    MapExpr.idM rfl rfl rfl

/-- ⚠ …and the popcount really is `3`, not the trip count. -/
theorem popCount_thirteen_over_five : popCount 13 5 = 3 := by decide

/-- ⚠⚠⚠ **THE FUEL CONTROL: AT TWO PEELS THE COST WALK RETURNS THE WRONG NUMBER, `5` NOT `3`.**

At fuel `2` the `call` and the `for` are peeled but the CELLS are not elaborated, so the surviving
`Circ.ite` is decided by `Circ.costN?` — which evaluates the predicate in the COST walk's
environment, where the loop variable `i` is unbound and therefore reads `0`.  Every trip then tests
bit `0` of `13`, which is set, and the walk charges five Cliffords.  ⇒ `f + 4` in §13f is
load-bearing, and a column stated at a smaller fuel would have been FALSE rather than merely weak.
★ Measured here rather than asserted, which is the only way this class of error is ever caught. -/
theorem cPrepConst_at_two_peels_reads_five_not_three :
    Circ.cost? [] []
      (elabAt cxGadgets [] 2 [] (Circ.call "cPrepConst" [.lit 8, .lit 13, .lit 5] MapExpr.idM))
      = some { cliff := 5 } := rfl

/-- …and at four peels it is the popcount, as §13f proves parametrically. -/
theorem cPrepConst_at_four_peels_reads_three :
    Circ.cost? [] []
      (elabAt cxGadgets [] 4 [] (Circ.call "cPrepConst" [.lit 8, .lit 13, .lit 5] MapExpr.idM))
      = some { cliff := 3 } := rfl

theorem cPrepConst_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt cxGadgets [] 0 env
        (Circ.call "cPrepConst" [.lit 8, .lit 13, .lit 5] MapExpr.idM)) = none := rfl

theorem cPrepMasked_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt cxGadgets [] 0 env
        (Circ.call "cPrepMasked" [.lit 0, .lit 8, .lit 13, .lit 5] MapExpr.idM)) = none := rfl

end FormalRV.Audit.CainXu2026.ResourceProof
