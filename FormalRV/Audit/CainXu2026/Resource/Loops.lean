/-
  FormalRV.Audit.CainXu2026.Resource.Loops — §14-§18: **THE LOOP COLUMNS.**

  * §14 `qclaFanoutInv` — the DESCENDING loop, and both its blockers discharged.
  * §15 the CARRY TREE — `qclaCarry` and `qclaCarryInv`, and both blockers discharged.
  * §16 Draper's OUT-OF-PLACE adder — four more columns on top of the carry tree.
  * §17 Draper's MOD-2ⁿ IN-PLACE adder — six more columns, and a SECOND log (`lgM1`, DERIVED
        rather than threaded).
  * §18 the RUNWAY adders — `qclaRunwayAdd` / `qclaRunwayAddC`, the loop rule at a CALL cell.

  Split out of `CainXu2026/ResourceProof.lean` on 2026-08-26; content byte-identical.
-/
import FormalRV.Audit.CainXu2026.Resource.Composites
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

/-! ## §14 ★★★★★ **`qclaFanoutInv` — THE DESCENDING LOOP, AND BOTH ITS BLOCKERS DISCHARGED**

§10 of this file named TWO independent blockers on this column, and it was right about both:

1. **the cell's cost is not constant in the index** — `ite (k ≠ 0) CX skip` costs nothing on trip
   `0` and one Clifford elsewhere.  §13 already spends the rule for that
   (`Grover.cost_call_forRange_sum` / `Core.Ledger.elab_ite_*`); here it is
   `Grover.cost_unrollDown_sum` at the same varying family.
2. **the descending unroller had NO cost rule at all.**  That one needed building, and it was built
   where it belongs: `Grover.lean` §13.2a′, next to `cost_unrollAsc_sum`, NOT in this audit file.
   ⚠ It is a genuinely different induction and not a reversal — `unrollDown g (m+1)
   = downFrom g (skip ⨾ g m) m` moves the **SEED**, so `Ledger.unrollAsc` (which keeps the
   accumulator fixed and appends at the tail) cannot be instantiated at it.  `cost_downFrom_sum`
   generalises the seed inside the induction; `cost_unrollDown_sum` is its `seed := skip` instance.

⚠ THE COLUMN NEEDS `0 < n`, FOR THE SAME REASON `qclaFanout`'s DOES AND NOT A DIFFERENT ONE: the
seed `CX(qc, qcat)` sits OUTSIDE the loop, so the circuit costs `(n − 1) + 1` and that is `n` only
when `n ≥ 1`.  §9h already MEASURES the `n = 0` failure for the forward gadget; the inverse fails at
the same point, and the gadget's own `requires 0 < n` excludes it.

★ THE ORDER IS THE OTHER WAY ROUND FROM `qclaFanout` — loop first, seed `CX` last — which is what
makes it the inverse.  The COST is the same vector, and `Grover.cost_seq` is applied with the
arguments swapped.  That the two columns are not interchangeable is `cxFanoutInvReq` vs
`cxFanoutReq`: different parsed blocks, proved separately. -/

/-! ### §14a THE PARSE PIN, THE COST WITNESS, AND THE `Σ` IT NEEDS -/

theorem qclaFanoutInv_resource_is_the_parse :
    cxFanoutInvReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0)
      , (ResKey.clifford, .var "n"), (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .var "n"), (ResKey.qubits, .add (.var "n") (.lit 1)) ] := rfl

/-- `n − 1` cascade `CX`s plus one seed `CX`.  ⚠ `= n` only for `n ≥ 1`. -/
def fanoutInvCost (n : Nat) : Cost := { cliff := n }

/-- The descending cascade's cell family: FREE at `k = 0`, one Clifford elsewhere. -/
def fanoutInvCell (k : Nat) : Cost := if k = 0 then {} else { cliff := 1 }

/-- ★ `p + 1` trips of which the FIRST is free cost `p`.  `Finset.sum_range_succ'` peels at the
    FRONT, which is the peel this cell family wants — the tail peel would leave `k = 0` inside. -/
theorem sum_range_fanoutInv : ∀ p : Nat,
    (∑ k ∈ Finset.range (p + 1), (if k = 0 then 0 else 1)) = p := by
  intro p
  rw [Finset.sum_range_succ']
  simp

/-! ### §14b THE SPEC HALF -/

theorem qclaFanoutInv_R_count_parsed (dim n : Nat) :
    specCostOK cxFanoutInvReq cxDefs 64 (cxCtx dim n) (fanoutInvCost n) := by
  intro key val hmem
  rw [qclaFanoutInv_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := n) (by simp only [evalF_var', look_n, fanoutInvCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial   -- ops    : not constrained by `specCostOK`
  · trivial   -- qubits : ditto

/-! ### §14c THE `*_defines` PIN

⚠ `for n > k ≥ 0` parses to `Circ.forRangeDown` with NO lower bound — `elab_forRangeDown` binds
`(v, k)` and not `(v, lo + k)`, which is one fewer `Nat.add` than every ascending lemma above.
⚠ The cascade control is `qcat + (k−1)/2` — a binary fan-out TREE (§9d's warning, on the inverse). -/

theorem qclaFanoutInv_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaFanoutInv" = some d
      ∧ d.params = ["n", "qc", "qcat"]
      ∧ d.body =
          Circ.seq
            (Circ.forRangeDown "k" (.var "n")
              (Circ.ite (GPred.nonzero (.var "k"))
                (Circ.CX (GExpr.add (.var "qcat")
                            (GExpr.div (GExpr.sub (.var "k") (.lit 1)) (.lit 2)))
                         (GExpr.add (.var "qcat") (.var "k")))
                Circ.skip))
            (Circ.CX (.var "qc") (.var "qcat")) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §14d THE PRICING LEMMA — the first consumer of `Grover.cost_unrollDown_sum` -/

theorem qclaFanoutInv_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE qcE qcatE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hn : 0 < nv) :
    (elabAt cxGadgets aenv (f + 5) eenv
        (Circ.call "qclaFanoutInv" [nE, qcE, qcatE] m)).costN? 0 lenv aenv
      = some (fanoutInvCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaFanoutInv_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, qcE, qcatE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.forRangeDown "k" (.lit (nE.eval eenv aenv))
            (Circ.ite (GPred.nonzero (.var "k"))
              (Circ.CX (GExpr.add (.lit (qcatE.eval eenv aenv))
                          (GExpr.div (GExpr.sub (.var "k") (.lit 1)) (.lit 2)))
                       (GExpr.add (.lit (qcatE.eval eenv aenv)) (.var "k")))
              Circ.skip))
          (Circ.CX (.lit (qcE.eval eenv aenv)) (.lit (qcatE.eval eenv aenv))) := by
    rw [hparams, hbody]; rfl
  have hcell : ∀ k : Nat,
      (elabAt cxGadgets aenv (f + 2) (("k", k) :: eenv)
        (Circ.ite (GPred.nonzero (.var "k"))
          (Circ.CX (GExpr.add (.lit (qcatE.eval eenv aenv))
                      (GExpr.div (GExpr.sub (.var "k") (.lit 1)) (.lit 2)))
                   (GExpr.add (.lit (qcatE.eval eenv aenv)) (.var "k")))
          Circ.skip)).costN? 0 lenv aenv
        = some (fanoutInvCell k) := by
    intro k
    by_cases hk : k = 0
    · subst hk
      have hp : (GPred.nonzero (GExpr.var "k")).eval (("k", (0 : Nat)) :: eenv) aenv = false := by
        simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
      rw [show f + 2 = f + 1 + 1 from rfl,
          FormalRV.QParam.elab_ite_false cxGadgets aenv (f + 1) _ hp,
          FormalRV.QParam.elab_skip, fanoutInvCell, if_pos rfl]
      rfl
    · have hp : (GPred.nonzero (GExpr.var "k")).eval (("k", k) :: eenv) aenv = true := by
        simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hk]
      rw [show f + 2 = f + 1 + 1 from rfl,
          FormalRV.QParam.elab_ite_true cxGadgets aenv (f + 1) _ hp,
          FormalRV.QParam.elab_CX, fanoutInvCell, if_neg hk]
      rfl
  show (elabAt cxGadgets aenv (f + 4 + 1) eenv
    (Circ.call "qclaFanoutInv" [nE, qcE, qcatE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 4) eenv hfind [nE, qcE, qcatE] hm, hsub,
      show f + 4 = f + 3 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 3 = f + 2 + 1 from rfl, FormalRV.QParam.elab_forRangeDown,
      FormalRV.QParam.elab_CX,
      show (GExpr.lit (nE.eval eenv aenv)).eval eenv aenv = nv from by simpa using hnE]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollDown_sum lenv aenv 0 fanoutInvCell hcell nv)
    (show (Circ.CX (GExpr.lit (qcE.eval eenv aenv)) (GExpr.lit (qcatE.eval eenv aenv))).costN?
        0 lenv aenv = some { cliff := 1 } from rfl)) ?_
  obtain ⟨p, rfl⟩ : ∃ p, nv = p + 1 := ⟨nv - 1, by omega⟩
  simp only [Option.some_inj, fanoutInvCost, fanoutInvCell,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq,
    apply_ite Cost.t, apply_ite Cost.toff, apply_ite Cost.cliff, apply_ite Cost.rot,
    apply_ite Cost.meas]
  refine ⟨by simp, by simp, ?_, by simp, by simp⟩
  simpa using sum_range_fanoutInv p

/-! ### §14e THE COLUMN, WELDED -/

theorem qclaFanoutInv_R_count_parsed_holds (dim n : Nat) (env : VarEnv) (off : Nat)
    (nE qcE qcatE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) (hn : 0 < n) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 5) env (Circ.call "qclaFanoutInv" [nE, qcE, qcatE] m))
      cxFanoutInvReq cxDefs 64 (cxCtx dim n) :=
  Meaning.SpecCost.intro
    (qclaFanoutInv_elab_cost env env off nE qcE qcatE m hm n hnE hn)
    (qclaFanoutInv_R_count_parsed dim n)

/-! ### §14f ⚠ ANTI-VACUITY AND THE CONTROLS

`requires 0 < n ∧ (∀ i < n . qc ≠ qcat + i) ∧ qc < dim ∧ qcat + n ≤ dim`.  At `n = 5`, `qc = 0`,
`qcat = 7`, `dim = 64`: `0 < 5` ✓, `0 ∉ {7,…,11}` ✓, `0 < 64` ✓, `7 + 5 = 12 ≤ 64` ✓. -/

theorem qclaFanoutInv_column_is_satisfiable :
    SpecCost [("n", 5)] []
      (elabAt cxGadgets [] (0 + 5) [("n", 5)]
        (Circ.call "qclaFanoutInv" [.var "n", .lit 0, .lit 7] MapExpr.idM))
      cxFanoutInvReq cxDefs 64 (cxCtx 64 5) :=
  qclaFanoutInv_R_count_parsed_holds 64 5 [("n", 5)] 0 (.var "n") (.lit 0) (.lit 7)
    MapExpr.idM rfl rfl (by norm_num)

theorem qclaFanoutInv_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt cxGadgets [] 0 env
        (Circ.call "qclaFanoutInv" [.var "n", .lit 0, .lit 7] MapExpr.idM)) = none := rfl

/-- ⚠⚠ **THE FUEL CONTROL, AND IT FAILS THE OTHER WAY FROM §13's.**  At THREE peels the descending
    loop IS unrolled but the cells are not elaborated, so `Circ.costN?` decides the surviving
    `ite` in the cost walk's environment where `k` is unbound and reads `0` — `nonzero 0` is FALSE,
    so EVERY trip takes the `skip` arm and the walk returns just the seed, `{ cliff := 1 }`, where
    the truth is `5`.  ★ §13's trap over-counts and this one UNDER-counts, from the same cause:
    a predicate read in the wrong environment.  `f + 5` is load-bearing. -/
theorem qclaFanoutInv_at_three_peels_reads_one_not_five :
    Circ.cost? [] []
      (elabAt cxGadgets [] 3 [] (Circ.call "qclaFanoutInv" [.lit 5, .lit 0, .lit 7] MapExpr.idM))
      = some { cliff := 1 } := rfl

theorem qclaFanoutInv_at_five_peels_reads_five :
    Circ.cost? [] []
      (elabAt cxGadgets [] 5 [] (Circ.call "qclaFanoutInv" [.lit 5, .lit 0, .lit 7] MapExpr.idM))
      = some { cliff := 5 } := rfl


/-! ## §15 ★★★★★★ **THE CARRY TREE — `qclaCarry` AND `qclaCarryInv`, AND BOTH BLOCKERS DISCHARGED**

§10 named exactly two blockers on this family and was right about both.

**(a) THE WEIGHT IDENTITY, INSIDE `evalF`.**  The `.prog` is FORCED to write Draper's `w(n)` as
`define wgt(n) = popCount(n, n)` — that is the only popcount the grammar has — while the circuit
produces a Σ of shifts.  `BasisRail` §8b″ now supplies the missing halves: `popCount n n` IS
`binWeight n` (`wgt_eq_binWeight`), and the three round sums in ADDITIVE form (`draperPSum` /
`draperGSum` / `draperCSum`).  §15f spends them inside `SExpr.evalF`.  ⚠ They are stated additively
(`A + w(n) + lg = n`, never `A = n − w(n) − lg`) because a `resource` line is read through `toI`
into ℤ and the additive form crosses that boundary with no side condition.

**(b) A THREE-DEEP NEST WITH A VARYING TRIP COUNT.**  `qclaCarry` → `qclaPRounds` (loop over `s`)
→ `qclaPLevel` (loop `1 ≤ r < n//2^s`, TRIP COUNT VARYING WITH THE OUTER INDEX) → `ite` → `CCX`.
★ NO NEW INDUCTION.  `Grover.cost_call_forRange_sum` is applied at a cell that is itself a CALL
whose own loop rule has already been discharged (§15c), and the descending families go through
`Grover.cost_unrollDown_sum` exactly as §14d does.  The only new arithmetic is §15a's re-indexing.

⚠ THE NINE CARRY-TREE INTERNALS SHIP WITH **NO `spec`** BY DESIGN (`ProgramProof.lean` header), so
none of them gets a column.  What they get here is a PRICING LEMMA — a fact about `Circ.costN?`,
not about a parsed obligation — and that distinction is why §15c/§15d are not columns.

★ AND THE TWO COLUMNS ARE ABOUT THE ELABORATED CALL, WELDED, like every column above: the subject
is `elabAt cxGadgets` of the gadget's own call at polymorphic fuel, and the obligation is the
artifact's own `resource` line read off disk by `qparmspec_def`. -/

open FormalRV.QParamSpec.BasisRail (binWeight wgt_eq_binWeight log_eq_of_pow_le
  draperPSum draperGSum draperCSum toN_cast)

/-! ### §15a THE `*_defines` PINS — `rfl` AGAINST `cxGadgets`

⚠ TRANSCRIBED FROM THE PARSE (`scripts/ProbeCainXuCarry.lean`), not from the `.prog` text: the
wire arithmetic below is what the READER produced, and a hand-written look-alike would not close
by `rfl`.  ⚠ The placement is `MapExpr.gen (.var "#i")` — `@ id()` parses to the GENERATOR form
(§12d records the same trap). -/
theorem qclaPLevel_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaPLevel" = some d
      ∧ d.params = ["n", "qb", "st", "qx", "s"]
      ∧ d.body =
          Circ.forRange "r" (GExpr.lit 1) (GExpr.div (GExpr.var "n") (GExpr.pow (GExpr.lit 2)
            (GExpr.var "s"))) (Circ.ite (GPred.isZero (GExpr.sub (GExpr.var "s") (GExpr.lit
            1))) (Circ.CCX (GExpr.add (GExpr.var "qb") (GExpr.mul (GExpr.var "st") (GExpr.mul
            (GExpr.lit 2) (GExpr.var "r")))) (GExpr.add (GExpr.var "qb") (GExpr.mul (GExpr.var
            "st") (GExpr.add (GExpr.mul (GExpr.lit 2) (GExpr.var "r")) (GExpr.lit 1))))
            (GExpr.add (GExpr.sub (GExpr.add (GExpr.var "qx") (GExpr.var "n")) (GExpr.div
            (GExpr.var "n") (GExpr.pow (GExpr.lit 2) (GExpr.sub (GExpr.var "s") (GExpr.lit
            1))))) (GExpr.var "r"))) (Circ.CCX (GExpr.add (GExpr.sub (GExpr.add (GExpr.var
            "qx") (GExpr.var "n")) (GExpr.div (GExpr.var "n") (GExpr.pow (GExpr.lit 2)
            (GExpr.sub (GExpr.var "s") (GExpr.lit 2))))) (GExpr.mul (GExpr.lit 2) (GExpr.var
            "r"))) (GExpr.add (GExpr.add (GExpr.sub (GExpr.add (GExpr.var "qx") (GExpr.var
            "n")) (GExpr.div (GExpr.var "n") (GExpr.pow (GExpr.lit 2) (GExpr.sub (GExpr.var
            "s") (GExpr.lit 2))))) (GExpr.mul (GExpr.lit 2) (GExpr.var "r"))) (GExpr.lit 1))
            (GExpr.add (GExpr.sub (GExpr.add (GExpr.var "qx") (GExpr.var "n")) (GExpr.div
            (GExpr.var "n") (GExpr.pow (GExpr.lit 2) (GExpr.sub (GExpr.var "s") (GExpr.lit
            1))))) (GExpr.var "r")))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaGLevel_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaGLevel" = some d
      ∧ d.params = ["n", "qb", "st", "qz", "qx", "s"]
      ∧ d.body =
          Circ.forRange "r" (GExpr.lit 0) (GExpr.div (GExpr.var "n") (GExpr.pow (GExpr.lit 2)
            (GExpr.var "s"))) (Circ.ite (GPred.isZero (GExpr.sub (GExpr.var "s") (GExpr.lit
            1))) (Circ.CCX (GExpr.add (GExpr.add (GExpr.var "qz") (GExpr.mul (GExpr.lit 2)
            (GExpr.var "r"))) (GExpr.lit 1)) (GExpr.add (GExpr.var "qb") (GExpr.mul (GExpr.var
            "st") (GExpr.add (GExpr.mul (GExpr.lit 2) (GExpr.var "r")) (GExpr.lit 1))))
            (GExpr.add (GExpr.add (GExpr.var "qz") (GExpr.mul (GExpr.lit 2) (GExpr.var "r")))
            (GExpr.lit 2))) (Circ.CCX (GExpr.add (GExpr.add (GExpr.var "qz") (GExpr.mul
            (GExpr.pow (GExpr.lit 2) (GExpr.var "s")) (GExpr.var "r"))) (GExpr.pow (GExpr.lit
            2) (GExpr.sub (GExpr.var "s") (GExpr.lit 1)))) (GExpr.add (GExpr.add (GExpr.sub
            (GExpr.add (GExpr.var "qx") (GExpr.var "n")) (GExpr.div (GExpr.var "n") (GExpr.pow
            (GExpr.lit 2) (GExpr.sub (GExpr.var "s") (GExpr.lit 2))))) (GExpr.mul (GExpr.lit
            2) (GExpr.var "r"))) (GExpr.lit 1)) (GExpr.add (GExpr.var "qz") (GExpr.mul
            (GExpr.pow (GExpr.lit 2) (GExpr.var "s")) (GExpr.add (GExpr.var "r") (GExpr.lit
            1)))))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaCLevel_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaCLevel" = some d
      ∧ d.params = ["n", "qb", "st", "qz", "qx", "s"]
      ∧ d.body =
          Circ.forRange "r" (GExpr.lit 1) (GExpr.div (GExpr.add (GExpr.div (GExpr.var "n")
            (GExpr.pow (GExpr.lit 2) (GExpr.var "s"))) (GExpr.lit 1)) (GExpr.lit 2)) (Circ.ite
            (GPred.isZero (GExpr.var "s")) (Circ.CCX (GExpr.add (GExpr.var "qz") (GExpr.mul
            (GExpr.lit 2) (GExpr.var "r"))) (GExpr.add (GExpr.var "qb") (GExpr.mul (GExpr.var
            "st") (GExpr.mul (GExpr.lit 2) (GExpr.var "r")))) (GExpr.add (GExpr.add (GExpr.var
            "qz") (GExpr.mul (GExpr.lit 2) (GExpr.var "r"))) (GExpr.lit 1))) (Circ.CCX
            (GExpr.add (GExpr.var "qz") (GExpr.mul (GExpr.pow (GExpr.lit 2) (GExpr.add
            (GExpr.var "s") (GExpr.lit 1))) (GExpr.var "r"))) (GExpr.add (GExpr.sub (GExpr.add
            (GExpr.var "qx") (GExpr.var "n")) (GExpr.div (GExpr.var "n") (GExpr.pow (GExpr.lit
            2) (GExpr.sub (GExpr.var "s") (GExpr.lit 1))))) (GExpr.mul (GExpr.lit 2)
            (GExpr.var "r"))) (GExpr.add (GExpr.var "qz") (GExpr.mul (GExpr.pow (GExpr.lit 2)
            (GExpr.var "s")) (GExpr.add (GExpr.mul (GExpr.lit 2) (GExpr.var "r")) (GExpr.lit
            1)))))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaPRounds_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaPRounds" = some d
      ∧ d.params = ["n", "lg", "qb", "st", "qx"]
      ∧ d.body =
          Circ.forRange "s" (GExpr.lit 1) (GExpr.var "lg") (Circ.call "qclaPLevel" [GExpr.var
            "n", GExpr.var "qb", GExpr.var "st", GExpr.var "qx", GExpr.var "s"] (MapExpr.gen
            (GExpr.var "#i"))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaPRoundsInv_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaPRoundsInv" = some d
      ∧ d.params = ["n", "lg", "qb", "st", "qx"]
      ∧ d.body =
          Circ.forRangeDown "s" (GExpr.var "lg") (Circ.ite (GPred.nonzero (GExpr.var "s"))
            (Circ.call "qclaPLevel" [GExpr.var "n", GExpr.var "qb", GExpr.var "st", GExpr.var
            "qx", GExpr.var "s"] (MapExpr.gen (GExpr.var "#i"))) (Circ.skip)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaGRounds_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaGRounds" = some d
      ∧ d.params = ["n", "lg", "qb", "st", "qz", "qx"]
      ∧ d.body =
          Circ.forRange "s" (GExpr.lit 1) (GExpr.add (GExpr.var "lg") (GExpr.lit 1))
            (Circ.call "qclaGLevel" [GExpr.var "n", GExpr.var "qb", GExpr.var "st", GExpr.var
            "qz", GExpr.var "qx", GExpr.var "s"] (MapExpr.gen (GExpr.var "#i"))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaGRoundsInv_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaGRoundsInv" = some d
      ∧ d.params = ["n", "lg", "qb", "st", "qz", "qx"]
      ∧ d.body =
          Circ.forRangeDown "s" (GExpr.add (GExpr.var "lg") (GExpr.lit 1)) (Circ.ite
            (GPred.nonzero (GExpr.var "s")) (Circ.call "qclaGLevel" [GExpr.var "n", GExpr.var
            "qb", GExpr.var "st", GExpr.var "qz", GExpr.var "qx", GExpr.var "s"] (MapExpr.gen
            (GExpr.var "#i"))) (Circ.skip)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaCRounds_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaCRounds" = some d
      ∧ d.params = ["n", "lg", "qb", "st", "qz", "qx"]
      ∧ d.body =
          Circ.forRangeDown "s" (GExpr.var "lg") (Circ.call "qclaCLevel" [GExpr.var "n",
            GExpr.var "qb", GExpr.var "st", GExpr.var "qz", GExpr.var "qx", GExpr.var "s"]
            (MapExpr.gen (GExpr.var "#i"))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaCRoundsInv_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaCRoundsInv" = some d
      ∧ d.params = ["n", "lg", "qb", "st", "qz", "qx"]
      ∧ d.body =
          Circ.forRange "s" (GExpr.lit 0) (GExpr.var "lg") (Circ.call "qclaCLevel" [GExpr.var
            "n", GExpr.var "qb", GExpr.var "st", GExpr.var "qz", GExpr.var "qx", GExpr.var
            "s"] (MapExpr.gen (GExpr.var "#i"))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaCarry_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaCarry" = some d
      ∧ d.params = ["n", "lg", "qb", "st", "qz", "qx"]
      ∧ d.body =
          Circ.seq (Circ.call "qclaPRounds" [GExpr.var "n", GExpr.var "lg", GExpr.var "qb",
            GExpr.var "st", GExpr.var "qx"] (MapExpr.gen (GExpr.var "#i"))) (Circ.seq
            (Circ.call "qclaGRounds" [GExpr.var "n", GExpr.var "lg", GExpr.var "qb", GExpr.var
            "st", GExpr.var "qz", GExpr.var "qx"] (MapExpr.gen (GExpr.var "#i"))) (Circ.seq
            (Circ.call "qclaCRounds" [GExpr.var "n", GExpr.var "lg", GExpr.var "qb", GExpr.var
            "st", GExpr.var "qz", GExpr.var "qx"] (MapExpr.gen (GExpr.var "#i"))) (Circ.call
            "qclaPRoundsInv" [GExpr.var "n", GExpr.var "lg", GExpr.var "qb", GExpr.var "st",
            GExpr.var "qx"] (MapExpr.gen (GExpr.var "#i"))))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaCarryInv_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaCarryInv" = some d
      ∧ d.params = ["n", "lg", "qb", "st", "qz", "qx"]
      ∧ d.body =
          Circ.seq (Circ.call "qclaPRounds" [GExpr.var "n", GExpr.var "lg", GExpr.var "qb",
            GExpr.var "st", GExpr.var "qx"] (MapExpr.gen (GExpr.var "#i"))) (Circ.seq
            (Circ.call "qclaCRoundsInv" [GExpr.var "n", GExpr.var "lg", GExpr.var "qb",
            GExpr.var "st", GExpr.var "qz", GExpr.var "qx"] (MapExpr.gen (GExpr.var "#i")))
            (Circ.seq (Circ.call "qclaGRoundsInv" [GExpr.var "n", GExpr.var "lg", GExpr.var
            "qb", GExpr.var "st", GExpr.var "qz", GExpr.var "qx"] (MapExpr.gen (GExpr.var
            "#i"))) (Circ.call "qclaPRoundsInv" [GExpr.var "n", GExpr.var "lg", GExpr.var
            "qb", GExpr.var "st", GExpr.var "qx"] (MapExpr.gen (GExpr.var "#i"))))) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §15b THE ROUND SUMS, AT THE ℕ LEVEL -/

/-- `m` Toffolis, at the FROZEN leaf price `xCtrlCost 2 = { t := 7, toff := 1 }`. -/
def toffCost (m : Nat) : Cost := { t := 7 * m, toff := m }

def pLevelToff (n s : Nat) : Nat := n / 2 ^ s - 1
def gLevelToff (n s : Nat) : Nat := n / 2 ^ s
def cLevelToff (n s : Nat) : Nat := (n / 2 ^ s + 1) / 2 - 1

def pRoundsToffN (n lg : Nat) : Nat := ∑ k ∈ Finset.range (lg - 1), pLevelToff n (1 + k)
def gRoundsToffN (n lg : Nat) : Nat := ∑ k ∈ Finset.range lg, gLevelToff n (1 + k)
def cRoundsToffN (n lg : Nat) : Nat := ∑ k ∈ Finset.range lg, cLevelToff n k

def carryToffN (n lg : Nat) : Nat :=
  2 * pRoundsToffN n lg + gRoundsToffN n lg + cRoundsToffN n lg

def carryCost (n lg : Nat) : Cost := toffCost (carryToffN n lg)

theorem pRounds_add (n lg : Nat) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    pRoundsToffN n lg + binWeight n + lg = n := by
  rw [show pRoundsToffN n lg = ∑ k ∈ Finset.range (lg - 1), (n / 2 ^ (k + 1) - 1) from
    Finset.sum_congr rfl (fun k _ => by rw [pLevelToff, Nat.add_comm])]
  exact draperPSum n lg hlo hhi

theorem gRounds_add (n lg : Nat) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    gRoundsToffN n lg + binWeight n = n := by
  rw [show gRoundsToffN n lg = ∑ k ∈ Finset.range lg, n / 2 ^ (k + 1) from
    Finset.sum_congr rfl (fun k _ => by rw [gLevelToff, Nat.add_comm])]
  exact draperGSum n lg hlo hhi

theorem cRounds_add (n lg : Nat) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    cRoundsToffN n lg + lg + 1 = n :=
  draperCSum n lg hlo hhi

/-- ★ THE DESCENDING INVERSES SKIP TRIP `0` AND ARE THE SAME SUM RE-INDEXED. -/
theorem sum_skip_zero (h : Nat → Nat) : ∀ m,
    (∑ k ∈ Finset.range m, (if k = 0 then 0 else h k)) = ∑ k ∈ Finset.range (m - 1), h (1 + k) := by
  intro m
  cases m with
  | zero => simp
  | succ p =>
      rw [Finset.sum_range_succ', Nat.add_sub_cancel]
      have h0 : (if (0 : Nat) = 0 then (0 : Nat) else h 0) = 0 := if_pos rfl
      rw [h0, Nat.add_zero]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [if_neg (Nat.succ_ne_zero k), Nat.add_comm]

/-! ### §15c THE THREE LEVEL PRICING LEMMAS -/

/-- ⚠ A `CCX` prices the same AT EVERY FUEL, ZERO INCLUDED — `Circ.costN?` walks CONSTRUCTORS and
    at zero fuel `elabAt` is the IDENTITY (`Elab.lean:106`), not a failure.  That is what lets the
    three level lemmas read their `ite` arms through `Ledger.elab_ite_any` without pinning a fuel
    to the arms. -/
theorem ccx_cost_any {aenv : ArrEnv} (lenv eenv : VarEnv) (F : Nat) (a b c : GExpr) :
    (elabAt cxGadgets aenv F eenv (Circ.CCX a b c)).costN? 0 lenv aenv
      = some { t := 7, toff := 1 } := by
  cases F with
  | zero => rfl
  | succ p => rw [FormalRV.QParam.elab_CCX]; rfl

/-- ★★★★★ **ONE P-LEVEL COSTS `n/2^s - 1` TOFFOLIS** — `log-adder.tex:363-370`.

⚠ THE TWO ARMS ARE DIFFERENT CIRCUITS ON DIFFERENT WIRES AND THE SAME COST: at `s = 1` the level
reads the propagate register `B`, above it the ancilla tree `X`.  `Ledger.elab_ite_any` reads the
branch instead of deciding it, which is what makes the lemma hold at SYMBOLIC `s`.

★ THE ARMS' WIRE EXPRESSIONS ARE OBTAINED, NOT TRANSCRIBED.  `Circ.costN?` prices by CONSTRUCTOR
and never by index (§6b), so a hypothesis pinning them would claim content this proof does not
have.  The LOOP BOUND and the PREDICATE — the two things a cost claim IS about — are written out,
and `qclaPLevel_defines` pins the whole body by `rfl`. -/
theorem qclaPLevel_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE qbE stE qxE sE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv sv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hsE : sE.eval eenv aenv = sv) :
    (elabAt cxGadgets aenv (f + 3) eenv
        (Circ.call "qclaPLevel" [nE, qbE, stE, qxE, sE] m)).costN? 0 lenv aenv
      = some (toffCost (pLevelToff nv sv)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaPLevel_defines
  obtain ⟨a1, a2, a3, b1, b2, b3, hsub⟩ :
      ∃ a1 a2 a3 b1 b2 b3 : GExpr, d.body.substE (d.params.zip
        ([nE, qbE, stE, qxE, sE].map (fun e => GExpr.lit (e.eval eenv aenv))))
        = Circ.forRange "r" (.lit 1)
            (GExpr.div (.lit (nE.eval eenv aenv))
              (GExpr.pow (.lit 2) (.lit (sE.eval eenv aenv))))
            (Circ.ite (GPred.isZero (GExpr.sub (.lit (sE.eval eenv aenv)) (.lit 1)))
              (Circ.CCX a1 a2 a3) (Circ.CCX b1 b2 b3)) :=
    ⟨_, _, _, _, _, _, by rw [hparams, hbody]; rfl⟩
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_const
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 1) hfind
    [nE, qbE, stE, qxE, sE] hm rfl hsub { t := 7, toff := 1 } (pLevelToff nv sv)
    (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hnE, hsE, pLevelToff])
    (fun k => FormalRV.QParamSpec.Core.Ledger.elab_ite_any
      (Q := fun c => c.costN? 0 lenv aenv = some ({ t := 7, toff := 1 } : Cost))
      cxGadgets aenv f _ _ _ _ (ccx_cost_any lenv _ f a1 a2 a3)
      (ccx_cost_any lenv _ f b1 b2 b3))) ?_
  simp only [Option.some_inj, toffCost, Cost.mk.injEq]
  and_intros <;> omega

/-- ★★★★★ **ONE G-LEVEL COSTS `n/2^s` TOFFOLIS** — `log-adder.tex:372-379`.  ⚠ The loop starts at
    `r = 0`, not `r = 1`: the generate tree has no missing bottom cell, and THAT is the whole
    difference between `n − w(n)` and `n − w(n) − ⌊log n⌋`. -/
theorem qclaGLevel_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE qbE stE qzE qxE sE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv sv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hsE : sE.eval eenv aenv = sv) :
    (elabAt cxGadgets aenv (f + 3) eenv
        (Circ.call "qclaGLevel" [nE, qbE, stE, qzE, qxE, sE] m)).costN? 0 lenv aenv
      = some (toffCost (gLevelToff nv sv)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaGLevel_defines
  obtain ⟨a1, a2, a3, b1, b2, b3, hsub⟩ :
      ∃ a1 a2 a3 b1 b2 b3 : GExpr, d.body.substE (d.params.zip
        ([nE, qbE, stE, qzE, qxE, sE].map (fun e => GExpr.lit (e.eval eenv aenv))))
        = Circ.forRange "r" (.lit 0)
            (GExpr.div (.lit (nE.eval eenv aenv))
              (GExpr.pow (.lit 2) (.lit (sE.eval eenv aenv))))
            (Circ.ite (GPred.isZero (GExpr.sub (.lit (sE.eval eenv aenv)) (.lit 1)))
              (Circ.CCX a1 a2 a3) (Circ.CCX b1 b2 b3)) :=
    ⟨_, _, _, _, _, _, by rw [hparams, hbody]; rfl⟩
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_const
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 1) hfind
    [nE, qbE, stE, qzE, qxE, sE] hm rfl hsub { t := 7, toff := 1 } (gLevelToff nv sv)
    (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hnE, hsE, gLevelToff])
    (fun k => FormalRV.QParamSpec.Core.Ledger.elab_ite_any
      (Q := fun c => c.costN? 0 lenv aenv = some ({ t := 7, toff := 1 } : Cost))
      cxGadgets aenv f _ _ _ _ (ccx_cost_any lenv _ f a1 a2 a3)
      (ccx_cost_any lenv _ f b1 b2 b3))) ?_
  simp only [Option.some_inj, toffCost, Cost.mk.injEq]
  and_intros <;> omega

/-- ★★★★★ **ONE C-LEVEL COSTS `(n/2^s + 1)/2 - 1` TOFFOLIS** — `log-adder.tex:381-389`.
    ⚠ The bound is a CEILING written with `//`, because the grammar has no ceiling operator. -/
theorem qclaCLevel_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE qbE stE qzE qxE sE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv sv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hsE : sE.eval eenv aenv = sv) :
    (elabAt cxGadgets aenv (f + 3) eenv
        (Circ.call "qclaCLevel" [nE, qbE, stE, qzE, qxE, sE] m)).costN? 0 lenv aenv
      = some (toffCost (cLevelToff nv sv)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaCLevel_defines
  obtain ⟨a1, a2, a3, b1, b2, b3, hsub⟩ :
      ∃ a1 a2 a3 b1 b2 b3 : GExpr, d.body.substE (d.params.zip
        ([nE, qbE, stE, qzE, qxE, sE].map (fun e => GExpr.lit (e.eval eenv aenv))))
        = Circ.forRange "r" (.lit 1)
            (GExpr.div (GExpr.add (GExpr.div (.lit (nE.eval eenv aenv))
                (GExpr.pow (.lit 2) (.lit (sE.eval eenv aenv)))) (.lit 1)) (.lit 2))
            (Circ.ite (GPred.isZero (.lit (sE.eval eenv aenv)))
              (Circ.CCX a1 a2 a3) (Circ.CCX b1 b2 b3)) :=
    ⟨_, _, _, _, _, _, by rw [hparams, hbody]; rfl⟩
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_const
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 1) hfind
    [nE, qbE, stE, qzE, qxE, sE] hm rfl hsub { t := 7, toff := 1 } (cLevelToff nv sv)
    (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hnE, hsE, cLevelToff])
    (fun k => FormalRV.QParamSpec.Core.Ledger.elab_ite_any
      (Q := fun c => c.costN? 0 lenv aenv = some ({ t := 7, toff := 1 } : Cost))
      cxGadgets aenv f _ _ _ _ (ccx_cost_any lenv _ f a1 a2 a3)
      (ccx_cost_any lenv _ f b1 b2 b3))) ?_
  simp only [Option.some_inj, toffCost, Cost.mk.injEq]
  and_intros <;> omega

/-! ### §15d THE SIX ROUND-FAMILY PRICING LEMMAS -/

/-- ★ A loop whose every cell is `toffCost (x k)` prices as `toffCost (Σ x k)`.  The five
    componentwise sums `cost_unrollAsc_sum` / `cost_unrollDown_sum` answer with are collapsed HERE,
    once, instead of in each of the six lemmas below. -/
theorem toffCost_sum (x : Nat → Nat) (N : Nat) :
    ({ t     := ∑ k ∈ Finset.range N, (toffCost (x k)).t
     , toff  := ∑ k ∈ Finset.range N, (toffCost (x k)).toff
     , cliff := ∑ k ∈ Finset.range N, (toffCost (x k)).cliff
     , rot   := ∑ k ∈ Finset.range N, (toffCost (x k)).rot
     , meas  := ∑ k ∈ Finset.range N, (toffCost (x k)).meas } : Cost)
      = toffCost (∑ k ∈ Finset.range N, x k) := by
  simp [toffCost, Finset.mul_sum]

/-- The `Inv` round families' cell: FREE on trip `0` (the `ite` takes `skip`), a level elsewhere. -/
def toffCellOrSkip (x : Nat → Nat) (k : Nat) : Cost := if k = 0 then {} else toffCost (x k)

/-- ★ …and its sum, which is the SAME number as the forward family's, because the trip the `ite`
    throws away is the one the forward family's `1 ≤ s` never runs. -/
theorem toffCellOrSkip_sum (x : Nat → Nat) (N : Nat) :
    ({ t     := ∑ k ∈ Finset.range N, (toffCellOrSkip x k).t
     , toff  := ∑ k ∈ Finset.range N, (toffCellOrSkip x k).toff
     , cliff := ∑ k ∈ Finset.range N, (toffCellOrSkip x k).cliff
     , rot   := ∑ k ∈ Finset.range N, (toffCellOrSkip x k).rot
     , meas  := ∑ k ∈ Finset.range N, (toffCellOrSkip x k).meas } : Cost)
      = toffCost (∑ k ∈ Finset.range (N - 1), x (1 + k)) := by
  simp only [toffCellOrSkip, toffCost, Cost.mk.injEq, apply_ite Cost.t, apply_ite Cost.toff,
    apply_ite Cost.cliff, apply_ite Cost.rot, apply_ite Cost.meas]
  refine ⟨?_, ?_, by simp, by simp, by simp⟩
  · rw [show (∑ k ∈ Finset.range N, (if k = 0 then 0 else 7 * x k))
          = ∑ k ∈ Finset.range (N - 1), 7 * x (1 + k) from sum_skip_zero (fun k => 7 * x k) N,
        Finset.mul_sum]
  · exact sum_skip_zero x N

/-- ★★★★★★ **THE P-ROUNDS COST `n − w(n) − ⌊log n⌋` TOFFOLIS** — and this is the FIRST THREE-DEEP
    NEST in this file: `call → forRange (over `s`) → call → forRange (over `r`, TRIP COUNT VARYING
    WITH THE OUTER INDEX) → ite → CCX`.  `Grover.cost_call_forRange_sum` is applied at a cell that
    is itself a CALL whose own loop rule has already been discharged; that nesting is exactly what
    §10 said was owed, and no new induction is introduced to do it. -/
theorem qclaPRounds_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE lgE qbE stE qxE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv lgv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hlgE : lgE.eval eenv aenv = lgv) :
    (elabAt cxGadgets aenv (f + 5) eenv
        (Circ.call "qclaPRounds" [nE, lgE, qbE, stE, qxE] m)).costN? 0 lenv aenv
      = some (toffCost (pRoundsToffN nv lgv)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaPRounds_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, lgE, qbE, stE, qxE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "s" (.lit 1) (.lit (lgE.eval eenv aenv))
          (Circ.call "qclaPLevel"
            [.lit (nE.eval eenv aenv), .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv),
             .lit (qxE.eval eenv aenv), .var "s"] (MapExpr.gen (.var "#i"))) := by
    rw [hparams, hbody]; rfl
  have hcell : ∀ k : Nat,
      (elabAt cxGadgets aenv (f + 3) (("s", (GExpr.lit 1).eval eenv aenv + k) :: eenv)
        (Circ.call "qclaPLevel"
          [.lit (nE.eval eenv aenv), .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv),
           .lit (qxE.eval eenv aenv), .var "s"] (MapExpr.gen (.var "#i")))).costN? 0 lenv aenv
        = some (toffCost (pLevelToff nv (1 + k))) := fun k =>
    qclaPLevel_elab_cost (aenv := aenv) _ lenv f _ _ _ _ (.var "s")
      (MapExpr.gen (.var "#i")) rfl nv (1 + k) hnE (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand])
  have hloop := FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_sum
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 3) hfind
    [nE, lgE, qbE, stE, qxE] hm rfl hsub (fun k => toffCost (pLevelToff nv (1 + k))) hcell
  rw [show ((GExpr.lit (lgE.eval eenv aenv)).eval eenv aenv - (GExpr.lit 1).eval eenv aenv)
        = lgv - 1 from by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hlgE]] at hloop
  show (elabAt cxGadgets aenv (f + 3 + 2) eenv
    (Circ.call "qclaPRounds" [nE, lgE, qbE, stE, qxE] m)).costN? 0 lenv aenv = _
  rw [hloop, toffCost_sum]
  rfl

/-- ★★★★★★ **THE G-ROUNDS COST `n − w(n)` TOFFOLIS.**  ⚠ The loop is `1 ≤ s < lg + 1` — ONE MORE
    round than the P-rounds, and its levels start at `r = 0` rather than `r = 1`.  Those two
    differences together are the whole `⌊log n⌋`. -/
theorem qclaGRounds_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE lgE qbE stE qzE qxE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv lgv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hlgE : lgE.eval eenv aenv = lgv) :
    (elabAt cxGadgets aenv (f + 5) eenv
        (Circ.call "qclaGRounds" [nE, lgE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv
      = some (toffCost (gRoundsToffN nv lgv)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaGRounds_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, lgE, qbE, stE, qzE, qxE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "s" (.lit 1) (GExpr.add (.lit (lgE.eval eenv aenv)) (.lit 1))
          (Circ.call "qclaGLevel"
            [.lit (nE.eval eenv aenv), .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv),
             .lit (qzE.eval eenv aenv), .lit (qxE.eval eenv aenv), .var "s"]
            (MapExpr.gen (.var "#i"))) := by
    rw [hparams, hbody]; rfl
  have hcell : ∀ k : Nat,
      (elabAt cxGadgets aenv (f + 3) (("s", (GExpr.lit 1).eval eenv aenv + k) :: eenv)
        (Circ.call "qclaGLevel"
          [.lit (nE.eval eenv aenv), .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv),
           .lit (qzE.eval eenv aenv), .lit (qxE.eval eenv aenv), .var "s"]
          (MapExpr.gen (.var "#i")))).costN? 0 lenv aenv
        = some (toffCost (gLevelToff nv (1 + k))) := fun k =>
    qclaGLevel_elab_cost (aenv := aenv) _ lenv f _ _ _ _ _ (.var "s")
      (MapExpr.gen (.var "#i")) rfl nv (1 + k) hnE (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand])
  have hloop := FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_sum
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 3) hfind
    [nE, lgE, qbE, stE, qzE, qxE] hm rfl hsub (fun k => toffCost (gLevelToff nv (1 + k))) hcell
  rw [show ((GExpr.add (GExpr.lit (lgE.eval eenv aenv)) (GExpr.lit 1)).eval eenv aenv
              - (GExpr.lit 1).eval eenv aenv) = lgv from by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hlgE]] at hloop
  show (elabAt cxGadgets aenv (f + 3 + 2) eenv
    (Circ.call "qclaGRounds" [nE, lgE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv = _
  rw [hloop, toffCost_sum]
  rfl

/-- ★★★★★ **THE C-ROUNDS-INVERSE COST** — the ASCENDING spelling of the C family, `0 ≤ s < lg`. -/
theorem qclaCRoundsInv_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE lgE qbE stE qzE qxE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv lgv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hlgE : lgE.eval eenv aenv = lgv) :
    (elabAt cxGadgets aenv (f + 5) eenv
        (Circ.call "qclaCRoundsInv" [nE, lgE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv
      = some (toffCost (cRoundsToffN nv lgv)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaCRoundsInv_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, lgE, qbE, stE, qzE, qxE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "s" (.lit 0) (.lit (lgE.eval eenv aenv))
          (Circ.call "qclaCLevel"
            [.lit (nE.eval eenv aenv), .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv),
             .lit (qzE.eval eenv aenv), .lit (qxE.eval eenv aenv), .var "s"]
            (MapExpr.gen (.var "#i"))) := by
    rw [hparams, hbody]; rfl
  have hcell : ∀ k : Nat,
      (elabAt cxGadgets aenv (f + 3) (("s", (GExpr.lit 0).eval eenv aenv + k) :: eenv)
        (Circ.call "qclaCLevel"
          [.lit (nE.eval eenv aenv), .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv),
           .lit (qzE.eval eenv aenv), .lit (qxE.eval eenv aenv), .var "s"]
          (MapExpr.gen (.var "#i")))).costN? 0 lenv aenv
        = some (toffCost (cLevelToff nv k)) := fun k =>
    qclaCLevel_elab_cost (aenv := aenv) _ lenv f _ _ _ _ _ (.var "s")
      (MapExpr.gen (.var "#i")) rfl nv k hnE (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand])
  have hloop := FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_sum
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 3) hfind
    [nE, lgE, qbE, stE, qzE, qxE] hm rfl hsub (fun k => toffCost (cLevelToff nv k)) hcell
  rw [show ((GExpr.lit (lgE.eval eenv aenv)).eval eenv aenv - (GExpr.lit 0).eval eenv aenv)
        = lgv from by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hlgE]] at hloop
  show (elabAt cxGadgets aenv (f + 3 + 2) eenv
    (Circ.call "qclaCRoundsInv" [nE, lgE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv = _
  rw [hloop, toffCost_sum]
  rfl

/-- ★★★★★ **THE C-ROUNDS, DESCENDING** — `for lg > s ≥ 0`.  ⚠ `Grover.cost_call_forRange_sum` does
    NOT apply: `forRangeDown` has no lower bound and its fold moves the SEED (`Elab.lean:404`), so
    the descent is written out and closed by `Grover.cost_unrollDown_sum`, as §14d does. -/
theorem qclaCRounds_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE lgE qbE stE qzE qxE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv lgv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hlgE : lgE.eval eenv aenv = lgv) :
    (elabAt cxGadgets aenv (f + 5) eenv
        (Circ.call "qclaCRounds" [nE, lgE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv
      = some (toffCost (cRoundsToffN nv lgv)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaCRounds_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, lgE, qbE, stE, qzE, qxE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRangeDown "s" (.lit (lgE.eval eenv aenv))
          (Circ.call "qclaCLevel"
            [.lit (nE.eval eenv aenv), .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv),
             .lit (qzE.eval eenv aenv), .lit (qxE.eval eenv aenv), .var "s"]
            (MapExpr.gen (.var "#i"))) := by
    rw [hparams, hbody]; rfl
  have hcell : ∀ k : Nat,
      (elabAt cxGadgets aenv (f + 3) (("s", k) :: eenv)
        (Circ.call "qclaCLevel"
          [.lit (nE.eval eenv aenv), .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv),
           .lit (qzE.eval eenv aenv), .lit (qxE.eval eenv aenv), .var "s"]
          (MapExpr.gen (.var "#i")))).costN? 0 lenv aenv
        = some (toffCost (cLevelToff nv k)) := fun k =>
    qclaCLevel_elab_cost (aenv := aenv) _ lenv f _ _ _ _ _ (.var "s")
      (MapExpr.gen (.var "#i")) rfl nv k hnE (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand])
  show (elabAt cxGadgets aenv (f + 4 + 1) eenv
    (Circ.call "qclaCRounds" [nE, lgE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 4) eenv hfind
        [nE, lgE, qbE, stE, qzE, qxE] hm, hsub,
      show f + 4 = f + 3 + 1 from rfl, FormalRV.QParam.elab_forRangeDown,
      show (GExpr.lit (lgE.eval eenv aenv)).eval eenv aenv = lgv from by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hlgE],
      FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollDown_sum lenv aenv 0
        (fun k => toffCost (cLevelToff nv k)) hcell lgv,
      toffCost_sum]
  rfl

/-- ★★★★★ **THE P-ROUNDS INVERSE** — descending AND skipping trip `0`, so the cell family is
    `if s = 0 then skip else one P-level`.  ⚠ Its total is the SAME `n − w(n) − ⌊log n⌋`. -/
theorem qclaPRoundsInv_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE lgE qbE stE qxE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv lgv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hlgE : lgE.eval eenv aenv = lgv) :
    (elabAt cxGadgets aenv (f + 6) eenv
        (Circ.call "qclaPRoundsInv" [nE, lgE, qbE, stE, qxE] m)).costN? 0 lenv aenv
      = some (toffCost (pRoundsToffN nv lgv)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaPRoundsInv_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, lgE, qbE, stE, qxE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRangeDown "s" (.lit (lgE.eval eenv aenv))
          (Circ.ite (GPred.nonzero (.var "s"))
            (Circ.call "qclaPLevel"
              [.lit (nE.eval eenv aenv), .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv),
               .lit (qxE.eval eenv aenv), .var "s"] (MapExpr.gen (.var "#i")))
            Circ.skip) := by
    rw [hparams, hbody]; rfl
  have hcell : ∀ k : Nat,
      (elabAt cxGadgets aenv (f + 4) (("s", k) :: eenv)
        (Circ.ite (GPred.nonzero (.var "s"))
          (Circ.call "qclaPLevel"
            [.lit (nE.eval eenv aenv), .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv),
             .lit (qxE.eval eenv aenv), .var "s"] (MapExpr.gen (.var "#i")))
          Circ.skip)).costN? 0 lenv aenv
        = some (toffCellOrSkip (pLevelToff nv) k) := by
    intro k
    by_cases hk : k = 0
    · subst hk
      have hp : (GPred.nonzero (GExpr.var "s")).eval (("s", (0 : Nat)) :: eenv) aenv = false := by
        simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
      rw [show f + 4 = f + 3 + 1 from rfl,
          FormalRV.QParam.elab_ite_false cxGadgets aenv (f + 3) _ hp,
          FormalRV.QParam.elab_skip, toffCellOrSkip, if_pos rfl]
      rfl
    · have hp : (GPred.nonzero (GExpr.var "s")).eval (("s", k) :: eenv) aenv = true := by
        simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hk]
      rw [show f + 4 = f + 3 + 1 from rfl,
          FormalRV.QParam.elab_ite_true cxGadgets aenv (f + 3) _ hp,
          toffCellOrSkip, if_neg hk]
      exact qclaPLevel_elab_cost (aenv := aenv) _ lenv f _ _ _ _ (.var "s")
        (MapExpr.gen (.var "#i")) rfl nv k hnE (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand])
  show (elabAt cxGadgets aenv (f + 5 + 1) eenv
    (Circ.call "qclaPRoundsInv" [nE, lgE, qbE, stE, qxE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 5) eenv hfind
        [nE, lgE, qbE, stE, qxE] hm, hsub,
      show f + 5 = f + 4 + 1 from rfl, FormalRV.QParam.elab_forRangeDown,
      show (GExpr.lit (lgE.eval eenv aenv)).eval eenv aenv = lgv from by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hlgE],
      FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollDown_sum lenv aenv 0
        (toffCellOrSkip (pLevelToff nv)) hcell lgv,
      toffCellOrSkip_sum]
  rfl

/-- ★★★★★ **THE G-ROUNDS INVERSE** — the same shape one round taller. -/
theorem qclaGRoundsInv_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE lgE qbE stE qzE qxE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv lgv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hlgE : lgE.eval eenv aenv = lgv) :
    (elabAt cxGadgets aenv (f + 6) eenv
        (Circ.call "qclaGRoundsInv" [nE, lgE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv
      = some (toffCost (gRoundsToffN nv lgv)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaGRoundsInv_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, lgE, qbE, stE, qzE, qxE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRangeDown "s" (GExpr.add (.lit (lgE.eval eenv aenv)) (.lit 1))
          (Circ.ite (GPred.nonzero (.var "s"))
            (Circ.call "qclaGLevel"
              [.lit (nE.eval eenv aenv), .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv),
               .lit (qzE.eval eenv aenv), .lit (qxE.eval eenv aenv), .var "s"]
              (MapExpr.gen (.var "#i")))
            Circ.skip) := by
    rw [hparams, hbody]; rfl
  have hcell : ∀ k : Nat,
      (elabAt cxGadgets aenv (f + 4) (("s", k) :: eenv)
        (Circ.ite (GPred.nonzero (.var "s"))
          (Circ.call "qclaGLevel"
            [.lit (nE.eval eenv aenv), .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv),
             .lit (qzE.eval eenv aenv), .lit (qxE.eval eenv aenv), .var "s"]
            (MapExpr.gen (.var "#i")))
          Circ.skip)).costN? 0 lenv aenv
        = some (toffCellOrSkip (gLevelToff nv) k) := by
    intro k
    by_cases hk : k = 0
    · subst hk
      have hp : (GPred.nonzero (GExpr.var "s")).eval (("s", (0 : Nat)) :: eenv) aenv = false := by
        simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
      rw [show f + 4 = f + 3 + 1 from rfl,
          FormalRV.QParam.elab_ite_false cxGadgets aenv (f + 3) _ hp,
          FormalRV.QParam.elab_skip, toffCellOrSkip, if_pos rfl]
      rfl
    · have hp : (GPred.nonzero (GExpr.var "s")).eval (("s", k) :: eenv) aenv = true := by
        simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hk]
      rw [show f + 4 = f + 3 + 1 from rfl,
          FormalRV.QParam.elab_ite_true cxGadgets aenv (f + 3) _ hp,
          toffCellOrSkip, if_neg hk]
      exact qclaGLevel_elab_cost (aenv := aenv) _ lenv f _ _ _ _ _ (.var "s")
        (MapExpr.gen (.var "#i")) rfl nv k hnE (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand])
  show (elabAt cxGadgets aenv (f + 5 + 1) eenv
    (Circ.call "qclaGRoundsInv" [nE, lgE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 5) eenv hfind
        [nE, lgE, qbE, stE, qzE, qxE] hm, hsub,
      show f + 5 = f + 4 + 1 from rfl, FormalRV.QParam.elab_forRangeDown,
      show (GExpr.add (GExpr.lit (lgE.eval eenv aenv)) (GExpr.lit 1)).eval eenv aenv = lgv + 1
        from by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hlgE],
      FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollDown_sum lenv aenv 0
        (toffCellOrSkip (gLevelToff nv)) hcell (lgv + 1),
      toffCellOrSkip_sum, Nat.add_sub_cancel]
  rfl

/-! ### §15e THE CARRY TREE ITSELF -/

/-- ★★★★★★ **`qclaCarry` COSTS `2·pToff + gToff + cToff` TOFFOLIS** — Draper's four round families
    in order, `Grover.cost_seq` three times.  ⚠ THE BODY IS RIGHT-NESTED `seq`, so the four calls
    elaborate at fuels `f+8`, `f+7`, `f+6`, `f+6`; each of the four lemmas above is stated at
    polymorphic fuel, which is why one statement covers every position. -/
theorem qclaCarry_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE lgE qbE stE qzE qxE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv lgv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hlgE : lgE.eval eenv aenv = lgv) :
    (elabAt cxGadgets aenv (f + 10) eenv
        (Circ.call "qclaCarry" [nE, lgE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv
      = some (carryCost nv lgv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaCarry_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, lgE, qbE, stE, qzE, qxE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "qclaPRounds"
            [.lit (nE.eval eenv aenv), .lit (lgE.eval eenv aenv), .lit (qbE.eval eenv aenv),
             .lit (stE.eval eenv aenv), .lit (qxE.eval eenv aenv)] (MapExpr.gen (.var "#i")))
          (Circ.seq
            (Circ.call "qclaGRounds"
              [.lit (nE.eval eenv aenv), .lit (lgE.eval eenv aenv), .lit (qbE.eval eenv aenv),
               .lit (stE.eval eenv aenv), .lit (qzE.eval eenv aenv), .lit (qxE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))
            (Circ.seq
              (Circ.call "qclaCRounds"
                [.lit (nE.eval eenv aenv), .lit (lgE.eval eenv aenv), .lit (qbE.eval eenv aenv),
                 .lit (stE.eval eenv aenv), .lit (qzE.eval eenv aenv), .lit (qxE.eval eenv aenv)]
                (MapExpr.gen (.var "#i")))
              (Circ.call "qclaPRoundsInv"
                [.lit (nE.eval eenv aenv), .lit (lgE.eval eenv aenv), .lit (qbE.eval eenv aenv),
                 .lit (stE.eval eenv aenv), .lit (qxE.eval eenv aenv)]
                (MapExpr.gen (.var "#i"))))) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 9 + 1) eenv
    (Circ.call "qclaCarry" [nE, lgE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 9) eenv hfind
        [nE, lgE, qbE, stE, qzE, qxE] hm, hsub,
      show f + 9 = f + 8 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 8 = f + 7 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 7 = f + 6 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (qclaPRounds_elab_cost (aenv := aenv) eenv lenv (f + 3) _ _ _ _ _
      (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (qclaGRounds_elab_cost (aenv := aenv) eenv lenv (f + 2) _ _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE)
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
        (qclaCRounds_elab_cost (aenv := aenv) eenv lenv (f + 1) _ _ _ _ _ _
          (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE)
        (qclaPRoundsInv_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _
          (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE)))) ?_
  simp only [Option.some_inj, carryCost, toffCost, carryToffN,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

/-- ★★★★★★ **`qclaCarryInv` COSTS THE SAME VECTOR** — P, C⁻¹, G⁻¹, P⁻¹.  ⚠ It is NOT the same
    circuit and the two columns are NOT interchangeable: `cxCarryInvReq` is a different parsed
    block, proved separately, and the round families appear in a different order. -/
theorem qclaCarryInv_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE lgE qbE stE qzE qxE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv lgv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hlgE : lgE.eval eenv aenv = lgv) :
    (elabAt cxGadgets aenv (f + 10) eenv
        (Circ.call "qclaCarryInv" [nE, lgE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv
      = some (carryCost nv lgv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaCarryInv_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, lgE, qbE, stE, qzE, qxE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "qclaPRounds"
            [.lit (nE.eval eenv aenv), .lit (lgE.eval eenv aenv), .lit (qbE.eval eenv aenv),
             .lit (stE.eval eenv aenv), .lit (qxE.eval eenv aenv)] (MapExpr.gen (.var "#i")))
          (Circ.seq
            (Circ.call "qclaCRoundsInv"
              [.lit (nE.eval eenv aenv), .lit (lgE.eval eenv aenv), .lit (qbE.eval eenv aenv),
               .lit (stE.eval eenv aenv), .lit (qzE.eval eenv aenv), .lit (qxE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))
            (Circ.seq
              (Circ.call "qclaGRoundsInv"
                [.lit (nE.eval eenv aenv), .lit (lgE.eval eenv aenv), .lit (qbE.eval eenv aenv),
                 .lit (stE.eval eenv aenv), .lit (qzE.eval eenv aenv), .lit (qxE.eval eenv aenv)]
                (MapExpr.gen (.var "#i")))
              (Circ.call "qclaPRoundsInv"
                [.lit (nE.eval eenv aenv), .lit (lgE.eval eenv aenv), .lit (qbE.eval eenv aenv),
                 .lit (stE.eval eenv aenv), .lit (qxE.eval eenv aenv)]
                (MapExpr.gen (.var "#i"))))) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 9 + 1) eenv
    (Circ.call "qclaCarryInv" [nE, lgE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 9) eenv hfind
        [nE, lgE, qbE, stE, qzE, qxE] hm, hsub,
      show f + 9 = f + 8 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 8 = f + 7 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 7 = f + 6 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (qclaPRounds_elab_cost (aenv := aenv) eenv lenv (f + 3) _ _ _ _ _
      (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (qclaCRoundsInv_elab_cost (aenv := aenv) eenv lenv (f + 2) _ _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE)
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
        (qclaGRoundsInv_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _ _
          (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE)
        (qclaPRoundsInv_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _
          (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE)))) ?_
  simp only [Option.some_inj, carryCost, toffCost, carryToffN,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

/-! ### §15f THE `define` CHAIN — `wgt` / `pToff` / `gToff` / `cToff` / `carryToff`

⚠⚠ THIS IS BLOCKER (a).  The `.prog` writes Draper's counts in the CLOSED form
`pToff(n,lg) = n − wgt(n) − ilog2(n)` with `wgt(n) = popCount(n, n)`, while the CIRCUIT produces a
Σ of shifts.  `BasisRail` §8b″ supplies the two halves the tree was missing — `popCount n n` IS
`binWeight n`, and the three round sums in ADDITIVE form — and this section spends them inside
`SExpr.evalF`.  ⚠ `evalF` lands in ℂ and `toN` is noncomputable, so none of this is `#eval`able;
it is symbolic throughout. -/

theorem wgt_lookup :
    cxDefs.find? (fun p => p.1 == "wgt")
      = some ("wgt", { params := ["n"], body := SExpr.app "popCount" [.var "n", .var "n"] }) := rfl

theorem pToff_lookup :
    cxDefs.find? (fun p => p.1 == "pToff")
      = some ("pToff", ⟨["n", "lg"], [],
          SExpr.sub (SExpr.sub (.var "n") (SExpr.app "wgt" [.var "n"]))
                    (SExpr.ilog2 (.var "n"))⟩) := rfl

theorem gToff_lookup :
    cxDefs.find? (fun p => p.1 == "gToff")
      = some ("gToff", ⟨["n", "lg"], [],
          SExpr.sub (.var "n") (SExpr.app "wgt" [.var "n"])⟩) := rfl

theorem cToff_lookup :
    cxDefs.find? (fun p => p.1 == "cToff")
      = some ("cToff", ⟨["n", "lg"], [],
          SExpr.sub (SExpr.sub (.var "n") (SExpr.ilog2 (.var "n"))) (.lit 1)⟩) := rfl

theorem carryToff_lookup :
    cxDefs.find? (fun p => p.1 == "carryToff")
      = some ("carryToff", ⟨["n", "lg"], [],
          SExpr.add
            (SExpr.add (SExpr.mul (.lit 2) (SExpr.app "pToff" [.var "n", .var "lg"]))
                       (SExpr.app "gToff" [.var "n", .var "lg"]))
            (SExpr.app "cToff" [.var "n", .var "lg"])⟩) := rfl

/-- ★ `QParamEval.evalF_app_any` at a TWO-parameter `define`, with the callee context in CONS form.
    The one-parameter companion is §12a's `evalF_app1_unfold`; neither is a second unfolding rule. -/
theorem evalF_app2_unfold (nm p q : String) (bd : SExpr)
    (hlk : cxDefs.find? (fun r => r.1 == nm) = some (nm, { params := [p, q], body := bd }))
    (F : Nat) (c : Ctx) (A B : SExpr) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app nm [A, B])
      = SExpr.evalF cxDefs F
          { c with vars := (p, SExpr.evalF cxDefs F c A)
                        :: (q, SExpr.evalF cxDefs F c B) :: c.vars } bd := by
  rw [evalF_app_any cxDefs F c nm nm [A, B] _ hlk]; rfl

private theorem look_n1 (c : Ctx) (v : ℂ) :
    ({ c with vars := ("n", v) :: c.vars } : Ctx).lookupVar "n" = v := by simp [Ctx.lookupVar]

private theorem look_n2 (c : Ctx) (v w : ℂ) :
    ({ c with vars := ("n", v) :: ("lg", w) :: c.vars } : Ctx).lookupVar "n" = v := by
  simp [Ctx.lookupVar]

/-- ★★★★★★ **`wgt(n)` READS AS `binWeight n`** — the bridge, inside `evalF`.  ⚠ `popCount(n, n)`
    is the only popcount the grammar can express, and `BasisRail.wgt_eq_binWeight` is what says it
    is Draper's `w`. -/
theorem wgt_value (F : Nat) (c : Ctx) (nv : Nat) (hn : c.lookupVar "n" = ((nv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 3) c (SExpr.app "wgt" [.var "n"]) = ((binWeight nv : ℕ) : ℂ) := by
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app1_unfold "wgt" "n" _ wgt_lookup (F + 2) c (.var "n"),
      evalF_var_any, hn,
      popCount_app_value F { c with vars := ("n", ((nv : ℕ) : ℂ)) :: c.vars }
        (.var "n") (.var "n") nv nv
        (by rw [evalF_var_any, look_n1]) (by rw [evalF_var_any, look_n1]),
      wgt_eq_binWeight]

/-- ★★★★★★ **`pToff(n, lg)` READS AS THE P-ROUNDS' OWN Σ.**  ⚠ The `requires 2^lg ≤ n < 2·2^lg`
    is what makes `ilog2 n` read as `lg` (`BasisRail.log_eq_of_pow_le`) — the gadget's `lg`
    parameter is not an independent quantity. -/
theorem pToff_value (F : Nat) (c : Ctx) (nv lgv : Nat)
    (hn : c.lookupVar "n" = ((nv : ℕ) : ℂ)) (hlg : c.lookupVar "lg" = ((lgv : ℕ) : ℂ))
    (hlo : 2 ^ lgv ≤ nv) (hhi : nv < 2 * 2 ^ lgv) :
    SExpr.evalF cxDefs (F + 5) c (SExpr.app "pToff" [.var "n", .var "lg"])
      = ((pRoundsToffN nv lgv : ℕ) : ℂ) := by
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app2_unfold "pToff" "n" "lg" _ pToff_lookup (F + 4) c (.var "n") (.var "lg")]
  simp only [evalF_var_any, hn, hlg]
  rw [evalF_sub_any, evalF_sub_any, evalF_var_any, look_n2,
      show F + 4 = (F + 1) + 3 from rfl, wgt_value (F + 1) _ nv (look_n2 c _ _),
      evalF_ilog2_any, evalF_var_any, look_n2, toN_cast, log_eq_of_pow_le nv lgv hlo hhi]
  have h := pRounds_add nv lgv hlo hhi
  have hc : ((pRoundsToffN nv lgv : ℕ) : ℂ) + ((binWeight nv : ℕ) : ℂ) + ((lgv : ℕ) : ℂ)
      = ((nv : ℕ) : ℂ) := by exact_mod_cast congrArg (fun m : ℕ => ((m : ℕ) : ℂ)) h
  rw [← hc]; ring

/-- ★★★★★ **`gToff(n, lg)` READS AS THE G-ROUNDS' OWN Σ.** -/
theorem gToff_value (F : Nat) (c : Ctx) (nv lgv : Nat)
    (hn : c.lookupVar "n" = ((nv : ℕ) : ℂ)) (hlg : c.lookupVar "lg" = ((lgv : ℕ) : ℂ))
    (hlo : 2 ^ lgv ≤ nv) (hhi : nv < 2 * 2 ^ lgv) :
    SExpr.evalF cxDefs (F + 4) c (SExpr.app "gToff" [.var "n", .var "lg"])
      = ((gRoundsToffN nv lgv : ℕ) : ℂ) := by
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app2_unfold "gToff" "n" "lg" _ gToff_lookup (F + 3) c (.var "n") (.var "lg")]
  simp only [evalF_var_any, hn, hlg]
  rw [evalF_sub_any, evalF_var_any, look_n2, wgt_value F _ nv (look_n2 c _ _)]
  have h := gRounds_add nv lgv hlo hhi
  have hc : ((gRoundsToffN nv lgv : ℕ) : ℂ) + ((binWeight nv : ℕ) : ℂ) = ((nv : ℕ) : ℂ) := by
    exact_mod_cast congrArg (fun m : ℕ => ((m : ℕ) : ℂ)) h
  rw [← hc]; ring

/-- ★★★★★ **`cToff(n, lg)` READS AS THE C-ROUNDS' OWN Σ.**  ⚠ WEIGHT-FREE — the shift half and
    the ceiling half cancel it (`BasisRail.draperCSum`), which is why this line has no `wgt`. -/
theorem cToff_value (F : Nat) (c : Ctx) (nv lgv : Nat)
    (hn : c.lookupVar "n" = ((nv : ℕ) : ℂ)) (hlg : c.lookupVar "lg" = ((lgv : ℕ) : ℂ))
    (hlo : 2 ^ lgv ≤ nv) (hhi : nv < 2 * 2 ^ lgv) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app "cToff" [.var "n", .var "lg"])
      = ((cRoundsToffN nv lgv : ℕ) : ℂ) := by
  rw [evalF_app2_unfold "cToff" "n" "lg" _ cToff_lookup F c (.var "n") (.var "lg")]
  simp only [evalF_var_any, hn, hlg]
  rw [evalF_sub_any, evalF_sub_any, evalF_var_any, look_n2, evalF_ilog2_any, evalF_var_any,
      look_n2, toN_cast, log_eq_of_pow_le nv lgv hlo hhi, evalF_lit_any]
  have h := cRounds_add nv lgv hlo hhi
  have hc : ((cRoundsToffN nv lgv : ℕ) : ℂ) + ((lgv : ℕ) : ℂ) + ((1 : ℕ) : ℂ)
      = ((nv : ℕ) : ℂ) := by exact_mod_cast congrArg (fun m : ℕ => ((m : ℕ) : ℂ)) h
  rw [← hc]; push_cast; ring

/-- ★★★★★★ **`carryToff(n, lg)` READS AS THE CIRCUIT'S OWN TOFFOLI COUNT.**  This is the equation
    the whole column turns on: `2·P + G + C`, each side computed independently — the left from the
    paper's closed forms through `evalF`, the right from four `Circ` loops through `costN?`. -/
theorem carryToff_value (F : Nat) (c : Ctx) (nv lgv : Nat)
    (hn : c.lookupVar "n" = ((nv : ℕ) : ℂ)) (hlg : c.lookupVar "lg" = ((lgv : ℕ) : ℂ))
    (hlo : 2 ^ lgv ≤ nv) (hhi : nv < 2 * 2 ^ lgv) :
    SExpr.evalF cxDefs (F + 6) c (SExpr.app "carryToff" [.var "n", .var "lg"])
      = ((carryToffN nv lgv : ℕ) : ℂ) := by
  rw [show F + 6 = (F + 5) + 1 from rfl,
      evalF_app2_unfold "carryToff" "n" "lg" _ carryToff_lookup (F + 5) c (.var "n") (.var "lg")]
  simp only [evalF_var_any, hn, hlg]
  rw [evalF_add_any, evalF_add_any, evalF_mul_any, evalF_lit_any,
      pToff_value F _ nv lgv (look_n2 c _ _) (by simp [Ctx.lookupVar]) hlo hhi,
      show F + 5 = (F + 1) + 4 from rfl,
      gToff_value (F + 1) _ nv lgv (look_n2 c _ _) (by simp [Ctx.lookupVar]) hlo hhi,
      show F + 1 + 4 = (F + 4) + 1 from rfl,
      cToff_value (F + 4) _ nv lgv (look_n2 c _ _) (by simp [Ctx.lookupVar]) hlo hhi,
      carryToffN]
  push_cast; ring

/-! ### §15g THE CONTEXT AND THE SPEC HALVES -/

/-- ⚠ Bound to `n` AND `lg`, the two names the carry line mentions. -/
noncomputable def cxCtxNL (dim n lg : Nat) : Ctx :=
  ctxOf cxTopReq dim [("n", n), ("lg", lg)]

theorem cxCtxNL_vars (dim n lg : Nat) :
    (cxCtxNL dim n lg).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("n", ((n : ℕ) : ℂ)), ("lg", ((lg : ℕ) : ℂ)) ] := rfl

theorem look_nNL (dim n lg : Nat) : (cxCtxNL dim n lg).lookupVar "n" = ((n : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxNL_vars]

theorem look_lgNL (dim n lg : Nat) : (cxCtxNL dim n lg).lookupVar "lg" = ((lg : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxNL_vars]

/-- The `resource` line's `carryToff(n, lg)`, at the block's own fuel `64 = 58 + 6`. -/
theorem carryToff_at_ctx (dim n lg : Nat) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    SExpr.evalF cxDefs 64 (cxCtxNL dim n lg) (SExpr.app "carryToff" [.var "n", .var "lg"])
      = ((carryToffN n lg : ℕ) : ℂ) := by
  rw [show (64 : Nat) = 58 + 6 from rfl]
  exact carryToff_value 58 (cxCtxNL dim n lg) n lg (look_nNL dim n lg) (look_lgNL dim n lg) hlo hhi

theorem qclaCarry_resource_is_the_parse :
    cxCarryReq.resource =
      [ (ResKey.toffoli, .app "carryToff" [.var "n", .var "lg"])
      , (ResKey.t, .mul (.lit 7) (.app "carryToff" [.var "n", .var "lg"]))
      , (ResKey.clifford, .lit 0), (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .app "carryToff" [.var "n", .var "lg"]) ] := rfl

theorem qclaCarryInv_resource_is_the_parse :
    cxCarryInvReq.resource =
      [ (ResKey.toffoli, .app "carryToff" [.var "n", .var "lg"])
      , (ResKey.t, .mul (.lit 7) (.app "carryToff" [.var "n", .var "lg"]))
      , (ResKey.clifford, .lit 0), (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .app "carryToff" [.var "n", .var "lg"]) ] := rfl

theorem qclaCarry_R_count_parsed (dim n lg : Nat) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    specCostOK cxCarryReq cxDefs 64 (cxCtxNL dim n lg) (carryCost n lg) := by
  intro key val hmem
  rw [qclaCarry_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := carryToffN n lg) (carryToff_at_ctx dim n lg hlo hhi)
  · refine toI_of_natCast_eq (m := 7 * carryToffN n lg) ?_
    rw [evalF_mul_any, evalF_lit_any, carryToff_at_ctx dim n lg hlo hhi]
    push_cast; ring
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial   -- ops : not constrained by `specCostOK`

theorem qclaCarryInv_R_count_parsed (dim n lg : Nat) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    specCostOK cxCarryInvReq cxDefs 64 (cxCtxNL dim n lg) (carryCost n lg) := by
  intro key val hmem
  rw [qclaCarryInv_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := carryToffN n lg) (carryToff_at_ctx dim n lg hlo hhi)
  · refine toI_of_natCast_eq (m := 7 * carryToffN n lg) ?_
    rw [evalF_mul_any, evalF_lit_any, carryToff_at_ctx dim n lg hlo hhi]
    push_cast; ring
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial

/-! ### §15h THE COLUMNS, WELDED -/

theorem qclaCarry_R_count_parsed_holds (dim n lg : Nat) (env : VarEnv) (off : Nat)
    (nE lgE qbE stE qzE qxE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) (hlgE : lgE.eval env [] = lg)
    (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 10) env
        (Circ.call "qclaCarry" [nE, lgE, qbE, stE, qzE, qxE] m))
      cxCarryReq cxDefs 64 (cxCtxNL dim n lg) :=
  Meaning.SpecCost.intro
    (qclaCarry_elab_cost env env off nE lgE qbE stE qzE qxE m hm n lg hnE hlgE)
    (qclaCarry_R_count_parsed dim n lg hlo hhi)

theorem qclaCarryInv_R_count_parsed_holds (dim n lg : Nat) (env : VarEnv) (off : Nat)
    (nE lgE qbE stE qzE qxE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) (hlgE : lgE.eval env [] = lg)
    (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 10) env
        (Circ.call "qclaCarryInv" [nE, lgE, qbE, stE, qzE, qxE] m))
      cxCarryInvReq cxDefs 64 (cxCtxNL dim n lg) :=
  Meaning.SpecCost.intro
    (qclaCarryInv_elab_cost env env off nE lgE qbE stE qzE qxE m hm n lg hnE hlgE)
    (qclaCarryInv_R_count_parsed dim n lg hlo hhi)

/-! ### §15i ⚠ ANTI-VACUITY AND THE CONTROLS

`qclaCarry`'s `requires` is `0 < n ∧ 0 < st ∧ 2^lg ≤ n ∧ n < 2·2^lg ∧ (disjointness) ∧
qb + st*n ≤ dim ∧ qz + n + 1 ≤ dim ∧ qx + n ≤ dim`.  At `n = 5`, `lg = 2`, `st = 1`, `qb = 0`,
`qz = 8`, `qx = 20`, `dim = 64`: `0 < 5` ✓, `0 < 1` ✓, `4 ≤ 5 < 8` ✓, the three bands
`{0..4}`, `{9..13}`, `{20..24}` are pairwise disjoint ✓, `5 ≤ 64`, `14 ≤ 64`, `25 ≤ 64` ✓.
★ `n = 5` is NOT a power of two, so `w(5) = 2` and `⌊log 5⌋ = 2` are different numbers and the
column is not reachable by a degenerate reading: `P = 5 − 2 − 2 = 1`, `G = 5 − 2 = 3`,
`C = 5 − 2 − 1 = 2`, total `2·1 + 3 + 2 = 7`. -/

theorem qclaCarry_column_is_satisfiable :
    SpecCost [("n", 5), ("lg", 2)] []
      (elabAt cxGadgets [] (0 + 10) [("n", 5), ("lg", 2)]
        (Circ.call "qclaCarry" [.var "n", .var "lg", .lit 0, .lit 1, .lit 8, .lit 20]
          MapExpr.idM))
      cxCarryReq cxDefs 64 (cxCtxNL 64 5 2) :=
  qclaCarry_R_count_parsed_holds 64 5 2 [("n", 5), ("lg", 2)] 0
    (.var "n") (.var "lg") (.lit 0) (.lit 1) (.lit 8) (.lit 20) MapExpr.idM rfl rfl rfl
    (by norm_num) (by norm_num)

theorem qclaCarryInv_column_is_satisfiable :
    SpecCost [("n", 5), ("lg", 2)] []
      (elabAt cxGadgets [] (0 + 10) [("n", 5), ("lg", 2)]
        (Circ.call "qclaCarryInv" [.var "n", .var "lg", .lit 0, .lit 1, .lit 8, .lit 20]
          MapExpr.idM))
      cxCarryInvReq cxDefs 64 (cxCtxNL 64 5 2) :=
  qclaCarryInv_R_count_parsed_holds 64 5 2 [("n", 5), ("lg", 2)] 0
    (.var "n") (.var "lg") (.lit 0) (.lit 1) (.lit 8) (.lit 20) MapExpr.idM rfl rfl rfl
    (by norm_num) (by norm_num)

/-- ⚠ …and the three round families really are three DIFFERENT numbers at that width, so the
    composite is not `4·P` in disguise. -/
theorem carry_sums_at_five_two :
    pRoundsToffN 5 2 = 1 ∧ gRoundsToffN 5 2 = 3 ∧ cRoundsToffN 5 2 = 2 ∧ carryToffN 5 2 = 7 :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem qclaCarry_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt cxGadgets [] 0 env
        (Circ.call "qclaCarry" [.var "n", .var "lg", .lit 0, .lit 1, .lit 8, .lit 20]
          MapExpr.idM)) = none := rfl

/-- ⚠⚠ THE FUEL CONTROL.  At SEVEN peels the four round calls are inlined but their LEVEL calls are
    not, so `Circ.costN?` meets an un-priced `.call` and refuses outright — `none`, not a wrong
    number.  ★ That is the healthy failure mode; §13's and §14's traps are the other one. -/
theorem qclaCarry_at_seven_peels_refuses :
    Circ.cost? [] []
      (elabAt cxGadgets [] 7 []
        (Circ.call "qclaCarry" [.lit 5, .lit 2, .lit 0, .lit 1, .lit 8, .lit 20] MapExpr.idM))
      = none := rfl

theorem qclaCarry_at_ten_peels_reads_seven_toffolis :
    Circ.cost? [] []
      (elabAt cxGadgets [] 10 []
        (Circ.call "qclaCarry" [.lit 5, .lit 2, .lit 0, .lit 1, .lit 8, .lit 20] MapExpr.idM))
      = some { t := 49, toff := 7 } := rfl



/-! ## §16 ★★★★★ **DRAPER'S OUT-OF-PLACE ADDER — FOUR MORE COLUMNS ON TOP OF THE CARRY TREE**

`qclaCompute`, `qclaComputeInv`, `qclaOutOfPlace`, `qclaOutOfPlaceStd`.  ★ EVERY ONE IS A `⨾` OF
CALLS whose pieces are already priced — §6's `qclaInitG` / `qclaInitP`, §7's `qclaSumOut`, §15's
`qclaCarry` / `qclaCarryInv` — so the circuit half is `Grover.cost_seq` and nothing else.  What is
new is the SPEC half: two more `define`s (`oopToff`, `oopCliffD`) whose closed forms have to be
shown equal to what the circuit counts.

★★ **`oopToff` IS THE FIRST LINE WHERE THE PAPER'S ALGEBRA AND THE CIRCUIT'S ALGEBRA ARE
DIFFERENT EXPRESSIONS OF THE SAME NUMBER.**  Draper writes `5n − 3w(n) − 3⌊log n⌋ − 1`
(`oop-qcla-sec`, `log-adder.tex:521-523`); the circuit computes `n` init-G Toffolis plus
`2·P + G + C`.  `oopToff_value` closes the gap with §15b's three ADDITIVE round identities and one
`omega` — no ML monus anywhere, which is the whole reason those identities are stated additively.

⚠⚠ **THE CLIFFORD COLUMNS NEED `1 ≤ n`, AND SAYING SO IS NOT BOOKKEEPING.**  The parsed lines are
`n − 1` and `3n − 1`, read through `evalF` into ℂ where subtraction is total; the circuit's counts
are `(n−1) + n + 1 + (n−1)` under ℕ monus.  The two agree only above zero, and the hypothesis is
carried explicitly rather than hidden — `qclaOutOfPlace`'s own `requires 1 < n` supplies it.

✅ AND THE `3n` / `3n − 1` DIVERGENCE A PREVIOUS LANE FLAGGED IS GONE, because THE CIRCUIT MOVED:
both `qclaInitP` calls now run `1 ≤ i < n` (`qclaInitP(n − 1, qa + st, …)`) and Draper's own
*"Set Z[0] ⊕= A[0]"* (`log-adder.tex:509`) is the single `CX(qa, qz)` in the body.  The line was
never relaxed; `oopCliffD` still reads `3n − 1` and the column now MEETS it. -/

/-! ### §16a THE `*_defines` PINS -/

theorem qclaCompute_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaCompute" = some d
      ∧ d.params = ["n", "lg", "qa", "qb", "st", "qz", "qx"]
      ∧ d.body =
          Circ.seq
            (Circ.call "qclaInitG" [GExpr.var "n", GExpr.var "qa", GExpr.var "qb", GExpr.var "st",
              GExpr.var "qz"] (MapExpr.gen (GExpr.var "#i")))
            (Circ.seq
              (Circ.call "qclaInitP" [GExpr.sub (GExpr.var "n") (GExpr.lit 1),
                GExpr.add (GExpr.var "qa") (GExpr.var "st"),
                GExpr.add (GExpr.var "qb") (GExpr.var "st"), GExpr.var "st"]
                (MapExpr.gen (GExpr.var "#i")))
              (Circ.call "qclaCarry" [GExpr.var "n", GExpr.var "lg", GExpr.var "qb",
                GExpr.var "st", GExpr.var "qz", GExpr.var "qx"]
                (MapExpr.gen (GExpr.var "#i")))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaComputeInv_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaComputeInv" = some d
      ∧ d.params = ["n", "lg", "qa", "qb", "st", "qz", "qx"]
      ∧ d.body =
          Circ.seq
            (Circ.call "qclaCarryInv" [GExpr.var "n", GExpr.var "lg", GExpr.var "qb",
              GExpr.var "st", GExpr.var "qz", GExpr.var "qx"] (MapExpr.gen (GExpr.var "#i")))
            (Circ.seq
              (Circ.call "qclaInitP" [GExpr.sub (GExpr.var "n") (GExpr.lit 1),
                GExpr.add (GExpr.var "qa") (GExpr.var "st"),
                GExpr.add (GExpr.var "qb") (GExpr.var "st"), GExpr.var "st"]
                (MapExpr.gen (GExpr.var "#i")))
              (Circ.call "qclaInitG" [GExpr.var "n", GExpr.var "qa", GExpr.var "qb",
                GExpr.var "st", GExpr.var "qz"] (MapExpr.gen (GExpr.var "#i")))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaOutOfPlace_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaOutOfPlace" = some d
      ∧ d.params = ["n", "lg", "qa", "qb", "st", "qz", "qx"]
      ∧ d.body =
          Circ.seq
            (Circ.call "qclaCompute" [GExpr.var "n", GExpr.var "lg", GExpr.var "qa",
              GExpr.var "qb", GExpr.var "st", GExpr.var "qz", GExpr.var "qx"]
              (MapExpr.gen (GExpr.var "#i")))
            (Circ.seq
              (Circ.call "qclaSumOut" [GExpr.var "n", GExpr.var "qb", GExpr.var "st",
                GExpr.var "qz"] (MapExpr.gen (GExpr.var "#i")))
              (Circ.seq (Circ.CX (GExpr.var "qa") (GExpr.var "qz"))
                (Circ.call "qclaInitP" [GExpr.sub (GExpr.var "n") (GExpr.lit 1),
                  GExpr.add (GExpr.var "qa") (GExpr.var "st"),
                  GExpr.add (GExpr.var "qb") (GExpr.var "st"), GExpr.var "st"]
                  (MapExpr.gen (GExpr.var "#i"))))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaOutOfPlaceStd_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaOutOfPlaceStd" = some d
      ∧ d.params = ["n", "lg"]
      ∧ d.body =
          Circ.call "qclaOutOfPlace" [GExpr.var "n", GExpr.var "lg", GExpr.lit 0, GExpr.var "n",
            GExpr.lit 1, GExpr.mul (GExpr.lit 2) (GExpr.var "n"),
            GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.var "n")) (GExpr.lit 1)]
            (MapExpr.gen (GExpr.var "#i")) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §16b THE COST WITNESSES -/

/-- Draper's out-of-place steps 1–3: `n` init-G Toffolis plus the carry tree, and `n − 1`
    init-P CNOTs.  ⚠ `n − 1`, not `n`: step 2 runs `1 ≤ i < n` (`log-adder.tex:503-505`). -/
def computeCost (n lg : Nat) : Cost :=
  { t := 7 * n + 7 * carryToffN n lg, toff := n + carryToffN n lg, cliff := n - 1 }

/-- …plus step 4 (`qclaSumOut`, `n` CNOTs), step 5 (`CX(qa, qz)`, ONE) and step 6 (init-P again,
    `n − 1`): `3n − 1` Cliffords, which is Draper's `oop-qcla-sec` count exactly. -/
def oopCost (n lg : Nat) : Cost :=
  { t := 7 * n + 7 * carryToffN n lg, toff := n + carryToffN n lg, cliff := 3 * n - 1 }

/-! ### §16c THE PRICING LEMMAS -/

/-- ⚠ A `CX` prices the same at every fuel, zero included — the `CCX` remark of §15c, at the
    Clifford leaf `qclaOutOfPlace` step 5 spends. -/
theorem cx_cost_any {aenv : ArrEnv} (lenv eenv : VarEnv) (F : Nat) (a b : GExpr) :
    (elabAt cxGadgets aenv F eenv (Circ.CX a b)).costN? 0 lenv aenv = some { cliff := 1 } := by
  cases F with
  | zero => rfl
  | succ p => rw [FormalRV.QParam.elab_CX]; rfl

theorem qclaCompute_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE lgE qaE qbE stE qzE qxE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv lgv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hlgE : lgE.eval eenv aenv = lgv) :
    (elabAt cxGadgets aenv (f + 13) eenv
        (Circ.call "qclaCompute" [nE, lgE, qaE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv
      = some (computeCost nv lgv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaCompute_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, lgE, qaE, qbE, stE, qzE, qxE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "qclaInitG"
            [.lit (nE.eval eenv aenv), .lit (qaE.eval eenv aenv), .lit (qbE.eval eenv aenv),
             .lit (stE.eval eenv aenv), .lit (qzE.eval eenv aenv)] (MapExpr.gen (.var "#i")))
          (Circ.seq
            (Circ.call "qclaInitP"
              [GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 1),
               GExpr.add (.lit (qaE.eval eenv aenv)) (.lit (stE.eval eenv aenv)),
               GExpr.add (.lit (qbE.eval eenv aenv)) (.lit (stE.eval eenv aenv)),
               .lit (stE.eval eenv aenv)] (MapExpr.gen (.var "#i")))
            (Circ.call "qclaCarry"
              [.lit (nE.eval eenv aenv), .lit (lgE.eval eenv aenv), .lit (qbE.eval eenv aenv),
               .lit (stE.eval eenv aenv), .lit (qzE.eval eenv aenv), .lit (qxE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 12 + 1) eenv
    (Circ.call "qclaCompute" [nE, lgE, qaE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 12) eenv hfind
        [nE, lgE, qaE, qbE, stE, qzE, qxE] hm, hsub,
      show f + 12 = f + 11 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 11 = f + 10 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (qclaInitG_elab_cost (aenv := aenv) eenv lenv (f + 8) _ _ _ _ _
      (MapExpr.gen (.var "#i")) rfl nv hnE)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (qclaInitP_elab_cost (aenv := aenv) eenv lenv (f + 7) _ _ _ _
        (MapExpr.gen (.var "#i")) rfl (nv - 1) (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hnE]))
      (qclaCarry_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE))) ?_
  simp only [Option.some_inj, computeCost, initGCost, initPCost, carryCost, toffCost,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

theorem qclaComputeInv_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE lgE qaE qbE stE qzE qxE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv lgv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hlgE : lgE.eval eenv aenv = lgv) :
    (elabAt cxGadgets aenv (f + 13) eenv
        (Circ.call "qclaComputeInv" [nE, lgE, qaE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv
      = some (computeCost nv lgv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaComputeInv_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, lgE, qaE, qbE, stE, qzE, qxE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "qclaCarryInv"
            [.lit (nE.eval eenv aenv), .lit (lgE.eval eenv aenv), .lit (qbE.eval eenv aenv),
             .lit (stE.eval eenv aenv), .lit (qzE.eval eenv aenv), .lit (qxE.eval eenv aenv)]
            (MapExpr.gen (.var "#i")))
          (Circ.seq
            (Circ.call "qclaInitP"
              [GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 1),
               GExpr.add (.lit (qaE.eval eenv aenv)) (.lit (stE.eval eenv aenv)),
               GExpr.add (.lit (qbE.eval eenv aenv)) (.lit (stE.eval eenv aenv)),
               .lit (stE.eval eenv aenv)] (MapExpr.gen (.var "#i")))
            (Circ.call "qclaInitG"
              [.lit (nE.eval eenv aenv), .lit (qaE.eval eenv aenv), .lit (qbE.eval eenv aenv),
               .lit (stE.eval eenv aenv), .lit (qzE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 12 + 1) eenv
    (Circ.call "qclaComputeInv" [nE, lgE, qaE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 12) eenv hfind
        [nE, lgE, qaE, qbE, stE, qzE, qxE] hm, hsub,
      show f + 12 = f + 11 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 11 = f + 10 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (qclaCarryInv_elab_cost (aenv := aenv) eenv lenv (f + 1) _ _ _ _ _ _
      (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (qclaInitP_elab_cost (aenv := aenv) eenv lenv (f + 7) _ _ _ _
        (MapExpr.gen (.var "#i")) rfl (nv - 1) (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hnE]))
      (qclaInitG_elab_cost (aenv := aenv) eenv lenv (f + 7) _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl nv hnE))) ?_
  simp only [Option.some_inj, computeCost, initGCost, initPCost, carryCost, toffCost,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

theorem qclaOutOfPlace_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE lgE qaE qbE stE qzE qxE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv lgv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hlgE : lgE.eval eenv aenv = lgv) (hn : 1 ≤ nv) :
    (elabAt cxGadgets aenv (f + 15) eenv
        (Circ.call "qclaOutOfPlace" [nE, lgE, qaE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv
      = some (oopCost nv lgv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaOutOfPlace_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, lgE, qaE, qbE, stE, qzE, qxE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "qclaCompute"
            [.lit (nE.eval eenv aenv), .lit (lgE.eval eenv aenv), .lit (qaE.eval eenv aenv),
             .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv), .lit (qzE.eval eenv aenv),
             .lit (qxE.eval eenv aenv)] (MapExpr.gen (.var "#i")))
          (Circ.seq
            (Circ.call "qclaSumOut"
              [.lit (nE.eval eenv aenv), .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv),
               .lit (qzE.eval eenv aenv)] (MapExpr.gen (.var "#i")))
            (Circ.seq (Circ.CX (.lit (qaE.eval eenv aenv)) (.lit (qzE.eval eenv aenv)))
              (Circ.call "qclaInitP"
                [GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 1),
                 GExpr.add (.lit (qaE.eval eenv aenv)) (.lit (stE.eval eenv aenv)),
                 GExpr.add (.lit (qbE.eval eenv aenv)) (.lit (stE.eval eenv aenv)),
                 .lit (stE.eval eenv aenv)] (MapExpr.gen (.var "#i"))))) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 14 + 1) eenv
    (Circ.call "qclaOutOfPlace" [nE, lgE, qaE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 14) eenv hfind
        [nE, lgE, qaE, qbE, stE, qzE, qxE] hm, hsub,
      show f + 14 = f + 13 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 13 = f + 12 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 12 = f + 11 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (qclaCompute_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _ _ _
      (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (qclaSumOut_elab_cost (aenv := aenv) eenv lenv (f + 9) _ _ _ _
        (MapExpr.gen (.var "#i")) rfl nv hnE)
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
        (cx_cost_any lenv eenv (f + 11) _ _)
        (qclaInitP_elab_cost (aenv := aenv) eenv lenv (f + 8) _ _ _ _
          (MapExpr.gen (.var "#i")) rfl (nv - 1) (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hnE]))))) ?_
  simp only [Option.some_inj, oopCost, computeCost, sumOutCost, initPCost,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

theorem qclaOutOfPlaceStd_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE lgE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv lgv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hlgE : lgE.eval eenv aenv = lgv) (hn : 1 ≤ nv) :
    (elabAt cxGadgets aenv (f + 16) eenv
        (Circ.call "qclaOutOfPlaceStd" [nE, lgE] m)).costN? 0 lenv aenv
      = some (oopCost nv lgv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaOutOfPlaceStd_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, lgE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.call "qclaOutOfPlace"
          [.lit (nE.eval eenv aenv), .lit (lgE.eval eenv aenv), .lit 0,
           .lit (nE.eval eenv aenv), .lit 1,
           GExpr.mul (.lit 2) (.lit (nE.eval eenv aenv)),
           GExpr.add (GExpr.mul (.lit 3) (.lit (nE.eval eenv aenv))) (.lit 1)]
          (MapExpr.gen (.var "#i")) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 15 + 1) eenv
    (Circ.call "qclaOutOfPlaceStd" [nE, lgE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 15) eenv hfind [nE, lgE] hm, hsub]
  exact qclaOutOfPlace_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _ _ _
    (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE hn

/-! ### §16d THE `define` VALUES FOR THE OUT-OF-PLACE LINE -/

theorem oopToff_lookup :
    cxDefs.find? (fun p => p.1 == "oopToff")
      = some ("oopToff", ⟨["n", "lg"], [],
          SExpr.sub (SExpr.sub (SExpr.sub (SExpr.mul (.lit 5) (.var "n"))
                                          (SExpr.mul (.lit 3) (SExpr.app "wgt" [.var "n"])))
                               (SExpr.mul (.lit 3) (SExpr.ilog2 (.var "n"))))
                    (.lit 1)⟩) := rfl

theorem oopCliffD_lookup :
    cxDefs.find? (fun p => p.1 == "oopCliffD")
      = some ("oopCliffD", ⟨["n"], [],
          SExpr.sub (SExpr.mul (.lit 3) (.var "n")) (.lit 1)⟩) := rfl

private theorem look_n2' (c : Ctx) (v w : ℂ) :
    ({ c with vars := ("n", v) :: ("lg", w) :: c.vars } : Ctx).lookupVar "n" = v := by
  simp [Ctx.lookupVar]

/-- ★★★★★★ **`oopToff(n, lg)` READS AS `n + carryToff(n, lg)`.**  Draper's `5n − 3w(n) − 3⌊log n⌋
    − 1` (`oop-qcla-sec`, `log-adder.tex:521-523`) and the circuit's `n` init-G Toffolis plus its
    carry tree are the SAME NUMBER — and that they are is exactly §15b's three additive round
    identities plus `omega`, with no ℕ monus anywhere. -/
theorem oopToff_value (F : Nat) (c : Ctx) (nv lgv : Nat)
    (hn : c.lookupVar "n" = ((nv : ℕ) : ℂ)) (hlg : c.lookupVar "lg" = ((lgv : ℕ) : ℂ))
    (hlo : 2 ^ lgv ≤ nv) (hhi : nv < 2 * 2 ^ lgv) :
    SExpr.evalF cxDefs (F + 5) c (SExpr.app "oopToff" [.var "n", .var "lg"])
      = ((nv + carryToffN nv lgv : ℕ) : ℂ) := by
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app2_unfold "oopToff" "n" "lg" _ oopToff_lookup (F + 4) c (.var "n") (.var "lg")]
  simp only [evalF_var_any, hn, hlg]
  rw [show F + 4 = (F + 1) + 3 from rfl]
  simp only [evalF_sub_any, evalF_mul_any, evalF_lit_any, evalF_ilog2_any, evalF_var_any,
    look_n2', wgt_value (F + 1) _ nv (look_n2' c _ _), toN_cast,
    log_eq_of_pow_le nv lgv hlo hhi]
  have hp := pRounds_add nv lgv hlo hhi
  have hg := gRounds_add nv lgv hlo hhi
  have hc := cRounds_add nv lgv hlo hhi
  have key : (nv + carryToffN nv lgv) + 3 * binWeight nv + 3 * lgv + 1 = 5 * nv := by
    simp only [carryToffN]; omega
  have h2 := congrArg (fun m : ℕ => ((m : ℕ) : ℂ)) key
  push_cast at h2 ⊢
  first | linear_combination -h2 | linear_combination h2

/-- ★★★★★ **`oopCliffD(n) = 3n − 1` READS AS THE CIRCUIT'S OWN CLIFFORD COUNT.**  ⚠ Needs `1 ≤ n`:
    the ℂ-valued line is `3n − 1` outright while the circuit's is `(n−1) + n + 1 + (n−1)` under ℕ
    monus, and the two agree only above zero.  The gadget's `requires 1 < n` supplies it. -/
theorem oopCliffD_value (F : Nat) (c : Ctx) (nv : Nat) (hn : c.lookupVar "n" = ((nv : ℕ) : ℂ))
    (hpos : 1 ≤ nv) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app "oopCliffD" [.var "n"])
      = ((3 * nv - 1 : ℕ) : ℂ) := by
  have hl : ∀ v : ℂ, ({ c with vars := ("n", v) :: c.vars } : Ctx).lookupVar "n" = v := by
    intro v; simp [Ctx.lookupVar]
  rw [evalF_app1_unfold "oopCliffD" "n" _ oopCliffD_lookup F c (.var "n")]
  simp only [evalF_var_any, hn, evalF_sub_any, evalF_mul_any, evalF_lit_any, hl]
  have h2 := congrArg (fun m : ℕ => ((m : ℕ) : ℂ)) (show (3 * nv - 1) + 1 = 3 * nv by omega)
  push_cast at h2 ⊢
  first | linear_combination -h2 | linear_combination h2

/-! ### §16e THE SPEC HALVES -/

theorem qclaCompute_resource_is_the_parse :
    cxComputeReq.resource =
      [ (ResKey.toffoli, .add (.var "n") (.app "carryToff" [.var "n", .var "lg"]))
      , (ResKey.t, .mul (.lit 7) (.add (.var "n") (.app "carryToff" [.var "n", .var "lg"])))
      , (ResKey.clifford, .sub (.var "n") (.lit 1))
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .sub (.add (.add (.var "n") (.app "carryToff" [.var "n", .var "lg"]))
          (.var "n")) (.lit 1)) ] := rfl

theorem qclaComputeInv_resource_is_the_parse :
    cxComputeInvReq.resource =
      [ (ResKey.toffoli, .add (.var "n") (.app "carryToff" [.var "n", .var "lg"]))
      , (ResKey.t, .mul (.lit 7) (.add (.var "n") (.app "carryToff" [.var "n", .var "lg"])))
      , (ResKey.clifford, .sub (.var "n") (.lit 1))
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .sub (.add (.add (.var "n") (.app "carryToff" [.var "n", .var "lg"]))
          (.var "n")) (.lit 1)) ] := rfl

theorem qclaOutOfPlace_resource_is_the_parse :
    cxOutOfPlaceReq.resource =
      [ (ResKey.toffoli, .app "oopToff" [.var "n", .var "lg"])
      , (ResKey.t, .mul (.lit 7) (.app "oopToff" [.var "n", .var "lg"]))
      , (ResKey.clifford, .app "oopCliffD" [.var "n"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .add (.app "oopToff" [.var "n", .var "lg"])
          (.app "oopCliffD" [.var "n"])) ] := rfl

theorem qclaOutOfPlaceStd_resource_is_the_parse :
    cxOutOfPlaceStdReq.resource =
      [ (ResKey.toffoli, .app "oopToff" [.var "n", .var "lg"])
      , (ResKey.t, .mul (.lit 7) (.app "oopToff" [.var "n", .var "lg"]))
      , (ResKey.clifford, .app "oopCliffD" [.var "n"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .add (.app "oopToff" [.var "n", .var "lg"])
          (.app "oopCliffD" [.var "n"])) ] := rfl

/-- `n − 1` at the block's own fuel, and it is `((n − 1 : ℕ) : ℂ)` only because `1 ≤ n`. -/
theorem n_sub_one_at_ctx (dim n lg : Nat) (hpos : 1 ≤ n) :
    SExpr.evalF cxDefs 64 (cxCtxNL dim n lg) (SExpr.sub (.var "n") (.lit 1))
      = ((n - 1 : ℕ) : ℂ) := by
  rw [evalF_sub_any, evalF_var_any, evalF_lit_any, look_nNL]
  have h2 := congrArg (fun m : ℕ => ((m : ℕ) : ℂ)) (show (n - 1) + 1 = n by omega)
  push_cast at h2 ⊢
  first | linear_combination -h2 | linear_combination h2

theorem oopToff_at_ctx (dim n lg : Nat) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    SExpr.evalF cxDefs 64 (cxCtxNL dim n lg) (SExpr.app "oopToff" [.var "n", .var "lg"])
      = ((n + carryToffN n lg : ℕ) : ℂ) := by
  rw [show (64 : Nat) = 59 + 5 from rfl]
  exact oopToff_value 59 (cxCtxNL dim n lg) n lg (look_nNL dim n lg) (look_lgNL dim n lg) hlo hhi

theorem oopCliffD_at_ctx (dim n lg : Nat) (hpos : 1 ≤ n) :
    SExpr.evalF cxDefs 64 (cxCtxNL dim n lg) (SExpr.app "oopCliffD" [.var "n"])
      = ((3 * n - 1 : ℕ) : ℂ) := by
  rw [show (64 : Nat) = 63 + 1 from rfl]
  exact oopCliffD_value 63 (cxCtxNL dim n lg) n (look_nNL dim n lg) hpos

theorem qclaCompute_R_count_parsed (dim n lg : Nat) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (hpos : 1 ≤ n) :
    specCostOK cxComputeReq cxDefs 64 (cxCtxNL dim n lg) (computeCost n lg) := by
  intro key val hmem
  rw [qclaCompute_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · refine toI_of_natCast_eq (m := n + carryToffN n lg) ?_
    rw [evalF_add_any, evalF_var_any, look_nNL, carryToff_at_ctx dim n lg hlo hhi]
    push_cast; ring
  · refine toI_of_natCast_eq (m := 7 * n + 7 * carryToffN n lg) ?_
    rw [evalF_mul_any, evalF_lit_any, evalF_add_any, evalF_var_any, look_nNL,
        carryToff_at_ctx dim n lg hlo hhi]
    push_cast; ring
  · exact toI_of_natCast_eq (m := n - 1) (n_sub_one_at_ctx dim n lg hpos)
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial

theorem qclaComputeInv_R_count_parsed (dim n lg : Nat) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (hpos : 1 ≤ n) :
    specCostOK cxComputeInvReq cxDefs 64 (cxCtxNL dim n lg) (computeCost n lg) := by
  intro key val hmem
  rw [qclaComputeInv_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · refine toI_of_natCast_eq (m := n + carryToffN n lg) ?_
    rw [evalF_add_any, evalF_var_any, look_nNL, carryToff_at_ctx dim n lg hlo hhi]
    push_cast; ring
  · refine toI_of_natCast_eq (m := 7 * n + 7 * carryToffN n lg) ?_
    rw [evalF_mul_any, evalF_lit_any, evalF_add_any, evalF_var_any, look_nNL,
        carryToff_at_ctx dim n lg hlo hhi]
    push_cast; ring
  · exact toI_of_natCast_eq (m := n - 1) (n_sub_one_at_ctx dim n lg hpos)
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial

theorem qclaOutOfPlace_R_count_parsed (dim n lg : Nat) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (hpos : 1 ≤ n) :
    specCostOK cxOutOfPlaceReq cxDefs 64 (cxCtxNL dim n lg) (oopCost n lg) := by
  intro key val hmem
  rw [qclaOutOfPlace_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := n + carryToffN n lg) (oopToff_at_ctx dim n lg hlo hhi)
  · refine toI_of_natCast_eq (m := 7 * n + 7 * carryToffN n lg) ?_
    rw [evalF_mul_any, evalF_lit_any, oopToff_at_ctx dim n lg hlo hhi]
    push_cast; ring
  · exact toI_of_natCast_eq (m := 3 * n - 1) (oopCliffD_at_ctx dim n lg hpos)
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial

theorem qclaOutOfPlaceStd_R_count_parsed (dim n lg : Nat) (hlo : 2 ^ lg ≤ n)
    (hhi : n < 2 * 2 ^ lg) (hpos : 1 ≤ n) :
    specCostOK cxOutOfPlaceStdReq cxDefs 64 (cxCtxNL dim n lg) (oopCost n lg) := by
  intro key val hmem
  rw [qclaOutOfPlaceStd_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := n + carryToffN n lg) (oopToff_at_ctx dim n lg hlo hhi)
  · refine toI_of_natCast_eq (m := 7 * n + 7 * carryToffN n lg) ?_
    rw [evalF_mul_any, evalF_lit_any, oopToff_at_ctx dim n lg hlo hhi]
    push_cast; ring
  · exact toI_of_natCast_eq (m := 3 * n - 1) (oopCliffD_at_ctx dim n lg hpos)
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial

/-! ### §16f THE COLUMNS, WELDED -/

theorem qclaCompute_R_count_parsed_holds (dim n lg : Nat) (env : VarEnv) (off : Nat)
    (nE lgE qaE qbE stE qzE qxE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) (hlgE : lgE.eval env [] = lg)
    (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) (hpos : 1 ≤ n) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 13) env
        (Circ.call "qclaCompute" [nE, lgE, qaE, qbE, stE, qzE, qxE] m))
      cxComputeReq cxDefs 64 (cxCtxNL dim n lg) :=
  Meaning.SpecCost.intro
    (qclaCompute_elab_cost env env off nE lgE qaE qbE stE qzE qxE m hm n lg hnE hlgE)
    (qclaCompute_R_count_parsed dim n lg hlo hhi hpos)

theorem qclaComputeInv_R_count_parsed_holds (dim n lg : Nat) (env : VarEnv) (off : Nat)
    (nE lgE qaE qbE stE qzE qxE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) (hlgE : lgE.eval env [] = lg)
    (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) (hpos : 1 ≤ n) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 13) env
        (Circ.call "qclaComputeInv" [nE, lgE, qaE, qbE, stE, qzE, qxE] m))
      cxComputeInvReq cxDefs 64 (cxCtxNL dim n lg) :=
  Meaning.SpecCost.intro
    (qclaComputeInv_elab_cost env env off nE lgE qaE qbE stE qzE qxE m hm n lg hnE hlgE)
    (qclaComputeInv_R_count_parsed dim n lg hlo hhi hpos)

theorem qclaOutOfPlace_R_count_parsed_holds (dim n lg : Nat) (env : VarEnv) (off : Nat)
    (nE lgE qaE qbE stE qzE qxE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) (hlgE : lgE.eval env [] = lg)
    (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) (hpos : 1 ≤ n) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 15) env
        (Circ.call "qclaOutOfPlace" [nE, lgE, qaE, qbE, stE, qzE, qxE] m))
      cxOutOfPlaceReq cxDefs 64 (cxCtxNL dim n lg) :=
  Meaning.SpecCost.intro
    (qclaOutOfPlace_elab_cost env env off nE lgE qaE qbE stE qzE qxE m hm n lg hnE hlgE hpos)
    (qclaOutOfPlace_R_count_parsed dim n lg hlo hhi hpos)

theorem qclaOutOfPlaceStd_R_count_parsed_holds (dim n lg : Nat) (env : VarEnv) (off : Nat)
    (nE lgE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) (hlgE : lgE.eval env [] = lg)
    (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) (hpos : 1 ≤ n) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 16) env (Circ.call "qclaOutOfPlaceStd" [nE, lgE] m))
      cxOutOfPlaceStdReq cxDefs 64 (cxCtxNL dim n lg) :=
  Meaning.SpecCost.intro
    (qclaOutOfPlaceStd_elab_cost env env off nE lgE m hm n lg hnE hlgE hpos)
    (qclaOutOfPlaceStd_R_count_parsed dim n lg hlo hhi hpos)

/-! ### §16g ⚠ ANTI-VACUITY AND THE CONTROLS -/

theorem qclaCompute_column_is_satisfiable :
    SpecCost [("n", 5), ("lg", 2)] []
      (elabAt cxGadgets [] (0 + 13) [("n", 5), ("lg", 2)]
        (Circ.call "qclaCompute"
          [.var "n", .var "lg", .lit 30, .lit 0, .lit 1, .lit 8, .lit 20] MapExpr.idM))
      cxComputeReq cxDefs 64 (cxCtxNL 64 5 2) :=
  qclaCompute_R_count_parsed_holds 64 5 2 [("n", 5), ("lg", 2)] 0
    (.var "n") (.var "lg") (.lit 30) (.lit 0) (.lit 1) (.lit 8) (.lit 20) MapExpr.idM rfl rfl rfl
    (by norm_num) (by norm_num) (by norm_num)

theorem qclaOutOfPlace_column_is_satisfiable :
    SpecCost [("n", 5), ("lg", 2)] []
      (elabAt cxGadgets [] (0 + 15) [("n", 5), ("lg", 2)]
        (Circ.call "qclaOutOfPlace"
          [.var "n", .var "lg", .lit 30, .lit 0, .lit 1, .lit 8, .lit 20] MapExpr.idM))
      cxOutOfPlaceReq cxDefs 64 (cxCtxNL 64 5 2) :=
  qclaOutOfPlace_R_count_parsed_holds 64 5 2 [("n", 5), ("lg", 2)] 0
    (.var "n") (.var "lg") (.lit 30) (.lit 0) (.lit 1) (.lit 8) (.lit 20) MapExpr.idM rfl rfl rfl
    (by norm_num) (by norm_num) (by norm_num)

theorem qclaOutOfPlaceStd_column_is_satisfiable :
    SpecCost [("n", 5), ("lg", 2)] []
      (elabAt cxGadgets [] (0 + 16) [("n", 5), ("lg", 2)]
        (Circ.call "qclaOutOfPlaceStd" [.var "n", .var "lg"] MapExpr.idM))
      cxOutOfPlaceStdReq cxDefs 64 (cxCtxNL 64 5 2) :=
  qclaOutOfPlaceStd_R_count_parsed_holds 64 5 2 [("n", 5), ("lg", 2)] 0
    (.var "n") (.var "lg") MapExpr.idM rfl rfl rfl (by norm_num) (by norm_num) (by norm_num)

/-- ⚠ THE TWO SIDES REALLY ARE THE SAME NUMBER AT A NON-DEGENERATE WIDTH: Draper's
    `5·5 − 3·w(5) − 3·⌊log 5⌋ − 1 = 25 − 6 − 6 − 1 = 12` and the circuit's `5 + 7 = 12`. -/
theorem oop_toffoli_agrees_at_five_two :
    5 + carryToffN 5 2 = 12 ∧ 5 * 5 - 3 * binWeight 5 - 3 * 2 - 1 = 12 ∧ binWeight 5 = 2 :=
  ⟨by decide, by decide, by decide⟩

theorem qclaOutOfPlaceStd_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt cxGadgets [] 0 env (Circ.call "qclaOutOfPlaceStd" [.lit 5, .lit 2] MapExpr.idM))
      = none := rfl

theorem qclaOutOfPlaceStd_at_sixteen_peels_reads_the_vector :
    Circ.cost? [] []
      (elabAt cxGadgets [] 16 [] (Circ.call "qclaOutOfPlaceStd" [.lit 5, .lit 2] MapExpr.idM))
      = some { t := 84, toff := 12, cliff := 14 } := rfl



/-! ## §17 ★★★★★★ **DRAPER'S MOD-2ⁿ IN-PLACE ADDER — SIX MORE COLUMNS, AND A SECOND LOG**

`qclaInPlace`, `qclaInPlaceStd`, `qclaPieceAdd`, `qclaPieceAddC`, `qclaCtrlInPlace`,
`qclaCtrlInPlaceStd`.

⚠⚠ **THE ONE PIECE OF REAL MATHEMATICS HERE IS `lgM1`.**  `mod-2n-sec` runs the carry tree at
width `n − 1`, so its count is in `w(n−1)` and `⌊log(n−1)⌋` — a SECOND log.  An earlier note in the
`.prog` predicted that this forces a second log PARAMETER threaded through `qclaPieceAdd` /
`qclaRunwayAdd` / `qclaCtrlInPlace` and the `Std` placements; that prediction was wrong, and
§17a is why: `2^lg ≤ n < 2·2^lg` DETERMINES `⌊log(n−1)⌋`, and the `.prog` writes it in-line as
`lg - 1 + ((n - 2^lg) - (n - 2^lg - 1))` — an indicator built from truncated subtraction, because
`GExpr` (the CIRCUIT index language) has no `ilog2` and the `.prog` conditional is parsed at the
wrong precedence.

★ `lgM1_bounds` DISCHARGES THE SIDE CONDITION rather than assuming it: `2^lgM1 ≤ n−1 < 2·2^lgM1`,
which is what §15's carry-tree lemmas demand at width `n−1`.  ⚠ IT HAS TWO CASES AND BOTH ARE
REAL — at `n = 2^lg` the indicator is `0` and `lgM1` reads `lg − 1`, everywhere else it reads `lg`.
`lgM1_switches` measures both branches; a proof that saw only one would be a proof about half the
widths.

★★ THE OTHER FIVE COLUMNS ARE FREE ONCE `qclaInPlace` IS PRICED.  `qclaInPlaceStd`,
`qclaPieceAdd` and `qclaPieceAddC` are SINGLE CALLS to it at three different register geometries
(and the geometry cannot move the vector — `Circ.costN?` prices by constructor); `qclaCtrlInPlace`
is fan-out / mask / in-place / mask / fan-out⁻¹, four already-priced leaves and one `cost_seq`
chain.  ⚠ `qclaCtrlInPlace` IS OURS WITH NO PAPER ANCHOR: `extensions-sec` builds no controlled
adder, and `ctrlToff` / `ctrlCliffD` are labelled as our counts in the `.prog`.

⚠ `2 < n` IS CARRIED EXPLICITLY through every theorem below, and it is not decoration: at `n = 2`
steps 6 and 8 are the width-`0` call `qclaInitP(0, …)`, and the Clifford identity
`n + (n−1) + (n−1) + (n−2) + (n−2) + (n−1) = 6n − 7` is false under ℕ monus below it. -/

/-! ### §17a `lgM1` — THE SECOND LOG, DERIVED RATHER THAN THREADED -/

/-- ⌊log(n−1)⌋, written the only way the CIRCUIT index language can write it.  `GExpr` has no
    `ilog2` (it is a SPEC leaf only) and the `.prog` conditional is parsed at the wrong precedence,
    so the indicator `[n > 2^lg]` is spelled as a truncated subtraction `d − (d − 1)`. -/
def lgM1N (n lg : Nat) : Nat := lg - 1 + ((n - 2 ^ lg) - (n - 2 ^ lg - 1))

/-- ★★★★★★ **THE SIDE CONDITION `qclaInPlace` OWES ITS CARRY TREE, DISCHARGED.**
    `2^lg ≤ n < 2·2^lg` and `2 < n` force `2^lgM1 ≤ n−1 < 2·2^lgM1`, so §15's lemmas apply at
    width `n−1`.  ⚠ TWO CASES AND BOTH ARE REAL: at `n = 2^lg` the indicator is `0` and `lgM1`
    reads `lg − 1`; everywhere else it reads `lg`.  A proof that handled only one would be a
    proof about half the widths. -/
theorem lgM1_bounds (n lg : Nat) (hn : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    2 ^ lgM1N n lg ≤ n - 1 ∧ n - 1 < 2 * 2 ^ lgM1N n lg := by
  have hlg1 : 1 ≤ lg := by
    rcases Nat.eq_zero_or_pos lg with rfl | h
    · simp at hhi; omega
    · exact h
  obtain ⟨m, rfl⟩ : ∃ m, lg = m + 1 := ⟨lg - 1, by omega⟩
  have hpow : (2 : Nat) ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  have hone : 1 ≤ (2 : Nat) ^ m := Nat.one_le_two_pow
  by_cases hd : n = 2 ^ (m + 1)
  · have hL : lgM1N n (m + 1) = m := by
      simp only [lgM1N, hd, Nat.sub_self, Nat.zero_sub, Nat.add_zero, Nat.add_sub_cancel]
    rw [hL]; omega
  · have hgt : 2 ^ (m + 1) < n := by omega
    have hL : lgM1N n (m + 1) = m + 1 := by
      simp only [lgM1N, Nat.add_sub_cancel]
      omega
    rw [hL]; omega

/-! ### §17b THE `*_defines` PINS -/

theorem qclaInPlace_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaInPlace" = some d
      ∧ d.params = ["n", "lg", "qa", "qb", "st", "qz", "qx"]
      ∧ d.body =
          Circ.seq
            (Circ.call "qclaInitG" [GExpr.sub (GExpr.var "n") (GExpr.lit 1), GExpr.var "qa",
              GExpr.var "qb", GExpr.var "st", GExpr.var "qz"] (MapExpr.gen (GExpr.var "#i")))
            (Circ.seq
              (Circ.call "qclaInitP" [GExpr.var "n", GExpr.var "qa", GExpr.var "qb",
                GExpr.var "st"] (MapExpr.gen (GExpr.var "#i")))
              (Circ.seq
                (Circ.call "qclaCarry" [GExpr.sub (GExpr.var "n") (GExpr.lit 1),
                  GExpr.add (GExpr.sub (GExpr.var "lg") (GExpr.lit 1))
                    (GExpr.sub (GExpr.sub (GExpr.var "n") (GExpr.pow (GExpr.lit 2) (GExpr.var "lg")))
                      (GExpr.sub (GExpr.sub (GExpr.var "n")
                        (GExpr.pow (GExpr.lit 2) (GExpr.var "lg"))) (GExpr.lit 1))),
                  GExpr.var "qb", GExpr.var "st", GExpr.var "qz", GExpr.var "qx"]
                  (MapExpr.gen (GExpr.var "#i")))
                (Circ.seq
                  (Circ.call "qclaSumIn" [GExpr.sub (GExpr.var "n") (GExpr.lit 1),
                    GExpr.add (GExpr.var "qb") (GExpr.var "st"), GExpr.var "st",
                    GExpr.add (GExpr.var "qz") (GExpr.lit 1)] (MapExpr.gen (GExpr.var "#i")))
                  (Circ.seq
                    (Circ.call "qclaNotB" [GExpr.sub (GExpr.var "n") (GExpr.lit 1),
                      GExpr.var "qb", GExpr.var "st"] (MapExpr.gen (GExpr.var "#i")))
                    (Circ.seq
                      (Circ.call "qclaInitP" [GExpr.sub (GExpr.var "n") (GExpr.lit 2),
                        GExpr.add (GExpr.var "qa") (GExpr.var "st"),
                        GExpr.add (GExpr.var "qb") (GExpr.var "st"), GExpr.var "st"]
                        (MapExpr.gen (GExpr.var "#i")))
                      (Circ.seq
                        (Circ.call "qclaComputeInv" [GExpr.sub (GExpr.var "n") (GExpr.lit 1),
                          GExpr.add (GExpr.sub (GExpr.var "lg") (GExpr.lit 1))
                            (GExpr.sub (GExpr.sub (GExpr.var "n")
                              (GExpr.pow (GExpr.lit 2) (GExpr.var "lg")))
                              (GExpr.sub (GExpr.sub (GExpr.var "n")
                                (GExpr.pow (GExpr.lit 2) (GExpr.var "lg"))) (GExpr.lit 1))),
                          GExpr.var "qa", GExpr.var "qb", GExpr.var "st", GExpr.var "qz",
                          GExpr.var "qx"] (MapExpr.gen (GExpr.var "#i")))
                        (Circ.call "qclaNotB" [GExpr.sub (GExpr.var "n") (GExpr.lit 1),
                          GExpr.var "qb", GExpr.var "st"]
                          (MapExpr.gen (GExpr.var "#i"))))))))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaInPlaceStd_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaInPlaceStd" = some d
      ∧ d.params = ["n", "lg"]
      ∧ d.body =
          Circ.call "qclaInPlace" [GExpr.var "n", GExpr.var "lg", GExpr.lit 0, GExpr.var "n",
            GExpr.lit 1, GExpr.mul (GExpr.lit 2) (GExpr.var "n"),
            GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.var "n")) (GExpr.lit 1)]
            (MapExpr.gen (GExpr.var "#i")) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaPieceAdd_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaPieceAdd" = some d
      ∧ d.params = ["n", "lg", "qbase", "qanc"]
      ∧ d.body =
          Circ.call "qclaInPlace" [GExpr.var "n", GExpr.var "lg",
            GExpr.add (GExpr.var "qbase") (GExpr.lit 2),
            GExpr.add (GExpr.var "qbase") (GExpr.lit 1), GExpr.lit 2, GExpr.var "qanc",
            GExpr.add (GExpr.add (GExpr.var "qanc") (GExpr.var "n")) (GExpr.lit 1)]
            (MapExpr.gen (GExpr.var "#i")) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaPieceAddC_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaPieceAddC" = some d
      ∧ d.params = ["n", "lg", "accBase", "addBase", "qanc"]
      ∧ d.body =
          Circ.call "qclaInPlace" [GExpr.var "n", GExpr.var "lg", GExpr.var "addBase",
            GExpr.var "accBase", GExpr.lit 1, GExpr.var "qanc",
            GExpr.add (GExpr.add (GExpr.var "qanc") (GExpr.var "n")) (GExpr.lit 1)]
            (MapExpr.gen (GExpr.var "#i")) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaCtrlInPlace_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaCtrlInPlace" = some d
      ∧ d.params = ["n", "lg", "qc", "qa", "qb", "st", "qz", "qx", "qm", "qcat"]
      ∧ d.body =
          Circ.seq
            (Circ.call "qclaFanout" [GExpr.var "n", GExpr.var "qc", GExpr.var "qcat"]
              (MapExpr.gen (GExpr.var "#i")))
            (Circ.seq
              (Circ.call "qclaMask" [GExpr.var "n", GExpr.var "qcat", GExpr.var "qa",
                GExpr.var "st", GExpr.var "qm"] (MapExpr.gen (GExpr.var "#i")))
              (Circ.seq
                (Circ.call "qclaInPlace" [GExpr.var "n", GExpr.var "lg", GExpr.var "qm",
                  GExpr.var "qb", GExpr.var "st", GExpr.var "qz", GExpr.var "qx"]
                  (MapExpr.gen (GExpr.var "#i")))
                (Circ.seq
                  (Circ.call "qclaMask" [GExpr.var "n", GExpr.var "qcat", GExpr.var "qa",
                    GExpr.var "st", GExpr.var "qm"] (MapExpr.gen (GExpr.var "#i")))
                  (Circ.call "qclaFanoutInv" [GExpr.var "n", GExpr.var "qc", GExpr.var "qcat"]
                    (MapExpr.gen (GExpr.var "#i")))))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaCtrlInPlaceStd_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaCtrlInPlaceStd" = some d
      ∧ d.params = ["n", "lg"]
      ∧ d.body =
          Circ.call "qclaCtrlInPlace" [GExpr.var "n", GExpr.var "lg", GExpr.lit 0, GExpr.lit 1,
            GExpr.add (GExpr.var "n") (GExpr.lit 1), GExpr.lit 1,
            GExpr.add (GExpr.mul (GExpr.lit 2) (GExpr.var "n")) (GExpr.lit 1),
            GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.var "n")) (GExpr.lit 2),
            GExpr.add (GExpr.mul (GExpr.lit 4) (GExpr.var "n")) (GExpr.lit 2),
            GExpr.add (GExpr.mul (GExpr.lit 5) (GExpr.var "n")) (GExpr.lit 2)]
            (MapExpr.gen (GExpr.var "#i")) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §17c THE COST WITNESSES -/

/-- `mod-2n-sec`'s ten steps: `2(n−1)` init-G Toffolis and TWO `(n−1)`-bit carry trees. -/
def ipToffN (n lg : Nat) : Nat := 2 * (n - 1) + 2 * carryToffN (n - 1) (lgM1N n lg)

def ipCost (n lg : Nat) : Cost :=
  { t := 7 * ipToffN n lg, toff := ipToffN n lg, cliff := 6 * n - 7 }

def ctrlCost (n lg : Nat) : Cost :=
  { t := 14 * n + 7 * ipToffN n lg, toff := 2 * n + ipToffN n lg, cliff := 8 * n - 7 }

/-! ### §17d THE PRICING LEMMAS

⚠ `maxHeartbeats` IS RAISED FOR THIS ONE PROOF AND ONLY THIS ONE.  `qclaInPlace`'s body is EIGHT
calls deep in a right-nested `⨾`, so the `elab_seq` chain alone is seven peels and the final
`Cost` equation carries eight summands; the default budget is not enough to check the `⨾`-tree by
`whnf`.  Nothing about the proof changes — no `native_decide`, no `decide`, no extra axiom. -/

set_option maxHeartbeats 1000000 in
theorem qclaInPlace_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE lgE qaE qbE stE qzE qxE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv lgv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hlgE : lgE.eval eenv aenv = lgv) (hn : 2 < nv) :
    (elabAt cxGadgets aenv (f + 21) eenv
        (Circ.call "qclaInPlace" [nE, lgE, qaE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv
      = some (ipCost nv lgv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaInPlace_defines
  set NL : GExpr :=
    GExpr.add (GExpr.sub (.lit (lgE.eval eenv aenv)) (.lit 1))
      (GExpr.sub (GExpr.sub (.lit (nE.eval eenv aenv))
          (GExpr.pow (.lit 2) (.lit (lgE.eval eenv aenv))))
        (GExpr.sub (GExpr.sub (.lit (nE.eval eenv aenv))
          (GExpr.pow (.lit 2) (.lit (lgE.eval eenv aenv)))) (.lit 1))) with hNL
  have hNLv : NL.eval eenv aenv = lgM1N nv lgv := by
    rw [hNL]; simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hnE, hlgE, lgM1N]
  have hsub : d.body.substE (d.params.zip
      ([nE, lgE, qaE, qbE, stE, qzE, qxE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "qclaInitG"
            [GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 1), .lit (qaE.eval eenv aenv),
             .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv), .lit (qzE.eval eenv aenv)]
            (MapExpr.gen (.var "#i")))
          (Circ.seq
            (Circ.call "qclaInitP"
              [.lit (nE.eval eenv aenv), .lit (qaE.eval eenv aenv), .lit (qbE.eval eenv aenv),
               .lit (stE.eval eenv aenv)] (MapExpr.gen (.var "#i")))
            (Circ.seq
              (Circ.call "qclaCarry"
                [GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 1), NL,
                 .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv),
                 .lit (qzE.eval eenv aenv), .lit (qxE.eval eenv aenv)]
                (MapExpr.gen (.var "#i")))
              (Circ.seq
                (Circ.call "qclaSumIn"
                  [GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 1),
                   GExpr.add (.lit (qbE.eval eenv aenv)) (.lit (stE.eval eenv aenv)),
                   .lit (stE.eval eenv aenv),
                   GExpr.add (.lit (qzE.eval eenv aenv)) (.lit 1)] (MapExpr.gen (.var "#i")))
                (Circ.seq
                  (Circ.call "qclaNotB"
                    [GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 1), .lit (qbE.eval eenv aenv),
                     .lit (stE.eval eenv aenv)] (MapExpr.gen (.var "#i")))
                  (Circ.seq
                    (Circ.call "qclaInitP"
                      [GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2),
                       GExpr.add (.lit (qaE.eval eenv aenv)) (.lit (stE.eval eenv aenv)),
                       GExpr.add (.lit (qbE.eval eenv aenv)) (.lit (stE.eval eenv aenv)),
                       .lit (stE.eval eenv aenv)] (MapExpr.gen (.var "#i")))
                    (Circ.seq
                      (Circ.call "qclaComputeInv"
                        [GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 1), NL,
                         .lit (qaE.eval eenv aenv), .lit (qbE.eval eenv aenv),
                         .lit (stE.eval eenv aenv), .lit (qzE.eval eenv aenv),
                         .lit (qxE.eval eenv aenv)] (MapExpr.gen (.var "#i")))
                      (Circ.call "qclaNotB"
                        [GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 1),
                         .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv)]
                        (MapExpr.gen (.var "#i"))))))))) := by
    rw [hparams, hbody, hNL]; rfl
  show (elabAt cxGadgets aenv (f + 20 + 1) eenv
    (Circ.call "qclaInPlace" [nE, lgE, qaE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 20) eenv hfind
        [nE, lgE, qaE, qbE, stE, qzE, qxE] hm, hsub,
      show f + 20 = f + 19 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 19 = f + 18 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 18 = f + 17 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 17 = f + 16 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 16 = f + 15 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 15 = f + 14 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 14 = f + 13 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (qclaInitG_elab_cost (aenv := aenv) eenv lenv (f + 16) _ _ _ _ _
      (MapExpr.gen (.var "#i")) rfl (nv - 1) (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hnE]))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (qclaInitP_elab_cost (aenv := aenv) eenv lenv (f + 15) _ _ _ _
        (MapExpr.gen (.var "#i")) rfl nv hnE)
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
        (qclaCarry_elab_cost (aenv := aenv) eenv lenv (f + 7) _ _ _ _ _ _
          (MapExpr.gen (.var "#i")) rfl (nv - 1) (lgM1N nv lgv)
          (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hnE]) hNLv)
        (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
          (qclaSumIn_elab_cost (aenv := aenv) eenv lenv (f + 13) _ _ _ _
            (MapExpr.gen (.var "#i")) rfl (nv - 1) (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hnE]))
          (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
            (qclaNotB_elab_cost (aenv := aenv) eenv lenv (f + 12) _ _ _
              (MapExpr.gen (.var "#i")) rfl (nv - 1) (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hnE]))
            (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
              (qclaInitP_elab_cost (aenv := aenv) eenv lenv (f + 11) _ _ _ _
                (MapExpr.gen (.var "#i")) rfl (nv - 2) (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hnE]))
              (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
                (qclaComputeInv_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _ _ _
                  (MapExpr.gen (.var "#i")) rfl (nv - 1) (lgM1N nv lgv)
                  (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hnE]) hNLv)
                (qclaNotB_elab_cost (aenv := aenv) eenv lenv (f + 10) _ _ _
                  (MapExpr.gen (.var "#i")) rfl (nv - 1)
                  (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hnE]))))))))) ?_
  simp only [Option.some_inj, ipCost, ipToffN, initGCost, initPCost, carryCost, computeCost,
    sumInCost, notBCost, toffCost, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

theorem qclaInPlaceStd_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE lgE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv lgv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hlgE : lgE.eval eenv aenv = lgv) (hn : 2 < nv) :
    (elabAt cxGadgets aenv (f + 22) eenv
        (Circ.call "qclaInPlaceStd" [nE, lgE] m)).costN? 0 lenv aenv = some (ipCost nv lgv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaInPlaceStd_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, lgE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.call "qclaInPlace"
          [.lit (nE.eval eenv aenv), .lit (lgE.eval eenv aenv), .lit 0,
           .lit (nE.eval eenv aenv), .lit 1,
           GExpr.mul (.lit 2) (.lit (nE.eval eenv aenv)),
           GExpr.add (GExpr.mul (.lit 3) (.lit (nE.eval eenv aenv))) (.lit 1)]
          (MapExpr.gen (.var "#i")) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 21 + 1) eenv
    (Circ.call "qclaInPlaceStd" [nE, lgE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 21) eenv hfind [nE, lgE] hm, hsub]
  exact qclaInPlace_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _ _ _
    (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE hn

theorem qclaPieceAdd_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE lgE qbaseE qancE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv lgv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hlgE : lgE.eval eenv aenv = lgv) (hn : 2 < nv) :
    (elabAt cxGadgets aenv (f + 22) eenv
        (Circ.call "qclaPieceAdd" [nE, lgE, qbaseE, qancE] m)).costN? 0 lenv aenv
      = some (ipCost nv lgv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaPieceAdd_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, lgE, qbaseE, qancE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.call "qclaInPlace"
          [.lit (nE.eval eenv aenv), .lit (lgE.eval eenv aenv),
           GExpr.add (.lit (qbaseE.eval eenv aenv)) (.lit 2),
           GExpr.add (.lit (qbaseE.eval eenv aenv)) (.lit 1), .lit 2,
           .lit (qancE.eval eenv aenv),
           GExpr.add (GExpr.add (.lit (qancE.eval eenv aenv)) (.lit (nE.eval eenv aenv)))
             (.lit 1)] (MapExpr.gen (.var "#i")) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 21 + 1) eenv
    (Circ.call "qclaPieceAdd" [nE, lgE, qbaseE, qancE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 21) eenv hfind
        [nE, lgE, qbaseE, qancE] hm, hsub]
  exact qclaInPlace_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _ _ _
    (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE hn

theorem qclaPieceAddC_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE lgE accE addE qancE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv lgv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hlgE : lgE.eval eenv aenv = lgv) (hn : 2 < nv) :
    (elabAt cxGadgets aenv (f + 22) eenv
        (Circ.call "qclaPieceAddC" [nE, lgE, accE, addE, qancE] m)).costN? 0 lenv aenv
      = some (ipCost nv lgv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaPieceAddC_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, lgE, accE, addE, qancE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.call "qclaInPlace"
          [.lit (nE.eval eenv aenv), .lit (lgE.eval eenv aenv), .lit (addE.eval eenv aenv),
           .lit (accE.eval eenv aenv), .lit 1, .lit (qancE.eval eenv aenv),
           GExpr.add (GExpr.add (.lit (qancE.eval eenv aenv)) (.lit (nE.eval eenv aenv)))
             (.lit 1)] (MapExpr.gen (.var "#i")) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 21 + 1) eenv
    (Circ.call "qclaPieceAddC" [nE, lgE, accE, addE, qancE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 21) eenv hfind
        [nE, lgE, accE, addE, qancE] hm, hsub]
  exact qclaInPlace_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _ _ _
    (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE hn

theorem qclaCtrlInPlace_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE lgE qcE qaE qbE stE qzE qxE qmE qcatE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (nv lgv : Nat) (hnE : nE.eval eenv aenv = nv) (hlgE : lgE.eval eenv aenv = lgv)
    (hn : 2 < nv) :
    (elabAt cxGadgets aenv (f + 25) eenv
        (Circ.call "qclaCtrlInPlace" [nE, lgE, qcE, qaE, qbE, stE, qzE, qxE, qmE, qcatE] m)).costN?
          0 lenv aenv
      = some (ctrlCost nv lgv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaCtrlInPlace_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, lgE, qcE, qaE, qbE, stE, qzE, qxE, qmE, qcatE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "qclaFanout"
            [.lit (nE.eval eenv aenv), .lit (qcE.eval eenv aenv), .lit (qcatE.eval eenv aenv)]
            (MapExpr.gen (.var "#i")))
          (Circ.seq
            (Circ.call "qclaMask"
              [.lit (nE.eval eenv aenv), .lit (qcatE.eval eenv aenv), .lit (qaE.eval eenv aenv),
               .lit (stE.eval eenv aenv), .lit (qmE.eval eenv aenv)] (MapExpr.gen (.var "#i")))
            (Circ.seq
              (Circ.call "qclaInPlace"
                [.lit (nE.eval eenv aenv), .lit (lgE.eval eenv aenv), .lit (qmE.eval eenv aenv),
                 .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv),
                 .lit (qzE.eval eenv aenv), .lit (qxE.eval eenv aenv)]
                (MapExpr.gen (.var "#i")))
              (Circ.seq
                (Circ.call "qclaMask"
                  [.lit (nE.eval eenv aenv), .lit (qcatE.eval eenv aenv),
                   .lit (qaE.eval eenv aenv), .lit (stE.eval eenv aenv),
                   .lit (qmE.eval eenv aenv)] (MapExpr.gen (.var "#i")))
                (Circ.call "qclaFanoutInv"
                  [.lit (nE.eval eenv aenv), .lit (qcE.eval eenv aenv),
                   .lit (qcatE.eval eenv aenv)] (MapExpr.gen (.var "#i")))))) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 24 + 1) eenv
    (Circ.call "qclaCtrlInPlace" [nE, lgE, qcE, qaE, qbE, stE, qzE, qxE, qmE, qcatE] m)).costN?
      0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 24) eenv hfind
        [nE, lgE, qcE, qaE, qbE, stE, qzE, qxE, qmE, qcatE] hm, hsub,
      show f + 24 = f + 23 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 23 = f + 22 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 22 = f + 21 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 21 = f + 20 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (qclaFanout_elab_cost (aenv := aenv) eenv lenv (f + 19) _ _ _
      (MapExpr.gen (.var "#i")) rfl nv hnE (by omega))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (qclaMask_elab_cost (aenv := aenv) eenv lenv (f + 19) _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl nv hnE)
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
        (qclaInPlace_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _ _ _
          (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE hn)
        (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
          (qclaMask_elab_cost (aenv := aenv) eenv lenv (f + 17) _ _ _ _ _
            (MapExpr.gen (.var "#i")) rfl nv hnE)
          (qclaFanoutInv_elab_cost (aenv := aenv) eenv lenv (f + 15) _ _ _
            (MapExpr.gen (.var "#i")) rfl nv hnE (by omega)))))) ?_
  simp only [Option.some_inj, ctrlCost, ipCost, fanoutCost, fanoutInvCost, maskCost,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

theorem qclaCtrlInPlaceStd_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE lgE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv lgv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hlgE : lgE.eval eenv aenv = lgv) (hn : 2 < nv) :
    (elabAt cxGadgets aenv (f + 26) eenv
        (Circ.call "qclaCtrlInPlaceStd" [nE, lgE] m)).costN? 0 lenv aenv
      = some (ctrlCost nv lgv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaCtrlInPlaceStd_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, lgE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.call "qclaCtrlInPlace"
          [.lit (nE.eval eenv aenv), .lit (lgE.eval eenv aenv), .lit 0, .lit 1,
           GExpr.add (.lit (nE.eval eenv aenv)) (.lit 1), .lit 1,
           GExpr.add (GExpr.mul (.lit 2) (.lit (nE.eval eenv aenv))) (.lit 1),
           GExpr.add (GExpr.mul (.lit 3) (.lit (nE.eval eenv aenv))) (.lit 2),
           GExpr.add (GExpr.mul (.lit 4) (.lit (nE.eval eenv aenv))) (.lit 2),
           GExpr.add (GExpr.mul (.lit 5) (.lit (nE.eval eenv aenv))) (.lit 2)]
          (MapExpr.gen (.var "#i")) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 25 + 1) eenv
    (Circ.call "qclaCtrlInPlaceStd" [nE, lgE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 25) eenv hfind [nE, lgE] hm, hsub]
  exact qclaCtrlInPlace_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _ _ _ _ _ _
    (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE hn

/-! ### §17e THE `define` VALUES -/

-- ⚠ NOT `private`: `mulInPlaceConst`'s Σ (§19, now `Resource/MulSigma.lean`) spends this lemma,
--   and a `private` cannot cross a module boundary.  The split of 2026-08-26 is what made that
--   visible; nothing else about it changed.
theorem look_n1p (c : Ctx) (v : ℂ) :
    ({ c with vars := ("n", v) :: c.vars } : Ctx).lookupVar "n" = v := by simp [Ctx.lookupVar]

private theorem look_n2p (c : Ctx) (v w : ℂ) :
    ({ c with vars := ("n", v) :: ("lg", w) :: c.vars } : Ctx).lookupVar "n" = v := by
  simp [Ctx.lookupVar]

private theorem look_lg2p (c : Ctx) (v w : ℂ) :
    ({ c with vars := ("n", v) :: ("lg", w) :: c.vars } : Ctx).lookupVar "lg" = w := by
  simp [Ctx.lookupVar]


theorem ipToff_lookup :
    cxDefs.find? (fun p => p.1 == "ipToff")
      = some ("ipToff", ⟨["n", "lg"], [],
          SExpr.sub (SExpr.sub (SExpr.sub (SExpr.mul (.lit 10) (.var "n"))
              (SExpr.mul (.lit 6) (SExpr.app "wgt" [SExpr.sub (.var "n") (.lit 1)])))
            (SExpr.mul (.lit 6) (SExpr.ilog2 (SExpr.sub (.var "n") (.lit 1)))))
            (.lit 12)⟩) := rfl

theorem ipCliffD_lookup :
    cxDefs.find? (fun p => p.1 == "ipCliffD")
      = some ("ipCliffD", ⟨["n"], [],
          SExpr.add (SExpr.sub (SExpr.mul (.lit 4) (.var "n")) (.lit 5))
                    (SExpr.sub (SExpr.mul (.lit 2) (.var "n")) (.lit 2))⟩) := rfl

theorem ctrlToff_lookup :
    cxDefs.find? (fun p => p.1 == "ctrlToff")
      = some ("ctrlToff", ⟨["n", "lg"], [],
          SExpr.add (SExpr.mul (.lit 2) (.var "n"))
                    (SExpr.app "ipToff" [.var "n", .var "lg"])⟩) := rfl

theorem ctrlCliffD_lookup :
    cxDefs.find? (fun p => p.1 == "ctrlCliffD")
      = some ("ctrlCliffD", ⟨["n"], [],
          SExpr.add (SExpr.mul (.lit 2) (.var "n"))
                    (SExpr.app "ipCliffD" [.var "n"])⟩) := rfl

/-- ★ `wgt` AT AN ARBITRARY ARGUMENT — `wgt_value` is the `N := .var "n"` instance, and
    `qclaInPlace`'s line needs `wgt(n − 1)`. -/
theorem wgt_value_at (F : Nat) (c : Ctx) (N : SExpr) (mv : Nat)
    (hN : SExpr.evalF cxDefs (F + 2) c N = ((mv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 3) c (SExpr.app "wgt" [N]) = ((binWeight mv : ℕ) : ℂ) := by
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app1_unfold "wgt" "n" _ wgt_lookup (F + 2) c N, hN,
      popCount_app_value F { c with vars := ("n", ((mv : ℕ) : ℂ)) :: c.vars }
        (.var "n") (.var "n") mv mv
        (by rw [evalF_var_any]; simp [Ctx.lookupVar])
        (by rw [evalF_var_any]; simp [Ctx.lookupVar]),
      wgt_eq_binWeight]

/-- ★★★★★★ **`ipToff(n, lg)` READS AS THE CIRCUIT'S OWN TOFFOLI COUNT.**
    `mod-2n-sec`, `log-adder.tex:654`: `10n − 6w(n−1) − 6⌊log(n−1)⌋ − 12`; the circuit runs
    `2(n−1)` init-G Toffolis and TWO `(n−1)`-bit carry trees.  ⚠ `⌊log(n−1)⌋` is `lgM1N n lg`
    only because `lgM1_bounds` says so — that side condition is discharged, not assumed. -/
theorem ipToff_value_at (F : Nat) (c : Ctx) (A B : SExpr) (nv lgv : Nat)
    (hA : SExpr.evalF cxDefs (F + 4) c A = ((nv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 4) c B = ((lgv : ℕ) : ℂ))
    (hgt : 2 < nv) (hlo : 2 ^ lgv ≤ nv) (hhi : nv < 2 * 2 ^ lgv) :
    SExpr.evalF cxDefs (F + 5) c (SExpr.app "ipToff" [A, B])
      = ((ipToffN nv lgv : ℕ) : ℂ) := by
  obtain ⟨hb1, hb2⟩ := lgM1_bounds nv lgv hgt hlo hhi
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app2_unfold "ipToff" "n" "lg" _ ipToff_lookup (F + 4) c A B]
  simp only [hA, hB]
  have hsub1 : ∀ G : Nat, SExpr.evalF cxDefs G
      ({ c with vars := ("n", ((nv : ℕ) : ℂ)) :: ("lg", ((lgv : ℕ) : ℂ)) :: c.vars } : Ctx)
      (SExpr.sub (.var "n") (.lit 1)) = (((nv - 1 : ℕ)) : ℂ) := by
    intro G
    rw [evalF_sub_any, evalF_var_any, evalF_lit_any, look_n2p]
    have h2 := congrArg (fun m : ℕ => ((m : ℕ) : ℂ)) (show (nv - 1) + 1 = nv by omega)
    push_cast at h2 ⊢
    first | linear_combination -h2 | linear_combination h2
  rw [show F + 4 = (F + 1) + 3 from rfl]
  simp only [evalF_sub_any, evalF_mul_any, evalF_lit_any, evalF_ilog2_any, evalF_var_any,
    hsub1, wgt_value_at (F + 1) _ _ (nv - 1) (hsub1 (F + 1 + 2)), toN_cast,
    log_eq_of_pow_le (nv - 1) (lgM1N nv lgv) hb1 hb2, look_n2p]
  have hp := pRounds_add (nv - 1) (lgM1N nv lgv) hb1 hb2
  have hg := gRounds_add (nv - 1) (lgM1N nv lgv) hb1 hb2
  have hc := cRounds_add (nv - 1) (lgM1N nv lgv) hb1 hb2
  have key : ipToffN nv lgv + 6 * binWeight (nv - 1) + 6 * lgM1N nv lgv + 12 = 10 * nv := by
    simp only [ipToffN, carryToffN]; omega
  have h2 := congrArg (fun m : ℕ => ((m : ℕ) : ℂ)) key
  push_cast at h2 ⊢
  first | linear_combination -h2 | linear_combination h2

/-- The `.var "n"` / `.var "lg"` instance — the shape §17f's own line writes.  ⚠ `qclaRunwayAdd`'s
    line calls the SAME `define` at `plen`, which is why the general form above exists. -/
theorem ipToff_value (F : Nat) (c : Ctx) (nv lgv : Nat)
    (hn : c.lookupVar "n" = ((nv : ℕ) : ℂ)) (hlg : c.lookupVar "lg" = ((lgv : ℕ) : ℂ))
    (hgt : 2 < nv) (hlo : 2 ^ lgv ≤ nv) (hhi : nv < 2 * 2 ^ lgv) :
    SExpr.evalF cxDefs (F + 5) c (SExpr.app "ipToff" [.var "n", .var "lg"])
      = ((ipToffN nv lgv : ℕ) : ℂ) :=
  ipToff_value_at F c (.var "n") (.var "lg") nv lgv
    (by rw [evalF_var_any]; exact hn) (by rw [evalF_var_any]; exact hlg) hgt hlo hhi

theorem ipCliffD_value_at (F : Nat) (c : Ctx) (A : SExpr) (nv : Nat)
    (hA : SExpr.evalF cxDefs F c A = ((nv : ℕ) : ℂ)) (hgt : 2 < nv) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app "ipCliffD" [A])
      = ((6 * nv - 7 : ℕ) : ℂ) := by
  rw [evalF_app1_unfold "ipCliffD" "n" _ ipCliffD_lookup F c A, hA]
  simp only [evalF_var_any, evalF_add_any, evalF_sub_any, evalF_mul_any, evalF_lit_any,
    look_n1p]
  have h2 := congrArg (fun m : ℕ => ((m : ℕ) : ℂ)) (show (6 * nv - 7) + 7 = 6 * nv by omega)
  push_cast at h2 ⊢
  first | linear_combination -h2 | linear_combination h2

theorem ipCliffD_value (F : Nat) (c : Ctx) (nv : Nat) (hn : c.lookupVar "n" = ((nv : ℕ) : ℂ))
    (hgt : 2 < nv) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app "ipCliffD" [.var "n"])
      = ((6 * nv - 7 : ℕ) : ℂ) :=
  ipCliffD_value_at F c (.var "n") nv (by rw [evalF_var_any]; exact hn) hgt

theorem ctrlToff_value (F : Nat) (c : Ctx) (nv lgv : Nat)
    (hn : c.lookupVar "n" = ((nv : ℕ) : ℂ)) (hlg : c.lookupVar "lg" = ((lgv : ℕ) : ℂ))
    (hgt : 2 < nv) (hlo : 2 ^ lgv ≤ nv) (hhi : nv < 2 * 2 ^ lgv) :
    SExpr.evalF cxDefs (F + 6) c (SExpr.app "ctrlToff" [.var "n", .var "lg"])
      = ((2 * nv + ipToffN nv lgv : ℕ) : ℂ) := by
  rw [show F + 6 = (F + 5) + 1 from rfl,
      evalF_app2_unfold "ctrlToff" "n" "lg" _ ctrlToff_lookup (F + 5) c (.var "n") (.var "lg")]
  simp only [evalF_var_any, hn, hlg]
  rw [evalF_add_any, evalF_mul_any, evalF_lit_any, evalF_var_any, look_n2p,
      ipToff_value F _ nv lgv (look_n2p c _ _) (look_lg2p c _ _) hgt hlo hhi]
  push_cast; ring

theorem ctrlCliffD_value (F : Nat) (c : Ctx) (nv : Nat) (hn : c.lookupVar "n" = ((nv : ℕ) : ℂ))
    (hgt : 2 < nv) :
    SExpr.evalF cxDefs (F + 2) c (SExpr.app "ctrlCliffD" [.var "n"])
      = ((8 * nv - 7 : ℕ) : ℂ) := by
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app1_unfold "ctrlCliffD" "n" _ ctrlCliffD_lookup (F + 1) c (.var "n")]
  simp only [evalF_var_any, hn]
  rw [evalF_add_any, evalF_mul_any, evalF_lit_any, evalF_var_any, look_n1p,
      ipCliffD_value F _ nv (look_n1p c _) hgt]
  have h2 := congrArg (fun m : ℕ => ((m : ℕ) : ℂ))
    (show (8 * nv - 7) = 2 * nv + (6 * nv - 7) by omega)
  push_cast at h2 ⊢
  first | linear_combination -h2 | linear_combination h2

/-! ### §17f THE PARSE PINS, THE SPEC HALVES AND THE COLUMNS -/

theorem ipToff_at_ctx (dim n lg : Nat) (hgt : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    SExpr.evalF cxDefs 64 (cxCtxNL dim n lg) (SExpr.app "ipToff" [.var "n", .var "lg"])
      = ((ipToffN n lg : ℕ) : ℂ) := by
  rw [show (64 : Nat) = 59 + 5 from rfl]
  exact ipToff_value 59 (cxCtxNL dim n lg) n lg (look_nNL dim n lg) (look_lgNL dim n lg)
    hgt hlo hhi

theorem ipCliffD_at_ctx (dim n lg : Nat) (hgt : 2 < n) :
    SExpr.evalF cxDefs 64 (cxCtxNL dim n lg) (SExpr.app "ipCliffD" [.var "n"])
      = ((6 * n - 7 : ℕ) : ℂ) := by
  rw [show (64 : Nat) = 63 + 1 from rfl]
  exact ipCliffD_value 63 (cxCtxNL dim n lg) n (look_nNL dim n lg) hgt

theorem ctrlToff_at_ctx (dim n lg : Nat) (hgt : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    SExpr.evalF cxDefs 64 (cxCtxNL dim n lg) (SExpr.app "ctrlToff" [.var "n", .var "lg"])
      = ((2 * n + ipToffN n lg : ℕ) : ℂ) := by
  rw [show (64 : Nat) = 58 + 6 from rfl]
  exact ctrlToff_value 58 (cxCtxNL dim n lg) n lg (look_nNL dim n lg) (look_lgNL dim n lg)
    hgt hlo hhi

theorem ctrlCliffD_at_ctx (dim n lg : Nat) (hgt : 2 < n) :
    SExpr.evalF cxDefs 64 (cxCtxNL dim n lg) (SExpr.app "ctrlCliffD" [.var "n"])
      = ((8 * n - 7 : ℕ) : ℂ) := by
  rw [show (64 : Nat) = 62 + 2 from rfl]
  exact ctrlCliffD_value 62 (cxCtxNL dim n lg) n (look_nNL dim n lg) hgt

theorem qclaInPlace_resource_is_the_parse :
    cxInPlaceReq.resource =
      [ (ResKey.toffoli, .app "ipToff" [.var "n", .var "lg"])
      , (ResKey.t, .mul (.lit 7) (.app "ipToff" [.var "n", .var "lg"]))
      , (ResKey.clifford, .app "ipCliffD" [.var "n"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .add (.app "ipToff" [.var "n", .var "lg"])
          (.app "ipCliffD" [.var "n"])) ] := rfl

theorem qclaInPlaceStd_resource_is_the_parse :
    cxInPlaceStdReq.resource =
      [ (ResKey.toffoli, .app "ipToff" [.var "n", .var "lg"])
      , (ResKey.t, .mul (.lit 7) (.app "ipToff" [.var "n", .var "lg"]))
      , (ResKey.clifford, .app "ipCliffD" [.var "n"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .add (.app "ipToff" [.var "n", .var "lg"])
          (.app "ipCliffD" [.var "n"])) ] := rfl

theorem qclaPieceAdd_resource_is_the_parse :
    cxPieceAddReq.resource =
      [ (ResKey.toffoli, .app "ipToff" [.var "n", .var "lg"])
      , (ResKey.t, .mul (.lit 7) (.app "ipToff" [.var "n", .var "lg"]))
      , (ResKey.clifford, .app "ipCliffD" [.var "n"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .add (.app "ipToff" [.var "n", .var "lg"])
          (.app "ipCliffD" [.var "n"])) ] := rfl

theorem qclaPieceAddC_resource_is_the_parse :
    cxPieceAddCReq.resource =
      [ (ResKey.toffoli, .app "ipToff" [.var "n", .var "lg"])
      , (ResKey.t, .mul (.lit 7) (.app "ipToff" [.var "n", .var "lg"]))
      , (ResKey.clifford, .app "ipCliffD" [.var "n"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .add (.app "ipToff" [.var "n", .var "lg"])
          (.app "ipCliffD" [.var "n"])) ] := rfl

theorem qclaCtrlInPlace_resource_is_the_parse :
    cxCtrlInPlaceReq.resource =
      [ (ResKey.toffoli, .app "ctrlToff" [.var "n", .var "lg"])
      , (ResKey.t, .mul (.lit 7) (.app "ctrlToff" [.var "n", .var "lg"]))
      , (ResKey.clifford, .app "ctrlCliffD" [.var "n"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .add (.app "ctrlToff" [.var "n", .var "lg"])
          (.app "ctrlCliffD" [.var "n"])) ] := rfl

theorem qclaCtrlInPlaceStd_resource_is_the_parse :
    cxCtrlInPlaceStdReq.resource =
      [ (ResKey.toffoli, .app "ctrlToff" [.var "n", .var "lg"])
      , (ResKey.t, .mul (.lit 7) (.app "ctrlToff" [.var "n", .var "lg"]))
      , (ResKey.clifford, .app "ctrlCliffD" [.var "n"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .add (.app "ctrlToff" [.var "n", .var "lg"])
          (.app "ctrlCliffD" [.var "n"])) ] := rfl

/-- ★ THE FOUR IN-PLACE COLUMNS SHARE ONE SPEC HALF — the parsed lines are IDENTICAL, so this is
    stated once over the block and instantiated four times.  ⚠ It is NOT one theorem about four
    blocks: each `*_resource_is_the_parse` is its own `rfl` against its own `qparmspec_def`. -/
theorem ip_spec_half {B : SpecBlock} (dim n lg : Nat)
    (hB : B.resource =
      [ (ResKey.toffoli, .app "ipToff" [.var "n", .var "lg"])
      , (ResKey.t, .mul (.lit 7) (.app "ipToff" [.var "n", .var "lg"]))
      , (ResKey.clifford, .app "ipCliffD" [.var "n"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .add (.app "ipToff" [.var "n", .var "lg"])
          (.app "ipCliffD" [.var "n"])) ])
    (hgt : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    specCostOK B cxDefs 64 (cxCtxNL dim n lg) (ipCost n lg) := by
  intro key val hmem
  rw [hB] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := ipToffN n lg) (ipToff_at_ctx dim n lg hgt hlo hhi)
  · refine toI_of_natCast_eq (m := 7 * ipToffN n lg) ?_
    rw [evalF_mul_any, evalF_lit_any, ipToff_at_ctx dim n lg hgt hlo hhi]
    push_cast; ring
  · exact toI_of_natCast_eq (m := 6 * n - 7) (ipCliffD_at_ctx dim n lg hgt)
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial

theorem ctrl_spec_half {B : SpecBlock} (dim n lg : Nat)
    (hB : B.resource =
      [ (ResKey.toffoli, .app "ctrlToff" [.var "n", .var "lg"])
      , (ResKey.t, .mul (.lit 7) (.app "ctrlToff" [.var "n", .var "lg"]))
      , (ResKey.clifford, .app "ctrlCliffD" [.var "n"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .add (.app "ctrlToff" [.var "n", .var "lg"])
          (.app "ctrlCliffD" [.var "n"])) ])
    (hgt : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    specCostOK B cxDefs 64 (cxCtxNL dim n lg) (ctrlCost n lg) := by
  intro key val hmem
  rw [hB] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 2 * n + ipToffN n lg) (ctrlToff_at_ctx dim n lg hgt hlo hhi)
  · refine toI_of_natCast_eq (m := 14 * n + 7 * ipToffN n lg) ?_
    rw [evalF_mul_any, evalF_lit_any, ctrlToff_at_ctx dim n lg hgt hlo hhi]
    push_cast; ring
  · exact toI_of_natCast_eq (m := 8 * n - 7) (ctrlCliffD_at_ctx dim n lg hgt)
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial

theorem qclaInPlace_R_count_parsed_holds (dim n lg : Nat) (env : VarEnv) (off : Nat)
    (nE lgE qaE qbE stE qzE qxE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) (hlgE : lgE.eval env [] = lg)
    (hgt : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 21) env
        (Circ.call "qclaInPlace" [nE, lgE, qaE, qbE, stE, qzE, qxE] m))
      cxInPlaceReq cxDefs 64 (cxCtxNL dim n lg) :=
  Meaning.SpecCost.intro
    (qclaInPlace_elab_cost env env off nE lgE qaE qbE stE qzE qxE m hm n lg hnE hlgE hgt)
    (ip_spec_half dim n lg qclaInPlace_resource_is_the_parse hgt hlo hhi)

theorem qclaInPlaceStd_R_count_parsed_holds (dim n lg : Nat) (env : VarEnv) (off : Nat)
    (nE lgE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) (hlgE : lgE.eval env [] = lg)
    (hgt : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 22) env (Circ.call "qclaInPlaceStd" [nE, lgE] m))
      cxInPlaceStdReq cxDefs 64 (cxCtxNL dim n lg) :=
  Meaning.SpecCost.intro
    (qclaInPlaceStd_elab_cost env env off nE lgE m hm n lg hnE hlgE hgt)
    (ip_spec_half dim n lg qclaInPlaceStd_resource_is_the_parse hgt hlo hhi)

theorem qclaPieceAdd_R_count_parsed_holds (dim n lg : Nat) (env : VarEnv) (off : Nat)
    (nE lgE qbaseE qancE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) (hlgE : lgE.eval env [] = lg)
    (hgt : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 22) env
        (Circ.call "qclaPieceAdd" [nE, lgE, qbaseE, qancE] m))
      cxPieceAddReq cxDefs 64 (cxCtxNL dim n lg) :=
  Meaning.SpecCost.intro
    (qclaPieceAdd_elab_cost env env off nE lgE qbaseE qancE m hm n lg hnE hlgE hgt)
    (ip_spec_half dim n lg qclaPieceAdd_resource_is_the_parse hgt hlo hhi)

theorem qclaPieceAddC_R_count_parsed_holds (dim n lg : Nat) (env : VarEnv) (off : Nat)
    (nE lgE accE addE qancE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) (hlgE : lgE.eval env [] = lg)
    (hgt : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 22) env
        (Circ.call "qclaPieceAddC" [nE, lgE, accE, addE, qancE] m))
      cxPieceAddCReq cxDefs 64 (cxCtxNL dim n lg) :=
  Meaning.SpecCost.intro
    (qclaPieceAddC_elab_cost env env off nE lgE accE addE qancE m hm n lg hnE hlgE hgt)
    (ip_spec_half dim n lg qclaPieceAddC_resource_is_the_parse hgt hlo hhi)

theorem qclaCtrlInPlace_R_count_parsed_holds (dim n lg : Nat) (env : VarEnv) (off : Nat)
    (nE lgE qcE qaE qbE stE qzE qxE qmE qcatE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) (hlgE : lgE.eval env [] = lg)
    (hgt : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 25) env
        (Circ.call "qclaCtrlInPlace" [nE, lgE, qcE, qaE, qbE, stE, qzE, qxE, qmE, qcatE] m))
      cxCtrlInPlaceReq cxDefs 64 (cxCtxNL dim n lg) :=
  Meaning.SpecCost.intro
    (qclaCtrlInPlace_elab_cost env env off nE lgE qcE qaE qbE stE qzE qxE qmE qcatE m hm n lg
      hnE hlgE hgt)
    (ctrl_spec_half dim n lg qclaCtrlInPlace_resource_is_the_parse hgt hlo hhi)

theorem qclaCtrlInPlaceStd_R_count_parsed_holds (dim n lg : Nat) (env : VarEnv) (off : Nat)
    (nE lgE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) (hlgE : lgE.eval env [] = lg)
    (hgt : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 26) env (Circ.call "qclaCtrlInPlaceStd" [nE, lgE] m))
      cxCtrlInPlaceStdReq cxDefs 64 (cxCtxNL dim n lg) :=
  Meaning.SpecCost.intro
    (qclaCtrlInPlaceStd_elab_cost env env off nE lgE m hm n lg hnE hlgE hgt)
    (ctrl_spec_half dim n lg qclaCtrlInPlaceStd_resource_is_the_parse hgt hlo hhi)

/-! ### §17g ⚠ ANTI-VACUITY AND THE CONTROLS -/

theorem qclaInPlaceStd_column_is_satisfiable :
    SpecCost [("n", 5), ("lg", 2)] []
      (elabAt cxGadgets [] (0 + 22) [("n", 5), ("lg", 2)]
        (Circ.call "qclaInPlaceStd" [.var "n", .var "lg"] MapExpr.idM))
      cxInPlaceStdReq cxDefs 64 (cxCtxNL 64 5 2) :=
  qclaInPlaceStd_R_count_parsed_holds 64 5 2 [("n", 5), ("lg", 2)] 0
    (.var "n") (.var "lg") MapExpr.idM rfl rfl rfl (by norm_num) (by norm_num) (by norm_num)

theorem qclaCtrlInPlaceStd_column_is_satisfiable :
    SpecCost [("n", 5), ("lg", 2)] []
      (elabAt cxGadgets [] (0 + 26) [("n", 5), ("lg", 2)]
        (Circ.call "qclaCtrlInPlaceStd" [.var "n", .var "lg"] MapExpr.idM))
      cxCtrlInPlaceStdReq cxDefs 64 (cxCtxNL 64 5 2) :=
  qclaCtrlInPlaceStd_R_count_parsed_holds 64 5 2 [("n", 5), ("lg", 2)] 0
    (.var "n") (.var "lg") MapExpr.idM rfl rfl rfl (by norm_num) (by norm_num) (by norm_num)

/-- ⚠ THE `lgM1` INDICATOR REALLY DOES SWITCH, and both branches are exercised: at `n = 4 = 2^2`
    it reads `1`, at `n = 5` it reads `2`.  A proof that only ever saw one branch would be a proof
    about half the widths. -/
theorem lgM1_switches : lgM1N 4 2 = 1 ∧ lgM1N 5 2 = 2 ∧ lgM1N 8 3 = 2 ∧ lgM1N 9 3 = 3 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- ⚠ …and Draper's `mod-2n-sec` count and the circuit's agree at BOTH branches:
    `10·4 − 6·w(3) − 6·⌊log 3⌋ − 12 = 40 − 12 − 6 − 12 = 10` and
    `10·5 − 6·w(4) − 6·⌊log 4⌋ − 12 = 50 − 6 − 12 − 12 = 20`. -/
theorem ip_toffoli_agrees_at_both_branches :
    ipToffN 4 2 = 10 ∧ ipToffN 5 2 = 20 ∧ binWeight 3 = 2 ∧ binWeight 4 = 1 :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem qclaInPlaceStd_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt cxGadgets [] 0 env (Circ.call "qclaInPlaceStd" [.lit 5, .lit 2] MapExpr.idM))
      = none := rfl

theorem qclaInPlaceStd_at_twentytwo_peels_reads_the_vector :
    Circ.cost? [] []
      (elabAt cxGadgets [] 22 [] (Circ.call "qclaInPlaceStd" [.lit 5, .lit 2] MapExpr.idM))
      = some { t := 140, toff := 20, cliff := 23 } := rfl


/-! ## §18 ★★★★★★ **THE RUNWAY ADDERS — `qclaRunwayAdd` AND `qclaRunwayAddC`, THE SUBSTITUTION
ITSELF**

★ `qclaRunwayAddC` IS THE ONE `GadgetDef` App. F REPLACES.  GE2021's `gRunwayAdd` is a `for` over
`pieceCount(bits, gSep)` trips of the RIPPLE-CARRY `relocAdder`; Cain–Xu's is the same loop over
`qclaPieceAddC → qclaInPlace`, the verified QCLA.  Both are a `for` over a CONSTANT cell, so the
circuit half is `Grover.cost_call_forRange_const` at a cell that is itself **a call with a proved
cost lemma** (§17d's `qclaPieceAdd_elab_cost` / `qclaPieceAddC_elab_cost`).  Nothing is unrolled and
no cost induction is written.

⚠ NO `costN?_env_congr` / `CostCallLoop` TRANSPORT IS NEEDED HERE, and that is worth recording
because the rail note calls that lemma "the hole under every loop whose cell is a call".  It is —
for a `<g>_cost` lemma stated with ONE environment in both positions.  **Every `*_elab_cost` in this
file takes `(eenv lenv : VarEnv) SEPARATELY`**, so `hcell`'s `elabAt … ((v, lo + k) :: eenv) … |>.costN?
0 lenv` instantiates verbatim.  ★ That is the reason to keep the two-environment statement, and a
future consolidation that collapses `eenv`/`lenv` into one would BREAK these two columns.

⚠⚠ THE DIVISION RUNS ON TWO RAILS, AND §18d IS WHERE THEY MEET.  The circuit's trip count is
`(bits + gSep − 1) / gSep` in ℕ — the `.prog` spells the `ceilDiv` out INLINE, because a `define`
call is refused inside a gadget body — while the `resource` line writes `pieceCount(bits, gSep)`,
which unfolds through `ceilDiv` to `SExpr.fdiv` in ℂ.  `QParamEval.evalF_fdiv_nat` is the bridge.
⚠ `hbs : 1 ≤ bits + gSep` IS LOAD-BEARING: `ceilDiv`'s body subtracts `1`, `evalF` subtracts in ℂ
and ℕ truncates, so the ℕ subtraction has to be exact.  Both gadgets' own `requires` assert
`0 < bits ∧ 0 < gSep`, strictly stronger, so this is the precondition CARRIED — not a new one. -/

/-! ### §18a THE `*_defines` PINS — `rfl` AGAINST `cxGadgets`
(`scripts/ProbeCxRunway.lean`; ⚠ `qclaRunwayAddC`'s addend argument repeats the whole `ceilDiv`
sub-tree inline, because the runway's addend block starts at `pieceCount·pieceLen`.) -/

theorem qclaRunwayAdd_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaRunwayAdd" = some d
      ∧ d.params = ["bits", "gSep", "pieceLen", "lg", "qbase", "ancBase"]
      ∧ d.body =
          Circ.forRange "p" (.lit 0)
            (GExpr.div (GExpr.sub (GExpr.add (.var "bits") (.var "gSep")) (.lit 1)) (.var "gSep"))
            (Circ.call "qclaPieceAdd"
              [.var "pieceLen", .var "lg",
               GExpr.add (.var "qbase")
                 (GExpr.mul (.var "p")
                   (GExpr.add (GExpr.mul (.lit 2) (.var "pieceLen")) (.lit 1))),
               GExpr.add (.var "ancBase")
                 (GExpr.mul (.var "p")
                   (GExpr.add (GExpr.mul (.lit 2) (.var "pieceLen")) (.lit 1)))]
              (MapExpr.gen (.var "#i"))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaRunwayAddC_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaRunwayAddC" = some d
      ∧ d.params = ["bits", "gSep", "pieceLen", "lg", "runBase", "ancBase"]
      ∧ d.body =
          Circ.forRange "p" (.lit 0)
            (GExpr.div (GExpr.sub (GExpr.add (.var "bits") (.var "gSep")) (.lit 1)) (.var "gSep"))
            (Circ.call "qclaPieceAddC"
              [.var "pieceLen", .var "lg",
               GExpr.add (.var "runBase") (GExpr.mul (.var "p") (.var "pieceLen")),
               GExpr.add
                 (GExpr.add (.var "runBase")
                   (GExpr.mul
                     (GExpr.div (GExpr.sub (GExpr.add (.var "bits") (.var "gSep")) (.lit 1))
                       (.var "gSep"))
                     (.var "pieceLen")))
                 (GExpr.mul (.var "p") (GExpr.add (.var "pieceLen") (.lit 1))),
               GExpr.add (.var "ancBase")
                 (GExpr.mul (.var "p")
                   (GExpr.add (GExpr.mul (.lit 2) (.var "pieceLen")) (.lit 1)))]
              (MapExpr.gen (.var "#i"))) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §18b THE COST WITNESS

⚠ SPELLED `pc * (7 * ipToffN pl lg)` AND NOT `7 * (pc * ipToffN pl lg)` ON PURPOSE: it is literally
what `cost_call_forRange_const` returns (`nv * c.t`), so §18c's last step is structural.  Written
the other way the goal would be a NONLINEAR ℕ identity in two unknowns and `omega` refuses those. -/

def runwayQCost (pc pl lg : Nat) : Cost :=
  { t := pc * (7 * ipToffN pl lg), toff := pc * ipToffN pl lg, cliff := pc * (6 * pl - 7) }

/-! ### §18c THE PRICING LEMMAS — the loop rule at a CALL cell -/

/-- ★★★★★ **`qclaRunwayAdd`'s ELABORATED CALL COSTS `pieceCount · qclaInPlace(pieceLen)`.**
    ⚠ `hpc` is the CIRCUIT's own ℕ division, handed in by the caller; nothing here assumes
    `gSep ∣ bits` or `0 < gSep`. -/
theorem qclaRunwayAdd_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE gSepE pieceLenE lgE qbaseE ancBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (pc pl lgv : Nat)
    (hpc : (bitsE.eval eenv aenv + gSepE.eval eenv aenv - 1) / gSepE.eval eenv aenv = pc)
    (hpl : pieceLenE.eval eenv aenv = pl) (hlg : lgE.eval eenv aenv = lgv) (hp : 2 < pl) :
    (elabAt cxGadgets aenv (f + 24) eenv
        (Circ.call "qclaRunwayAdd" [bitsE, gSepE, pieceLenE, lgE, qbaseE, ancBaseE] m)).costN?
          0 lenv aenv
      = some (runwayQCost pc pl lgv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaRunwayAdd_defines
  have hsub : d.body.substE (d.params.zip
      ([bitsE, gSepE, pieceLenE, lgE, qbaseE, ancBaseE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "p" (.lit 0)
          (GExpr.div (GExpr.sub (GExpr.add (.lit (bitsE.eval eenv aenv))
                                           (.lit (gSepE.eval eenv aenv))) (.lit 1))
                     (.lit (gSepE.eval eenv aenv)))
          (Circ.call "qclaPieceAdd"
            [.lit (pieceLenE.eval eenv aenv), .lit (lgE.eval eenv aenv),
             GExpr.add (.lit (qbaseE.eval eenv aenv))
               (GExpr.mul (.var "p")
                 (GExpr.add (GExpr.mul (.lit 2) (.lit (pieceLenE.eval eenv aenv))) (.lit 1))),
             GExpr.add (.lit (ancBaseE.eval eenv aenv))
               (GExpr.mul (.var "p")
                 (GExpr.add (GExpr.mul (.lit 2) (.lit (pieceLenE.eval eenv aenv))) (.lit 1)))]
            (MapExpr.gen (.var "#i"))) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 22 + 2) eenv
    (Circ.call "qclaRunwayAdd" [bitsE, gSepE, pieceLenE, lgE, qbaseE, ancBaseE] m)).costN?
      0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_const
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 22) hfind
    [bitsE, gSepE, pieceLenE, lgE, qbaseE, ancBaseE] hm rfl hsub (ipCost pl lgv) pc
    (by simpa using hpc)
    (fun k =>
      qclaPieceAdd_elab_cost (aenv := aenv) _ lenv f _ _ _ _ (MapExpr.gen (.var "#i")) rfl pl lgv
        (by simpa using hpl) (by simpa using hlg) hp)) ?_
  simp only [Option.some_inj, runwayQCost, ipCost, Cost.mk.injEq]
  and_intros <;> trivial

/-- ★★★★★ **`qclaRunwayAddC` COSTS THE SAME**, on GE2021's CONTIGUOUS runway geometry.
    ⚠ Same `resource` line, DIFFERENT wires — the substitution changes where each piece sits, not
    what it costs, which is exactly the claim App. F makes. -/
theorem qclaRunwayAddC_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE gSepE pieceLenE lgE runBaseE ancBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (pc pl lgv : Nat)
    (hpc : (bitsE.eval eenv aenv + gSepE.eval eenv aenv - 1) / gSepE.eval eenv aenv = pc)
    (hpl : pieceLenE.eval eenv aenv = pl) (hlg : lgE.eval eenv aenv = lgv) (hp : 2 < pl) :
    (elabAt cxGadgets aenv (f + 24) eenv
        (Circ.call "qclaRunwayAddC" [bitsE, gSepE, pieceLenE, lgE, runBaseE, ancBaseE] m)).costN?
          0 lenv aenv
      = some (runwayQCost pc pl lgv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaRunwayAddC_defines
  have hsub : d.body.substE (d.params.zip
      ([bitsE, gSepE, pieceLenE, lgE, runBaseE, ancBaseE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "p" (.lit 0)
          (GExpr.div (GExpr.sub (GExpr.add (.lit (bitsE.eval eenv aenv))
                                           (.lit (gSepE.eval eenv aenv))) (.lit 1))
                     (.lit (gSepE.eval eenv aenv)))
          (Circ.call "qclaPieceAddC"
            [.lit (pieceLenE.eval eenv aenv), .lit (lgE.eval eenv aenv),
             GExpr.add (.lit (runBaseE.eval eenv aenv))
               (GExpr.mul (.var "p") (.lit (pieceLenE.eval eenv aenv))),
             GExpr.add
               (GExpr.add (.lit (runBaseE.eval eenv aenv))
                 (GExpr.mul
                   (GExpr.div (GExpr.sub (GExpr.add (.lit (bitsE.eval eenv aenv))
                                                    (.lit (gSepE.eval eenv aenv))) (.lit 1))
                     (.lit (gSepE.eval eenv aenv)))
                   (.lit (pieceLenE.eval eenv aenv))))
               (GExpr.mul (.var "p")
                 (GExpr.add (.lit (pieceLenE.eval eenv aenv)) (.lit 1))),
             GExpr.add (.lit (ancBaseE.eval eenv aenv))
               (GExpr.mul (.var "p")
                 (GExpr.add (GExpr.mul (.lit 2) (.lit (pieceLenE.eval eenv aenv))) (.lit 1)))]
            (MapExpr.gen (.var "#i"))) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 22 + 2) eenv
    (Circ.call "qclaRunwayAddC" [bitsE, gSepE, pieceLenE, lgE, runBaseE, ancBaseE] m)).costN?
      0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_const
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 22) hfind
    [bitsE, gSepE, pieceLenE, lgE, runBaseE, ancBaseE] hm rfl hsub (ipCost pl lgv) pc
    (by simpa using hpc)
    (fun k =>
      qclaPieceAddC_elab_cost (aenv := aenv) _ lenv f _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl
        pl lgv (by simpa using hpl) (by simpa using hlg) hp)) ?_
  simp only [Option.some_inj, runwayQCost, ipCost, Cost.mk.injEq]
  and_intros <;> trivial

/-! ### §18d THE SPEC HALF — `pieceCount` THROUGH `ceilDiv` THROUGH `SExpr.fdiv` -/

/-- `QParamEval.evalF_app_any` at a THREE-parameter `define`; §12a/§15f have the one- and
    two-parameter companions.  None of them is a second unfolding rule. -/
theorem evalF_app3_unfold (nm p q r : String) (bd : SExpr)
    (hlk : cxDefs.find? (fun s => s.1 == nm) = some (nm, { params := [p, q, r], body := bd }))
    (F : Nat) (c : Ctx) (A B C : SExpr) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app nm [A, B, C])
      = SExpr.evalF cxDefs F
          { c with vars := (p, SExpr.evalF cxDefs F c A)
                        :: (q, SExpr.evalF cxDefs F c B)
                        :: (r, SExpr.evalF cxDefs F c C) :: c.vars } bd := by
  rw [evalF_app_any cxDefs F c nm nm [A, B, C] _ hlk]; rfl

/-- …and at a FOUR-parameter one.  `toffRunwayQ(b, sep, plen, lg)` is the file's first. -/
theorem evalF_app4_unfold (nm p q r s : String) (bd : SExpr)
    (hlk : cxDefs.find? (fun u => u.1 == nm) = some (nm, { params := [p, q, r, s], body := bd }))
    (F : Nat) (c : Ctx) (A B C D : SExpr) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app nm [A, B, C, D])
      = SExpr.evalF cxDefs F
          { c with vars := (p, SExpr.evalF cxDefs F c A)
                        :: (q, SExpr.evalF cxDefs F c B)
                        :: (r, SExpr.evalF cxDefs F c C)
                        :: (s, SExpr.evalF cxDefs F c D) :: c.vars } bd := by
  rw [evalF_app_any cxDefs F c nm nm [A, B, C, D] _ hlk]; rfl

theorem pieceCount_lookup :
    cxDefs.find? (fun p => p.1 == "pieceCount")
      = some ("pieceCount", ⟨["b", "sep"], [], SExpr.app "ceilDiv" [.var "b", .var "sep"]⟩) := rfl

theorem ceilDiv_lookup :
    cxDefs.find? (fun p => p.1 == "ceilDiv")
      = some ("ceilDiv", ⟨["x", "y"], [],
          SExpr.fdiv (.sub (.add (.var "x") (.var "y")) (.lit 1)) (.var "y")⟩) := rfl

theorem toffRunwayQ_lookup :
    cxDefs.find? (fun p => p.1 == "toffRunwayQ")
      = some ("toffRunwayQ", ⟨["b", "sep", "plen", "lg"], [],
          SExpr.mul (.app "pieceCount" [.var "b", .var "sep"])
                    (.app "ipToff" [.var "plen", .var "lg"])⟩) := rfl

theorem cliffRunwayQ_lookup :
    cxDefs.find? (fun p => p.1 == "cliffRunwayQ")
      = some ("cliffRunwayQ", ⟨["b", "sep", "plen"], [],
          SExpr.mul (.app "pieceCount" [.var "b", .var "sep"])
                    (.app "ipCliffD" [.var "plen"])⟩) := rfl

/-- ★★★★★ **`pieceCount(A, B)` READS AS `⌈b/sep⌉`, AT ARBITRARY ARGUMENTS.**
    ⚠ `hbs` is the exactness of the ℕ subtraction inside `ceilDiv`, not a divisibility assumption:
    `evalF_fdiv_nat` needs no `0 < sep` because both rails return `0` on a zero divisor. -/
theorem pieceCount_value_at (F : Nat) (c : Ctx) (A B : SExpr) (bv sv : Nat)
    (hA : SExpr.evalF cxDefs (F + 1) c A = ((bv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 1) c B = ((sv : ℕ) : ℂ))
    (hbs : 1 ≤ bv + sv) :
    SExpr.evalF cxDefs (F + 2) c (SExpr.app "pieceCount" [A, B])
      = (((bv + sv - 1) / sv : ℕ) : ℂ) := by
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app2_unfold "pieceCount" "b" "sep" _ pieceCount_lookup (F + 1) c A B, hA, hB]
  set c2 : Ctx :=
    { c with vars := ("b", ((bv : ℕ) : ℂ)) :: ("sep", ((sv : ℕ) : ℂ)) :: c.vars } with hc2
  have m1 : c2.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc2, Ctx.lookupVar]
  have m2 : c2.lookupVar "sep" = ((sv : ℕ) : ℂ) := by simp [hc2, Ctx.lookupVar]
  rw [evalF_app2_unfold "ceilDiv" "x" "y" _ ceilDiv_lookup F c2 (.var "b") (.var "sep"),
      evalF_var_any, evalF_var_any, m1, m2]
  set c3 : Ctx :=
    { c2 with vars := ("x", ((bv : ℕ) : ℂ)) :: ("y", ((sv : ℕ) : ℂ)) :: c2.vars } with hc3
  have n1 : c3.lookupVar "x" = ((bv : ℕ) : ℂ) := by simp [hc3, Ctx.lookupVar]
  have n2 : c3.lookupVar "y" = ((sv : ℕ) : ℂ) := by simp [hc3, Ctx.lookupVar]
  exact evalF_fdiv_nat cxDefs F c3 _ _ (bv + sv - 1) sv
    (evalF_sub_nat cxDefs F c3 _ _ (bv + sv) 1 hbs
      (evalF_add_nat cxDefs F c3 _ _ bv sv
        (by rw [evalF_var_any]; exact n1) (by rw [evalF_var_any]; exact n2))
      (evalF_lit_any cxDefs F c3 1))
    (by rw [evalF_var_any]; exact n2)

/-- ⚠ Bound to `bits`, `gSep`, `pieceLen` AND `lg` — the four names the runway lines mention. -/
noncomputable def cxCtxRW (dim b g p lg : Nat) : Ctx :=
  ctxOf cxTopReq dim [("bits", b), ("gSep", g), ("pieceLen", p), ("lg", lg)]

theorem cxCtxRW_vars (dim b g p lg : Nat) :
    (cxCtxRW dim b g p lg).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("bits", ((b : ℕ) : ℂ)), ("gSep", ((g : ℕ) : ℂ))
      , ("pieceLen", ((p : ℕ) : ℂ)), ("lg", ((lg : ℕ) : ℂ)) ] := rfl

theorem look_bitsRW (dim b g p lg : Nat) :
    (cxCtxRW dim b g p lg).lookupVar "bits" = ((b : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxRW_vars]

theorem look_gSepRW (dim b g p lg : Nat) :
    (cxCtxRW dim b g p lg).lookupVar "gSep" = ((g : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxRW_vars]

theorem look_pieceLenRW (dim b g p lg : Nat) :
    (cxCtxRW dim b g p lg).lookupVar "pieceLen" = ((p : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxRW_vars]

theorem look_lgRW (dim b g p lg : Nat) :
    (cxCtxRW dim b g p lg).lookupVar "lg" = ((lg : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxRW_vars]

/-- ★★★★★★ **`toffRunwayQ(bits, gSep, pieceLen, lg)` READS AS `⌈bits/gSep⌉ · ipToffN(pieceLen, lg)`**
    — a `.app` inside a `.app` inside a `.app`, over BOTH the division bridge and the `wgt`/`ilog2`
    descent §17e opened.  ⚠ `hgt`/`hlo`/`hhi` are `ipToff`'s side conditions AT THE PIECE WIDTH, not
    at `bits`: the runway's carry trees are `pieceLen` wide. -/
theorem toffRunwayQ_at_ctx (dim b g p lg : Nat) (hbs : 1 ≤ b + g)
    (hgt : 2 < p) (hlo : 2 ^ lg ≤ p) (hhi : p < 2 * 2 ^ lg) :
    SExpr.evalF cxDefs 64 (cxCtxRW dim b g p lg)
        (SExpr.app "toffRunwayQ" [.var "bits", .var "gSep", .var "pieceLen", .var "lg"])
      = ((((b + g - 1) / g) * ipToffN p lg : ℕ) : ℂ) := by
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app4_unfold "toffRunwayQ" "b" "sep" "plen" "lg" _ toffRunwayQ_lookup 63
        (cxCtxRW dim b g p lg) (.var "bits") (.var "gSep") (.var "pieceLen") (.var "lg")]
  simp only [evalF_var_any, look_bitsRW, look_gSepRW, look_pieceLenRW, look_lgRW]
  set c1 : Ctx :=
    { cxCtxRW dim b g p lg with
      vars := ("b", ((b : ℕ) : ℂ)) :: ("sep", ((g : ℕ) : ℂ)) :: ("plen", ((p : ℕ) : ℂ))
                :: ("lg", ((lg : ℕ) : ℂ)) :: (cxCtxRW dim b g p lg).vars } with hc1
  have l1 : c1.lookupVar "b" = ((b : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "sep" = ((g : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "plen" = ((p : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l4 : c1.lookupVar "lg" = ((lg : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  refine evalF_mul_nat cxDefs 63 c1 _ _ ((b + g - 1) / g) (ipToffN p lg) ?_ ?_
  · exact pieceCount_value_at 61 c1 (.var "b") (.var "sep") b g
      (by rw [evalF_var_any]; exact l1) (by rw [evalF_var_any]; exact l2) hbs
  · exact ipToff_value_at 58 c1 (.var "plen") (.var "lg") p lg
      (by rw [evalF_var_any]; exact l3) (by rw [evalF_var_any]; exact l4) hgt hlo hhi

theorem cliffRunwayQ_at_ctx (dim b g p lg : Nat) (hbs : 1 ≤ b + g) (hgt : 2 < p) :
    SExpr.evalF cxDefs 64 (cxCtxRW dim b g p lg)
        (SExpr.app "cliffRunwayQ" [.var "bits", .var "gSep", .var "pieceLen"])
      = ((((b + g - 1) / g) * (6 * p - 7) : ℕ) : ℂ) := by
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app3_unfold "cliffRunwayQ" "b" "sep" "plen" _ cliffRunwayQ_lookup 63
        (cxCtxRW dim b g p lg) (.var "bits") (.var "gSep") (.var "pieceLen")]
  simp only [evalF_var_any, look_bitsRW, look_gSepRW, look_pieceLenRW]
  set c1 : Ctx :=
    { cxCtxRW dim b g p lg with
      vars := ("b", ((b : ℕ) : ℂ)) :: ("sep", ((g : ℕ) : ℂ)) :: ("plen", ((p : ℕ) : ℂ))
                :: (cxCtxRW dim b g p lg).vars } with hc1
  have l1 : c1.lookupVar "b" = ((b : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "sep" = ((g : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "plen" = ((p : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  refine evalF_mul_nat cxDefs 63 c1 _ _ ((b + g - 1) / g) (6 * p - 7) ?_ ?_
  · exact pieceCount_value_at 61 c1 (.var "b") (.var "sep") b g
      (by rw [evalF_var_any]; exact l1) (by rw [evalF_var_any]; exact l2) hbs
  · exact ipCliffD_value_at 62 c1 (.var "plen") p (by rw [evalF_var_any]; exact l3) hgt

/-! ### §18e THE PARSE PINS AND THE SPEC HALF -/

theorem qclaRunwayAdd_resource_is_the_parse :
    cxRunwayAddReq.resource =
      [ (ResKey.toffoli, .app "toffRunwayQ"
          [.var "bits", .var "gSep", .var "pieceLen", .var "lg"])
      , (ResKey.t, .mul (.lit 7) (.app "toffRunwayQ"
          [.var "bits", .var "gSep", .var "pieceLen", .var "lg"]))
      , (ResKey.clifford, .app "cliffRunwayQ" [.var "bits", .var "gSep", .var "pieceLen"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .add
          (.app "toffRunwayQ" [.var "bits", .var "gSep", .var "pieceLen", .var "lg"])
          (.app "cliffRunwayQ" [.var "bits", .var "gSep", .var "pieceLen"])) ] := rfl

theorem qclaRunwayAddC_resource_is_the_parse :
    cxRunwayAddCReq.resource =
      [ (ResKey.toffoli, .app "toffRunwayQ"
          [.var "bits", .var "gSep", .var "pieceLen", .var "lg"])
      , (ResKey.t, .mul (.lit 7) (.app "toffRunwayQ"
          [.var "bits", .var "gSep", .var "pieceLen", .var "lg"]))
      , (ResKey.clifford, .app "cliffRunwayQ" [.var "bits", .var "gSep", .var "pieceLen"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .add
          (.app "toffRunwayQ" [.var "bits", .var "gSep", .var "pieceLen", .var "lg"])
          (.app "cliffRunwayQ" [.var "bits", .var "gSep", .var "pieceLen"])) ] := rfl

/-- ★ THE TWO RUNWAY COLUMNS SHARE ONE SPEC HALF — the parsed lines are IDENTICAL.  ⚠ It is NOT one
    theorem about two blocks: each `*_resource_is_the_parse` is its own `rfl` against its own
    `qparmspec_def`, so a divergence between the two artifacts' lines would be caught there. -/
theorem runway_spec_half {B : SpecBlock} (dim b g p lg : Nat)
    (hB : B.resource =
      [ (ResKey.toffoli, .app "toffRunwayQ"
          [.var "bits", .var "gSep", .var "pieceLen", .var "lg"])
      , (ResKey.t, .mul (.lit 7) (.app "toffRunwayQ"
          [.var "bits", .var "gSep", .var "pieceLen", .var "lg"]))
      , (ResKey.clifford, .app "cliffRunwayQ" [.var "bits", .var "gSep", .var "pieceLen"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .add
          (.app "toffRunwayQ" [.var "bits", .var "gSep", .var "pieceLen", .var "lg"])
          (.app "cliffRunwayQ" [.var "bits", .var "gSep", .var "pieceLen"])) ])
    (hbs : 1 ≤ b + g) (hgt : 2 < p) (hlo : 2 ^ lg ≤ p) (hhi : p < 2 * 2 ^ lg) :
    specCostOK B cxDefs 64 (cxCtxRW dim b g p lg)
      (runwayQCost ((b + g - 1) / g) p lg) := by
  intro key val hmem
  rw [hB] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (b + g - 1) / g * ipToffN p lg)
      (toffRunwayQ_at_ctx dim b g p lg hbs hgt hlo hhi)
  · refine toI_of_natCast_eq (m := (b + g - 1) / g * (7 * ipToffN p lg)) ?_
    rw [evalF_mul_any, evalF_lit_any, toffRunwayQ_at_ctx dim b g p lg hbs hgt hlo hhi]
    push_cast; ring
  · exact toI_of_natCast_eq (m := (b + g - 1) / g * (6 * p - 7))
      (cliffRunwayQ_at_ctx dim b g p lg hbs hgt)
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial

/-! ### §18f THE COLUMNS, WELDED -/

theorem qclaRunwayAdd_R_count_parsed_holds (dim b g p lg : Nat) (env : VarEnv) (off : Nat)
    (bitsE gSepE pieceLenE lgE qbaseE ancBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hbE : bitsE.eval env [] = b) (hgE : gSepE.eval env [] = g)
    (hpE : pieceLenE.eval env [] = p) (hlgE : lgE.eval env [] = lg)
    (hbs : 1 ≤ b + g) (hgt : 2 < p) (hlo : 2 ^ lg ≤ p) (hhi : p < 2 * 2 ^ lg) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 24) env
        (Circ.call "qclaRunwayAdd" [bitsE, gSepE, pieceLenE, lgE, qbaseE, ancBaseE] m))
      cxRunwayAddReq cxDefs 64 (cxCtxRW dim b g p lg) :=
  Meaning.SpecCost.intro
    (qclaRunwayAdd_elab_cost env env off bitsE gSepE pieceLenE lgE qbaseE ancBaseE m hm
      ((b + g - 1) / g) p lg (by rw [hbE, hgE]) hpE hlgE hgt)
    (runway_spec_half dim b g p lg qclaRunwayAdd_resource_is_the_parse hbs hgt hlo hhi)

theorem qclaRunwayAddC_R_count_parsed_holds (dim b g p lg : Nat) (env : VarEnv) (off : Nat)
    (bitsE gSepE pieceLenE lgE runBaseE ancBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hbE : bitsE.eval env [] = b) (hgE : gSepE.eval env [] = g)
    (hpE : pieceLenE.eval env [] = p) (hlgE : lgE.eval env [] = lg)
    (hbs : 1 ≤ b + g) (hgt : 2 < p) (hlo : 2 ^ lg ≤ p) (hhi : p < 2 * 2 ^ lg) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 24) env
        (Circ.call "qclaRunwayAddC" [bitsE, gSepE, pieceLenE, lgE, runBaseE, ancBaseE] m))
      cxRunwayAddCReq cxDefs 64 (cxCtxRW dim b g p lg) :=
  Meaning.SpecCost.intro
    (qclaRunwayAddC_elab_cost env env off bitsE gSepE pieceLenE lgE runBaseE ancBaseE m hm
      ((b + g - 1) / g) p lg (by rw [hbE, hgE]) hpE hlgE hgt)
    (runway_spec_half dim b g p lg qclaRunwayAddC_resource_is_the_parse hbs hgt hlo hhi)

/-! ### §18g ⚠ ANTI-VACUITY AND THE CONTROLS

`qclaRunwayAdd`'s `requires` is `0 < bits ∧ 0 < gSep ∧ 2 < pieceLen ∧ 2^lg ≤ pieceLen ∧
pieceLen < 2·2^lg ∧ qbase + regWidth(bits,gSep,pieceLen) ≤ ancBase ∧
ancBase + regWidth(bits,gSep,pieceLen) ≤ dim`.  At `bits = 8, gSep = 4, pieceLen = 5, lg = 2,
qbase = 0, ancBase = 22, dim = 64`: `0 < 8` ✓, `0 < 4` ✓, `2 < 5` ✓, `4 ≤ 5` ✓, `5 < 8` ✓,
`pieceCount = ⌈8/4⌉ = 2` so `regWidth = 2·(2·5+1) = 22`, `0 + 22 ≤ 22` ✓, `22 + 22 = 44 ≤ 64` ✓.
EVERY conjunct checked numerically at a NON-DEGENERATE point (two pieces, not one). -/

theorem qclaRunwayAdd_column_is_satisfiable :
    SpecCost [("bits", 8), ("gSep", 4), ("pieceLen", 5), ("lg", 2)] []
      (elabAt cxGadgets [] (0 + 24) [("bits", 8), ("gSep", 4), ("pieceLen", 5), ("lg", 2)]
        (Circ.call "qclaRunwayAdd"
          [.var "bits", .var "gSep", .var "pieceLen", .var "lg", .lit 0, .lit 22] MapExpr.idM))
      cxRunwayAddReq cxDefs 64 (cxCtxRW 64 8 4 5 2) :=
  qclaRunwayAdd_R_count_parsed_holds 64 8 4 5 2
    [("bits", 8), ("gSep", 4), ("pieceLen", 5), ("lg", 2)] 0
    (.var "bits") (.var "gSep") (.var "pieceLen") (.var "lg") (.lit 0) (.lit 22) MapExpr.idM
    rfl rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem qclaRunwayAddC_column_is_satisfiable :
    SpecCost [("bits", 8), ("gSep", 4), ("pieceLen", 5), ("lg", 2)] []
      (elabAt cxGadgets [] (0 + 24) [("bits", 8), ("gSep", 4), ("pieceLen", 5), ("lg", 2)]
        (Circ.call "qclaRunwayAddC"
          [.var "bits", .var "gSep", .var "pieceLen", .var "lg", .lit 0, .lit 22] MapExpr.idM))
      cxRunwayAddCReq cxDefs 64 (cxCtxRW 64 8 4 5 2) :=
  qclaRunwayAddC_R_count_parsed_holds 64 8 4 5 2
    [("bits", 8), ("gSep", 4), ("pieceLen", 5), ("lg", 2)] 0
    (.var "bits") (.var "gSep") (.var "pieceLen") (.var "lg") (.lit 0) (.lit 22) MapExpr.idM
    rfl rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- ⚠⚠ THE NEGATIVE CONTROLS — an un-elaborated call refuses to price, so §18f's `∃` is evidence
    that no `.call` survived the elaboration. -/
theorem qclaRunwayAdd_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt cxGadgets [] 0 env
        (Circ.call "qclaRunwayAdd"
          [.lit 8, .lit 4, .lit 5, .lit 2, .lit 0, .lit 22] MapExpr.idM))
      = none := rfl

theorem qclaRunwayAddC_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt cxGadgets [] 0 env
        (Circ.call "qclaRunwayAddC"
          [.lit 8, .lit 4, .lit 5, .lit 2, .lit 0, .lit 22] MapExpr.idM))
      = none := rfl

/-- ⚠ …AND THE FUEL IS REAL.  MEASURED, not guessed (`scripts/ProbeCxRunwayPeels.lean`): at 20
    peels the inner `qclaPieceAdd → qclaInPlace` chain is still un-inlined and the walk REFUSES; at
    21 it reads TWO pieces of `qclaInPlace(5, 2)` — `2 · {t := 140, toff := 20, cliff := 23}`.
    ★ `f + 24` in §18c is therefore a SUFFICIENT fuel, three peels of slack over the threshold at
    this width; the columns are stated at the polymorphic fuel, not at this numeral. -/
theorem qclaRunwayAdd_at_twenty_peels_refuses :
    Circ.cost? [] []
      (elabAt cxGadgets [] 20 []
        (Circ.call "qclaRunwayAdd"
          [.lit 8, .lit 4, .lit 5, .lit 2, .lit 0, .lit 22] MapExpr.idM))
      = none := rfl

set_option maxHeartbeats 1000000 in
theorem qclaRunwayAdd_at_twentyone_peels_reads_two_pieces :
    Circ.cost? [] []
      (elabAt cxGadgets [] 21 []
        (Circ.call "qclaRunwayAdd"
          [.lit 8, .lit 4, .lit 5, .lit 2, .lit 0, .lit 22] MapExpr.idM))
      = some { t := 280, toff := 40, cliff := 46 } := rfl

set_option maxHeartbeats 1000000 in
theorem qclaRunwayAddC_at_twentytwo_peels_reads_two_pieces :
    Circ.cost? [] []
      (elabAt cxGadgets [] 22 []
        (Circ.call "qclaRunwayAddC"
          [.lit 8, .lit 4, .lit 5, .lit 2, .lit 0, .lit 22] MapExpr.idM))
      = some { t := 280, toff := 40, cliff := 46 } := rfl

/-- ⚠ …and the two runway variants price IDENTICALLY on the same parameters while sitting on
    DIFFERENT wires — which is exactly the claim App. F's substitution makes.  ★ `runwayQCost 2 5 2`
    is `{ t := 2·(7·20), toff := 2·20, cliff := 2·(6·5 − 7) }` = the vector both read. -/
theorem the_two_runways_agree_numerically :
    runwayQCost 2 5 2 = { t := 280, toff := 40, cliff := 46 } := by
  simp only [runwayQCost, ipToffN, carryToffN, lgM1N]
  decide

end FormalRV.Audit.CainXu2026.ResourceProof
