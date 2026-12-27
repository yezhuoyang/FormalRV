import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.Bindings

/-!
# Cain–Xu resource lane: the leaf columns, welded

This module proves the resource columns of the Cain–Xu leaf gadgets: `qclaInitG`, `qclaInitP` and
`hadamards` (§4-§6), `qclaSumOut`, `qclaSumIn` and `qclaNotB` (§7), and `cuccaroMAJ` and `cuccaroUMA` (§9).
For each gadget, `*_R_count_parsed` states that the parsed `resource` block holds of the cost, `*_defines`
pins the body against `cxGadgets`, `*_elab_cost` prices the elaborated call, and `*_R_count_parsed_holds`
welds the two, so the subject is the elaborated call and not a look-alike. §5 states what is not proved
here, and §8 says how the QCLA composite columns follow Draper and where they are proved.

## Anti-vacuity witnesses and negative controls

The anti-vacuity witnesses (`*_column_is_satisfiable`, at a non-degenerate point) and the negative controls
(`*_unelaborated_call_refuses_to_price`, showing that `Circ.cost?` refuses an un-inlined call) stay beside
the columns they guard: `specCostOK` is not conditioned on `requires`, so a column can be true and vacuous,
and the witness that excludes this is readable only beside the statement.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.ResourceProof

-- `Binding` is the one that carries `ctxOf`; without it `cxCtx` below elaborates to an
--   `autoImplicit` and the whole file type-checks about nothing.  That is why
--   `autoImplicit` is off above — the same guard `FormalRV/Examples/MeasAdder/Gadgets.lean` sets, for the same reason.
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.CainXu2026.ProgramProof

/-! ## §4 The columns — the parsed `resource` block holds of the cost

Each is `specCostOK <the parsed block> cxDefs 64 <ctx> <cost>`: the obligation is the artifact's
own line, read off disk by `qparmspec_def`, never restated here. -/

/-- **`qclaInitG`'s `resource` column holds.**  The Toffoli and T entries carry the content;
the four layering keys are `specCostOK`-`True` and are not proved. -/
theorem qclaInitG_R_count_parsed (dim n : Nat) :
    specCostOK cxInitGReq cxDefs 64 (cxCtx dim n) (initGCost n) := by
  intro key val hmem
  rw [qclaInitG_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := n) (by simp only [evalF_var', look_n, initGCost])
  · refine toI_of_natCast_eq (m := 7 * n) ?_
    simp only [evalF_mul', evalF_var', evalF_lit', look_n, initGCost]; push_cast; ring
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', initGCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', initGCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', initGCost])
  · trivial   -- depth  : not constrained by `specCostOK`
  · trivial   -- width  : ditto
  · trivial   -- ops    : ditto
  · trivial   -- qubits : ditto

/-- **`qclaInitP`'s `resource` column holds.** -/
theorem qclaInitP_R_count_parsed (dim n : Nat) :
    specCostOK cxInitPReq cxDefs 64 (cxCtx dim n) (initPCost n) := by
  intro key val hmem
  rw [qclaInitP_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', initPCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', initPCost])
  · exact toI_of_natCast_eq (m := n) (by simp only [evalF_var', look_n, initPCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', initPCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', initPCost])
  · trivial
  · trivial
  · trivial
  · trivial

/-- **`hadamards`'s `resource` column holds.**  Same cost as `qclaInitP` and a different
parsed block — `qubits` is `n` here and `2*n` there.  That the two columns are not
interchangeable is what stops this file reading as one theorem stated three times. -/
theorem hadamards_R_count_parsed (dim n : Nat) :
    specCostOK cxHadamardsReq cxDefs 64 (cxCtx dim n) (hadamardsCost n) := by
  intro key val hmem
  rw [hadamards_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', hadamardsCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', hadamardsCost])
  · exact toI_of_natCast_eq (m := n) (by simp only [evalF_var', look_n, hadamardsCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', hadamardsCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', hadamardsCost])
  · trivial
  · trivial
  · trivial
  · trivial

/-! ## §5 What is not proved here

§4 is the spec half: the artifact's own `resource` line evaluates to the stated cost. It is a
statement about the parsed block and is not by itself tied to the circuit. The full column is
`SpecCost`, i.e. `∃ cost, Circ.cost? env aenv <the elaborated gadget call> = some cost ∧ specCostOK …`;
the weld makes the column a fact about the program rather than about a list of `SExpr`s.
`SpecCost.intro` closes it from §4 plus one pricing lemma per gadget; §6 does this for all three
gadgets, consuming §4's lemmas verbatim.

`depth`, `width`, `ops` and `qubits` are not proved by any of it: `specCostOK` reads them as `True`.
`depth` is `specLayeringOK`'s key (`FormalRV.Examples.MeasAdder.Parsed.ma_R_depth_parsed_holds` is the
worked example); the other three have no checker. -/

/-! ## §6 The weld — the subject is the elaborated call, not a look-alike

**Read `FormalRV/Examples/MeasAdder/Gadgets.lean` §7 before touching this section.**  A genuine
`SpecCost` proved for a hand-built `⨾`-composite against a parsed block is not the gadget's column:
the rules and the arithmetic are real, but the subject is not the gadget, because the fuel triple
the hand-built term uses cannot arise from any elaboration of the gadget.

So the subject of every `SpecCost` below is literally

    `elabAt cxGadgets [] (off + 3) env (Circ.call "qclaInitG" [args] m)`

— the parse `cxGadgets` (from `CainXu2026.prog`), the gadget's own name, and `elabAt`'s own
call rule.  Nothing is hand-assembled: the body is reached by `FormalRV.QParam.elab_call_idM`
applied to a `*_defines` pin that is `rfl` against the parse, so a `.prog` edit that changes the
loop moves these lines instead of leaving them true about a stale circuit.

## The fuel is `off + 3`, polymorphic in `off`

`elabAt` spends exactly one unit per peel and each of these three gadgets is a two-level term:
`call` (1) → `forRange` (1) → leaf `CCX`/`CX`/`H` (1).  ⇒ **three**, the budget at which the
elaborate is fully ground, and `off` is free — which is what lets these lemmas be fed to
`SpecCost.seq` at whatever a caller's own peels leave.  That is the shape
`FormalRV/Examples/MeasAdder/Resource.lean`'s `*_elab_cost` lemmas have, and the reason a fuel
triple such as `(10, 3, 16)` is diagnosable as impossible.

**`3` is not the minimum at which the cost walk succeeds — and the minimum is `1`, not `2`.**
An audit measured the sweep on this file's own subject term and an earlier draft of this paragraph
was still wrong:

    fuel=0  cost? = none                    ground=false  leaves=1
    fuel=1  cost? = some {t:=35, toff:=5}   ground=false  leaves=1   ← already the right number
    fuel=2  cost? = some {t:=35, toff:=5}   ground=false  leaves=5
    fuel=3  cost? = some {t:=35, toff:=5}   ground=true   leaves=5   (= fuel 64)

At fuel `1` the term is still a single un-unrolled `forRange` node and the walk prices it
correctly anyway, because `Circ.costN?` reads the constructor and the loop arm folds the bound.
⇒ `3` is the fuel at which the elaborate is fully ground — the property a composing caller wants
— and nothing weaker should be read into it.

## What is reused

`FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const` — the loop rule for a constant cell, in the
`unrollAsc` form `elabAt` actually produces.  It is exactly what
`MeasAdderResource.finalCxCascade_elab_cost` reaches for, and `finalCxCascade`'s body
(`for i < n: CX(3i, 3i+1)`) is structurally the same object as `qclaInitP`'s and `hadamards`'s;
`qclaInitG` differs only in the leaf.  No loop rule, no sequence rule and no leaf cost is
re-derived here. -/

open FormalRV.QParam (elabAt)

/-! ### §6a The `*_defines` pins — `rfl` against `cxGadgets`

Each body below was `#eval`'d off the parse before it was written down.  `qz + k + 1` really does parse left-associated as `(qz + k) + 1`, and a
hand-written `qz + (k + 1)` would not close by `rfl` — which is the point of measuring first. -/

theorem qclaInitG_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaInitG" = some d
      ∧ d.params = ["n", "qa", "qb", "st", "qz"]
      ∧ d.body =
          Circ.forRange "k" (.lit 0) (.var "n")
            (Circ.CCX (GExpr.add (.var "qa") (GExpr.mul (.var "st") (.var "k")))
                      (GExpr.add (.var "qb") (GExpr.mul (.var "st") (.var "k")))
                      (GExpr.add (GExpr.add (.var "qz") (.var "k")) (.lit 1))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaInitP_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaInitP" = some d
      ∧ d.params = ["n", "qa", "qb", "st"]
      ∧ d.body =
          Circ.forRange "k" (.lit 0) (.var "n")
            (Circ.CX (GExpr.add (.var "qa") (GExpr.mul (.var "st") (.var "k")))
                     (GExpr.add (.var "qb") (GExpr.mul (.var "st") (.var "k")))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem hadamards_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "hadamards" = some d
      ∧ d.params = ["base", "n"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0) (.var "n")
            (Circ.H (GExpr.add (.var "base") (.var "i"))) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §6b The pricing lemmas — `hprice`, on the elaborated call

`eenv` is the elaboration environment and `lenv` the one the cost walk reads; they are kept
independent for the same reason `FormalRV/Examples/MeasAdder/Resource.lean` §R2 keeps them so — a caller's loop
elaborates a cell under an extended environment and prices it under its own.

The arguments are universally quantified `GExpr`s and only the first is constrained
(`hnE : nE.eval eenv aenv = nv`).  That is not laxity, it is measured content: `Circ.costN?`
prices by constructor and never by wire index, so the placement arguments `qa`, `qb`, `st`, `qz`
cannot move the vector.  A hypothesis pinning them would have hidden that. -/

/-- **`qclaInitG`'s elaborated call costs `initGCost n = { t := 7n, toff := n }`.**
    `n` trips of one `CCX`, and `xCtrlCost 2 = some { t := 7, toff := 1 }` is frozen
    (`xCtrlCost_two` in `FormalRV/QParam/GateLang/CostAndInstantiation.lean`) — the leaf cost is quoted, not re-derived.

    The proof goes through `BasisCostAlgebra.cost_call_forRange_const`, which performs the
    `call → forRange → leaf` descent (a `show` at `f+2+1`, the `elab_call_idM` rewrite, the
    `Circ.substE` `simp`, a second `show` transcribing the unrolled cell, `Nat.sub_zero`); what is
    left here is exactly the two lane facts — `hsub`, the gadget's own substituted body, and
    `fun k => rfl`, the leaf's price.  The sibling `*_elab_cost` lemmas below write the descent
    out by hand. -/
theorem qclaInitG_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE qaE qbE stE qzE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv : Nat)
    (hnE : nE.eval eenv aenv = nv) :
    (elabAt cxGadgets aenv (f + 3) eenv
        (Circ.call "qclaInitG" [nE, qaE, qbE, stE, qzE] m)).costN? 0 lenv aenv
      = some (initGCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaInitG_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, qaE, qbE, stE, qzE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "k" (.lit 0) (.lit (nE.eval eenv aenv))
          (Circ.CCX (GExpr.add (.lit (qaE.eval eenv aenv))
                               (GExpr.mul (.lit (stE.eval eenv aenv)) (.var "k")))
                    (GExpr.add (.lit (qbE.eval eenv aenv))
                               (GExpr.mul (.lit (stE.eval eenv aenv)) (.var "k")))
                    (GExpr.add (GExpr.add (.lit (qzE.eval eenv aenv)) (.var "k")) (.lit 1))) := by
    rw [hparams, hbody]; rfl
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_const
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 1) hfind
    [nE, qaE, qbE, stE, qzE] hm rfl hsub { t := 7, toff := 1 } nv
    (by simpa using! hnE) (fun k => rfl)) ?_
  simp only [Option.some_inj, initGCost, Cost.mk.injEq]
  and_intros <;> omega

/-- **`qclaInitP`'s elaborated call costs `initPCost n = { cliff := n }`.**
    `xCtrlCost 1 = some { cliff := 1 }` (`FormalRV/QParam/GateLang/CostAndInstantiation.lean`, frozen). -/
theorem qclaInitP_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE qaE qbE stE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv : Nat)
    (hnE : nE.eval eenv aenv = nv) :
    (elabAt cxGadgets aenv (f + 3) eenv
        (Circ.call "qclaInitP" [nE, qaE, qbE, stE] m)).costN? 0 lenv aenv
      = some (initPCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaInitP_defines
  show (elabAt cxGadgets aenv (f + 2 + 1) eenv
    (Circ.call "qclaInitP" [nE, qaE, qbE, stE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 2) eenv hfind
        [nE, qaE, qbE, stE] hm, hparams, hbody, show f + 2 = f + 1 + 1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt cxGadgets aenv (f + 1) (("k", (0 : Nat) + k) :: eenv)
        (Circ.CX (GExpr.add (.lit (qaE.eval eenv aenv))
                            (GExpr.mul (.lit (stE.eval eenv aenv)) (.var "k")))
                 (GExpr.add (.lit (qbE.eval eenv aenv))
                            (GExpr.mul (.lit (stE.eval eenv aenv)) (.var "k")))))
      (nE.eval eenv aenv - 0)).costN? 0 lenv aenv = _
  rw [Nat.sub_zero, hnE]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const lenv aenv 0
    { cliff := 1 } (fun k => rfl) _) ?_
  simp only [Option.some_inj, initPCost, Cost.mk.injEq]
  and_intros <;> omega

/-- **`hadamards`'s elaborated call costs `hadamardsCost n = { cliff := n }`.**
    `hCtrlCost 0 = some { cliff := 1 }` (`FormalRV/QParam/GateLang/CostAndInstantiation.lean`, frozen).  Same cost as
    `qclaInitP` and a different circuit — the two are welded to different parsed blocks below. -/
theorem hadamards_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (baseE nE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv : Nat)
    (hnE : nE.eval eenv aenv = nv) :
    (elabAt cxGadgets aenv (f + 3) eenv
        (Circ.call "hadamards" [baseE, nE] m)).costN? 0 lenv aenv
      = some (hadamardsCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := hadamards_defines
  show (elabAt cxGadgets aenv (f + 2 + 1) eenv
    (Circ.call "hadamards" [baseE, nE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 2) eenv hfind
        [baseE, nE] hm, hparams, hbody, show f + 2 = f + 1 + 1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt cxGadgets aenv (f + 1) (("i", (0 : Nat) + k) :: eenv)
        (Circ.H (GExpr.add (.lit (baseE.eval eenv aenv)) (.var "i"))))
      (nE.eval eenv aenv - 0)).costN? 0 lenv aenv = _
  rw [Nat.sub_zero, hnE]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const lenv aenv 0
    { cliff := 1 } (fun k => rfl) _) ?_
  simp only [Option.some_inj, hadamardsCost, Cost.mk.injEq]
  and_intros <;> omega

/-! ### §6c The columns, welded

`SpecCost.intro (hprice) (hblock)` — §6b supplies `hprice` about the elaborated call, §4 supplies
`hblock` about the parsed block, and neither is restated.  `Circ.cost? env aenv c` is
`c.costN? 0 env aenv` by `rfl` (`Circ.cost?` in `FormalRV/QParam/GateLang/CostAndInstantiation.lean`), which is why §6b's lemmas apply directly.

The `∃` in `SpecCost` is load-bearing and it is discharged, not assumed: `Circ.cost?` is `none`
on any surviving `.call`, so a `some` here says **no `.call` survived the elaboration**.

And that is all it says — an earlier draft of this line claimed it witnessed complete inlining,
which is false: at fuel `1` the walk already returns the right cost while the body is still an
un-unrolled `forRange` (§6a's sweep).  Complete inlining at `off + 3` is true and measured, but it
is not what the `∃` witnesses. -/

/-- **`qclaInitG`'s full resource column.**  The subject is the elaboration of the call
    `qclaInitG(nE, qaE, qbE, stE, qzE)` against the parse of `CainXu2026.prog`; the obligation is
    that file's own `resource` line, read off disk by `qparmspec_def`. -/
theorem qclaInitG_R_count_parsed_holds (dim n : Nat) (env : VarEnv) (off : Nat)
    (nE qaE qbE stE qzE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 3) env
        (Circ.call "qclaInitG" [nE, qaE, qbE, stE, qzE] m))
      cxInitGReq cxDefs 64 (cxCtx dim n) :=
  Meaning.SpecCost.intro
    (qclaInitG_elab_cost env env off nE qaE qbE stE qzE m hm n hnE)
    (qclaInitG_R_count_parsed dim n)

/-- **`qclaInitP`'s full resource column**, same route. -/
theorem qclaInitP_R_count_parsed_holds (dim n : Nat) (env : VarEnv) (off : Nat)
    (nE qaE qbE stE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 3) env (Circ.call "qclaInitP" [nE, qaE, qbE, stE] m))
      cxInitPReq cxDefs 64 (cxCtx dim n) :=
  Meaning.SpecCost.intro
    (qclaInitP_elab_cost env env off nE qaE qbE stE m hm n hnE)
    (qclaInitP_R_count_parsed dim n)

/-- **`hadamards`'s full resource column**, same route. -/
theorem hadamards_R_count_parsed_holds (dim n : Nat) (env : VarEnv) (off : Nat)
    (baseE nE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 3) env (Circ.call "hadamards" [baseE, nE] m))
      cxHadamardsReq cxDefs 64 (cxCtx dim n) :=
  Meaning.SpecCost.intro
    (hadamards_elab_cost env env off baseE nE m hm n hnE)
    (hadamards_R_count_parsed dim n)

/-! ### §6d Anti-vacuity: the hypotheses are satisfiable, and at a non-degenerate point

Every theorem in §6c is hypothesised on `hm : m.isId = true` and `hnE : nE.eval env [] = n`.  Had
either been unsatisfiable the three columns above would be vacuous with the build green
(`unsatisfiable-hypothesis-passes-every-gate`).  The three lines below instantiate them at a
concrete, nonzero point — `n = 5` — so the welds are known to have an inhabitant, not merely a type.

**And the wire arguments had to move.**  The first draft used `qa=7, qb=13, st=2`, which an
audit showed violates `qclaInitG`'s own `requires`: at `st = 2` the a-register is `{7,9,11,13,15}`
and the b-register `{13,15,17,19,21}`, so `∀i<n.∀j<n. qa+st·i ≠ qb+st·j` fails at `(i,j) = (3,0)`
and `(4,1)` — the registers overlap.  Harmless for what these three lines prove (`specCostOK` never
reads `requires`, and the cost walk is index-blind), but a reader reusing them as evidence that the
gadget is meaningfully instantiable would have been misled.  The point below uses disjoint
registers, so the witness is admissible under the gadget's own precondition. -/

theorem qclaInitG_column_is_satisfiable :
    SpecCost [("n", 5)] []
      (elabAt cxGadgets [] (0 + 3) [("n", 5)]
        (Circ.call "qclaInitG" [.var "n", .lit 7, .lit 41, .lit 2, .lit 51] MapExpr.idM))
      cxInitGReq cxDefs 64 (cxCtx 64 5) :=
  qclaInitG_R_count_parsed_holds 64 5 [("n", 5)] 0 (.var "n") (.lit 7) (.lit 41) (.lit 2)
    (.lit 51) MapExpr.idM rfl rfl

theorem qclaInitP_column_is_satisfiable :
    SpecCost [("n", 5)] []
      (elabAt cxGadgets [] (0 + 3) [("n", 5)]
        (Circ.call "qclaInitP" [.var "n", .lit 7, .lit 41, .lit 2] MapExpr.idM))
      cxInitPReq cxDefs 64 (cxCtx 64 5) :=
  qclaInitP_R_count_parsed_holds 64 5 [("n", 5)] 0 (.var "n") (.lit 7) (.lit 41) (.lit 2)
    MapExpr.idM rfl rfl

theorem hadamards_column_is_satisfiable :
    SpecCost [("n", 5)] []
      (elabAt cxGadgets [] (0 + 3) [("n", 5)]
        (Circ.call "hadamards" [.lit 7, .var "n"] MapExpr.idM))
      cxHadamardsReq cxDefs 64 (cxCtx 64 5) :=
  hadamards_R_count_parsed_holds 64 5 [("n", 5)] 0 (.lit 7) (.var "n") MapExpr.idM rfl rfl

/-! ### §6e The negative control — `Circ.cost?` really does refuse an un-inlined call

The header says the `∃` in `SpecCost` is load-bearing because `Circ.cost?` is `none` on a
surviving `.call`.  That is asserted all over the tree; here it is checked, on this file's own
subject term.  At fuel `0` the elaborator leaves the call standing and the cost walk refuses —
so §6c's three theorems are evidence that **no `.call` survives** — not a consequence of the
definition being easy to satisfy.  They are not evidence of complete inlining; see §6b's sweep,
where fuel `1` prices correctly with the loop still rolled. -/

theorem qclaInitG_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt cxGadgets [] 0 env
        (Circ.call "qclaInitG" [.var "n", .lit 7, .lit 41, .lit 2, .lit 51] MapExpr.idM))
      = none := rfl

theorem qclaInitP_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt cxGadgets [] 0 env
        (Circ.call "qclaInitP" [.var "n", .lit 7, .lit 41, .lit 2] MapExpr.idM))
      = none := rfl

theorem hadamards_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt cxGadgets [] 0 env (Circ.call "hadamards" [.lit 7, .var "n"] MapExpr.idM))
      = none := rfl

/-- …and the other side of the same control, which keeps §6's header honest.  `3` is the fuel at
    which the elaborate is ground, **not** the least at which it prices: at two peels the leaf
    `CCX`s survive with symbolic wire indices and `Circ.costN?` charges them anyway, because it
    reads the constructor and never the index.  Measured here rather than asserted in prose. -/
theorem qclaInitG_prices_at_two_peels_with_symbolic_wires (env : VarEnv) :
    Circ.cost? env []
      (elabAt cxGadgets [] 2 env
        (Circ.call "qclaInitG" [.lit 5, .var "qa", .var "qb", .var "st", .var "qz"] MapExpr.idM))
      = some (initGCost 5) := rfl

/-! ## §7 Four more welded columns — the leaves the QCLA composites are built from

**These are not Draper columns, and saying so is the point.**  `log-adder.tex` states a
per-stage Toffoli count for exactly three things — the P-rounds (`:370`), the G-rounds (`:379`) and
the C-rounds (`:389`) — plus composite totals for the out-of-place adder (`:521-523`), the in-place
adder (`:601-603`) and the mod-2ⁿ adder (`:656-657`).  For `qclaSumOut` / `qclaSumIn` / `qclaNotB`
it quotes nothing: those gates exist in the paper only as steps folded into a composite
sum.  Inventing a per-stage split and calling it Draper's would be fabrication, so the three columns
below state our counts and are labelled as ours.

Their value is §8.  The refutation of `qclaInPlace`'s Clifford column is `6n` against Draper's
`6n − 7`, and `6n` is the sum of six of these leaves; proving each leaf welded turns that `6n` from
an assertion about a body into a machine-checked fact about the elaborated call.

Nothing new is derived.  Each is `Grover.cost_unrollAsc_const` at a different frozen leaf:
`xCtrlCost 1 = { cliff := 1 }` (CX, `FormalRV/QParam/GateLang/CostAndInstantiation.lean`), `xCtrlCost 0 = { cliff := 1 }` (X,
`:1677`) and `xCtrlCost 2 = { t := 7, toff := 1 }` (CCX, `:1679`). -/

/-! ### §7a The parse pins — `#eval`'d off the artifact -/

theorem qclaSumOut_resource_is_the_parse :
    cxSumOutReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0)
      , (ResKey.clifford, .var "n"), (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.depth, .lit 1), (ResKey.width, .var "n"), (ResKey.ops, .var "n")
      , (ResKey.qubits, .mul (.lit 2) (.var "n")) ] := rfl

theorem qclaSumIn_resource_is_the_parse :
    cxSumInReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0)
      , (ResKey.clifford, .var "n"), (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.depth, .lit 1), (ResKey.width, .var "n"), (ResKey.ops, .var "n")
      , (ResKey.qubits, .mul (.lit 2) (.var "n")) ] := rfl

theorem qclaNotB_resource_is_the_parse :
    cxNotBReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0)
      , (ResKey.clifford, .var "n"), (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.depth, .lit 1), (ResKey.width, .var "n"), (ResKey.ops, .var "n")
      , (ResKey.qubits, .var "n") ] := rfl

/-! ### §7b The cost witnesses -/

/-- `n` CNOTs. -/
def sumOutCost (n : Nat) : Cost := { cliff := n }
/-- `n` CNOTs. -/
def sumInCost (n : Nat) : Cost := { cliff := n }
/-- `n` `X`s — `xCtrlCost 0 = some { cliff := 1 }` (`FormalRV/QParam/GateLang/CostAndInstantiation.lean`). -/
def notBCost (n : Nat) : Cost := { cliff := n }
/-! ### §7c The spec half -/

theorem qclaSumOut_R_count_parsed (dim n : Nat) :
    specCostOK cxSumOutReq cxDefs 64 (cxCtx dim n) (sumOutCost n) := by
  intro key val hmem
  rw [qclaSumOut_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', sumOutCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', sumOutCost])
  · exact toI_of_natCast_eq (m := n) (by simp only [evalF_var', look_n, sumOutCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', sumOutCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', sumOutCost])
  · trivial
  · trivial
  · trivial
  · trivial

theorem qclaSumIn_R_count_parsed (dim n : Nat) :
    specCostOK cxSumInReq cxDefs 64 (cxCtx dim n) (sumInCost n) := by
  intro key val hmem
  rw [qclaSumIn_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', sumInCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', sumInCost])
  · exact toI_of_natCast_eq (m := n) (by simp only [evalF_var', look_n, sumInCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', sumInCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', sumInCost])
  · trivial
  · trivial
  · trivial
  · trivial

theorem qclaNotB_R_count_parsed (dim n : Nat) :
    specCostOK cxNotBReq cxDefs 64 (cxCtx dim n) (notBCost n) := by
  intro key val hmem
  rw [qclaNotB_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', notBCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', notBCost])
  · exact toI_of_natCast_eq (m := n) (by simp only [evalF_var', look_n, notBCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', notBCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', notBCost])
  · trivial
  · trivial
  · trivial
  · trivial

/-! ### §7d The `*_defines` pins — `rfl` against `cxGadgets`
(`qclaSumIn` reverses `qclaSumOut`'s two wire arguments — measured, not guessed). -/

theorem qclaSumOut_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaSumOut" = some d
      ∧ d.params = ["n", "qb", "st", "qz"]
      ∧ d.body =
          Circ.forRange "k" (.lit 0) (.var "n")
            (Circ.CX (GExpr.add (.var "qb") (GExpr.mul (.var "st") (.var "k")))
                     (GExpr.add (.var "qz") (.var "k"))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaSumIn_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaSumIn" = some d
      ∧ d.params = ["n", "qb", "st", "qz"]
      ∧ d.body =
          Circ.forRange "k" (.lit 0) (.var "n")
            (Circ.CX (GExpr.add (.var "qz") (.var "k"))
                     (GExpr.add (.var "qb") (GExpr.mul (.var "st") (.var "k")))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaNotB_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaNotB" = some d
      ∧ d.params = ["n", "qb", "st"]
      ∧ d.body =
          Circ.forRange "k" (.lit 0) (.var "n")
            (Circ.X (GExpr.add (.var "qb") (GExpr.mul (.var "st") (.var "k")))) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §7e The pricing lemmas — on the elaborated call, at polymorphic fuel `f + 3` -/

theorem qclaSumOut_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE qbE stE qzE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv : Nat)
    (hnE : nE.eval eenv aenv = nv) :
    (elabAt cxGadgets aenv (f + 3) eenv
        (Circ.call "qclaSumOut" [nE, qbE, stE, qzE] m)).costN? 0 lenv aenv
      = some (sumOutCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaSumOut_defines
  show (elabAt cxGadgets aenv (f + 2 + 1) eenv
    (Circ.call "qclaSumOut" [nE, qbE, stE, qzE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 2) eenv hfind
        [nE, qbE, stE, qzE] hm, hparams, hbody, show f + 2 = f + 1 + 1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt cxGadgets aenv (f + 1) (("k", (0 : Nat) + k) :: eenv)
        (Circ.CX (GExpr.add (.lit (qbE.eval eenv aenv))
                            (GExpr.mul (.lit (stE.eval eenv aenv)) (.var "k")))
                 (GExpr.add (.lit (qzE.eval eenv aenv)) (.var "k"))))
      (nE.eval eenv aenv - 0)).costN? 0 lenv aenv = _
  rw [Nat.sub_zero, hnE]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const lenv aenv 0
    { cliff := 1 } (fun k => rfl) _) ?_
  simp only [Option.some_inj, sumOutCost, Cost.mk.injEq]
  and_intros <;> omega

theorem qclaSumIn_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE qbE stE qzE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv : Nat)
    (hnE : nE.eval eenv aenv = nv) :
    (elabAt cxGadgets aenv (f + 3) eenv
        (Circ.call "qclaSumIn" [nE, qbE, stE, qzE] m)).costN? 0 lenv aenv
      = some (sumInCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaSumIn_defines
  show (elabAt cxGadgets aenv (f + 2 + 1) eenv
    (Circ.call "qclaSumIn" [nE, qbE, stE, qzE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 2) eenv hfind
        [nE, qbE, stE, qzE] hm, hparams, hbody, show f + 2 = f + 1 + 1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt cxGadgets aenv (f + 1) (("k", (0 : Nat) + k) :: eenv)
        (Circ.CX (GExpr.add (.lit (qzE.eval eenv aenv)) (.var "k"))
                 (GExpr.add (.lit (qbE.eval eenv aenv))
                            (GExpr.mul (.lit (stE.eval eenv aenv)) (.var "k")))))
      (nE.eval eenv aenv - 0)).costN? 0 lenv aenv = _
  rw [Nat.sub_zero, hnE]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const lenv aenv 0
    { cliff := 1 } (fun k => rfl) _) ?_
  simp only [Option.some_inj, sumInCost, Cost.mk.injEq]
  and_intros <;> omega

theorem qclaNotB_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE qbE stE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv : Nat)
    (hnE : nE.eval eenv aenv = nv) :
    (elabAt cxGadgets aenv (f + 3) eenv
        (Circ.call "qclaNotB" [nE, qbE, stE] m)).costN? 0 lenv aenv
      = some (notBCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaNotB_defines
  show (elabAt cxGadgets aenv (f + 2 + 1) eenv
    (Circ.call "qclaNotB" [nE, qbE, stE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 2) eenv hfind
        [nE, qbE, stE] hm, hparams, hbody, show f + 2 = f + 1 + 1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt cxGadgets aenv (f + 1) (("k", (0 : Nat) + k) :: eenv)
        (Circ.X (GExpr.add (.lit (qbE.eval eenv aenv))
                           (GExpr.mul (.lit (stE.eval eenv aenv)) (.var "k")))))
      (nE.eval eenv aenv - 0)).costN? 0 lenv aenv = _
  rw [Nat.sub_zero, hnE]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const lenv aenv 0
    { cliff := 1 } (fun k => rfl) _) ?_
  simp only [Option.some_inj, notBCost, Cost.mk.injEq]
  and_intros <;> omega

/-! ### §7f The columns, welded -/

theorem qclaSumOut_R_count_parsed_holds (dim n : Nat) (env : VarEnv) (off : Nat)
    (nE qbE stE qzE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 3) env (Circ.call "qclaSumOut" [nE, qbE, stE, qzE] m))
      cxSumOutReq cxDefs 64 (cxCtx dim n) :=
  Meaning.SpecCost.intro
    (qclaSumOut_elab_cost env env off nE qbE stE qzE m hm n hnE)
    (qclaSumOut_R_count_parsed dim n)

theorem qclaSumIn_R_count_parsed_holds (dim n : Nat) (env : VarEnv) (off : Nat)
    (nE qbE stE qzE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 3) env (Circ.call "qclaSumIn" [nE, qbE, stE, qzE] m))
      cxSumInReq cxDefs 64 (cxCtx dim n) :=
  Meaning.SpecCost.intro
    (qclaSumIn_elab_cost env env off nE qbE stE qzE m hm n hnE)
    (qclaSumIn_R_count_parsed dim n)

theorem qclaNotB_R_count_parsed_holds (dim n : Nat) (env : VarEnv) (off : Nat)
    (nE qbE stE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 3) env (Circ.call "qclaNotB" [nE, qbE, stE] m))
      cxNotBReq cxDefs 64 (cxCtx dim n) :=
  Meaning.SpecCost.intro
    (qclaNotB_elab_cost env env off nE qbE stE m hm n hnE)
    (qclaNotB_R_count_parsed dim n)

/-! ### §7g Anti-vacuity, at a nonzero point with registers the `requires` admits -/

theorem qclaSumOut_column_is_satisfiable :
    SpecCost [("n", 5)] []
      (elabAt cxGadgets [] (0 + 3) [("n", 5)]
        (Circ.call "qclaSumOut" [.var "n", .lit 7, .lit 2, .lit 41] MapExpr.idM))
      cxSumOutReq cxDefs 64 (cxCtx 64 5) :=
  qclaSumOut_R_count_parsed_holds 64 5 [("n", 5)] 0 (.var "n") (.lit 7) (.lit 2) (.lit 41)
    MapExpr.idM rfl rfl

theorem qclaSumIn_column_is_satisfiable :
    SpecCost [("n", 5)] []
      (elabAt cxGadgets [] (0 + 3) [("n", 5)]
        (Circ.call "qclaSumIn" [.var "n", .lit 7, .lit 2, .lit 41] MapExpr.idM))
      cxSumInReq cxDefs 64 (cxCtx 64 5) :=
  qclaSumIn_R_count_parsed_holds 64 5 [("n", 5)] 0 (.var "n") (.lit 7) (.lit 2) (.lit 41)
    MapExpr.idM rfl rfl

theorem qclaNotB_column_is_satisfiable :
    SpecCost [("n", 5)] []
      (elabAt cxGadgets [] (0 + 3) [("n", 5)]
        (Circ.call "qclaNotB" [.var "n", .lit 7, .lit 2] MapExpr.idM))
      cxNotBReq cxDefs 64 (cxCtx 64 5) :=
  qclaNotB_R_count_parsed_holds 64 5 [("n", 5)] 0 (.var "n") (.lit 7) (.lit 2)
    MapExpr.idM rfl rfl

/-! ## §8 The QCLA composite columns

The QCLA `resource` lines in `CainXu2026.prog` are Draper's closed forms (`log-adder.tex`), and the
circuit follows Draper: `qclaOutOfPlace` runs the propagate step from `i = 1` (`qclaInitP(n - 1, …)`) and
repairs `Z[0]` with a single `CX`, and `qclaInPlace` follows `mod-2n-sec`, with the carry circuit at
width `n − 1`. The columns are proved by `qclaCarry_R_count_parsed_holds`
(`Loops/CarryTree.lean`), `qclaOutOfPlace_R_count_parsed_holds` (`Loops/OutOfPlace.lean`) and
`qclaInPlace_R_count_parsed_holds` (`Loops/InPlace.lean`). As in §5, `depth`, `width`, `ops` and `qubits`
are `True` under `specCostOK`. -/

/-! ## §9 Two more welded columns — `cuccaroMAJ`, `cuccaroUMA`

**These are not Draper columns either, and the reason differs from §7's.**  §7's four leaves are
QCLA stages Draper folds into a composite sum.  These two are not in `log-adder.tex` at all:
they are the ripple adder Cain–Xu's substitution *replaces* — retained because the coset
preparation still adds at register width, not in runway pieces.  Both state our counts.

Why they are worth proving anyway.  `cuccaroMAJ`/`cuccaroUMA` are the first straight-line bodies in
this file (`CX ⨾ CX ⨾ CCX`), so they exercise `elab_seq` rather than `elab_forRange`, and they are the
leaves of `relocAdder` → `mulInPlaceConst` → `cosetPrepFromZero` → the program column. -/

/-! ### §9a The parse pins — `#eval`'d off the artifact

`cuccaroMAJ`/`cuccaroUMA` write **ten** keys, not nine: they are the only blocks in the file
carrying `toffdepth`.  A nine-long `rcases` chain would not close, and pinning the list is what makes
that visible instead of mysterious. -/

theorem cuccaroMAJ_resource_is_the_parse :
    cxMAJReq.resource =
      [ (ResKey.toffoli, .lit 1), (ResKey.t, .lit 7)
      , (ResKey.clifford, .lit 2), (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.depth, .lit 3), (ResKey.toffdepth, .lit 1), (ResKey.width, .lit 1)
      , (ResKey.ops, .lit 3), (ResKey.qubits, .lit 3) ] := rfl

theorem cuccaroUMA_resource_is_the_parse :
    cxUMAReq.resource =
      [ (ResKey.toffoli, .lit 1), (ResKey.t, .lit 7)
      , (ResKey.clifford, .lit 2), (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.depth, .lit 3), (ResKey.toffdepth, .lit 1), (ResKey.width, .lit 1)
      , (ResKey.ops, .lit 3), (ResKey.qubits, .lit 3) ] := rfl

/-! ### §9b The cost witnesses -/

/-- `CX ⨾ CX ⨾ CCX`: `xCtrlCost 1 = { cliff := 1 }` twice and `xCtrlCost 2 = { t := 7, toff := 1 }`. -/
def majCost : Cost := { t := 7, toff := 1, cliff := 2 }
/-- `CCX ⨾ CX ⨾ CX` — the same multiset in the other order, hence the same vector. -/
def umaCost : Cost := { t := 7, toff := 1, cliff := 2 }
/-! ### §9c The spec half -/

theorem cuccaroMAJ_R_count_parsed (dim n : Nat) :
    specCostOK cxMAJReq cxDefs 64 (cxCtx dim n) majCost := by
  intro key val hmem
  rw [cuccaroMAJ_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 1) (by simp [evalF_lit', majCost])
  · exact toI_of_natCast_eq (m := 7) (by simp [evalF_lit', majCost])
  · exact toI_of_natCast_eq (m := 2) (by simp [evalF_lit', majCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', majCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', majCost])
  · trivial   -- depth     : not constrained by `specCostOK`
  · trivial   -- toffdepth : ditto
  · trivial   -- width     : ditto
  · trivial   -- ops       : ditto
  · trivial   -- qubits    : ditto

theorem cuccaroUMA_R_count_parsed (dim n : Nat) :
    specCostOK cxUMAReq cxDefs 64 (cxCtx dim n) umaCost := by
  intro key val hmem
  rw [cuccaroUMA_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 1) (by simp [evalF_lit', umaCost])
  · exact toI_of_natCast_eq (m := 7) (by simp [evalF_lit', umaCost])
  · exact toI_of_natCast_eq (m := 2) (by simp [evalF_lit', umaCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', umaCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', umaCost])
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial

/-! ### §9d The `*_defines` pins — `rfl` against `cxGadgets` -/

theorem cuccaroMAJ_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "cuccaroMAJ" = some d
      ∧ d.params = ["a", "b", "cin"]
      ∧ d.body =
          Circ.seq (Circ.CX (.var "cin") (.var "b"))
            (Circ.seq (Circ.CX (.var "cin") (.var "a"))
              (Circ.CCX (.var "a") (.var "b") (.var "cin"))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem cuccaroUMA_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "cuccaroUMA" = some d
      ∧ d.params = ["a", "b", "cin"]
      ∧ d.body =
          Circ.seq (Circ.CCX (.var "a") (.var "b") (.var "cin"))
            (Circ.seq (Circ.CX (.var "cin") (.var "a"))
              (Circ.CX (.var "a") (.var "b"))) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §9e The pricing lemmas — on the elaborated call

The fuel is `f + 4`, not §6's `f + 3`, and the extra peel is real: these bodies are three levels
deep (`call` → `seq` → `seq` → leaf for the Cuccaro pair, `call` → `seq` → `forRange` → leaf for the
fan-out) where §6's are two.  `f + 4` is the budget at which the elaborate is fully ground. -/

theorem cuccaroMAJ_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (aE bE cinE : GExpr) (m : MapExpr) (hm : m.isId = true) :
    (elabAt cxGadgets aenv (f + 4) eenv
        (Circ.call "cuccaroMAJ" [aE, bE, cinE] m)).costN? 0 lenv aenv
      = some majCost := by
  obtain ⟨d, hfind, hparams, hbody⟩ := cuccaroMAJ_defines
  show (elabAt cxGadgets aenv (f + 3 + 1) eenv
    (Circ.call "cuccaroMAJ" [aE, bE, cinE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 3) eenv hfind [aE, bE, cinE] hm,
      hparams, hbody]
  rfl

theorem cuccaroUMA_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (aE bE cinE : GExpr) (m : MapExpr) (hm : m.isId = true) :
    (elabAt cxGadgets aenv (f + 4) eenv
        (Circ.call "cuccaroUMA" [aE, bE, cinE] m)).costN? 0 lenv aenv
      = some umaCost := by
  obtain ⟨d, hfind, hparams, hbody⟩ := cuccaroUMA_defines
  show (elabAt cxGadgets aenv (f + 3 + 1) eenv
    (Circ.call "cuccaroUMA" [aE, bE, cinE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 3) eenv hfind [aE, bE, cinE] hm,
      hparams, hbody]
  rfl

/-! ### §9f The columns, welded -/

theorem cuccaroMAJ_R_count_parsed_holds (dim n : Nat) (env : VarEnv) (off : Nat)
    (aE bE cinE : GExpr) (m : MapExpr) (hm : m.isId = true) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 4) env (Circ.call "cuccaroMAJ" [aE, bE, cinE] m))
      cxMAJReq cxDefs 64 (cxCtx dim n) :=
  Meaning.SpecCost.intro
    (cuccaroMAJ_elab_cost env env off aE bE cinE m hm)
    (cuccaroMAJ_R_count_parsed dim n)

theorem cuccaroUMA_R_count_parsed_holds (dim n : Nat) (env : VarEnv) (off : Nat)
    (aE bE cinE : GExpr) (m : MapExpr) (hm : m.isId = true) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 4) env (Circ.call "cuccaroUMA" [aE, bE, cinE] m))
      cxUMAReq cxDefs 64 (cxCtx dim n) :=
  Meaning.SpecCost.intro
    (cuccaroUMA_elab_cost env env off aE bE cinE m hm)
    (cuccaroUMA_R_count_parsed dim n)

/-! ### §9g Anti-vacuity, at a nonzero point with wires the `requires` admits -/

theorem cuccaroMAJ_column_is_satisfiable :
    SpecCost [("n", 5)] []
      (elabAt cxGadgets [] (0 + 4) [("n", 5)]
        (Circ.call "cuccaroMAJ" [.lit 7, .lit 8, .lit 9] MapExpr.idM))
      cxMAJReq cxDefs 64 (cxCtx 64 5) :=
  cuccaroMAJ_R_count_parsed_holds 64 5 [("n", 5)] 0 (.lit 7) (.lit 8) (.lit 9) MapExpr.idM rfl

theorem cuccaroUMA_column_is_satisfiable :
    SpecCost [("n", 5)] []
      (elabAt cxGadgets [] (0 + 4) [("n", 5)]
        (Circ.call "cuccaroUMA" [.lit 7, .lit 8, .lit 9] MapExpr.idM))
      cxUMAReq cxDefs 64 (cxCtx 64 5) :=
  cuccaroUMA_R_count_parsed_holds 64 5 [("n", 5)] 0 (.lit 7) (.lit 8) (.lit 9) MapExpr.idM rfl

/-! ### §9h The negative controls -/

theorem cuccaroMAJ_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt cxGadgets [] 0 env (Circ.call "cuccaroMAJ" [.lit 7, .lit 8, .lit 9] MapExpr.idM))
      = none := rfl

end FormalRV.Audit.CainXu2026.ResourceProof
