/-
  FormalRV.Audit.CainXu2026.ResourceProof — ★★★★★ **CAIN–XU's `resource` COLUMN, GADGET BY GADGET.**

  ⚠ REBUILD MARKER: a `.prog` edit does NOT invalidate this olean.  After editing
  `80_CainXu2026.prog`, change THIS file (not just `touch` it: lake hashes content) or the
  constants below silently keep the OLD parse.

  ## ★★★ THE CANONICAL PATH, AND NOTHING ELSE

  Every theorem here is one of exactly two shapes, both already in the tree:

    `specCostOK <parsedReq> cxDefs 64 <ctx> <cost>`     -- the parsed `resource` block holds of a cost
    `SpecCost env aenv <circ> <parsedReq> cxDefs 64 <ctx>`  -- …AND the circuit prices to it

  The second is `QParamCompose.lean`'s **welded** judgment,
  `∃ cost, Circ.cost? env aenv circ = some cost ∧ specCostOK …`.  ⚠⚠ THE `∃` IS LOAD-BEARING:
  `Circ.cost?` is `none` on any un-inlined `.call`, so a `∀`-shaped wrapper is satisfied by a
  program that REFUSES TO PRICE.  `MeasAdderParsed.lean` records that trap; do not restate the
  column without the weld.

  ## ★★ WHAT IS REUSED — the lane supplies no calculus of its own

  `SpecCost.intro` / `.seq` / `.unrollAsc` / `.conseq` (`QParamCompose.lean` §3) are the whole
  composition story, and they mention no lane: `p`, `q`, the blocks, the environment and the
  context are all arbitrary.  A lane's ONLY input is `ResourceSum` / `ResourceScale` — arithmetic
  facts about what two or three parsed lines READ TO, discharged by `push_cast`/`omega`.
  ⇒ nothing in this file re-derives a cost walk, a loop rule, or a sequence rule.

  ## ⚠⚠ NINE KEYS, NOT FIVE — and only five are constrained

  `30_MeasAdder.prog` writes five `resource` keys; **Cain–Xu writes nine** (`toffoli t clifford rot
  meas depth width ops qubits`), so every `rcases` chain below is nine long.  `specCostOK`
  constrains only the first five — `depth`/`width`/`ops`/`qubits` are `True` — which is why each
  proof ends in four `trivial`s.  ★ That asymmetry is `speccostok-checks-five-of-ten-reskeys`, and
  it is the honest reading: **this file does NOT prove the depth, width, ops or qubit columns.**

  ## ★ THE NUMBERS WERE CHECKED AGAINST THE FROZEN LEAF COSTS BEFORE BEING WRITTEN

  `xCtrlCost 2 = some { t := 7, toff := 1 }` (`GateLang.lean:2081`, FROZEN) and
  `xCtrlCost 1 = hCtrlCost 0 = some { cliff := 1 }` (`:2078`, `:2084`).  A body of `n` `CCX`s
  therefore costs `{ t := 7*n, toff := n }`, which is exactly what `qclaInitG`'s shipped line says
  (`toffoli: n, t: 7*n`).  The spec was not adjusted to fit a proof; it already agreed.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.CainXu2026.ProgramProof
import FormalRV.QParamSpec.QParamBinding
import FormalRV.QParamSpec.QParamEval
import FormalRV.QParamSpec.QParamCompose

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.ResourceProof

-- ⚠ `Binding` is the one that carries `ctxOf`; without it `cxCtx` below elaborates to an
--   `autoImplicit` and the whole file type-checks about nothing.  That is why
--   `autoImplicit` is OFF above — the same guard `MeasAdderGadgets.lean` sets, for the same reason.
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.CainXu2026.ProgramProof

/-! ## §1 THE CONTEXT

⚠ Built from the PROGRAM's block (`cxTopReq`), as every lane does, because `ctxOf` reads the
`q:` width off the block it is given.  ★ It is sound to use it for the gadgets below for a reason
worth stating rather than assuming: `ctxOf` sets `rbase` to that width, and
`gadget-slot-base-is-added-twice-by-the-spec-reader` records that this is WRONG for a gadget that
owns records — but every gadget proved in this file has `meas: 0` and no `c[…]` in its spec, so no
`Space.c` band is ever read and the `rbase` value cannot matter.  **Do not copy this context to a
MEASURING gadget without re-reading that memory.** -/
noncomputable def cxCtx (dim n : Nat) : Ctx :=
  ctxOf cxTopReq dim [("n", n)]

theorem cxCtx_vars (dim n : Nat) :
    (cxCtx dim n).vars = [("dim", ((dim : ℕ) : ℂ)), ("n", ((n : ℕ) : ℂ))] := rfl

theorem look_n (dim n : Nat) : (cxCtx dim n).lookupVar "n" = ((n : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtx_vars]

/-! ## §2 ★★★ THE PARSE PINS

⚠ `rfl` against the PARSE, so a drifting `.prog` moves these lines rather than silently changing
what the column below is about.  ★ Every list here was `#eval`'d off the artifact before it was
written down (`scripts/ProbeCainXuResource.lean`) — an obligation's shape is the parse, and a
hand-written list that merely looks right will not close by `rfl`. -/

theorem qclaInitG_resource_is_the_parse :
    cxInitGReq.resource =
      [ (ResKey.toffoli, .var "n"), (ResKey.t, .mul (.lit 7) (.var "n"))
      , (ResKey.clifford, .lit 0), (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.depth, .lit 1), (ResKey.width, .var "n"), (ResKey.ops, .var "n")
      , (ResKey.qubits, .mul (.lit 3) (.var "n")) ] := rfl

theorem qclaInitP_resource_is_the_parse :
    cxInitPReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0)
      , (ResKey.clifford, .var "n"), (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.depth, .lit 1), (ResKey.width, .var "n"), (ResKey.ops, .var "n")
      , (ResKey.qubits, .mul (.lit 2) (.var "n")) ] := rfl

theorem hadamards_resource_is_the_parse :
    cxHadamardsReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0)
      , (ResKey.clifford, .var "n"), (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.depth, .lit 1), (ResKey.width, .var "n"), (ResKey.ops, .var "n")
      , (ResKey.qubits, .var "n") ] := rfl

/-! ## §3 THE COST WITNESSES — read off the FROZEN leaf costs, not invented -/

/-- `n` Toffolis: `xCtrlCost 2 = { t := 7, toff := 1 }`, `n` times. -/
def initGCost (n : Nat) : Cost := { t := 7 * n, toff := n }

/-- `n` CNOTs: `xCtrlCost 1 = { cliff := 1 }`, `n` times. -/
def initPCost (n : Nat) : Cost := { cliff := n }

/-- `n` Hadamards: `hCtrlCost 0 = { cliff := 1 }`, `n` times. -/
def hadamardsCost (n : Nat) : Cost := { cliff := n }

/-! ## §4 ★★★★★ THE COLUMNS — the parsed `resource` block HOLDS of the cost

Each is `specCostOK <the parsed block> cxDefs 64 <ctx> <cost>`: the obligation is the artifact's
own line, read off disk by `qparmspec_def`, never restated here. -/

/-- ★★★★ **`qclaInitG`'s `resource` COLUMN HOLDS.**  The Toffoli and T entries carry the content;
the four layering keys are `specCostOK`-`True` and are NOT proved. -/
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

/-- ★★★ **`qclaInitP`'s `resource` COLUMN HOLDS.** -/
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

/-- ★★★ **`hadamards`'s `resource` COLUMN HOLDS.**  ⚠ Same COST as `qclaInitP` and a DIFFERENT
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

/-! ## §5 ⚠⚠ WHAT IS **NOT** PROVED HERE, SAID PLAINLY

★ §4 is the SPEC half: the artifact's own `resource` line evaluates to the stated cost.  It is a
statement about the parsed BLOCK.

⚠ ON ITS OWN IT IS NOT WELDED TO THE CIRCUIT.  The full column is `SpecCost`, i.e.
`∃ cost, Circ.cost? env aenv <the elaborated gadget call> = some cost ∧ specCostOK …`, and the weld
is what makes the column a fact about the PROGRAM rather than about a list of `SExpr`s.
`SpecCost.intro` closes it from §4 plus one pricing lemma per gadget — **§6 does all three**, and
§4's lemmas are consumed there verbatim rather than restated.

⚠ AND `depth` / `width` / `ops` / `qubits` ARE NOT PROVED BY ANY OF IT: `specCostOK` reads them as
`True`.  `depth` is `specLayeringOK`'s key (`MeasAdderParsed.ma_R_depth_parsed_holds` is the
worked example); the other three have no checker in the tree today. -/

/-! ## §6 ★★★★★★ **THE WELD — THE SUBJECT IS THE ELABORATED CALL, NOT A LOOK-ALIKE**

⚠⚠⚠ **READ `MeasAdderGadgets.lean` §7 BEFORE TOUCHING THIS SECTION.**  That section is a
RETRACTION: a genuine `SpecCost` was proved for a HAND-BUILT `⨾`-composite against a parsed block
and advertised as the gadget's column.  It was not — *"the rules and the arithmetic are real, the
SUBJECT is not the gadget"* — and the refutation turned on FUEL: the fuel triple the hand-built
term used cannot arise from any elaboration of the gadget.

★ So the subject of every `SpecCost` below is literally

    `elabAt cxGadgets [] (off + 3) env (Circ.call "qclaInitG" [args] m)`

— the parse `cxGadgets` (from `80_CainXu2026.prog`), the gadget's own NAME, and `elabAt`'s own
call rule.  Nothing is hand-assembled: the body is reached by `FormalRV.QParam.elab_call_idM`
applied to a `*_defines` pin that is `rfl` against the parse, so a `.prog` edit that changes the
loop moves these lines instead of leaving them true about a stale circuit.

## ★ THE FUEL IS `off + 3`, POLYMORPHIC IN `off`

`elabAt` spends exactly one unit per peel and each of these three gadgets is a two-level term:
`call` (1) → `forRange` (1) → leaf `CCX`/`CX`/`H` (1).  ⇒ **three**, the budget at which the
elaborate is fully GROUND, and `off` is free — which is what lets these lemmas be fed to
`SpecCost.seq` at whatever a caller's own peels leave.  That is the shape
`MeasAdderResource.lean`'s `*_elab_cost` lemmas have, and the reason §7's `(10, 3, 16)` was
diagnosable as impossible in the first place.

⚠⚠ **`3` IS NOT THE MINIMUM AT WHICH THE COST WALK SUCCEEDS — AND THE MINIMUM IS `1`, NOT `2`.**
An audit measured the sweep on this file's own subject term and an earlier draft of this paragraph
was still wrong:

    fuel=0  cost? = none                    ground=false  leaves=1
    fuel=1  cost? = some {t:=35, toff:=5}   ground=false  leaves=1   ← already the RIGHT number
    fuel=2  cost? = some {t:=35, toff:=5}   ground=false  leaves=5
    fuel=3  cost? = some {t:=35, toff:=5}   ground=TRUE   leaves=5   (= fuel 64)

At fuel `1` the term is still a single un-unrolled `forRange` node and the walk prices it
correctly anyway, because `Circ.costN?` reads the CONSTRUCTOR and the loop arm folds the bound.
⇒ `3` is the fuel at which the elaborate is fully GROUND — the property a composing caller wants
— and nothing weaker should be read into it.

## ★★ WHAT IS REUSED

`FormalRV.QParamSpec.Grover.cost_unrollAsc_const` — the loop rule for a CONSTANT cell, in the
`unrollAsc` form `elabAt` actually produces.  It is exactly what
`MeasAdderResource.finalCxCascade_elab_cost` reaches for, and `finalCxCascade`'s body
(`for i < n: CX(3i, 3i+1)`) is structurally the same object as `qclaInitP`'s and `hadamards`'s;
`qclaInitG` differs only in the leaf.  No loop rule, no sequence rule and no leaf cost is
re-derived here. -/

open FormalRV.QParam (elabAt)

/-! ### §6a THE `*_defines` PINS — `rfl` AGAINST `cxGadgets`

⚠ Each body below was `#eval`'d off the parse (`scripts/ProbeCainXuBodies.lean`) before it was
written down.  `qz + k + 1` really does parse LEFT-associated as `(qz + k) + 1`, and a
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

/-! ### §6b THE PRICING LEMMAS — `hprice`, on the ELABORATED CALL

⚠ `eenv` is the ELABORATION environment and `lenv` the one the cost walk reads; they are kept
independent for the same reason `MeasAdderResource.lean` §R2 keeps them so — a caller's loop
elaborates a cell under an extended environment and prices it under its own.

★ The ARGUMENTS are universally quantified `GExpr`s and only the FIRST is constrained
(`hnE : nE.eval eenv aenv = nv`).  That is not laxity, it is measured content: `Circ.costN?`
prices by CONSTRUCTOR and never by wire index, so the placement arguments `qa`, `qb`, `st`, `qz`
cannot move the vector.  A hypothesis pinning them would have hidden that. -/

/-- ★★★★ **`qclaInitG`'s ELABORATED CALL COSTS `initGCost n = { t := 7n, toff := n }`.**
    `n` trips of one `CCX`, and `xCtrlCost 2 = some { t := 7, toff := 1 }` is FROZEN
    (`GateLang.lean:2081`) — the leaf cost is quoted, not re-derived.

    ★★★ **RETROFITTED 2026-08-24 ONTO `Grover.cost_call_forRange_const`** — the ONE named consumer
    proving that rule usable.  The `call → forRange → leaf` descent (a `show` at `f+2+1`, the
    `elab_call_idM` rewrite, the `Circ.substE` `simp`, a second `show` transcribing the unrolled
    cell, `Nat.sub_zero`) is no longer written here; what is left is exactly the two lane facts —
    `hsub`, the gadget's own substituted body, and `fun k => rfl`, the leaf's price.  The STATEMENT
    is unchanged, so `qclaInitG_R_count_parsed_holds` and `qclaInitG_column_is_satisfiable` are
    untouched.  ⚠ The six sibling lemmas below are DELIBERATELY left in the old style: they belong
    to lanes other agents are editing concurrently, and one retrofit is what the rule needs to be
    proved usable. -/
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
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_call_forRange_const
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 1) hfind
    [nE, qaE, qbE, stE, qzE] hm rfl hsub { t := 7, toff := 1 } nv
    (by simpa using hnE) (fun k => rfl)) ?_
  simp only [Option.some_inj, initGCost, Cost.mk.injEq]
  and_intros <;> omega

/-- ★★★ **`qclaInitP`'s ELABORATED CALL COSTS `initPCost n = { cliff := n }`.**
    `xCtrlCost 1 = some { cliff := 1 }` (`GateLang.lean:2078`, FROZEN). -/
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
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_unrollAsc_const lenv aenv 0
    { cliff := 1 } (fun k => rfl) _) ?_
  simp only [Option.some_inj, initPCost, Cost.mk.injEq]
  and_intros <;> omega

/-- ★★★ **`hadamards`'s ELABORATED CALL COSTS `hadamardsCost n = { cliff := n }`.**
    `hCtrlCost 0 = some { cliff := 1 }` (`GateLang.lean:2084`, FROZEN).  ⚠ Same COST as
    `qclaInitP` and a DIFFERENT circuit — the two are welded to different parsed blocks below. -/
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
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_unrollAsc_const lenv aenv 0
    { cliff := 1 } (fun k => rfl) _) ?_
  simp only [Option.some_inj, hadamardsCost, Cost.mk.injEq]
  and_intros <;> omega

/-! ### §6c ★★★★★★ THE COLUMNS, WELDED

`SpecCost.intro (hprice) (hblock)` — §6b supplies `hprice` about the ELABORATED CALL, §4 supplies
`hblock` about the PARSED BLOCK, and neither is restated.  `Circ.cost? env aenv c` is
`c.costN? 0 env aenv` by `rfl` (`GateLang.lean:2048`), which is why §6b's lemmas apply directly.

⚠⚠ THE `∃` IN `SpecCost` IS LOAD-BEARING and it is DISCHARGED, not assumed: `Circ.cost?` is `none`
on any surviving `.call`, so a `some` here says **NO `.call` SURVIVED THE ELABORATION**.

⚠ AND THAT IS ALL IT SAYS — an earlier draft of this line claimed it witnessed COMPLETE INLINING,
which is false: at fuel `1` the walk already returns the right cost while the body is still an
un-unrolled `forRange` (§6a's sweep).  Complete inlining at `off + 3` is true and measured, but it
is NOT what the `∃` witnesses. -/

/-- ★★★★★★ **`qclaInitG`'s FULL RESOURCE COLUMN.**  The subject is the elaboration of the CALL
    `qclaInitG(nE, qaE, qbE, stE, qzE)` against the parse of `80_CainXu2026.prog`; the obligation is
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

/-- ★★★★★ **`qclaInitP`'s FULL RESOURCE COLUMN**, same route. -/
theorem qclaInitP_R_count_parsed_holds (dim n : Nat) (env : VarEnv) (off : Nat)
    (nE qaE qbE stE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 3) env (Circ.call "qclaInitP" [nE, qaE, qbE, stE] m))
      cxInitPReq cxDefs 64 (cxCtx dim n) :=
  Meaning.SpecCost.intro
    (qclaInitP_elab_cost env env off nE qaE qbE stE m hm n hnE)
    (qclaInitP_R_count_parsed dim n)

/-- ★★★★★ **`hadamards`'s FULL RESOURCE COLUMN**, same route. -/
theorem hadamards_R_count_parsed_holds (dim n : Nat) (env : VarEnv) (off : Nat)
    (baseE nE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 3) env (Circ.call "hadamards" [baseE, nE] m))
      cxHadamardsReq cxDefs 64 (cxCtx dim n) :=
  Meaning.SpecCost.intro
    (hadamards_elab_cost env env off baseE nE m hm n hnE)
    (hadamards_R_count_parsed dim n)

/-! ### §6d ⚠ ANTI-VACUITY: THE HYPOTHESES ARE SATISFIABLE, AND AT A NON-DEGENERATE POINT

Every theorem in §6c is hypothesised on `hm : m.isId = true` and `hnE : nE.eval env [] = n`.  Had
either been unsatisfiable the three columns above would be vacuous with the build green
(`unsatisfiable-hypothesis-passes-every-gate`).  The three lines below instantiate them at a
concrete, NONZERO point — `n = 5` — so the welds are known to have an inhabitant, not merely a type.

⚠⚠ **AND THE WIRE ARGUMENTS HAD TO MOVE.**  The first draft used `qa=7, qb=13, st=2`, which an
audit showed VIOLATES `qclaInitG`'s own `requires`: at `st = 2` the a-register is `{7,9,11,13,15}`
and the b-register `{13,15,17,19,21}`, so `∀i<n.∀j<n. qa+st·i ≠ qb+st·j` fails at `(i,j) = (3,0)`
and `(4,1)` — the registers OVERLAP.  Harmless for what these three lines prove (`specCostOK` never
reads `requires`, and the cost walk is index-blind), but a reader reusing them as evidence that the
gadget is meaningfully instantiable would have been misled.  ★ The point below uses DISJOINT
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

/-! ### §6e ⚠⚠ THE NEGATIVE CONTROL — `Circ.cost?` REALLY DOES REFUSE AN UN-INLINED CALL

★ The header says the `∃` in `SpecCost` is load-bearing because `Circ.cost?` is `none` on a
surviving `.call`.  That is asserted all over the tree; here it is CHECKED, on this file's own
subject term.  At fuel `0` the elaborator leaves the call standing and the cost walk refuses —
so §6c's three theorems are evidence that **no `.call` survives** — not a consequence of the
definition being easy to satisfy.  ⚠ They are NOT evidence of complete inlining; see §6b's sweep,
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

/-- ⚠ …AND THE OTHER SIDE OF THE SAME CONTROL, WHICH KEEPS §6's HEADER HONEST.  `3` is the fuel at
    which the elaborate is GROUND, **not** the least at which it prices: at TWO peels the leaf
    `CCX`s survive with symbolic wire indices and `Circ.costN?` charges them anyway, because it
    reads the CONSTRUCTOR and never the index.  Measured here rather than asserted in prose. -/
theorem qclaInitG_prices_at_two_peels_with_symbolic_wires (env : VarEnv) :
    Circ.cost? env []
      (elabAt cxGadgets [] 2 env
        (Circ.call "qclaInitG" [.lit 5, .var "qa", .var "qb", .var "st", .var "qz"] MapExpr.idM))
      = some (initGCost 5) := rfl

/-! ## §7 ★★★ FOUR MORE WELDED COLUMNS — the leaves the QCLA composites are built from

⚠⚠ **THESE ARE NOT DRAPER COLUMNS, AND SAYING SO IS THE POINT.**  `log-adder.tex` states a
per-stage Toffoli count for exactly three things — the P-rounds (`:370`), the G-rounds (`:379`) and
the C-rounds (`:389`) — plus composite totals for the out-of-place adder (`:521-523`), the in-place
adder (`:601-603`) and the mod-2ⁿ adder (`:656-657`).  For `qclaSumOut` / `qclaSumIn` / `qclaNotB` /
`qclaMask` it quotes NOTHING: those gates exist in the paper only as steps folded into a composite
sum.  Inventing a per-stage split and calling it Draper's would be fabrication, so the four columns
below state OUR counts and are labelled as ours.

★ Their value is §8.  The refutation of `qclaInPlace`'s Clifford column is `6n` against Draper's
`6n − 7`, and `6n` is the sum of six of these leaves; proving each leaf welded turns that `6n` from
an assertion about a body into a machine-checked fact about the elaborated call.

★★ NOTHING NEW IS DERIVED.  Each is `Grover.cost_unrollAsc_const` at a different frozen leaf:
`xCtrlCost 1 = { cliff := 1 }` (CX, `GateLang.lean:1678`), `xCtrlCost 0 = { cliff := 1 }` (X,
`:1677`) and `xCtrlCost 2 = { t := 7, toff := 1 }` (CCX, `:1679`). -/

/-! ### §7a THE PARSE PINS — `#eval`'d off the artifact (`scripts/ProbeCainXuResource.lean`) -/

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

theorem qclaMask_resource_is_the_parse :
    cxMaskReq.resource =
      [ (ResKey.toffoli, .var "n"), (ResKey.t, .mul (.lit 7) (.var "n"))
      , (ResKey.clifford, .lit 0), (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.depth, .lit 1), (ResKey.width, .var "n"), (ResKey.ops, .var "n")
      , (ResKey.qubits, .mul (.lit 3) (.var "n")) ] := rfl

/-! ### §7b THE COST WITNESSES -/

/-- `n` CNOTs. -/
def sumOutCost (n : Nat) : Cost := { cliff := n }
/-- `n` CNOTs. -/
def sumInCost (n : Nat) : Cost := { cliff := n }
/-- `n` `X`s — `xCtrlCost 0 = some { cliff := 1 }` (`GateLang.lean:1677`). -/
def notBCost (n : Nat) : Cost := { cliff := n }
/-- `n` Toffolis. -/
def maskCost (n : Nat) : Cost := { t := 7 * n, toff := n }

/-! ### §7c THE SPEC HALF -/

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

theorem qclaMask_R_count_parsed (dim n : Nat) :
    specCostOK cxMaskReq cxDefs 64 (cxCtx dim n) (maskCost n) := by
  intro key val hmem
  rw [qclaMask_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := n) (by simp only [evalF_var', look_n, maskCost])
  · refine toI_of_natCast_eq (m := 7 * n) ?_
    simp only [evalF_mul', evalF_var', evalF_lit', look_n, maskCost]; push_cast; ring
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', maskCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', maskCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', maskCost])
  · trivial
  · trivial
  · trivial
  · trivial

/-! ### §7d THE `*_defines` PINS — `rfl` against `cxGadgets`
(`scripts/ProbeCainXuBodies.lean`; ⚠ `qclaSumIn` reverses `qclaSumOut`'s two wire arguments and
`qclaMask`'s FIRST control is unstrided — both measured, neither guessed). -/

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

theorem qclaMask_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaMask" = some d
      ∧ d.params = ["n", "qcat", "qa", "st", "qm"]
      ∧ d.body =
          Circ.forRange "k" (.lit 0) (.var "n")
            (Circ.CCX (GExpr.add (.var "qcat") (.var "k"))
                      (GExpr.add (.var "qa") (GExpr.mul (.var "st") (.var "k")))
                      (GExpr.add (.var "qm") (GExpr.mul (.var "st") (.var "k")))) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §7e THE PRICING LEMMAS — on the ELABORATED CALL, at polymorphic fuel `f + 3` -/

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
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_unrollAsc_const lenv aenv 0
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
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_unrollAsc_const lenv aenv 0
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
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_unrollAsc_const lenv aenv 0
    { cliff := 1 } (fun k => rfl) _) ?_
  simp only [Option.some_inj, notBCost, Cost.mk.injEq]
  and_intros <;> omega

theorem qclaMask_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE qcatE qaE stE qmE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv : Nat)
    (hnE : nE.eval eenv aenv = nv) :
    (elabAt cxGadgets aenv (f + 3) eenv
        (Circ.call "qclaMask" [nE, qcatE, qaE, stE, qmE] m)).costN? 0 lenv aenv
      = some (maskCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaMask_defines
  show (elabAt cxGadgets aenv (f + 2 + 1) eenv
    (Circ.call "qclaMask" [nE, qcatE, qaE, stE, qmE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 2) eenv hfind
        [nE, qcatE, qaE, stE, qmE] hm, hparams, hbody, show f + 2 = f + 1 + 1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt cxGadgets aenv (f + 1) (("k", (0 : Nat) + k) :: eenv)
        (Circ.CCX (GExpr.add (.lit (qcatE.eval eenv aenv)) (.var "k"))
                  (GExpr.add (.lit (qaE.eval eenv aenv))
                             (GExpr.mul (.lit (stE.eval eenv aenv)) (.var "k")))
                  (GExpr.add (.lit (qmE.eval eenv aenv))
                             (GExpr.mul (.lit (stE.eval eenv aenv)) (.var "k")))))
      (nE.eval eenv aenv - 0)).costN? 0 lenv aenv = _
  rw [Nat.sub_zero, hnE]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_unrollAsc_const lenv aenv 0
    { t := 7, toff := 1 } (fun k => rfl) _) ?_
  simp only [Option.some_inj, maskCost, Cost.mk.injEq]
  and_intros <;> omega

/-! ### §7f THE COLUMNS, WELDED -/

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

theorem qclaMask_R_count_parsed_holds (dim n : Nat) (env : VarEnv) (off : Nat)
    (nE qcatE qaE stE qmE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 3) env (Circ.call "qclaMask" [nE, qcatE, qaE, stE, qmE] m))
      cxMaskReq cxDefs 64 (cxCtx dim n) :=
  Meaning.SpecCost.intro
    (qclaMask_elab_cost env env off nE qcatE qaE stE qmE m hm n hnE)
    (qclaMask_R_count_parsed dim n)

/-! ### §7g ⚠ ANTI-VACUITY, at a NONZERO point with registers the `requires` admits -/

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

theorem qclaMask_column_is_satisfiable :
    SpecCost [("n", 5)] []
      (elabAt cxGadgets [] (0 + 3) [("n", 5)]
        (Circ.call "qclaMask" [.var "n", .lit 0, .lit 7, .lit 2, .lit 41] MapExpr.idM))
      cxMaskReq cxDefs 64 (cxCtx 64 5) :=
  qclaMask_R_count_parsed_holds 64 5 [("n", 5)] 0 (.var "n") (.lit 0) (.lit 7) (.lit 2) (.lit 41)
    MapExpr.idM rfl rfl

/-! ## §8 ✅✅✅ **THE REFUTATION, AND ITS RESOLUTION — THE CIRCUIT MOVED, THE LINES DID NOT**

★ This section is the RESULT of the lane, not its residue.  `80_CainXu2026.prog` §0 carries DRAPER's
closed forms as its QCLA `resource` lines (the owner's method: the paper's number goes in FIRST, and
the proof — or the measurement — is the discriminator).  Two of those columns REFUTED our circuit.
Both refutations have now been discharged BY CHANGING THE CIRCUIT.  **No `resource` line was relaxed
at any point**; the closed forms in the `.prog` today are byte-for-byte the ones that failed.

## §8a WHAT WAS MEASURED, AND ON WHICH RAIL

`scripts/ProbeCainXuDraperGap.lean` prices `Circ.cost? [] [] (elabAt cxGadgets [] 400 [] <the CALL>)`
— the elaboration of the real parse of the real file, by the frozen leaf costs — at EVERY width in
the gadget's own admitted domain, and prints the SET of `(ours − Draper)` gaps.  That is the CIRCUIT
rail.  ⚠ The SPEC rail cannot be `#eval`'d: `SExpr.evalF` lands in ℂ and `toN` is `noncomputable`
(`QParamExpr.lean:113`), and `QParamExpr.lean` §4 ships exactly one interpreter by design.  So the
spec rail is discharged SYMBOLICALLY — §4/§7c above — and the two rails meet only where a
`specCostOK` theorem exists.  **Say which rail a number came from; §8b is all circuit-rail.**

`scripts/ProbeCainXuSemantics.lean` is the second, independent harness and the one that licensed the
edit: every gate in the QCLA family is `X`/`CX`/`CCX`, so the elaborated circuit is a permutation of
the computational basis and can be checked EXACTLY by enumerating all `2^n × 2^n` input pairs.

## §8b THE COLUMNS AND THEIR VERDICTS — BEFORE AND AFTER

| gadget | key | Draper (`log-adder.tex`) | gap BEFORE | gap AFTER |
|---|---|---|---|---|
| `qclaCarry` | `toffoli` | `4n − 3w(n) − 3⌊log n⌋ − 1` (`:423-426`) | `{0}` | `{0}` |
| `qclaOutOfPlace` | `toffoli` | `5n − 3w(n) − 3⌊log n⌋ − 1` (`:521`) | `{0}` | `{0}` |
| `qclaOutOfPlace` | `clifford` | `3n − 1` (`:523`) | **`{+1}`, flat** | **`{0}` ✅** |
| `qclaInPlace` | `toffoli` | `10n − 6w(n−1) − 6⌊log(n−1)⌋ − 12` (`:654`) | **`{+4…+34}`, GROWS** | **`{0}` ✅** |
| `qclaInPlace` | `clifford` | `(4n−5) + (2n−2) = 6n − 7` (`:655`) | **`{+7}`, flat** | **`{0}` ✅** |
| `qclaCtrlInPlace` | both | ⚠ no paper form exists | inherited the above | `{0}` vs OUR line |

★★ **A FLAT GAP AND A GROWING GAP ARE DIFFERENT DIAGNOSES, WHICH IS WHY BOTH RAILS WERE RUN AT EVERY
WIDTH RATHER THAN AT ONE.**  A percentage at a single width would have read as "≈1% off" and "≈6%
off" and would have hidden that the first was one redundant gate (rung 4) and the second Θ(log n) of
missing optimisation (rung 2).  The two lived in the SAME gadget.

## §8c THE ATTRIBUTION LADDER, RUNG BY RUNG — AND WHAT EACH RUNG COST TO FIX

* **wrong section?**  No.  Every form is cited by `\label` (`reversible-carry-status-sec`,
  `oop-qcla-sec`, `mod-2n-sec`), never by number — the arXiv source and the published paper number
  these 3/4.1/4.2/5.1 vs 4/5.1/5.2/6.1.
* **wrong variant?**  **YES, for `qclaInPlace`'s Toffoli column, and it was OURS.**  `mod-2n-sec` runs
  the **(n−1)-bit** carry circuit and stops step 1 at `i = n−2`; the old body ran `qclaCompute` /
  `qclaComputeInv` at the FULL width n, computing the high carry `c_n` and then un-computing it.  The
  gap was exactly `6k − 2` at `n = 2^k` — the (n vs n−1) carry-tree saving, taken twice.
  ✅ FIXED: `qclaInPlace` is now `mod-2n-sec`'s ten steps verbatim.
* **different cost model?**  No.  Both sides count Toffolis; `xCtrlCost 2` is frozen and Draper
  "count[s] only Toffoli gates" (`:1044`) for the tables while quoting CNOTs and negations separately
  in the section text, which is what the Clifford rows use.
* **our transcription?**  **YES, for both FLAT gaps.**  Draper's out-of-place steps 2 and 5 run
  `1 ≤ i < n` and repair `Z[0]` with a single `Z[0] ⊕= A[0]`; the old body called `qclaInitP` twice at
  full width and let the two `i = 0` CNOTs cancel.  ✅ FIXED, and the fix EXPOSED A FIFTH DEFECT that
  no counting could have found:

## §8d ⚠⚠ THE DEFECT THE FIX UNCOVERED — AN OVER-STRONG `requires`

Running Draper's step 2 from `i = 1` leaves `B[0] = v₀` instead of `u₀ ⊕ v₀`, and `qclaCarry`'s
`requires` demanded `∀ i < n . bit(p,i) * bit(g,i) = 0` — which `p₀ = v₀`, `g₀ = u₀v₀` violates.  The
hypothesis was **strictly stronger than the circuit needs**: `qclaPLevel` loops `1 ≤ r`, `qclaGLevel`
reads only `B[2r+1]`, `qclaCLevel` loops `1 ≤ r`, so **`B[0]` is never read**, and
`cFromPG(1,p,g) = bit(g,0) ⊕ (bit(p,0) * 0)` does not mention `p₀` either.  Draper says so outright —
*"This sets B[i] = p[i,i+1] **for i > 0**"* (`:504`).  The `requires` now runs from index 1.
★ **AN OVER-STRONG PRECONDITION IS INVISIBLE TO EVERY GREEN SIGNAL** — it makes theorems easier, not
harder — and it was what had been forcing the redundant gate.  It surfaced only because the paper's
number was written in first and the circuit had to move to meet it.

## §8e ⚠ WHAT IS **NOT** DONE, SAID PLAINLY

1. **THE EXACT COLUMNS ARE MEASURED, NOT PROVED IN LEAN.**  `carryToff`, `oopToff`, `ipToff` and
   `ipCliffD` agree with Draper at every width in the gadget's admitted domain on the circuit rail,
   and the circuits are exhaustively verified semantically — but a `specCostOK` for them still needs
   (a) the identity `Σ_{i≥1} ⌊n/2^i⌋ = n − w(n)` (`log-adder.tex:137-138`, eq. `wn-eqn`) inside
   `SExpr.evalF`, and (b) an `unrollAsc` rule for a cell whose cost VARIES with the index.  Neither
   existed in this file's dependencies when the lane ran.  **They are numeric agreement plus exact
   semantics, not theorems.**
2. `depth` / `width` / `ops` / `qubits` remain `specCostOK`-`True` for every column in this file.
3. `qclaCtrlInPlace` has **NO PAPER ANCHOR** and its `resource` line is labelled as ours:
   `extensions-sec` covers incoming carry, subtraction, comparison and mod 2ⁿ−1, and none of them is
   a controlled add.  Its `{0}` above is agreement with OUR OWN line, which proves consistency and
   nothing about Draper. -/

/-! ## §9 ★★★ THREE MORE WELDED COLUMNS — `cuccaroMAJ`, `cuccaroUMA`, `qclaFanout`

⚠⚠ **THESE ARE NOT DRAPER COLUMNS EITHER, AND THE REASON DIFFERS FROM §7's.**  §7's four leaves are
QCLA stages Draper folds into a composite sum.  These three are not in `log-adder.tex` AT ALL:
`cuccaroMAJ`/`cuccaroUMA` are the RIPPLE adder Cain–Xu's substitution *replaces* — retained because
the coset preparation still adds at register width, not in runway pieces — and `qclaFanout` is part
of the controlled adder, which `extensions-sec` does not build.  All three state OUR counts.

★ WHY THEY ARE WORTH PROVING ANYWAY.  `cuccaroMAJ`/`cuccaroUMA` are the first STRAIGHT-LINE bodies in
this file (`CX ⨾ CX ⨾ CCX`), so they exercise `elab_seq` rather than `elab_forRange`, and they are the
leaves of `relocAdder` → `mulInPlaceConst` → `cosetPrepFromZero` → the PROGRAM column.  `qclaFanout` is
the first body that is a leaf `⨾` a LOOP, i.e. the first place a `Cost` ADDITION has to be discharged
rather than a multiplication — and the first whose arithmetic needs a HYPOTHESIS (`1 + (n−1) = n`
holds in ℕ only for `n ≥ 1`, which is exactly the gadget's own `requires 0 < n`).

⚠ `qclaFanoutInv` IS DELIBERATELY ABSENT and §10 says why. -/

/-! ### §9a THE PARSE PINS — `#eval`'d off the artifact (`scripts/ProbeCainXuNewCols.lean`)

⚠ `cuccaroMAJ`/`cuccaroUMA` write **TEN** keys, not nine: they are the only blocks in the file
carrying `toffdepth`.  A nine-long `rcases` chain would not close, and pinning the list is what makes
that visible instead of mysterious.  ⚠ `qclaFanout` writes **SEVEN** — no `depth`, no `width`. -/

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

theorem qclaFanout_resource_is_the_parse :
    cxFanoutReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0)
      , (ResKey.clifford, .var "n"), (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .var "n"), (ResKey.qubits, .add (.var "n") (.lit 1)) ] := rfl

/-! ### §9b THE COST WITNESSES -/

/-- `CX ⨾ CX ⨾ CCX`: `xCtrlCost 1 = { cliff := 1 }` twice and `xCtrlCost 2 = { t := 7, toff := 1 }`. -/
def majCost : Cost := { t := 7, toff := 1, cliff := 2 }
/-- `CCX ⨾ CX ⨾ CX` — the same multiset in the other order, hence the same vector. -/
def umaCost : Cost := { t := 7, toff := 1, cliff := 2 }
/-- One seed `CX` plus `n − 1` cascade `CX`s.  ⚠ `= n` only for `n ≥ 1`. -/
def fanoutCost (n : Nat) : Cost := { cliff := n }

/-! ### §9c THE SPEC HALF -/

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

theorem qclaFanout_R_count_parsed (dim n : Nat) :
    specCostOK cxFanoutReq cxDefs 64 (cxCtx dim n) (fanoutCost n) := by
  intro key val hmem
  rw [qclaFanout_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', fanoutCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', fanoutCost])
  · exact toI_of_natCast_eq (m := n) (by simp only [evalF_var', look_n, fanoutCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', fanoutCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', fanoutCost])
  · trivial   -- ops    : not constrained by `specCostOK`
  · trivial   -- qubits : ditto

/-! ### §9d THE `*_defines` PINS — `rfl` against `cxGadgets` -/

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

/-- ⚠ THE CASCADE CONTROL IS `qcat + (k − 1)/2`, NOT `qcat + k − 1` — a binary fan-out TREE, not a
    chain, and `(k-1)/2` parses as `GExpr.div (GExpr.sub …) (.lit 2)`.  Measured, not guessed. -/
theorem qclaFanout_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaFanout" = some d
      ∧ d.params = ["n", "qc", "qcat"]
      ∧ d.body =
          Circ.seq (Circ.CX (.var "qc") (.var "qcat"))
            (Circ.forRange "k" (.lit 1) (.var "n")
              (Circ.CX (GExpr.add (.var "qcat")
                          (GExpr.div (GExpr.sub (.var "k") (.lit 1)) (.lit 2)))
                       (GExpr.add (.var "qcat") (.var "k")))) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §9e THE PRICING LEMMAS — on the ELABORATED CALL

★ THE FUEL IS `f + 4`, not §6's `f + 3`, and the extra peel is real: these bodies are three levels
deep (`call` → `seq` → `seq` → leaf for the Cuccaro pair, `call` → `seq` → `forRange` → leaf for the
fan-out) where §6's are two.  `f + 4` is the budget at which the elaborate is fully GROUND. -/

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

/-- ⚠⚠ **THE ONLY PRICING LEMMA IN THIS FILE WITH AN ARITHMETIC SIDE CONDITION.**  The body is one
    seed `CX` followed by a loop of `n − 1`, so the walk returns `{ cliff := 1 + (n − 1) }`, and in ℕ
    that is `n` **only when `n ≥ 1`**.  `hn` is exactly `qclaFanout`'s own `requires 0 < n`; §9h
    MEASURES that at `n = 0` the parsed line claims `0` while the circuit costs `1`, so the hypothesis
    is load-bearing rather than defensive, and §9g instantiates it so it is not vacuous. -/
theorem qclaFanout_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE qcE qcatE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hn : 0 < nv) :
    (elabAt cxGadgets aenv (f + 4) eenv
        (Circ.call "qclaFanout" [nE, qcE, qcatE] m)).costN? 0 lenv aenv
      = some (fanoutCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaFanout_defines
  show (elabAt cxGadgets aenv (f + 3 + 1) eenv
    (Circ.call "qclaFanout" [nE, qcE, qcatE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 3) eenv hfind [nE, qcE, qcatE] hm,
      hparams, hbody, show f + 3 = f + 2 + 1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_seq,
    FormalRV.QParam.elab_forRange, show f + 2 = f + 1 + 1 from rfl]
  show (Circ.seq (Circ.CX (.lit (qcE.eval eenv aenv)) (.lit (qcatE.eval eenv aenv)))
      (FormalRV.QParam.unrollAsc
        (fun k => elabAt cxGadgets aenv (f + 1) (("k", (1 : Nat) + k) :: eenv)
          (Circ.CX (GExpr.add (.lit (qcatE.eval eenv aenv))
                      (GExpr.div (GExpr.sub (.var "k") (.lit 1)) (.lit 2)))
                   (GExpr.add (.lit (qcatE.eval eenv aenv)) (.var "k"))))
        (nE.eval eenv aenv - 1))).costN? 0 lenv aenv = _
  rw [hnE]
  show (match (some { cliff := 1 } : Option Cost),
              (FormalRV.QParam.unrollAsc
                (fun k => elabAt cxGadgets aenv (f + 1) (("k", (1 : Nat) + k) :: eenv)
                  (Circ.CX (GExpr.add (.lit (qcatE.eval eenv aenv))
                              (GExpr.div (GExpr.sub (.var "k") (.lit 1)) (.lit 2)))
                           (GExpr.add (.lit (qcatE.eval eenv aenv)) (.var "k"))))
                (nv - 1)).costN? 0 lenv aenv with
        | some x, some y => some (x + y)
        | _, _ => none) = _
  rw [FormalRV.QParamSpec.Grover.cost_unrollAsc_const lenv aenv 0
        { cliff := 1 } (fun k => rfl) (nv - 1)]
  show some ((_ : Cost) + _) = _
  -- ⚠ `Cost.add` and `Cost.mk.injEq` do NOT fire here — Lean reports both as unused simp args and
  --   the goal is left as an OPAQUE `+` on `Cost`, so `and_intros` splits the wrong thing and
  --   `omega` is handed a goal with a cast it cannot see through (`a := ↑nv`).  The tree's own
  --   unfolding lemma for this is `Grover.cost_add_eq` (`Grover.lean:1767`, `rfl`), which is what
  --   `QParamCompose`'s sequence rule reaches for; use it and the five fields come out plainly.
  simp only [Option.some_inj, fanoutCost, FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq]
  and_intros <;> omega

/-! ### §9f THE COLUMNS, WELDED -/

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

theorem qclaFanout_R_count_parsed_holds (dim n : Nat) (env : VarEnv) (off : Nat)
    (nE qcE qcatE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) (hn : 0 < n) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 4) env (Circ.call "qclaFanout" [nE, qcE, qcatE] m))
      cxFanoutReq cxDefs 64 (cxCtx dim n) :=
  Meaning.SpecCost.intro
    (qclaFanout_elab_cost env env off nE qcE qcatE m hm n hnE hn)
    (qclaFanout_R_count_parsed dim n)

/-! ### §9g ⚠ ANTI-VACUITY, at a NONZERO point with wires the `requires` admits -/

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

/-- ⚠ `hn : 0 < 5` is DISCHARGED here, so §9e's side condition is known to have an inhabitant. -/
theorem qclaFanout_column_is_satisfiable :
    SpecCost [("n", 5)] []
      (elabAt cxGadgets [] (0 + 4) [("n", 5)]
        (Circ.call "qclaFanout" [.var "n", .lit 0, .lit 7] MapExpr.idM))
      cxFanoutReq cxDefs 64 (cxCtx 64 5) :=
  qclaFanout_R_count_parsed_holds 64 5 [("n", 5)] 0 (.var "n") (.lit 0) (.lit 7)
    MapExpr.idM rfl rfl (by norm_num)

/-! ### §9h ⚠⚠ THE NEGATIVE CONTROLS -/

theorem cuccaroMAJ_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt cxGadgets [] 0 env (Circ.call "cuccaroMAJ" [.lit 7, .lit 8, .lit 9] MapExpr.idM))
      = none := rfl

theorem qclaFanout_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt cxGadgets [] 0 env (Circ.call "qclaFanout" [.var "n", .lit 0, .lit 7] MapExpr.idM))
      = none := rfl

/-- ⚠⚠⚠ **THE CONTROL THAT MAKES §9e's SIDE CONDITION REAL: AT `n = 0` THE PARSED LINE IS FALSE ABOUT
    THE CIRCUIT.**  `qclaFanout`'s `clifford` entry reads `n`, so at `n = 0` it claims ZERO — but the
    seed `CX(qc, qcat)` sits OUTSIDE the loop and fires regardless, so the circuit costs ONE Clifford.
    Measured here rather than asserted in prose, which is what distinguishes `hn : 0 < nv` from a
    decorative hypothesis.  ★ The gadget's own `requires 0 < n` already excludes the point, so this is
    a witness that the `requires` is load-bearing — not a defect. -/
theorem qclaFanout_at_zero_costs_one_not_zero :
    Circ.cost? [] []
      (elabAt cxGadgets [] 8 [] (Circ.call "qclaFanout" [.lit 0, .lit 0, .lit 7] MapExpr.idM))
      = some { cliff := 1 } := rfl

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
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_call_forRange_const
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 4) hfind
    [wExpE, expWireE, recBaseE, numMultsE, cbE] hm rfl hsub
    { cliff := 2, meas := 1 } (nv * wv)
    (by simp [GExpr.eval, hwE, hnE])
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
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_call_forRange_const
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
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_call_forRange_const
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
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (relocMajChain_elab_cost eenv lenv f _ _ _ (MapExpr.gen (.var "#i")) rfl nv (by simpa using hnE))
    (relocUmaChainRev_elab_cost eenv lenv f _ _ _ (MapExpr.gen (.var "#i")) rfl nv
      (by simpa using hnE))) ?_
  simp only [Option.some_inj, relocAdderCost, majChainCost, umaChainCost,
    FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq]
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
        simp [GPred.eval, GExpr.eval, hcE, hb]
      rw [show f + 2 = f + 1 + 1 from rfl,
          FormalRV.QParam.elab_ite_true cxGadgets aenv (f + 1) _ hp,
          FormalRV.QParam.elab_X, maskCell, if_pos hb]
      rfl
    · have hp : (GPred.testBit (GExpr.lit (cstE.eval eenv aenv)) (GExpr.var "i")).eval
          (("i", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv = false := by
        simp [GPred.eval, GExpr.eval, hcE, hb]
      rw [show f + 2 = f + 1 + 1 from rfl,
          FormalRV.QParam.elab_ite_false cxGadgets aenv (f + 1) _ hp,
          FormalRV.QParam.elab_skip, maskCell, if_neg hb]
      rfl
  have hloop := FormalRV.QParamSpec.Grover.cost_call_forRange_sum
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
        simp [GPred.eval, GExpr.eval, hcE, hb]
      rw [show f + 2 = f + 1 + 1 from rfl,
          FormalRV.QParam.elab_ite_true cxGadgets aenv (f + 1) _ hp,
          FormalRV.QParam.elab_CX, maskCell, if_pos hb]
      rfl
    · have hp : (GPred.testBit (GExpr.lit (cstE.eval eenv aenv)) (GExpr.var "i")).eval
          (("i", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv = false := by
        simp [GPred.eval, GExpr.eval, hcE, hb]
      rw [show f + 2 = f + 1 + 1 from rfl,
          FormalRV.QParam.elab_ite_false cxGadgets aenv (f + 1) _ hp,
          FormalRV.QParam.elab_skip, maskCell, if_neg hb]
      rfl
  have hloop := FormalRV.QParamSpec.Grover.cost_call_forRange_sum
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
        simp [GPred.eval, GExpr.eval]
      rw [show f + 2 = f + 1 + 1 from rfl,
          FormalRV.QParam.elab_ite_false cxGadgets aenv (f + 1) _ hp,
          FormalRV.QParam.elab_skip, fanoutInvCell, if_pos rfl]
      rfl
    · have hp : (GPred.nonzero (GExpr.var "k")).eval (("k", k) :: eenv) aenv = true := by
        simp [GPred.eval, GExpr.eval, hk]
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
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (FormalRV.QParamSpec.Grover.cost_unrollDown_sum lenv aenv 0 fanoutInvCell hcell nv)
    (show (Circ.CX (GExpr.lit (qcE.eval eenv aenv)) (GExpr.lit (qcatE.eval eenv aenv))).costN?
        0 lenv aenv = some { cliff := 1 } from rfl)) ?_
  obtain ⟨p, rfl⟩ : ∃ p, nv = p + 1 := ⟨nv - 1, by omega⟩
  simp only [Option.some_inj, fanoutInvCost, fanoutInvCell,
    FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq,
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
produces a Σ of shifts.  `CorpusRail` §8b″ now supplies the missing halves: `popCount n n` IS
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

open FormalRV.QParamSpec.CorpusRail (binWeight wgt_eq_binWeight log_eq_of_pow_le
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
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_call_forRange_const
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 1) hfind
    [nE, qbE, stE, qxE, sE] hm rfl hsub { t := 7, toff := 1 } (pLevelToff nv sv)
    (by simp [GExpr.eval, hnE, hsE, pLevelToff])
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
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_call_forRange_const
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 1) hfind
    [nE, qbE, stE, qzE, qxE, sE] hm rfl hsub { t := 7, toff := 1 } (gLevelToff nv sv)
    (by simp [GExpr.eval, hnE, hsE, gLevelToff])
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
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_call_forRange_const
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 1) hfind
    [nE, qbE, stE, qzE, qxE, sE] hm rfl hsub { t := 7, toff := 1 } (cLevelToff nv sv)
    (by simp [GExpr.eval, hnE, hsE, cLevelToff])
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
      (MapExpr.gen (.var "#i")) rfl nv (1 + k) hnE (by simp [GExpr.eval])
  have hloop := FormalRV.QParamSpec.Grover.cost_call_forRange_sum
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 3) hfind
    [nE, lgE, qbE, stE, qxE] hm rfl hsub (fun k => toffCost (pLevelToff nv (1 + k))) hcell
  rw [show ((GExpr.lit (lgE.eval eenv aenv)).eval eenv aenv - (GExpr.lit 1).eval eenv aenv)
        = lgv - 1 from by simp [GExpr.eval, hlgE]] at hloop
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
      (MapExpr.gen (.var "#i")) rfl nv (1 + k) hnE (by simp [GExpr.eval])
  have hloop := FormalRV.QParamSpec.Grover.cost_call_forRange_sum
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 3) hfind
    [nE, lgE, qbE, stE, qzE, qxE] hm rfl hsub (fun k => toffCost (gLevelToff nv (1 + k))) hcell
  rw [show ((GExpr.add (GExpr.lit (lgE.eval eenv aenv)) (GExpr.lit 1)).eval eenv aenv
              - (GExpr.lit 1).eval eenv aenv) = lgv from by simp [GExpr.eval, hlgE]] at hloop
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
      (MapExpr.gen (.var "#i")) rfl nv k hnE (by simp [GExpr.eval])
  have hloop := FormalRV.QParamSpec.Grover.cost_call_forRange_sum
    (genv := cxGadgets) (aenv := aenv) eenv lenv (f + 3) hfind
    [nE, lgE, qbE, stE, qzE, qxE] hm rfl hsub (fun k => toffCost (cLevelToff nv k)) hcell
  rw [show ((GExpr.lit (lgE.eval eenv aenv)).eval eenv aenv - (GExpr.lit 0).eval eenv aenv)
        = lgv from by simp [GExpr.eval, hlgE]] at hloop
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
      (MapExpr.gen (.var "#i")) rfl nv k hnE (by simp [GExpr.eval])
  show (elabAt cxGadgets aenv (f + 4 + 1) eenv
    (Circ.call "qclaCRounds" [nE, lgE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 4) eenv hfind
        [nE, lgE, qbE, stE, qzE, qxE] hm, hsub,
      show f + 4 = f + 3 + 1 from rfl, FormalRV.QParam.elab_forRangeDown,
      show (GExpr.lit (lgE.eval eenv aenv)).eval eenv aenv = lgv from by simp [GExpr.eval, hlgE],
      FormalRV.QParamSpec.Grover.cost_unrollDown_sum lenv aenv 0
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
        simp [GPred.eval, GExpr.eval]
      rw [show f + 4 = f + 3 + 1 from rfl,
          FormalRV.QParam.elab_ite_false cxGadgets aenv (f + 3) _ hp,
          FormalRV.QParam.elab_skip, toffCellOrSkip, if_pos rfl]
      rfl
    · have hp : (GPred.nonzero (GExpr.var "s")).eval (("s", k) :: eenv) aenv = true := by
        simp [GPred.eval, GExpr.eval, hk]
      rw [show f + 4 = f + 3 + 1 from rfl,
          FormalRV.QParam.elab_ite_true cxGadgets aenv (f + 3) _ hp,
          toffCellOrSkip, if_neg hk]
      exact qclaPLevel_elab_cost (aenv := aenv) _ lenv f _ _ _ _ (.var "s")
        (MapExpr.gen (.var "#i")) rfl nv k hnE (by simp [GExpr.eval])
  show (elabAt cxGadgets aenv (f + 5 + 1) eenv
    (Circ.call "qclaPRoundsInv" [nE, lgE, qbE, stE, qxE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 5) eenv hfind
        [nE, lgE, qbE, stE, qxE] hm, hsub,
      show f + 5 = f + 4 + 1 from rfl, FormalRV.QParam.elab_forRangeDown,
      show (GExpr.lit (lgE.eval eenv aenv)).eval eenv aenv = lgv from by simp [GExpr.eval, hlgE],
      FormalRV.QParamSpec.Grover.cost_unrollDown_sum lenv aenv 0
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
        simp [GPred.eval, GExpr.eval]
      rw [show f + 4 = f + 3 + 1 from rfl,
          FormalRV.QParam.elab_ite_false cxGadgets aenv (f + 3) _ hp,
          FormalRV.QParam.elab_skip, toffCellOrSkip, if_pos rfl]
      rfl
    · have hp : (GPred.nonzero (GExpr.var "s")).eval (("s", k) :: eenv) aenv = true := by
        simp [GPred.eval, GExpr.eval, hk]
      rw [show f + 4 = f + 3 + 1 from rfl,
          FormalRV.QParam.elab_ite_true cxGadgets aenv (f + 3) _ hp,
          toffCellOrSkip, if_neg hk]
      exact qclaGLevel_elab_cost (aenv := aenv) _ lenv f _ _ _ _ _ (.var "s")
        (MapExpr.gen (.var "#i")) rfl nv k hnE (by simp [GExpr.eval])
  show (elabAt cxGadgets aenv (f + 5 + 1) eenv
    (Circ.call "qclaGRoundsInv" [nE, lgE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 5) eenv hfind
        [nE, lgE, qbE, stE, qzE, qxE] hm, hsub,
      show f + 5 = f + 4 + 1 from rfl, FormalRV.QParam.elab_forRangeDown,
      show (GExpr.add (GExpr.lit (lgE.eval eenv aenv)) (GExpr.lit 1)).eval eenv aenv = lgv + 1
        from by simp [GExpr.eval, hlgE],
      FormalRV.QParamSpec.Grover.cost_unrollDown_sum lenv aenv 0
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
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (qclaPRounds_elab_cost (aenv := aenv) eenv lenv (f + 3) _ _ _ _ _
      (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE)
    (FormalRV.QParamSpec.Grover.cost_seq
      (qclaGRounds_elab_cost (aenv := aenv) eenv lenv (f + 2) _ _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE)
      (FormalRV.QParamSpec.Grover.cost_seq
        (qclaCRounds_elab_cost (aenv := aenv) eenv lenv (f + 1) _ _ _ _ _ _
          (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE)
        (qclaPRoundsInv_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _
          (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE)))) ?_
  simp only [Option.some_inj, carryCost, toffCost, carryToffN,
    FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq]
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
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (qclaPRounds_elab_cost (aenv := aenv) eenv lenv (f + 3) _ _ _ _ _
      (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE)
    (FormalRV.QParamSpec.Grover.cost_seq
      (qclaCRoundsInv_elab_cost (aenv := aenv) eenv lenv (f + 2) _ _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE)
      (FormalRV.QParamSpec.Grover.cost_seq
        (qclaGRoundsInv_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _ _
          (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE)
        (qclaPRoundsInv_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _
          (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE)))) ?_
  simp only [Option.some_inj, carryCost, toffCost, carryToffN,
    FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

/-! ### §15f THE `define` CHAIN — `wgt` / `pToff` / `gToff` / `cToff` / `carryToff`

⚠⚠ THIS IS BLOCKER (a).  The `.prog` writes Draper's counts in the CLOSED form
`pToff(n,lg) = n − wgt(n) − ilog2(n)` with `wgt(n) = popCount(n, n)`, while the CIRCUIT produces a
Σ of shifts.  `CorpusRail` §8b″ supplies the two halves the tree was missing — `popCount n n` IS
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
    is the only popcount the grammar can express, and `CorpusRail.wgt_eq_binWeight` is what says it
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
    is what makes `ilog2 n` read as `lg` (`CorpusRail.log_eq_of_pow_le`) — the gadget's `lg`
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
    the ceiling half cancel it (`CorpusRail.draperCSum`), which is why this line has no `wgt`. -/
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
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (qclaInitG_elab_cost (aenv := aenv) eenv lenv (f + 8) _ _ _ _ _
      (MapExpr.gen (.var "#i")) rfl nv hnE)
    (FormalRV.QParamSpec.Grover.cost_seq
      (qclaInitP_elab_cost (aenv := aenv) eenv lenv (f + 7) _ _ _ _
        (MapExpr.gen (.var "#i")) rfl (nv - 1) (by simp [GExpr.eval, hnE]))
      (qclaCarry_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE))) ?_
  simp only [Option.some_inj, computeCost, initGCost, initPCost, carryCost, toffCost,
    FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq]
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
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (qclaCarryInv_elab_cost (aenv := aenv) eenv lenv (f + 1) _ _ _ _ _ _
      (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE)
    (FormalRV.QParamSpec.Grover.cost_seq
      (qclaInitP_elab_cost (aenv := aenv) eenv lenv (f + 7) _ _ _ _
        (MapExpr.gen (.var "#i")) rfl (nv - 1) (by simp [GExpr.eval, hnE]))
      (qclaInitG_elab_cost (aenv := aenv) eenv lenv (f + 7) _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl nv hnE))) ?_
  simp only [Option.some_inj, computeCost, initGCost, initPCost, carryCost, toffCost,
    FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq]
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
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (qclaCompute_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _ _ _
      (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE)
    (FormalRV.QParamSpec.Grover.cost_seq
      (qclaSumOut_elab_cost (aenv := aenv) eenv lenv (f + 9) _ _ _ _
        (MapExpr.gen (.var "#i")) rfl nv hnE)
      (FormalRV.QParamSpec.Grover.cost_seq
        (cx_cost_any lenv eenv (f + 11) _ _)
        (qclaInitP_elab_cost (aenv := aenv) eenv lenv (f + 8) _ _ _ _
          (MapExpr.gen (.var "#i")) rfl (nv - 1) (by simp [GExpr.eval, hnE]))))) ?_
  simp only [Option.some_inj, oopCost, computeCost, sumOutCost, initPCost,
    FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq]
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
    rw [hNL]; simp [GExpr.eval, hnE, hlgE, lgM1N]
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
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (qclaInitG_elab_cost (aenv := aenv) eenv lenv (f + 16) _ _ _ _ _
      (MapExpr.gen (.var "#i")) rfl (nv - 1) (by simp [GExpr.eval, hnE]))
    (FormalRV.QParamSpec.Grover.cost_seq
      (qclaInitP_elab_cost (aenv := aenv) eenv lenv (f + 15) _ _ _ _
        (MapExpr.gen (.var "#i")) rfl nv hnE)
      (FormalRV.QParamSpec.Grover.cost_seq
        (qclaCarry_elab_cost (aenv := aenv) eenv lenv (f + 7) _ _ _ _ _ _
          (MapExpr.gen (.var "#i")) rfl (nv - 1) (lgM1N nv lgv)
          (by simp [GExpr.eval, hnE]) hNLv)
        (FormalRV.QParamSpec.Grover.cost_seq
          (qclaSumIn_elab_cost (aenv := aenv) eenv lenv (f + 13) _ _ _ _
            (MapExpr.gen (.var "#i")) rfl (nv - 1) (by simp [GExpr.eval, hnE]))
          (FormalRV.QParamSpec.Grover.cost_seq
            (qclaNotB_elab_cost (aenv := aenv) eenv lenv (f + 12) _ _ _
              (MapExpr.gen (.var "#i")) rfl (nv - 1) (by simp [GExpr.eval, hnE]))
            (FormalRV.QParamSpec.Grover.cost_seq
              (qclaInitP_elab_cost (aenv := aenv) eenv lenv (f + 11) _ _ _ _
                (MapExpr.gen (.var "#i")) rfl (nv - 2) (by simp [GExpr.eval, hnE]))
              (FormalRV.QParamSpec.Grover.cost_seq
                (qclaComputeInv_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _ _ _
                  (MapExpr.gen (.var "#i")) rfl (nv - 1) (lgM1N nv lgv)
                  (by simp [GExpr.eval, hnE]) hNLv)
                (qclaNotB_elab_cost (aenv := aenv) eenv lenv (f + 10) _ _ _
                  (MapExpr.gen (.var "#i")) rfl (nv - 1)
                  (by simp [GExpr.eval, hnE]))))))))) ?_
  simp only [Option.some_inj, ipCost, ipToffN, initGCost, initPCost, carryCost, computeCost,
    sumInCost, notBCost, toffCost, FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq]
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
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (qclaFanout_elab_cost (aenv := aenv) eenv lenv (f + 19) _ _ _
      (MapExpr.gen (.var "#i")) rfl nv hnE (by omega))
    (FormalRV.QParamSpec.Grover.cost_seq
      (qclaMask_elab_cost (aenv := aenv) eenv lenv (f + 19) _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl nv hnE)
      (FormalRV.QParamSpec.Grover.cost_seq
        (qclaInPlace_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _ _ _
          (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE hn)
        (FormalRV.QParamSpec.Grover.cost_seq
          (qclaMask_elab_cost (aenv := aenv) eenv lenv (f + 17) _ _ _ _ _
            (MapExpr.gen (.var "#i")) rfl nv hnE)
          (qclaFanoutInv_elab_cost (aenv := aenv) eenv lenv (f + 15) _ _ _
            (MapExpr.gen (.var "#i")) rfl nv hnE (by omega)))))) ?_
  simp only [Option.some_inj, ctrlCost, ipCost, fanoutCost, fanoutInvCost, maskCost,
    FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq]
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

private theorem look_n1p (c : Ctx) (v : ℂ) :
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
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_call_forRange_const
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
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_call_forRange_const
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
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (cPrepMasked_elab_cost (aenv := aenv) eenv lenv (f + 6) _ _ _ _
      (MapExpr.gen (.var "#i")) rfl cv bv (by simpa using hcE) (by simpa using hbE))
    (FormalRV.QParamSpec.Grover.cost_seq
      (relocAdder_elab_cost (aenv := aenv) eenv lenv f _ _ _
        (MapExpr.gen (.var "#i")) rfl bv (by simpa using hbE))
      (cPrepMasked_elab_cost (aenv := aenv) eenv lenv (f + 5) _ _ _ _
        (MapExpr.gen (.var "#i")) rfl cv bv (by simpa using hcE) (by simpa using hbE)))) ?_
  simp only [Option.some_inj, ctrlAddConstCost, cPrepMaskedCost, relocAdderCost,
    FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq]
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
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (cPrepConst_elab_cost (aenv := aenv) eenv lenv (f + 6) _ _ _
      (MapExpr.gen (.var "#i")) rfl cv bv (by simpa using hcE) (by simpa using hbE))
    (FormalRV.QParamSpec.Grover.cost_seq
      (relocAdder_elab_cost (aenv := aenv) eenv lenv f _ _ _
        (MapExpr.gen (.var "#i")) rfl bv (by simpa using hbE))
      (cPrepConst_elab_cost (aenv := aenv) eenv lenv (f + 5) _ _ _
        (MapExpr.gen (.var "#i")) rfl cv bv (by simpa using hcE) (by simpa using hbE)))) ?_
  simp only [Option.some_inj, ctrlAddConstCost, cPrepConstCost, relocAdderCost,
    FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq]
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
      (by simpa using hbE) (by simp [GExpr.eval, hbE, hcE])
  have hloop := FormalRV.QParamSpec.Grover.cost_call_forRange_sum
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
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_call_forRange_const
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
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (cxCascade_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _
      (MapExpr.gen (.var "#i")) rfl bv (by simpa using hbE))
    (FormalRV.QParamSpec.Grover.cost_seq
      (cxCascade_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl bv (by simpa using hbE))
      (cxCascade_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl bv (by simpa using hbE)))) ?_
  simp only [Option.some_inj, accSwapCost, FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq]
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
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (mulAccConst_elab_cost (aenv := aenv) eenv lenv (f + 1) _ _ _ _ _
      (MapExpr.gen (.var "#i")) rfl bv cv (by simpa using hbE) (by simpa using hcE))
    (FormalRV.QParamSpec.Grover.cost_seq
      (accYSwapG_elab_cost (aenv := aenv) eenv lenv (f + 8) _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl bv (by simpa using hbE))
      (mulAccConst_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl bv ((2 ^ bv - civ) % 2 ^ bv)
        (by simpa using hbE) (by simp [GExpr.eval, hbE, hiE])))) ?_
  simp only [Option.some_inj, mulInPlaceCost, accSwapCost, mulAcc_rot, mulAcc_meas,
    FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq]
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
      (by simpa using hbE) (by simp [GExpr.eval, hbE, hcE])
  have hloop := FormalRV.QParamSpec.Grover.cost_call_forRange_sum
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
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (mulAccConstLow_elab_cost (aenv := aenv) eenv lenv (f + 1) _ _ _ _ _ _
      (MapExpr.gen (.var "#i")) rfl bv lv cv
      (by simpa using hbE) (by simpa using hlE) (by simpa using hcE))
    (FormalRV.QParamSpec.Grover.cost_seq
      (accYSwapG_elab_cost (aenv := aenv) eenv lenv (f + 8) _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl bv (by simpa using hbE))
      (mulAccConst_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl bv ((2 ^ bv - civ) % 2 ^ bv)
        (by simpa using hbE) (by simp [GExpr.eval, hbE, hiE])))) ?_
  simp only [Option.some_inj, mulFromLowCost, accSwapCost, mulAccLow_rot, mulAccLow_meas,
    mulAcc_rot, mulAcc_meas, FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq]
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
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (hadamards_elab_cost (aenv := aenv) eenv lenv (f + 15) _ _
      (MapExpr.gen (.var "#i")) rfl cmv (by simpa using hcmE))
    (FormalRV.QParamSpec.Grover.cost_seq
      (mulFromLowConst_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _ _ _
        (MapExpr.gen (.var "#i")) rfl bv cmv nv niv
        (by simpa using hbE) (by simpa using hcmE) (by simpa using hnE) (by simpa using hiE))
      (addConstInto_elab_cost (aenv := aenv) eenv lenv (f + 5) _ _ _ _
        (MapExpr.gen (.var "#i")) rfl bv kv (by simpa using hbE) (by simpa using hkE)))) ?_
  simp only [Option.some_inj, cosetPrepCost, hadamardsCost, mulFromLowCost, ctrlAddConstCost,
    FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq]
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


/-! ## §20 ⚠⚠ **THE WHOLE-PROGRAM COLUMN `cainxu2026` — WHAT IT IS BLOCKED ON, MEASURED**

★★ THE SUBJECT IS NOT A `Circ.call`.  `cainxu2026` is a `program` block, so it is **ABSENT from
`cxGadgets`** (`scripts/ProbeCxProgramReach.lean`: 61 gadgets, and the program is not one of them).
`prog_env` binds GADGETS only — the memory hook is
`measadder-is-a-program-block-so-its-row-is-unstatable`.  ★ Here that does NOT block the row,
because `ProgramProof.lean` ALSO ships `prog_def cxProgC`, so the subject is
`elabAt cxGadgets aenv F env cxProgC` rather than `elabAt … (Circ.call "cainxu2026" …)`.  A future
agent must NOT reach for the `.call` shape: there is nothing to find.

★★★ AND THE CIRCUIT PRICES.  At `bits=3, cm=2, N=Ninv=3, gSep=4, pieceLen=5, lgPiece=2,
wExp=wMul=W=numMults=numWinMul=1, tSize=2, nA=1` and `aenv = []`, the whole program refuses at
30 peels and reads `{ t := 826, toff := 118, cliff := 321, rot := 0, meas := 20 }` at 40.
That is `§20a` below, and it is the machine-checked half.

⚠ THOSE NUMBERS MOVED at `00143407`: they were `910 / 130 / 349` before the coset-prep narrowing.
The program runs `cosetPrepFromZero` TWICE, each `−6` Toffoli and `−14` Clifford, so
`130 − 12 = 118` and `349 − 28 = 321`; `t` is `7·toffoli` here because the `Σ tIdealRead` term is
`0` at this point.

⚠⚠⚠ **AND THE `resource` LINE READS THE SAME FIVE NUMBERS AT THAT POINT** — `t = 826`,
`toffoli = 118`, `clifford = 321`, `rot = 0`, `meas = 20`, computed key by key from
`toffCosetPrep` / `toffLaChain` / `cliffCosetPrep` / `cliffLaChain` / `measLaChain` /
`tIdealRead` / `rotIdealRead` / `cliffIdealRead`.  ⚠ **THAT HALF IS A HAND COMPUTATION, NOT A
THEOREM** — `SExpr.evalF` is ℂ-valued and therefore `noncomputable`, so the line cannot be `#eval`'d
and `decide` cannot see it; it was reproduced independently outside Lean and is recorded here as a
SIGNAL, not as evidence.  `a-tally-is-not-a-text` applies: do not cite it as a proof.

⇒ **THE VERDICT FOR THE NEXT AGENT: `cainxu2026` IS BLOCKED ON BOOKKEEPING, NOT ON A DIVERGENCE.**
The line and the circuit agree on all five constrained keys at the point tested, so the remaining
work is symbolic pricing lemmas for the fourteen gadgets between `cxProgC` and the priced leaves,
NONE of which exists today at `cxGadgets`:

    cxModExp · cxMultiplication · cxMultiplyAdd · cxLaAt · cxLaRunwayAt · cxUnlookup ·
    cxPhaseFixup · unaryQROMSegCoh · powerProduct · powerProductRelease · maskedPhaseFlips ·
    copyWindowTo · cxIQFT · cxIQFTRead

⚠ THREE OF THOSE ARE PRICED IN `Audit/GidneyEkera2021/ResourceProof.lean` (`copyWindowTo`,
`powerProduct`, `maskedPhaseFlips`) — **but against `geGadgets`, a DIFFERENT `GadgetEnv`**, so they
are TEMPLATES and not lemmas that can be applied here.  Restating them at `cxGadgets` is three of
the fourteen.

⚠ TWO OF THE FOURTEEN ARE NOT MERE COMPOSITION AND SHOULD BE COSTED FIRST:
* `maskedPhaseFlips` / `cxPhaseFixup` — the cell's cost reads `Tbar[tOff + mL]`, an **`ArrEnv`**
  entry, so the `clifford` column is DATA-DEPENDENT and the column can only be stated at an `aenv`
  that binds `Tbar` (the `.prog` line agrees — `czMasked` is a `Σ` over `bit(Tbar[…], mH)`).  The
  numbers above are at `aenv = []`, where BOTH rails read the array as `0`; that is a consistent
  point but a DEGENERATE one, and a future column must not be validated only there.
* `cxIQFTRead` — the inner ladder runs `(m·wExp // nA)·nA ≤ u < m·wExp + i`, so the `rot` trip count
  is `ladderLen(wExp, nA, m, i)`, a `//`-valued bound.  At the point tested it is `0` for every
  `(m, i)`, which is why `rot = 0` above; that too is degenerate and the symbolic column needs
  `evalF_fdiv_nat` at the ladder, not the numeral.
  ⚠⚠⚠ **RETRACTED 2026-08-25 — THE `//`-VALUED TRIP COUNT WAS THE WRONG SUSPECT.**  This bullet is
  right that the point is degenerate and right that `evalF_fdiv_nat` is needed; it is WRONG in
  naming `ladderLen` as the HAZARD.  When the readout columns were later measured off the degenerate
  point they did diverge — but `ladderLen` was correct at every point, both rails compute the trip
  count with the SAME `ladderLen`, and `cliffIdealRead = wExp + 2·Σ L`, a pure function of that same
  count, AGREED on every row where `t` and `rot` diverged.  The defect was in the PER-TRIP PRICE
  (`3` where `crzCost` charges `2`, and the `d = 1` site double-billed under `rot` and `t`), and it
  was fixed in `80_CainXu2026.prog`.  See §21j and `ladderLen_was_never_the_hazard`. -/

/-! ### §20a THE MACHINE-CHECKED HALF — the program's own circuit, priced -/

/-- The point every number in §20 is measured at.  ⚠ It binds `dim` and `recSlots` as well: the
    program's own `for … measure` tail reads `recSlots`-many record slots. -/
def cxProgEnv : VarEnv :=
  [ ("bits", 3), ("cm", 2), ("N", 3), ("Ninv", 3), ("gSep", 4), ("pieceLen", 5)
  , ("lgPiece", 2), ("wExp", 1), ("wMul", 1), ("W", 1), ("numMults", 1), ("numWinMul", 1)
  , ("tSize", 2), ("nA", 1), ("pBase", 0), ("wBase", 22), ("accBase", 100), ("addBase", 110)
  , ("ancZone", 44), ("addrZone", 200), ("expWire", 300), ("recBase", 310), ("ctrlWire", 320)
  , ("dim", 4096), ("recSlots", 64) ]

/-- ⚠⚠ THE PROGRAM IS NOT A GADGET.  This is the control that stops a future agent spending a
    session looking for `Circ.call "cainxu2026"`: `cxGadgets` does not contain it, and
    `prog_def cxProgC` is the only handle on the program's circuit. -/
theorem cainxu2026_is_not_a_gadget :
    GadgetEnv.find cxGadgets "cainxu2026" = none := rfl

set_option maxHeartbeats 4000000 in
/-- ★★★★★ **THE WHOLE PROGRAM PRICES.**  Every `.call` in `cxProgC` — through `cxModExp`, the QROM,
    the unlookup and the inverse QFT — inlines at 40 peels and the cost walk returns a vector.  This
    is the evidence that the `cainxu2026` row is REACHABLE; what it is missing is the fourteen
    SYMBOLIC pricing lemmas §20 names, not a rule and not a circuit. -/
theorem cainxu2026_program_prices_at_forty_peels :
    Circ.cost? cxProgEnv []
      (elabAt cxGadgets [] 40 cxProgEnv cxProgC)
      = some { t := 826, toff := 118, cliff := 321, rot := 0, meas := 20 } := rfl

set_option maxHeartbeats 4000000 in
/-- ⚠ …AND THE FUEL IS REAL: at 30 peels a `.call` still survives and the walk REFUSES.  A
    `∀`-shaped whole-program claim would have been satisfied by this `none`. -/
theorem cainxu2026_program_at_thirty_peels_refuses :
    Circ.cost? cxProgEnv []
      (elabAt cxGadgets [] 30 cxProgEnv cxProgC) = none := rfl


/-! ## §21 ★★★★★★ **THE WHOLE-PROGRAM COLUMN — §20's HAND COMPUTATION BECOMES A THEOREM**

★★ WHAT §20 LEFT OPEN, PRECISELY.  §20a already proves the CIRCUIT half by `rfl`
(`cainxu2026_program_prices_at_forty_peels`).  What it did **not** have was the SPEC half: the
sentence *"and the `resource` line reads the same five numbers at that point"* was flagged there,
correctly, as **a hand computation, not a theorem** — `a-tally-is-not-a-text`.  This section
supplies it, and then welds the two.

★★★ AND THE SPEC HALF IS **NOT** PINNED TO THE POINT.  §21d states
`cainxu2026_R_count_parsed` at ARBITRARY `bits, cm, N, Ninv, gSep, pieceLen, lgPiece, wExp, wMul,
W, numMults, numWinMul, tSize, nA` **and at an ARBITRARY pair of lookup tables** `T`, `Tbar` — the
`aenv = []` reading §20 warned was DEGENERATE is one instantiation of it, not the statement.  Only
the WELD is at a point, because only there does `Circ.cost?` return a vector.

⚠⚠ **SO THE HONEST HEADLINE IS: the whole-program column is CLOSED AT ONE POINT, not for all
parameters.**  That is strictly weaker than the 31 gadget columns above, every one of which is
`∀`-quantified in its gadget's own arguments.  The gap is exactly §20's list of fourteen missing
SYMBOLIC pricing lemmas: nothing here prices `cxModExp`, `cxLaAt`, `cxUnlookup`, … at a symbolic
`n`, and this section does not pretend to.  What has moved is that the SPEC side of the whole
program is now general and machine-checked, so the remaining work is entirely on the CIRCUIT side.

⚠ AND THE POINT IS NOT ADMISSIBLE.  §21f measures `cainxu2026`'s own `requires` at `cxProgEnv` and
finds THREE conjuncts FALSE (`numWinMul·wMul ≥ pieceCount·pieceLen`, the `numWinMul = ceilDiv(…)`
equation, and the `recSlots` equation).  `specCostOK` is not conditioned on `requires`, so the
column is a true and non-trivial claim there — but it is NOT the anti-vacuity certificate the other
31 columns ship, and it must not be read as one.  §21f states the refutation rather than hiding it.

## ★ WHAT IS REUSED, AND WHAT IS NEW

`QParamEval`'s `evalF_{add,mul,sub,fdiv,mod,sum,pow_two_var,bit}_nat` do all the walking; §12a/§15f/
§18d/§19d's `evalF_app{1,2,3,4,5}_unfold` do the peeling.  New here: `evalF_app{6,8,9}_unfold` (the
`define`s in this chain take up to NINE parameters), `evalF_min_nat` (`tIdealRead` is the file's
first `SExpr.min`), `evalF_pow_two_at` (`2^halfLo(w)` — an exponent that is a `define` CALL, not a
`.var`) and `evalF_idx_nat` (the ARRAY read `T[…]` / `Tbar[…]`).  ⚠ Those four are GENERIC facts
about `SExpr.evalF` and belong in `QParamEval.lean`, not in an audit file; they are here only
because this agent owns one file.  Promoting them is owed and is recorded in the report. -/

/-! ### §21a THE FOUR GENERIC BRIDGES -/

/-- `2^A` where the exponent is an ARBITRARY sub-expression.  §4's `evalF_pow_two_var` is the
    `.var` instance; `czUnlookup` writes `2^halfLo(w)`, a `define` CALL in the exponent. -/
theorem evalF_pow_two_at (F : Nat) (c : Ctx) (A : SExpr) (e : Nat)
    (hA : SExpr.evalF cxDefs F c A = ((e : ℕ) : ℂ)) :
    SExpr.evalF cxDefs F c (.pow (.lit 2) A) = ((2 ^ e : ℕ) : ℂ) := by
  rw [evalF_pow_any, evalF_lit_any, hA, toI_natCast, zpow_natCast]
  push_cast; ring

/-- ★ **`min` AT TWO ℕ-VALUED ARGUMENTS.**  ⚠ `SExpr.min` compares REAL PARTS, so the bridge is
    not `rfl`: it is `Nat.cast_le` in both directions. -/
theorem evalF_min_nat (F : Nat) (c : Ctx) (a b : SExpr) (av bv : Nat)
    (ha : SExpr.evalF cxDefs F c a = ((av : ℕ) : ℂ))
    (hb : SExpr.evalF cxDefs F c b = ((bv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs F c (.min a b) = ((min av bv : ℕ) : ℂ) := by
  rw [evalF_min_any, ha, hb]
  simp only [Complex.natCast_re]
  rcases le_total av bv with h | h
  · rw [if_pos (by exact_mod_cast h), min_eq_left h]
  · rcases eq_or_lt_of_le h with h2 | h2
    · subst h2; simp
    · rw [if_neg (by
        have : ((bv : ℕ) : ℝ) < ((av : ℕ) : ℝ) := by exact_mod_cast h2
        exact this.not_ge), min_eq_right h]

/-- ★★ **`max(A − 1, 0)` IS ℕ-MONUS — AND THE `max` IS WHAT MAKES IT SO.**  Without the `max` the
    two sides genuinely disagree at `A = 0` (ℂ gives `−1`, ℕ gives `0`), so `evalF_sub_nat` is the
    WRONG bridge for `rotIdealRead` and would need a `1 ≤ L` side condition the block's `requires`
    does not supply.  With the `max` they agree at EVERY `A` and nothing is assumed.
    ⚠ A restatement at `cxDefs` of `Audit/GidneyEkera2021/ResourceProof.lean` §18a's
    `evalF_max_sub_one`, which is `private` there and stated at `geDefs`.  Both belong in
    `QParamSpec/QParamEval.lean`; promoting them is owed. -/
theorem evalF_max_sub_one (F : Nat) (c : Ctx) (A : SExpr) (av : Nat)
    (hA : SExpr.evalF cxDefs F c A = ((av : ℕ) : ℂ)) :
    SExpr.evalF cxDefs F c (.max (.sub A (.lit 1)) (.lit 0)) = ((av - 1 : ℕ) : ℂ) := by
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

/-- ★★ **THE ARRAY READ.**  `T[E]` / `Tbar[E]` at a ctx whose `arrs` binds the name to a ℕ-valued
    table.  ⚠ This is what makes §21's `clifford` column general in the lookup DATA rather than
    true only where the table is all-zero. -/
theorem evalF_idx_nat (F : Nat) (c : Ctx) (nm : String) (E : SExpr) (f : ℕ → ℕ) (iv : Nat)
    (harr : c.lookupArr nm = fun i => ((f i : ℕ) : ℂ))
    (hE : SExpr.evalF cxDefs F c E = ((iv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs F c (.idx nm E) = ((f iv : ℕ) : ℂ) := by
  rw [evalF_idx_any, hE, harr]
  simp [toN, toI_natCast]

/-- Look a name up PAST one `Σ` binder. -/
private theorem look_under (c : Ctx) (v s : String) (w z : ℂ)
    (h : (v == s) = false) (hz : c.lookupVar s = z) :
    (c.withVar v w).lookupVar s = z := by
  simp only [Ctx.withVar, Ctx.lookupVar, List.find?_cons, h]
  exact hz

theorem evalF_app6_unfold (nm p q r s t u : String) (bd : SExpr)
    (hlk : cxDefs.find? (fun z => z.1 == nm)
      = some (nm, { params := [p, q, r, s, t, u], body := bd }))
    (F : Nat) (c : Ctx) (A B C D E G : SExpr) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app nm [A, B, C, D, E, G])
      = SExpr.evalF cxDefs F
          { c with vars := (p, SExpr.evalF cxDefs F c A)
                        :: (q, SExpr.evalF cxDefs F c B)
                        :: (r, SExpr.evalF cxDefs F c C)
                        :: (s, SExpr.evalF cxDefs F c D)
                        :: (t, SExpr.evalF cxDefs F c E)
                        :: (u, SExpr.evalF cxDefs F c G) :: c.vars } bd := by
  rw [evalF_app_any cxDefs F c nm nm [A, B, C, D, E, G] _ hlk]; rfl

theorem evalF_app8_unfold (nm p q r s t u v w : String) (bd : SExpr)
    (hlk : cxDefs.find? (fun z => z.1 == nm)
      = some (nm, { params := [p, q, r, s, t, u, v, w], body := bd }))
    (F : Nat) (c : Ctx) (A B C D E G H I : SExpr) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app nm [A, B, C, D, E, G, H, I])
      = SExpr.evalF cxDefs F
          { c with vars := (p, SExpr.evalF cxDefs F c A)
                        :: (q, SExpr.evalF cxDefs F c B)
                        :: (r, SExpr.evalF cxDefs F c C)
                        :: (s, SExpr.evalF cxDefs F c D)
                        :: (t, SExpr.evalF cxDefs F c E)
                        :: (u, SExpr.evalF cxDefs F c G)
                        :: (v, SExpr.evalF cxDefs F c H)
                        :: (w, SExpr.evalF cxDefs F c I) :: c.vars } bd := by
  rw [evalF_app_any cxDefs F c nm nm [A, B, C, D, E, G, H, I] _ hlk]; rfl

theorem evalF_app9_unfold (nm p q r s t u v w x : String) (bd : SExpr)
    (hlk : cxDefs.find? (fun z => z.1 == nm)
      = some (nm, { params := [p, q, r, s, t, u, v, w, x], body := bd }))
    (F : Nat) (c : Ctx) (A B C D E G H I J : SExpr) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app nm [A, B, C, D, E, G, H, I, J])
      = SExpr.evalF cxDefs F
          { c with vars := (p, SExpr.evalF cxDefs F c A)
                        :: (q, SExpr.evalF cxDefs F c B)
                        :: (r, SExpr.evalF cxDefs F c C)
                        :: (s, SExpr.evalF cxDefs F c D)
                        :: (t, SExpr.evalF cxDefs F c E)
                        :: (u, SExpr.evalF cxDefs F c G)
                        :: (v, SExpr.evalF cxDefs F c H)
                        :: (w, SExpr.evalF cxDefs F c I)
                        :: (x, SExpr.evalF cxDefs F c J) :: c.vars } bd := by
  rw [evalF_app_any cxDefs F c nm nm [A, B, C, D, E, G, H, I, J] _ hlk]; rfl

/-! ### §21b THE ℕ MODEL — one `def` per `define`, in the ASSOCIATION THE PARSE HAS

⚠ These are not a second semantics: each is the ℕ value a §21c lemma PROVES the parsed `SExpr`
reads to.  They are written left-associated exactly as the parser builds the tree, so the
`evalF_add_nat` chain lands on them syntactically. -/

def halfLoN (w : Nat) : Nat := w / 2
def halfHiN (w : Nat) : Nat := w - w / 2
def toffPPN (k : Nat) : Nat := 2 ^ k - k - 1
def cliffPPN (k : Nat) : Nat := k + 1
/-- ⚠⚠ `5`, NOT `3` — the release cell is `H ⨾ measure ⨾ when(CZ ⨾ X)` and `CZ` is THREE Cliffords
    (`crzCost 0 = { cliff := 3 }`, `CZ = H·CX·H`), so the cell is `1 + 3 + 1 = 5`.  The `.prog`
    line read `3*toffPP(k)` until 2026-08-25 and was refuted by its own circuit; `80_CainXu2026.prog`
    §`cliffPPRelease` records the five measured points. -/
def cliffPPReleaseN (k : Nat) : Nat := 5 * toffPPN k + k + 1
def measPPReleaseN (k : Nat) : Nat := toffPPN k
def qromN (d : Nat) : Nat := 2 ^ d - 1
def toffPhaseupN (w : Nat) : Nat := toffPPN (halfLoN w) + toffPPN (halfHiN w)
def pieceCountN (b sep : Nat) : Nat := (b + sep - 1) / sep

def toffLookupAddN (w b sep plen lg : Nat) : Nat :=
  (qromN w + pieceCountN b sep * ipToffN plen lg) + toffPhaseupN w

def toffLaChainN (we wm b sep plen lg nm nwm : Nat) : Nat :=
  2 * nm * nwm * toffLookupAddN (we + wm) b sep plen lg

def cliffQROMN (tf : ℕ → ℕ) (d ww base tOff : Nat) : Nat :=
  7 * (2 ^ d - 1)
    + ∑ a ∈ Finset.range (2 ^ d), ∑ j ∈ Finset.range ww,
        (if (tf (tOff + base + a)).testBit j then 1 else 0)

def czMaskedN (tbf : ℕ → ℕ) (kL kH tOff : Nat) : Nat :=
  ∑ mL ∈ Finset.range (2 ^ kL), ∑ mH ∈ Finset.range (2 ^ kH),
    (if (tbf (tOff + mL)).testBit mH then 1 else 0)

def czUnlookupN (tbf : ℕ → ℕ) (ww w tOff : Nat) : Nat :=
  ∑ i ∈ Finset.range ww,
    czMaskedN tbf (halfLoN w) (halfHiN w) (tOff * (ww * 2 ^ halfLoN w) + i * 2 ^ halfLoN w)

/-- ⚠⚠ THE `3 *` ON `czUnlookupN` IS THE SECOND HALF OF THE 2026-08-25 CZ CORRECTION, and it is
    **LATENT AT `Tbar ≡ 0`** — which is exactly where §20/§21h took their measurements, so it was
    invisible to every number in this file until the table was made non-zero on purpose.
    `czUnlookup` counts CZ GATES; the Clifford column must charge `crzCost 0 = 3` for each. -/
def cliffUnlookupN (tbf : ℕ → ℕ) (ww w tOff : Nat) : Nat :=
  ((((2 * ww + cliffPPN (halfLoN w)) + cliffPPN (halfHiN w)) + cliffPPReleaseN (halfLoN w))
      + cliffPPReleaseN (halfHiN w)) + 3 * czUnlookupN tbf ww w tOff

def cliffLookupAddN (tf tbf : ℕ → ℕ) (w ww b sep plen tOff : Nat) : Nat :=
  (cliffQROMN tf w ww 0 tOff + pieceCountN b sep * (6 * plen - 7))
    + cliffUnlookupN tbf ww w tOff

def cliffLaChainN (tf tbf : ℕ → ℕ) (we wm ww b sep plen nm nwm ts : Nat) : Nat :=
  ∑ m ∈ Finset.range nm, ∑ p ∈ Finset.range 2, ∑ k ∈ Finset.range nwm,
    ((2 * we + 2 * wm)
      + cliffLookupAddN tf tbf (we + wm) ww b sep plen (((2 * m + p) * nwm + k) * ts))

def measUnlookupN (ww w : Nat) : Nat :=
  (ww + measPPReleaseN (halfLoN w)) + measPPReleaseN (halfHiN w)

def measLookupAddN (w ww : Nat) : Nat := qromN w + measUnlookupN ww w

def measLaChainN (we wm ww nm nwm : Nat) : Nat := 2 * nm * nwm * measLookupAddN (we + wm) ww

def regWidthN (b sep plen : Nat) : Nat := pieceCountN b sep * (2 * plen + 1)

def ladderLenN (we na m i : Nat) : Nat := (m * we + i) - (m * we / na) * na

/-! ⚠⚠ THE TWO READOUT COLUMNS MOVED AT 2026-08-25, THE TRIP COUNT DID NOT.  `cxIQFTRead`'s inner
trip `k` sits at `u = lo + k`, so its `Rz` index is `d = L − k` with `L = ladderLen(we, na, m, i)`:
the indices enumerate `L, L−1, …, 1` and **NEVER `0`**.  `crzCost` splits them in exactly one place —
`crzCost 1 = { t := 2, cliff := 2 }`, `crzCost (j+2) = { rot := 2, cliff := 2 }` — so per inner loop
`t = 2·min(L,1)`, `rot = 2·max(L−1,0)`, `cliff = 2·L`.

* `tIdealReadN`'s multiplier was `3`, transcribed from `00_GRAMMAR.md` §9.4's THREE-rotation ruling
  for a `ctrl Rz`; the frozen COST MODEL charges `2` (the filed defect
  `crzCost-undercounts-by-one-rotation`), and a `resource` line is an obligation about `Circ.cost?`.
* `rotIdealReadN` was `3 * Σ L`, which billed the `d = 1` site as a rotation — but `rzCost 2` files
  it under `t`, where `tIdealRead` ALSO charged it.  ★ That half is wrong under BOTH cost models.
  ⚠ ℕ-monus `L - 1` is the `max(L − 1, 0)` the parsed body writes; the `max` is load-bearing, since
  `L = 0` genuinely happens (at `i = 0` with `m·we % na = 0`).
* `cliffIdealReadN` is UNCHANGED — the Clifford column was right all along. -/

def tIdealReadN (we na m : Nat) : Nat := 2 * ∑ i ∈ Finset.range we, min (ladderLenN we na m i) 1
def rotIdealReadN (we na m : Nat) : Nat := 2 * ∑ i ∈ Finset.range we, (ladderLenN we na m i - 1)
def cliffIdealReadN (we na m : Nat) : Nat := we + 2 * ∑ i ∈ Finset.range we, ladderLenN we na m i

/-- `k + 1 ≤ 2^k` — the ONE arithmetic fact `toffPP`'s two ℕ subtractions need, at every `k`.
    ⚠ Without it `2^k − k − 1` in ℕ and in ℂ are different functions. -/
theorem toffPP_guard (k : Nat) : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self

/-! ### §21c THE `*_lookup` PINS — `rfl` AGAINST `cxDefs`

⚠ One per `define` this section depends on.  `a-pin-on-a-call-cannot-witness-its-callee`: an
`.app`-HEAD pin would survive a `.prog` edit that changed the body. -/

theorem halfLo_lookup :
    cxDefs.find? (fun p => p.1 == "halfLo")
      = some ("halfLo", { params := ["w"], body := SExpr.fdiv (.var "w") (.lit 2) }) := rfl

theorem halfHi_lookup :
    cxDefs.find? (fun p => p.1 == "halfHi")
      = some ("halfHi", ⟨["w"], [], SExpr.sub (.var "w") (.fdiv (.var "w") (.lit 2))⟩) := rfl

theorem toffPP_lookup :
    cxDefs.find? (fun p => p.1 == "toffPP")
      = some ("toffPP", ⟨["k"], [], SExpr.sub (.sub (.pow (.lit 2) (.var "k")) (.var "k")) (.lit 1)⟩) := rfl

theorem cliffPP_lookup :
    cxDefs.find? (fun p => p.1 == "cliffPP")
      = some ("cliffPP", { params := ["k"], body := SExpr.add (.var "k") (.lit 1) }) := rfl

theorem cliffPPRelease_lookup :
    cxDefs.find? (fun p => p.1 == "cliffPPRelease")
      = some ("cliffPPRelease", ⟨["k"], [], SExpr.add (.add (.mul (.lit 5) (.app "toffPP" [.var "k"])) (.var "k"))
                            (.lit 1)⟩) := rfl

theorem measPPRelease_lookup :
    cxDefs.find? (fun p => p.1 == "measPPRelease")
      = some ("measPPRelease", ⟨["k"], [], SExpr.app "toffPP" [.var "k"]⟩) := rfl

theorem toffQROM_lookup :
    cxDefs.find? (fun p => p.1 == "toffQROM")
      = some ("toffQROM", ⟨["d"], [], SExpr.sub (.pow (.lit 2) (.var "d")) (.lit 1)⟩) := rfl

theorem measQROM_lookup :
    cxDefs.find? (fun p => p.1 == "measQROM")
      = some ("measQROM", ⟨["d"], [], SExpr.sub (.pow (.lit 2) (.var "d")) (.lit 1)⟩) := rfl

theorem toffPhaseup_lookup :
    cxDefs.find? (fun p => p.1 == "toffPhaseup")
      = some ("toffPhaseup", ⟨["w"], [], SExpr.add (.app "toffPP" [.app "halfLo" [.var "w"]])
                            (.app "toffPP" [.app "halfHi" [.var "w"]])⟩) := rfl

theorem toffLookupAdd_lookup :
    cxDefs.find? (fun p => p.1 == "toffLookupAdd")
      = some ("toffLookupAdd", ⟨["w", "b", "sep", "plen", "lg"], [], SExpr.add
            (.add (.app "toffQROM" [.var "w"])
                  (.app "toffRunwayQ" [.var "b", .var "sep", .var "plen", .var "lg"]))
            (.app "toffPhaseup" [.var "w"])⟩) := rfl

theorem toffLaChain_lookup :
    cxDefs.find? (fun p => p.1 == "toffLaChain")
      = some ("toffLaChain", ⟨["we", "wm", "b", "sep", "plen", "lg", "nm", "nwm"], [], SExpr.mul (.mul (.mul (.lit 2) (.var "nm")) (.var "nwm"))
            (.app "toffLookupAdd"
              [.add (.var "we") (.var "wm"), .var "b", .var "sep", .var "plen", .var "lg"])⟩)
      := rfl

theorem cliffQROM_lookup :
    cxDefs.find? (fun p => p.1 == "cliffQROM")
      = some ("cliffQROM", ⟨["d", "ww", "base", "tOff"], [], SExpr.add
            (.mul (.lit 7) (.sub (.pow (.lit 2) (.var "d")) (.lit 1)))
            (.sum "a" (.pow (.lit 2) (.var "d"))
              (.sum "j" (.var "ww")
                (.app "bit"
                  [.idx "T" (.add (.add (.var "tOff") (.var "base")) (.var "a")),
                   .var "j"])))⟩) := rfl

theorem czMasked_lookup :
    cxDefs.find? (fun p => p.1 == "czMasked")
      = some ("czMasked", ⟨["kL", "kH", "tOff"], [], SExpr.sum "mL" (.pow (.lit 2) (.var "kL"))
            (.sum "mH" (.pow (.lit 2) (.var "kH"))
              (.app "bit" [.idx "Tbar" (.add (.var "tOff") (.var "mL")), .var "mH"]))⟩) := rfl

theorem czUnlookup_lookup :
    cxDefs.find? (fun p => p.1 == "czUnlookup")
      = some ("czUnlookup", ⟨["ww", "w", "tOff"], [], SExpr.sum "i" (.var "ww")
            (.app "czMasked"
              [.app "halfLo" [.var "w"], .app "halfHi" [.var "w"],
               .add (.mul (.var "tOff")
                       (.mul (.var "ww") (.pow (.lit 2) (.app "halfLo" [.var "w"]))))
                    (.mul (.var "i") (.pow (.lit 2) (.app "halfLo" [.var "w"])))])⟩) := rfl

theorem cliffUnlookup_lookup :
    cxDefs.find? (fun p => p.1 == "cliffUnlookup")
      = some ("cliffUnlookup", ⟨["ww", "w", "tOff"], [], SExpr.add
            (.add (.add (.add (.add (.mul (.lit 2) (.var "ww"))
                                    (.app "cliffPP" [.app "halfLo" [.var "w"]]))
                              (.app "cliffPP" [.app "halfHi" [.var "w"]]))
                        (.app "cliffPPRelease" [.app "halfLo" [.var "w"]]))
                  (.app "cliffPPRelease" [.app "halfHi" [.var "w"]]))
            (.mul (.lit 3) (.app "czUnlookup" [.var "ww", .var "w", .var "tOff"]))⟩) := rfl

theorem cliffLookupAdd_lookup :
    cxDefs.find? (fun p => p.1 == "cliffLookupAdd")
      = some ("cliffLookupAdd", ⟨["w", "ww", "b", "sep", "plen", "tOff"], [], SExpr.add
            (.add (.app "cliffQROM" [.var "w", .var "ww", .lit 0, .var "tOff"])
                  (.app "cliffRunwayQ" [.var "b", .var "sep", .var "plen"]))
            (.app "cliffUnlookup" [.var "ww", .var "w", .var "tOff"])⟩) := rfl

theorem cliffLaChain_lookup :
    cxDefs.find? (fun p => p.1 == "cliffLaChain")
      = some ("cliffLaChain",
          ⟨["we", "wm", "ww", "b", "sep", "plen", "nm", "nwm", "ts"], [], SExpr.sum "m" (.var "nm")
              (.sum "p" (.lit 2)
                (.sum "k" (.var "nwm")
                  (.add (.add (.mul (.lit 2) (.var "we")) (.mul (.lit 2) (.var "wm")))
                    (.app "cliffLookupAdd"
                      [.add (.var "we") (.var "wm"), .var "ww", .var "b", .var "sep",
                       .var "plen",
                       .mul (.add (.mul (.add (.mul (.lit 2) (.var "m")) (.var "p"))
                                        (.var "nwm"))
                                  (.var "k"))
                            (.var "ts")]))))⟩) := rfl

theorem measUnlookup_lookup :
    cxDefs.find? (fun p => p.1 == "measUnlookup")
      = some ("measUnlookup", ⟨["ww", "w"], [], SExpr.add
            (.add (.var "ww") (.app "measPPRelease" [.app "halfLo" [.var "w"]]))
            (.app "measPPRelease" [.app "halfHi" [.var "w"]])⟩) := rfl

theorem measLookupAdd_lookup :
    cxDefs.find? (fun p => p.1 == "measLookupAdd")
      = some ("measLookupAdd", ⟨["w", "ww"], [], SExpr.add (.app "measQROM" [.var "w"])
                            (.app "measUnlookup" [.var "ww", .var "w"])⟩) := rfl

theorem measLaChain_lookup :
    cxDefs.find? (fun p => p.1 == "measLaChain")
      = some ("measLaChain", ⟨["we", "wm", "ww", "nm", "nwm"], [], SExpr.mul (.mul (.mul (.lit 2) (.var "nm")) (.var "nwm"))
            (.app "measLookupAdd" [.add (.var "we") (.var "wm"), .var "ww"])⟩) := rfl

theorem regWidth_lookup :
    cxDefs.find? (fun p => p.1 == "regWidth")
      = some ("regWidth", ⟨["b", "sep", "plen"], [], SExpr.mul (.app "pieceCount" [.var "b", .var "sep"])
                            (.add (.mul (.lit 2) (.var "plen")) (.lit 1))⟩) := rfl

theorem ladderLen_lookup :
    cxDefs.find? (fun p => p.1 == "ladderLen")
      = some ("ladderLen", ⟨["we", "na", "m", "i"], [], SExpr.sub (.add (.mul (.var "m") (.var "we")) (.var "i"))
            (.mul (.fdiv (.mul (.var "m") (.var "we")) (.var "na")) (.var "na"))⟩) := rfl

theorem tIdealRead_lookup :
    cxDefs.find? (fun p => p.1 == "tIdealRead")
      = some ("tIdealRead", ⟨["we", "na", "m"], [], SExpr.mul (.lit 2)
            (.sum "i" (.var "we")
              (.min (.app "ladderLen" [.var "we", .var "na", .var "m", .var "i"])
                    (.lit 1)))⟩) := rfl

/-- ⚠ THE `max` IS PART OF THE PIN.  The parsed body is `2*(Σ i < we . max(ladderLen(…) − 1, 0))`;
    a pin written `.sub` without the `.max` would be a pin on a DIFFERENT `define`. -/
theorem rotIdealRead_lookup :
    cxDefs.find? (fun p => p.1 == "rotIdealRead")
      = some ("rotIdealRead", ⟨["we", "na", "m"], [], SExpr.mul (.lit 2)
            (.sum "i" (.var "we")
              (.max (.sub (.app "ladderLen" [.var "we", .var "na", .var "m", .var "i"])
                          (.lit 1))
                    (.lit 0)))⟩) := rfl

theorem cliffIdealRead_lookup :
    cxDefs.find? (fun p => p.1 == "cliffIdealRead")
      = some ("cliffIdealRead", ⟨["we", "na", "m"], [], SExpr.add (.var "we")
            (.mul (.lit 2)
              (.sum "i" (.var "we")
                (.app "ladderLen" [.var "we", .var "na", .var "m", .var "i"])))⟩) := rfl


/-! ### §21d THE `define` VALUES — one lemma per `define`, at ARBITRARY arguments

⚠ THE FUEL OFFSET IS THE `define`'s CALL DEPTH, and it is not decoration: `evalF`'s `.app` arm
spends exactly one unit, so a lemma stated one short is FALSE, not merely weaker. -/

theorem evalF_sum_finset (F : Nat) (c : Ctx) (v : String) (bd bo : SExpr) (n : Nat)
    (g : Nat → Nat) (hn : toN (SExpr.evalF cxDefs F c bd) = n)
    (hpt : ∀ j, j < n → SExpr.evalF cxDefs F (c.withVar v ((j : ℕ) : ℂ)) bo = ((g j : ℕ) : ℂ)) :
    SExpr.evalF cxDefs F c (.sum v bd bo) = (((∑ j ∈ Finset.range n, g j : ℕ)) : ℂ) := by
  rw [evalF_sum_nat cxDefs F c v bd bo n g hn hpt, list_map_sum_eq_finset_sum]

theorem halfLo_value_at (F : Nat) (c : Ctx) (A : SExpr) (wv : Nat)
    (hA : SExpr.evalF cxDefs F c A = ((wv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app "halfLo" [A]) = ((halfLoN wv : ℕ) : ℂ) := by
  simp only [halfLoN]
  rw [evalF_app1_unfold "halfLo" "w" _ halfLo_lookup F c A, hA]
  set c1 : Ctx := { c with vars := ("w", ((wv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_fdiv_nat cxDefs F c1 _ _ wv 2 (by rw [evalF_var_any]; exact l1)
    (evalF_lit_any cxDefs F c1 2)

theorem halfHi_value_at (F : Nat) (c : Ctx) (A : SExpr) (wv : Nat)
    (hA : SExpr.evalF cxDefs F c A = ((wv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app "halfHi" [A]) = ((halfHiN wv : ℕ) : ℂ) := by
  simp only [halfHiN]
  rw [evalF_app1_unfold "halfHi" "w" _ halfHi_lookup F c A, hA]
  set c1 : Ctx := { c with vars := ("w", ((wv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_sub_nat cxDefs F c1 _ _ wv (wv / 2) (Nat.div_le_self _ _)
    (by rw [evalF_var_any]; exact l1)
    (evalF_fdiv_nat cxDefs F c1 _ _ wv 2 (by rw [evalF_var_any]; exact l1)
      (evalF_lit_any cxDefs F c1 2))

/-- ⚠ BOTH ℕ subtractions in `2^k − k − 1` are guarded by `toffPP_guard`; in ℂ they are not
    subtractions of the same thing at all. -/
theorem toffPP_value_at (F : Nat) (c : Ctx) (A : SExpr) (kv : Nat)
    (hA : SExpr.evalF cxDefs F c A = ((kv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app "toffPP" [A]) = ((toffPPN kv : ℕ) : ℂ) := by
  simp only [toffPPN]
  rw [evalF_app1_unfold "toffPP" "k" _ toffPP_lookup F c A, hA]
  set c1 : Ctx := { c with vars := ("k", ((kv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "k" = ((kv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have hg := toffPP_guard kv
  exact evalF_sub_nat cxDefs F c1 _ _ (2 ^ kv - kv) 1 (by omega)
    (evalF_sub_nat cxDefs F c1 _ _ (2 ^ kv) kv (by omega)
      (evalF_pow_two_at F c1 (.var "k") kv (by rw [evalF_var_any]; exact l1))
      (by rw [evalF_var_any]; exact l1))
    (evalF_lit_any cxDefs F c1 1)

theorem cliffPP_value_at (F : Nat) (c : Ctx) (A : SExpr) (kv : Nat)
    (hA : SExpr.evalF cxDefs F c A = ((kv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app "cliffPP" [A]) = ((cliffPPN kv : ℕ) : ℂ) := by
  simp only [cliffPPN]
  rw [evalF_app1_unfold "cliffPP" "k" _ cliffPP_lookup F c A, hA]
  set c1 : Ctx := { c with vars := ("k", ((kv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "k" = ((kv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat cxDefs F c1 _ _ kv 1 (by rw [evalF_var_any]; exact l1)
    (evalF_lit_any cxDefs F c1 1)

theorem cliffPPRelease_value_at (F : Nat) (c : Ctx) (A : SExpr) (kv : Nat)
    (hA : SExpr.evalF cxDefs (F + 1) c A = ((kv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 2) c (SExpr.app "cliffPPRelease" [A])
      = ((cliffPPReleaseN kv : ℕ) : ℂ) := by
  simp only [cliffPPReleaseN]
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app1_unfold "cliffPPRelease" "k" _ cliffPPRelease_lookup (F + 1) c A, hA]
  set c1 : Ctx := { c with vars := ("k", ((kv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "k" = ((kv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat cxDefs (F + 1) c1 _ _ (5 * toffPPN kv + kv) 1
    (evalF_add_nat cxDefs (F + 1) c1 _ _ (5 * toffPPN kv) kv
      (evalF_mul_nat cxDefs (F + 1) c1 _ _ 5 (toffPPN kv)
        (evalF_lit_any cxDefs (F + 1) c1 5)
        (toffPP_value_at F c1 (.var "k") kv (by rw [evalF_var_any]; exact l1)))
      (by rw [evalF_var_any]; exact l1))
    (evalF_lit_any cxDefs (F + 1) c1 1)

theorem measPPRelease_value_at (F : Nat) (c : Ctx) (A : SExpr) (kv : Nat)
    (hA : SExpr.evalF cxDefs (F + 1) c A = ((kv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 2) c (SExpr.app "measPPRelease" [A])
      = ((measPPReleaseN kv : ℕ) : ℂ) := by
  simp only [measPPReleaseN]
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app1_unfold "measPPRelease" "k" _ measPPRelease_lookup (F + 1) c A, hA]
  set c1 : Ctx := { c with vars := ("k", ((kv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "k" = ((kv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact toffPP_value_at F c1 (.var "k") kv (by rw [evalF_var_any]; exact l1)

/-- ★ ONE PROOF, TWO `define`s: `toffQROM` and `measQROM` have the SAME body `2^d − 1` — a unary
    QROM emits one Toffoli and one measurement per address above the first. -/
theorem qromLike_value_at (nm : String) (F : Nat) (c : Ctx) (A : SExpr) (dv : Nat)
    (hlk : cxDefs.find? (fun q => q.1 == nm)
      = some (nm, ⟨["d"], [], SExpr.sub (.pow (.lit 2) (.var "d")) (.lit 1)⟩))
    (hA : SExpr.evalF cxDefs F c A = ((dv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app nm [A]) = ((qromN dv : ℕ) : ℂ) := by
  simp only [qromN]
  rw [evalF_app1_unfold nm "d" _ hlk F c A, hA]
  set c1 : Ctx := { c with vars := ("d", ((dv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "d" = ((dv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_sub_nat cxDefs F c1 _ _ (2 ^ dv) 1 Nat.one_le_two_pow
    (evalF_pow_two_at F c1 (.var "d") dv (by rw [evalF_var_any]; exact l1))
    (evalF_lit_any cxDefs F c1 1)

theorem toffPhaseup_value_at (F : Nat) (c : Ctx) (A : SExpr) (wv : Nat)
    (hA : SExpr.evalF cxDefs (F + 2) c A = ((wv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 3) c (SExpr.app "toffPhaseup" [A])
      = ((toffPhaseupN wv : ℕ) : ℂ) := by
  simp only [toffPhaseupN]
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app1_unfold "toffPhaseup" "w" _ toffPhaseup_lookup (F + 2) c A, hA]
  set c1 : Ctx := { c with vars := ("w", ((wv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat cxDefs (F + 2) c1 _ _ (toffPPN (halfLoN wv)) (toffPPN (halfHiN wv))
    (toffPP_value_at (F + 1) c1 (.app "halfLo" [.var "w"]) (halfLoN wv)
      (halfLo_value_at F c1 (.var "w") wv (by rw [evalF_var_any]; exact l1)))
    (toffPP_value_at (F + 1) c1 (.app "halfHi" [.var "w"]) (halfHiN wv)
      (halfHi_value_at F c1 (.var "w") wv (by rw [evalF_var_any]; exact l1)))

/-- §18d's `toffRunwayQ_at_ctx` is this at `cxCtxRW` and at `.var` arguments; the lookup-addition
    chain calls it at `pieceLen` under two `define` peels, so it needs the general form. -/
theorem toffRunwayQ_value_at (F : Nat) (c : Ctx) (A B C D : SExpr) (bv sv pv lgv : Nat)
    (hA : SExpr.evalF cxDefs (F + 5) c A = ((bv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 5) c B = ((sv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 5) c C = ((pv : ℕ) : ℂ))
    (hD : SExpr.evalF cxDefs (F + 5) c D = ((lgv : ℕ) : ℂ))
    (hbs : 1 ≤ bv + sv) (hgt : 2 < pv) (hlo : 2 ^ lgv ≤ pv) (hhi : pv < 2 * 2 ^ lgv) :
    SExpr.evalF cxDefs (F + 6) c (SExpr.app "toffRunwayQ" [A, B, C, D])
      = ((pieceCountN bv sv * ipToffN pv lgv : ℕ) : ℂ) := by
  simp only [pieceCountN]
  rw [show F + 6 = (F + 5) + 1 from rfl,
      evalF_app4_unfold "toffRunwayQ" "b" "sep" "plen" "lg" _ toffRunwayQ_lookup (F + 5) c A B C D,
      hA, hB, hC, hD]
  set c1 : Ctx := { c with vars := ("b", ((bv : ℕ) : ℂ)) :: ("sep", ((sv : ℕ) : ℂ))
      :: ("plen", ((pv : ℕ) : ℂ)) :: ("lg", ((lgv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "sep" = ((sv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "plen" = ((pv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l4 : c1.lookupVar "lg" = ((lgv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat cxDefs (F + 5) c1 _ _ ((bv + sv - 1) / sv) (ipToffN pv lgv)
    (pieceCount_value_at (F + 3) c1 (.var "b") (.var "sep") bv sv
      (by rw [evalF_var_any]; exact l1) (by rw [evalF_var_any]; exact l2) hbs)
    (ipToff_value_at F c1 (.var "plen") (.var "lg") pv lgv
      (by rw [evalF_var_any]; exact l3) (by rw [evalF_var_any]; exact l4) hgt hlo hhi)

theorem cliffRunwayQ_value_at (F : Nat) (c : Ctx) (A B C : SExpr) (bv sv pv : Nat)
    (hA : SExpr.evalF cxDefs (F + 2) c A = ((bv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 2) c B = ((sv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 2) c C = ((pv : ℕ) : ℂ))
    (hbs : 1 ≤ bv + sv) (hgt : 2 < pv) :
    SExpr.evalF cxDefs (F + 3) c (SExpr.app "cliffRunwayQ" [A, B, C])
      = ((pieceCountN bv sv * (6 * pv - 7) : ℕ) : ℂ) := by
  simp only [pieceCountN]
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app3_unfold "cliffRunwayQ" "b" "sep" "plen" _ cliffRunwayQ_lookup (F + 2) c A B C,
      hA, hB, hC]
  set c1 : Ctx := { c with vars := ("b", ((bv : ℕ) : ℂ)) :: ("sep", ((sv : ℕ) : ℂ))
      :: ("plen", ((pv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "sep" = ((sv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "plen" = ((pv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat cxDefs (F + 2) c1 _ _ ((bv + sv - 1) / sv) (6 * pv - 7)
    (pieceCount_value_at F c1 (.var "b") (.var "sep") bv sv
      (by rw [evalF_var_any]; exact l1) (by rw [evalF_var_any]; exact l2) hbs)
    (ipCliffD_value_at (F + 1) c1 (.var "plen") pv (by rw [evalF_var_any]; exact l3) hgt)

theorem toffLookupAdd_value_at (F : Nat) (c : Ctx) (A B C D E : SExpr)
    (wv bv sv pv lgv : Nat)
    (hA : SExpr.evalF cxDefs (F + 6) c A = ((wv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 6) c B = ((bv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 6) c C = ((sv : ℕ) : ℂ))
    (hD : SExpr.evalF cxDefs (F + 6) c D = ((pv : ℕ) : ℂ))
    (hE : SExpr.evalF cxDefs (F + 6) c E = ((lgv : ℕ) : ℂ))
    (hbs : 1 ≤ bv + sv) (hgt : 2 < pv) (hlo : 2 ^ lgv ≤ pv) (hhi : pv < 2 * 2 ^ lgv) :
    SExpr.evalF cxDefs (F + 7) c (SExpr.app "toffLookupAdd" [A, B, C, D, E])
      = ((toffLookupAddN wv bv sv pv lgv : ℕ) : ℂ) := by
  simp only [toffLookupAddN]
  rw [show F + 7 = (F + 6) + 1 from rfl,
      evalF_app5_unfold "toffLookupAdd" "w" "b" "sep" "plen" "lg" _ toffLookupAdd_lookup
        (F + 6) c A B C D E, hA, hB, hC, hD, hE]
  set c1 : Ctx := { c with vars := ("w", ((wv : ℕ) : ℂ)) :: ("b", ((bv : ℕ) : ℂ))
      :: ("sep", ((sv : ℕ) : ℂ)) :: ("plen", ((pv : ℕ) : ℂ)) :: ("lg", ((lgv : ℕ) : ℂ))
      :: c.vars } with hc1
  have l0 : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l1 : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "sep" = ((sv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "plen" = ((pv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l4 : c1.lookupVar "lg" = ((lgv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat cxDefs (F + 6) c1 _ _
    (qromN wv + pieceCountN bv sv * ipToffN pv lgv) (toffPhaseupN wv)
    (evalF_add_nat cxDefs (F + 6) c1 _ _ (qromN wv) (pieceCountN bv sv * ipToffN pv lgv)
      (qromLike_value_at "toffQROM" (F + 5) c1 (.var "w") wv toffQROM_lookup
        (by rw [evalF_var_any]; exact l0))
      (toffRunwayQ_value_at F c1 (.var "b") (.var "sep") (.var "plen") (.var "lg") bv sv pv lgv
        (by rw [evalF_var_any]; exact l1) (by rw [evalF_var_any]; exact l2)
        (by rw [evalF_var_any]; exact l3) (by rw [evalF_var_any]; exact l4) hbs hgt hlo hhi))
    (toffPhaseup_value_at (F + 3) c1 (.var "w") wv (by rw [evalF_var_any]; exact l0))

theorem toffLaChain_value_at (F : Nat) (c : Ctx) (A B C D E G H I : SExpr)
    (wev wmv bv sv pv lgv nmv nwmv : Nat)
    (hA : SExpr.evalF cxDefs (F + 7) c A = ((wev : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 7) c B = ((wmv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 7) c C = ((bv : ℕ) : ℂ))
    (hD : SExpr.evalF cxDefs (F + 7) c D = ((sv : ℕ) : ℂ))
    (hE : SExpr.evalF cxDefs (F + 7) c E = ((pv : ℕ) : ℂ))
    (hG : SExpr.evalF cxDefs (F + 7) c G = ((lgv : ℕ) : ℂ))
    (hH : SExpr.evalF cxDefs (F + 7) c H = ((nmv : ℕ) : ℂ))
    (hI : SExpr.evalF cxDefs (F + 7) c I = ((nwmv : ℕ) : ℂ))
    (hbs : 1 ≤ bv + sv) (hgt : 2 < pv) (hlo : 2 ^ lgv ≤ pv) (hhi : pv < 2 * 2 ^ lgv) :
    SExpr.evalF cxDefs (F + 8) c (SExpr.app "toffLaChain" [A, B, C, D, E, G, H, I])
      = ((toffLaChainN wev wmv bv sv pv lgv nmv nwmv : ℕ) : ℂ) := by
  simp only [toffLaChainN]
  rw [show F + 8 = (F + 7) + 1 from rfl,
      evalF_app8_unfold "toffLaChain" "we" "wm" "b" "sep" "plen" "lg" "nm" "nwm" _
        toffLaChain_lookup (F + 7) c A B C D E G H I, hA, hB, hC, hD, hE, hG, hH, hI]
  set c1 : Ctx := { c with vars := ("we", ((wev : ℕ) : ℂ)) :: ("wm", ((wmv : ℕ) : ℂ))
      :: ("b", ((bv : ℕ) : ℂ)) :: ("sep", ((sv : ℕ) : ℂ)) :: ("plen", ((pv : ℕ) : ℂ))
      :: ("lg", ((lgv : ℕ) : ℂ)) :: ("nm", ((nmv : ℕ) : ℂ)) :: ("nwm", ((nwmv : ℕ) : ℂ))
      :: c.vars } with hc1
  have lwe : c1.lookupVar "we" = ((wev : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lwm : c1.lookupVar "wm" = ((wmv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lb : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lsep : c1.lookupVar "sep" = ((sv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lplen : c1.lookupVar "plen" = ((pv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have llg : c1.lookupVar "lg" = ((lgv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lnm : c1.lookupVar "nm" = ((nmv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lnwm : c1.lookupVar "nwm" = ((nwmv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat cxDefs (F + 7) c1 _ _ (2 * nmv * nwmv)
    (toffLookupAddN (wev + wmv) bv sv pv lgv)
    (evalF_mul_nat cxDefs (F + 7) c1 _ _ (2 * nmv) nwmv
      (evalF_mul_nat cxDefs (F + 7) c1 _ _ 2 nmv (evalF_lit_any cxDefs (F + 7) c1 2)
        (by rw [evalF_var_any]; exact lnm))
      (by rw [evalF_var_any]; exact lnwm))
    (toffLookupAdd_value_at F c1 (.add (.var "we") (.var "wm")) (.var "b") (.var "sep")
      (.var "plen") (.var "lg") (wev + wmv) bv sv pv lgv
      (evalF_add_nat cxDefs (F + 6) c1 _ _ wev wmv (by rw [evalF_var_any]; exact lwe)
        (by rw [evalF_var_any]; exact lwm))
      (by rw [evalF_var_any]; exact lb) (by rw [evalF_var_any]; exact lsep)
      (by rw [evalF_var_any]; exact lplen) (by rw [evalF_var_any]; exact llg)
      hbs hgt hlo hhi)

/-! ### §21e THE CLIFFORD AND MEASUREMENT CHAINS — the `Σ`s, and the two LOOKUP TABLES

⚠⚠ `cliffQROM` reads `T[…]` and `czMasked` reads `Tbar[…]`: the Clifford column is a function of
the lookup DATA, not of the parameters alone.  §20 flagged that the numbers it reported were taken
at `aenv = []`, where both tables read `0`, and warned that a future column "must not be validated
only there".  These lemmas are stated at an ARBITRARY `tf`/`tbf : ℕ → ℕ`, so that warning is
discharged for the SPEC side. -/

private theorem toN_of_natCast (n : Nat) : toN (((n : ℕ) : ℂ)) = n := by
  simp [toN, toI_natCast]

private theorem look_self (c : Ctx) (v : String) (w : ℂ) : (c.withVar v w).lookupVar v = w := by
  simp [Ctx.withVar, Ctx.lookupVar]

private theorem look_under2 (c : Ctx) (v1 v2 s : String) (w1 w2 z : ℂ)
    (h1 : (v1 == s) = false) (h2 : (v2 == s) = false) (hz : c.lookupVar s = z) :
    ((c.withVar v1 w1).withVar v2 w2).lookupVar s = z :=
  look_under _ v2 s w2 z h2 (look_under c v1 s w1 z h1 hz)

private theorem look_under3 (c : Ctx) (v1 v2 v3 s : String) (w1 w2 w3 z : ℂ)
    (h1 : (v1 == s) = false) (h2 : (v2 == s) = false) (h3 : (v3 == s) = false)
    (hz : c.lookupVar s = z) :
    (((c.withVar v1 w1).withVar v2 w2).withVar v3 w3).lookupVar s = z :=
  look_under _ v3 s w3 z h3 (look_under2 c v1 v2 s w1 w2 z h1 h2 hz)

/-- ★ A `Ctx` REBIND TOUCHES `vars` ONLY, so an array binding survives every `define` peel and
    every `Σ` binder.  ⚠ This is `rfl`, and saying so is the point: it is why the table can be
    carried as ONE hypothesis on the outermost context. -/
private theorem arr_set (c : Ctx) (vs : List (String × ℂ)) (nm : String) (f : ℕ → ℕ)
    (h : c.lookupArr nm = fun i => ((f i : ℕ) : ℂ)) :
    ({ c with vars := vs } : Ctx).lookupArr nm = fun i => ((f i : ℕ) : ℂ) := h

theorem cliffQROM_value_at (F : Nat) (c : Ctx) (A B C D : SExpr) (tf : ℕ → ℕ)
    (dv wwv basev tOffv : Nat)
    (harr : c.lookupArr "T" = fun i => ((tf i : ℕ) : ℂ))
    (hA : SExpr.evalF cxDefs (F + 1) c A = ((dv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 1) c B = ((wwv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 1) c C = ((basev : ℕ) : ℂ))
    (hD : SExpr.evalF cxDefs (F + 1) c D = ((tOffv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 2) c (SExpr.app "cliffQROM" [A, B, C, D])
      = ((cliffQROMN tf dv wwv basev tOffv : ℕ) : ℂ) := by
  simp only [cliffQROMN]
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app4_unfold "cliffQROM" "d" "ww" "base" "tOff" _ cliffQROM_lookup (F + 1) c A B C D,
      hA, hB, hC, hD]
  set c1 : Ctx := { c with vars := ("d", ((dv : ℕ) : ℂ)) :: ("ww", ((wwv : ℕ) : ℂ))
      :: ("base", ((basev : ℕ) : ℂ)) :: ("tOff", ((tOffv : ℕ) : ℂ)) :: c.vars } with hc1
  have ld : c1.lookupVar "d" = ((dv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lww : c1.lookupVar "ww" = ((wwv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lbase : c1.lookupVar "base" = ((basev : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have ltoff : c1.lookupVar "tOff" = ((tOffv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have harr1 : c1.lookupArr "T" = fun i => ((tf i : ℕ) : ℂ) := by
    rw [hc1]; exact arr_set c _ "T" tf harr
  have hd2 : SExpr.evalF cxDefs (F + 1) c1 (.pow (.lit 2) (.var "d")) = ((2 ^ dv : ℕ) : ℂ) :=
    evalF_pow_two_at (F + 1) c1 (.var "d") dv (by rw [evalF_var_any]; exact ld)
  refine evalF_add_nat cxDefs (F + 1) c1 _ _ (7 * (2 ^ dv - 1))
    (∑ a ∈ Finset.range (2 ^ dv), ∑ j ∈ Finset.range wwv,
      (if (tf (tOffv + basev + a)).testBit j then 1 else 0)) ?_ ?_
  · exact evalF_mul_nat cxDefs (F + 1) c1 _ _ 7 (2 ^ dv - 1)
      (evalF_lit_any cxDefs (F + 1) c1 7)
      (evalF_sub_nat cxDefs (F + 1) c1 _ _ (2 ^ dv) 1 Nat.one_le_two_pow hd2
        (evalF_lit_any cxDefs (F + 1) c1 1))
  · refine evalF_sum_finset (F + 1) c1 "a" (.pow (.lit 2) (.var "d")) _ (2 ^ dv)
      (fun a => ∑ j ∈ Finset.range wwv,
        (if (tf (tOffv + basev + a)).testBit j then 1 else 0))
      (by rw [hd2]; exact toN_of_natCast _) ?_
    intro a _
    have lwwa : (c1.withVar "a" ((a : ℕ) : ℂ)).lookupVar "ww" = ((wwv : ℕ) : ℂ) :=
      look_under c1 "a" "ww" _ _ (by decide) lww
    refine evalF_sum_finset (F + 1) (c1.withVar "a" ((a : ℕ) : ℂ)) "j" (.var "ww") _ wwv
      (fun j => if (tf (tOffv + basev + a)).testBit j then 1 else 0)
      (by rw [evalF_var_any, lwwa]; exact toN_of_natCast _) ?_
    intro j _
    have ltoff2 : ((c1.withVar "a" ((a : ℕ) : ℂ)).withVar "j" ((j : ℕ) : ℂ)).lookupVar "tOff"
        = ((tOffv : ℕ) : ℂ) :=
      look_under2 c1 "a" "j" "tOff" _ _ _ (by decide) (by decide) ltoff
    have lbase2 : ((c1.withVar "a" ((a : ℕ) : ℂ)).withVar "j" ((j : ℕ) : ℂ)).lookupVar "base"
        = ((basev : ℕ) : ℂ) :=
      look_under2 c1 "a" "j" "base" _ _ _ (by decide) (by decide) lbase
    have la2 : ((c1.withVar "a" ((a : ℕ) : ℂ)).withVar "j" ((j : ℕ) : ℂ)).lookupVar "a"
        = ((a : ℕ) : ℂ) :=
      look_under _ "j" "a" _ _ (by decide) (look_self c1 "a" ((a : ℕ) : ℂ))
    have lj2 : ((c1.withVar "a" ((a : ℕ) : ℂ)).withVar "j" ((j : ℕ) : ℂ)).lookupVar "j"
        = ((j : ℕ) : ℂ) := look_self _ "j" ((j : ℕ) : ℂ)
    have harr2 : ((c1.withVar "a" ((a : ℕ) : ℂ)).withVar "j" ((j : ℕ) : ℂ)).lookupArr "T"
        = fun i => ((tf i : ℕ) : ℂ) := arr_set _ _ "T" tf (arr_set _ _ "T" tf harr1)
    refine bit_app_value F ((c1.withVar "a" ((a : ℕ) : ℂ)).withVar "j" ((j : ℕ) : ℂ))
      (.idx "T" (.add (.add (.var "tOff") (.var "base")) (.var "a"))) (.var "j")
      (tf (tOffv + basev + a)) j ?_ (by rw [evalF_var_any]; exact lj2)
    refine evalF_idx_nat F _ "T" _ tf (tOffv + basev + a) harr2 ?_
    exact evalF_add_nat cxDefs F _ _ _ (tOffv + basev) a
      (evalF_add_nat cxDefs F _ _ _ tOffv basev
        (by rw [evalF_var_any]; exact ltoff2) (by rw [evalF_var_any]; exact lbase2))
      (by rw [evalF_var_any]; exact la2)

theorem czMasked_value_at (F : Nat) (c : Ctx) (A B C : SExpr) (tbf : ℕ → ℕ)
    (kLv kHv tOffv : Nat)
    (harr : c.lookupArr "Tbar" = fun i => ((tbf i : ℕ) : ℂ))
    (hA : SExpr.evalF cxDefs (F + 1) c A = ((kLv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 1) c B = ((kHv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 1) c C = ((tOffv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 2) c (SExpr.app "czMasked" [A, B, C])
      = ((czMaskedN tbf kLv kHv tOffv : ℕ) : ℂ) := by
  simp only [czMaskedN]
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app3_unfold "czMasked" "kL" "kH" "tOff" _ czMasked_lookup (F + 1) c A B C,
      hA, hB, hC]
  set c1 : Ctx := { c with vars := ("kL", ((kLv : ℕ) : ℂ)) :: ("kH", ((kHv : ℕ) : ℂ))
      :: ("tOff", ((tOffv : ℕ) : ℂ)) :: c.vars } with hc1
  have lkL : c1.lookupVar "kL" = ((kLv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lkH : c1.lookupVar "kH" = ((kHv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have ltoff : c1.lookupVar "tOff" = ((tOffv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have harr1 : c1.lookupArr "Tbar" = fun i => ((tbf i : ℕ) : ℂ) := by
    rw [hc1]; exact arr_set c _ "Tbar" tbf harr
  have hpL : SExpr.evalF cxDefs (F + 1) c1 (.pow (.lit 2) (.var "kL")) = ((2 ^ kLv : ℕ) : ℂ) :=
    evalF_pow_two_at (F + 1) c1 (.var "kL") kLv (by rw [evalF_var_any]; exact lkL)
  refine evalF_sum_finset (F + 1) c1 "mL" (.pow (.lit 2) (.var "kL")) _ (2 ^ kLv)
    (fun mL => ∑ mH ∈ Finset.range (2 ^ kHv),
      (if (tbf (tOffv + mL)).testBit mH then 1 else 0))
    (by rw [hpL]; exact toN_of_natCast _) ?_
  intro mL _
  have lkH1 : (c1.withVar "mL" ((mL : ℕ) : ℂ)).lookupVar "kH" = ((kHv : ℕ) : ℂ) :=
    look_under c1 "mL" "kH" _ _ (by decide) lkH
  have hpH : SExpr.evalF cxDefs (F + 1) (c1.withVar "mL" ((mL : ℕ) : ℂ))
      (.pow (.lit 2) (.var "kH")) = ((2 ^ kHv : ℕ) : ℂ) :=
    evalF_pow_two_at (F + 1) _ (.var "kH") kHv (by rw [evalF_var_any]; exact lkH1)
  refine evalF_sum_finset (F + 1) (c1.withVar "mL" ((mL : ℕ) : ℂ)) "mH"
    (.pow (.lit 2) (.var "kH")) _ (2 ^ kHv)
    (fun mH => if (tbf (tOffv + mL)).testBit mH then 1 else 0)
    (by rw [hpH]; exact toN_of_natCast _) ?_
  intro mH _
  have ltoff2 : ((c1.withVar "mL" ((mL : ℕ) : ℂ)).withVar "mH" ((mH : ℕ) : ℂ)).lookupVar "tOff"
      = ((tOffv : ℕ) : ℂ) :=
    look_under2 c1 "mL" "mH" "tOff" _ _ _ (by decide) (by decide) ltoff
  have lmL2 : ((c1.withVar "mL" ((mL : ℕ) : ℂ)).withVar "mH" ((mH : ℕ) : ℂ)).lookupVar "mL"
      = ((mL : ℕ) : ℂ) :=
    look_under _ "mH" "mL" _ _ (by decide) (look_self c1 "mL" ((mL : ℕ) : ℂ))
  have lmH2 : ((c1.withVar "mL" ((mL : ℕ) : ℂ)).withVar "mH" ((mH : ℕ) : ℂ)).lookupVar "mH"
      = ((mH : ℕ) : ℂ) := look_self _ "mH" ((mH : ℕ) : ℂ)
  have harr2 : ((c1.withVar "mL" ((mL : ℕ) : ℂ)).withVar "mH" ((mH : ℕ) : ℂ)).lookupArr "Tbar"
      = fun i => ((tbf i : ℕ) : ℂ) := arr_set _ _ "Tbar" tbf (arr_set _ _ "Tbar" tbf harr1)
  refine bit_app_value F ((c1.withVar "mL" ((mL : ℕ) : ℂ)).withVar "mH" ((mH : ℕ) : ℂ))
    (.idx "Tbar" (.add (.var "tOff") (.var "mL"))) (.var "mH") (tbf (tOffv + mL)) mH ?_
    (by rw [evalF_var_any]; exact lmH2)
  refine evalF_idx_nat F _ "Tbar" _ tbf (tOffv + mL) harr2 ?_
  exact evalF_add_nat cxDefs F _ _ _ tOffv mL
    (by rw [evalF_var_any]; exact ltoff2) (by rw [evalF_var_any]; exact lmL2)

theorem czUnlookup_value_at (F : Nat) (c : Ctx) (A B C : SExpr) (tbf : ℕ → ℕ)
    (wwv wv tOffv : Nat)
    (harr : c.lookupArr "Tbar" = fun i => ((tbf i : ℕ) : ℂ))
    (hA : SExpr.evalF cxDefs (F + 2) c A = ((wwv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 2) c B = ((wv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 2) c C = ((tOffv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 3) c (SExpr.app "czUnlookup" [A, B, C])
      = ((czUnlookupN tbf wwv wv tOffv : ℕ) : ℂ) := by
  simp only [czUnlookupN]
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app3_unfold "czUnlookup" "ww" "w" "tOff" _ czUnlookup_lookup (F + 2) c A B C,
      hA, hB, hC]
  set c1 : Ctx := { c with vars := ("ww", ((wwv : ℕ) : ℂ)) :: ("w", ((wv : ℕ) : ℂ))
      :: ("tOff", ((tOffv : ℕ) : ℂ)) :: c.vars } with hc1
  have lww : c1.lookupVar "ww" = ((wwv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lw : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have ltoff : c1.lookupVar "tOff" = ((tOffv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have harr1 : c1.lookupArr "Tbar" = fun i => ((tbf i : ℕ) : ℂ) := by
    rw [hc1]; exact arr_set c _ "Tbar" tbf harr
  refine evalF_sum_finset (F + 2) c1 "i" (.var "ww") _ wwv
    (fun i => czMaskedN tbf (halfLoN wv) (halfHiN wv)
      (tOffv * (wwv * 2 ^ halfLoN wv) + i * 2 ^ halfLoN wv))
    (by rw [evalF_var_any, lww]; exact toN_of_natCast _) ?_
  intro i _
  have lw' : (c1.withVar "i" ((i : ℕ) : ℂ)).lookupVar "w" = ((wv : ℕ) : ℂ) :=
    look_under c1 "i" "w" _ _ (by decide) lw
  have lww' : (c1.withVar "i" ((i : ℕ) : ℂ)).lookupVar "ww" = ((wwv : ℕ) : ℂ) :=
    look_under c1 "i" "ww" _ _ (by decide) lww
  have ltoff' : (c1.withVar "i" ((i : ℕ) : ℂ)).lookupVar "tOff" = ((tOffv : ℕ) : ℂ) :=
    look_under c1 "i" "tOff" _ _ (by decide) ltoff
  have li' : (c1.withVar "i" ((i : ℕ) : ℂ)).lookupVar "i" = ((i : ℕ) : ℂ) :=
    look_self c1 "i" ((i : ℕ) : ℂ)
  have hhalf : SExpr.evalF cxDefs (F + 1) (c1.withVar "i" ((i : ℕ) : ℂ))
      (SExpr.app "halfLo" [.var "w"]) = ((halfLoN wv : ℕ) : ℂ) :=
    halfLo_value_at F _ (.var "w") wv (by rw [evalF_var_any]; exact lw')
  have hpow : SExpr.evalF cxDefs (F + 1) (c1.withVar "i" ((i : ℕ) : ℂ))
      (.pow (.lit 2) (.app "halfLo" [.var "w"])) = ((2 ^ halfLoN wv : ℕ) : ℂ) :=
    evalF_pow_two_at (F + 1) _ (.app "halfLo" [.var "w"]) (halfLoN wv) hhalf
  refine czMasked_value_at F _ (.app "halfLo" [.var "w"]) (.app "halfHi" [.var "w"]) _
    tbf (halfLoN wv) (halfHiN wv)
    (tOffv * (wwv * 2 ^ halfLoN wv) + i * 2 ^ halfLoN wv)
    (arr_set _ _ "Tbar" tbf harr1) hhalf
    (halfHi_value_at F _ (.var "w") wv (by rw [evalF_var_any]; exact lw')) ?_
  refine evalF_add_nat cxDefs (F + 1) _ _ _ (tOffv * (wwv * 2 ^ halfLoN wv))
    (i * 2 ^ halfLoN wv) ?_ ?_
  · refine evalF_mul_nat cxDefs (F + 1) _ _ _ tOffv (wwv * 2 ^ halfLoN wv)
      (by rw [evalF_var_any]; exact ltoff') ?_
    exact evalF_mul_nat cxDefs (F + 1) _ _ _ wwv (2 ^ halfLoN wv)
      (by rw [evalF_var_any]; exact lww') hpow
  · exact evalF_mul_nat cxDefs (F + 1) _ _ _ i (2 ^ halfLoN wv)
      (by rw [evalF_var_any]; exact li') hpow

theorem cliffUnlookup_value_at (F : Nat) (c : Ctx) (A B C : SExpr) (tbf : ℕ → ℕ)
    (wwv wv tOffv : Nat)
    (harr : c.lookupArr "Tbar" = fun i => ((tbf i : ℕ) : ℂ))
    (hA : SExpr.evalF cxDefs (F + 3) c A = ((wwv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 3) c B = ((wv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 3) c C = ((tOffv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 4) c (SExpr.app "cliffUnlookup" [A, B, C])
      = ((cliffUnlookupN tbf wwv wv tOffv : ℕ) : ℂ) := by
  simp only [cliffUnlookupN]
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app3_unfold "cliffUnlookup" "ww" "w" "tOff" _ cliffUnlookup_lookup (F + 3) c A B C,
      hA, hB, hC]
  set c1 : Ctx := { c with vars := ("ww", ((wwv : ℕ) : ℂ)) :: ("w", ((wv : ℕ) : ℂ))
      :: ("tOff", ((tOffv : ℕ) : ℂ)) :: c.vars } with hc1
  have lww : c1.lookupVar "ww" = ((wwv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lw : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have ltoff : c1.lookupVar "tOff" = ((tOffv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have harr1 : c1.lookupArr "Tbar" = fun i => ((tbf i : ℕ) : ℂ) := by
    rw [hc1]; exact arr_set c _ "Tbar" tbf harr
  have hlo2 : SExpr.evalF cxDefs (F + 2) c1 (SExpr.app "halfLo" [.var "w"])
      = ((halfLoN wv : ℕ) : ℂ) :=
    halfLo_value_at (F + 1) c1 (.var "w") wv (by rw [evalF_var_any]; exact lw)
  have hhi2 : SExpr.evalF cxDefs (F + 2) c1 (SExpr.app "halfHi" [.var "w"])
      = ((halfHiN wv : ℕ) : ℂ) :=
    halfHi_value_at (F + 1) c1 (.var "w") wv (by rw [evalF_var_any]; exact lw)
  refine evalF_add_nat cxDefs (F + 3) c1 _ _
    ((((2 * wwv + cliffPPN (halfLoN wv)) + cliffPPN (halfHiN wv))
        + cliffPPReleaseN (halfLoN wv)) + cliffPPReleaseN (halfHiN wv))
    (3 * czUnlookupN tbf wwv wv tOffv) ?_ ?_
  · refine evalF_add_nat cxDefs (F + 3) c1 _ _
      (((2 * wwv + cliffPPN (halfLoN wv)) + cliffPPN (halfHiN wv))
        + cliffPPReleaseN (halfLoN wv)) (cliffPPReleaseN (halfHiN wv)) ?_
      (cliffPPRelease_value_at (F + 1) c1 (.app "halfHi" [.var "w"]) (halfHiN wv) hhi2)
    refine evalF_add_nat cxDefs (F + 3) c1 _ _
      ((2 * wwv + cliffPPN (halfLoN wv)) + cliffPPN (halfHiN wv))
      (cliffPPReleaseN (halfLoN wv)) ?_
      (cliffPPRelease_value_at (F + 1) c1 (.app "halfLo" [.var "w"]) (halfLoN wv) hlo2)
    refine evalF_add_nat cxDefs (F + 3) c1 _ _ (2 * wwv + cliffPPN (halfLoN wv))
      (cliffPPN (halfHiN wv)) ?_
      (cliffPP_value_at (F + 2) c1 (.app "halfHi" [.var "w"]) (halfHiN wv) hhi2)
    exact evalF_add_nat cxDefs (F + 3) c1 _ _ (2 * wwv) (cliffPPN (halfLoN wv))
      (evalF_mul_nat cxDefs (F + 3) c1 _ _ 2 wwv (evalF_lit_any cxDefs (F + 3) c1 2)
        (by rw [evalF_var_any]; exact lww))
      (cliffPP_value_at (F + 2) c1 (.app "halfLo" [.var "w"]) (halfLoN wv) hlo2)
  · exact evalF_mul_nat cxDefs (F + 3) c1 _ _ 3 (czUnlookupN tbf wwv wv tOffv)
      (evalF_lit_any cxDefs (F + 3) c1 3)
      (czUnlookup_value_at F c1 (.var "ww") (.var "w") (.var "tOff") tbf wwv wv tOffv harr1
        (by rw [evalF_var_any]; exact lww) (by rw [evalF_var_any]; exact lw)
        (by rw [evalF_var_any]; exact ltoff))

theorem cliffLookupAdd_value_at (F : Nat) (c : Ctx) (A B C D E G : SExpr) (tf tbf : ℕ → ℕ)
    (wv wwv bv sv pv tOffv : Nat)
    (harrT : c.lookupArr "T" = fun i => ((tf i : ℕ) : ℂ))
    (harrTb : c.lookupArr "Tbar" = fun i => ((tbf i : ℕ) : ℂ))
    (hA : SExpr.evalF cxDefs (F + 4) c A = ((wv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 4) c B = ((wwv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 4) c C = ((bv : ℕ) : ℂ))
    (hD : SExpr.evalF cxDefs (F + 4) c D = ((sv : ℕ) : ℂ))
    (hE : SExpr.evalF cxDefs (F + 4) c E = ((pv : ℕ) : ℂ))
    (hG : SExpr.evalF cxDefs (F + 4) c G = ((tOffv : ℕ) : ℂ))
    (hbs : 1 ≤ bv + sv) (hgt : 2 < pv) :
    SExpr.evalF cxDefs (F + 5) c (SExpr.app "cliffLookupAdd" [A, B, C, D, E, G])
      = ((cliffLookupAddN tf tbf wv wwv bv sv pv tOffv : ℕ) : ℂ) := by
  simp only [cliffLookupAddN]
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app6_unfold "cliffLookupAdd" "w" "ww" "b" "sep" "plen" "tOff" _
        cliffLookupAdd_lookup (F + 4) c A B C D E G, hA, hB, hC, hD, hE, hG]
  set c1 : Ctx := { c with vars := ("w", ((wv : ℕ) : ℂ)) :: ("ww", ((wwv : ℕ) : ℂ))
      :: ("b", ((bv : ℕ) : ℂ)) :: ("sep", ((sv : ℕ) : ℂ)) :: ("plen", ((pv : ℕ) : ℂ))
      :: ("tOff", ((tOffv : ℕ) : ℂ)) :: c.vars } with hc1
  have lw : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lww : c1.lookupVar "ww" = ((wwv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lb : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lsep : c1.lookupVar "sep" = ((sv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lplen : c1.lookupVar "plen" = ((pv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have ltoff : c1.lookupVar "tOff" = ((tOffv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have harrT1 : c1.lookupArr "T" = fun i => ((tf i : ℕ) : ℂ) := by
    rw [hc1]; exact arr_set c _ "T" tf harrT
  have harrTb1 : c1.lookupArr "Tbar" = fun i => ((tbf i : ℕ) : ℂ) := by
    rw [hc1]; exact arr_set c _ "Tbar" tbf harrTb
  refine evalF_add_nat cxDefs (F + 4) c1 _ _
    (cliffQROMN tf wv wwv 0 tOffv + pieceCountN bv sv * (6 * pv - 7))
    (cliffUnlookupN tbf wwv wv tOffv) ?_ ?_
  · refine evalF_add_nat cxDefs (F + 4) c1 _ _ (cliffQROMN tf wv wwv 0 tOffv)
      (pieceCountN bv sv * (6 * pv - 7)) ?_
      (cliffRunwayQ_value_at (F + 1) c1 (.var "b") (.var "sep") (.var "plen") bv sv pv
        (by rw [evalF_var_any]; exact lb) (by rw [evalF_var_any]; exact lsep)
        (by rw [evalF_var_any]; exact lplen) hbs hgt)
    exact cliffQROM_value_at (F + 2) c1 (.var "w") (.var "ww") (.lit 0) (.var "tOff") tf
      wv wwv 0 tOffv harrT1 (by rw [evalF_var_any]; exact lw)
      (by rw [evalF_var_any]; exact lww) (evalF_lit_any cxDefs (F + 3) c1 0)
      (by rw [evalF_var_any]; exact ltoff)
  · exact cliffUnlookup_value_at F c1 (.var "ww") (.var "w") (.var "tOff") tbf wwv wv tOffv
      harrTb1 (by rw [evalF_var_any]; exact lww) (by rw [evalF_var_any]; exact lw)
      (by rw [evalF_var_any]; exact ltoff)

/-- ★★★★★★ **THE TRIPLE `Σ`.**  `cliffLaChain` runs `m < numMults`, `p < 2` (the pair of
    half-window passes) and `k < numWinMul`, and its cell's `tOff` MOVES with all three —
    `((2m+p)·nwm + k)·ts` — so the summand is a different lookup table SLICE at every trip.  A
    constant-cell rule would have been about a different circuit. -/
theorem cliffLaChain_value_at (F : Nat) (c : Ctx) (A B C D E G H I J : SExpr) (tf tbf : ℕ → ℕ)
    (wev wmv wwv bv sv pv nmv nwmv tsv : Nat)
    (harrT : c.lookupArr "T" = fun i => ((tf i : ℕ) : ℂ))
    (harrTb : c.lookupArr "Tbar" = fun i => ((tbf i : ℕ) : ℂ))
    (hA : SExpr.evalF cxDefs (F + 5) c A = ((wev : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 5) c B = ((wmv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 5) c C = ((wwv : ℕ) : ℂ))
    (hD : SExpr.evalF cxDefs (F + 5) c D = ((bv : ℕ) : ℂ))
    (hE : SExpr.evalF cxDefs (F + 5) c E = ((sv : ℕ) : ℂ))
    (hG : SExpr.evalF cxDefs (F + 5) c G = ((pv : ℕ) : ℂ))
    (hH : SExpr.evalF cxDefs (F + 5) c H = ((nmv : ℕ) : ℂ))
    (hI : SExpr.evalF cxDefs (F + 5) c I = ((nwmv : ℕ) : ℂ))
    (hJ : SExpr.evalF cxDefs (F + 5) c J = ((tsv : ℕ) : ℂ))
    (hbs : 1 ≤ bv + sv) (hgt : 2 < pv) :
    SExpr.evalF cxDefs (F + 6) c (SExpr.app "cliffLaChain" [A, B, C, D, E, G, H, I, J])
      = ((cliffLaChainN tf tbf wev wmv wwv bv sv pv nmv nwmv tsv : ℕ) : ℂ) := by
  simp only [cliffLaChainN]
  rw [show F + 6 = (F + 5) + 1 from rfl,
      evalF_app9_unfold "cliffLaChain" "we" "wm" "ww" "b" "sep" "plen" "nm" "nwm" "ts" _
        cliffLaChain_lookup (F + 5) c A B C D E G H I J, hA, hB, hC, hD, hE, hG, hH, hI, hJ]
  set c1 : Ctx := { c with vars := ("we", ((wev : ℕ) : ℂ)) :: ("wm", ((wmv : ℕ) : ℂ))
      :: ("ww", ((wwv : ℕ) : ℂ)) :: ("b", ((bv : ℕ) : ℂ)) :: ("sep", ((sv : ℕ) : ℂ))
      :: ("plen", ((pv : ℕ) : ℂ)) :: ("nm", ((nmv : ℕ) : ℂ)) :: ("nwm", ((nwmv : ℕ) : ℂ))
      :: ("ts", ((tsv : ℕ) : ℂ)) :: c.vars } with hc1
  have lwe : c1.lookupVar "we" = ((wev : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lwm : c1.lookupVar "wm" = ((wmv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lww : c1.lookupVar "ww" = ((wwv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lb : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lsep : c1.lookupVar "sep" = ((sv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lplen : c1.lookupVar "plen" = ((pv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lnm : c1.lookupVar "nm" = ((nmv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lnwm : c1.lookupVar "nwm" = ((nwmv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lts : c1.lookupVar "ts" = ((tsv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have harrT1 : c1.lookupArr "T" = fun i => ((tf i : ℕ) : ℂ) := by
    rw [hc1]; exact arr_set c _ "T" tf harrT
  have harrTb1 : c1.lookupArr "Tbar" = fun i => ((tbf i : ℕ) : ℂ) := by
    rw [hc1]; exact arr_set c _ "Tbar" tbf harrTb
  refine evalF_sum_finset (F + 5) c1 "m" (.var "nm") _ nmv
    (fun m => ∑ p ∈ Finset.range 2, ∑ k ∈ Finset.range nwmv,
      ((2 * wev + 2 * wmv)
        + cliffLookupAddN tf tbf (wev + wmv) wwv bv sv pv (((2 * m + p) * nwmv + k) * tsv)))
    (by rw [evalF_var_any, lnm]; exact toN_of_natCast _) ?_
  intro m _
  refine evalF_sum_finset (F + 5) _ "p" (.lit 2) _ 2
    (fun p => ∑ k ∈ Finset.range nwmv,
      ((2 * wev + 2 * wmv)
        + cliffLookupAddN tf tbf (wev + wmv) wwv bv sv pv (((2 * m + p) * nwmv + k) * tsv)))
    (by rw [evalF_lit_any]; exact toN_of_natCast _) ?_
  intro p _
  have lnwm2 : ((c1.withVar "m" ((m : ℕ) : ℂ)).withVar "p" ((p : ℕ) : ℂ)).lookupVar "nwm"
      = ((nwmv : ℕ) : ℂ) :=
    look_under2 c1 "m" "p" "nwm" _ _ _ (by decide) (by decide) lnwm
  refine evalF_sum_finset (F + 5) _ "k" (.var "nwm") _ nwmv
    (fun k => (2 * wev + 2 * wmv)
      + cliffLookupAddN tf tbf (wev + wmv) wwv bv sv pv (((2 * m + p) * nwmv + k) * tsv))
    (by rw [evalF_var_any, lnwm2]; exact toN_of_natCast _) ?_
  intro k _
  have lwe3 := look_under3 c1 "m" "p" "k" "we" ((m : ℕ) : ℂ) ((p : ℕ) : ℂ) ((k : ℕ) : ℂ) _
    (by decide) (by decide) (by decide) lwe
  have lwm3 := look_under3 c1 "m" "p" "k" "wm" ((m : ℕ) : ℂ) ((p : ℕ) : ℂ) ((k : ℕ) : ℂ) _
    (by decide) (by decide) (by decide) lwm
  have lww3 := look_under3 c1 "m" "p" "k" "ww" ((m : ℕ) : ℂ) ((p : ℕ) : ℂ) ((k : ℕ) : ℂ) _
    (by decide) (by decide) (by decide) lww
  have lb3 := look_under3 c1 "m" "p" "k" "b" ((m : ℕ) : ℂ) ((p : ℕ) : ℂ) ((k : ℕ) : ℂ) _
    (by decide) (by decide) (by decide) lb
  have lsep3 := look_under3 c1 "m" "p" "k" "sep" ((m : ℕ) : ℂ) ((p : ℕ) : ℂ) ((k : ℕ) : ℂ) _
    (by decide) (by decide) (by decide) lsep
  have lplen3 := look_under3 c1 "m" "p" "k" "plen" ((m : ℕ) : ℂ) ((p : ℕ) : ℂ) ((k : ℕ) : ℂ) _
    (by decide) (by decide) (by decide) lplen
  have lnwm3 := look_under3 c1 "m" "p" "k" "nwm" ((m : ℕ) : ℂ) ((p : ℕ) : ℂ) ((k : ℕ) : ℂ) _
    (by decide) (by decide) (by decide) lnwm
  have lts3 := look_under3 c1 "m" "p" "k" "ts" ((m : ℕ) : ℂ) ((p : ℕ) : ℂ) ((k : ℕ) : ℂ) _
    (by decide) (by decide) (by decide) lts
  have lm3 := look_under2 (c1.withVar "m" ((m : ℕ) : ℂ)) "p" "k" "m" ((p : ℕ) : ℂ)
    ((k : ℕ) : ℂ) _ (by decide) (by decide) (look_self c1 "m" ((m : ℕ) : ℂ))
  have lp3 := look_under ((c1.withVar "m" ((m : ℕ) : ℂ)).withVar "p" ((p : ℕ) : ℂ)) "k" "p"
    ((k : ℕ) : ℂ) _ (by decide)
    (look_self (c1.withVar "m" ((m : ℕ) : ℂ)) "p" ((p : ℕ) : ℂ))
  have lk3 := look_self ((c1.withVar "m" ((m : ℕ) : ℂ)).withVar "p" ((p : ℕ) : ℂ)) "k"
    ((k : ℕ) : ℂ)
  refine evalF_add_nat cxDefs (F + 5) _ _ _ (2 * wev + 2 * wmv)
    (cliffLookupAddN tf tbf (wev + wmv) wwv bv sv pv (((2 * m + p) * nwmv + k) * tsv)) ?_ ?_
  · exact evalF_add_nat cxDefs (F + 5) _ _ _ (2 * wev) (2 * wmv)
      (evalF_mul_nat cxDefs (F + 5) _ _ _ 2 wev (evalF_lit_any cxDefs (F + 5) _ 2)
        (by rw [evalF_var_any]; exact lwe3))
      (evalF_mul_nat cxDefs (F + 5) _ _ _ 2 wmv (evalF_lit_any cxDefs (F + 5) _ 2)
        (by rw [evalF_var_any]; exact lwm3))
  · refine cliffLookupAdd_value_at F _ (.add (.var "we") (.var "wm")) (.var "ww") (.var "b")
      (.var "sep") (.var "plen")
      (.mul (.add (.mul (.add (.mul (.lit 2) (.var "m")) (.var "p")) (.var "nwm")) (.var "k"))
        (.var "ts"))
      tf tbf (wev + wmv) wwv bv sv pv (((2 * m + p) * nwmv + k) * tsv)
      (arr_set _ _ "T" tf (arr_set _ _ "T" tf (arr_set _ _ "T" tf harrT1)))
      (arr_set _ _ "Tbar" tbf (arr_set _ _ "Tbar" tbf (arr_set _ _ "Tbar" tbf harrTb1)))
      (evalF_add_nat cxDefs (F + 4) _ _ _ wev wmv
        (by rw [evalF_var_any]; exact lwe3) (by rw [evalF_var_any]; exact lwm3))
      (by rw [evalF_var_any]; exact lww3)
      (by rw [evalF_var_any]; exact lb3)
      (by rw [evalF_var_any]; exact lsep3)
      (by rw [evalF_var_any]; exact lplen3)
      ?_ hbs hgt
    refine evalF_mul_nat cxDefs (F + 4) _ _ _ ((2 * m + p) * nwmv + k) tsv ?_
      (by rw [evalF_var_any]; exact lts3)
    refine evalF_add_nat cxDefs (F + 4) _ _ _ ((2 * m + p) * nwmv) k ?_
      (by rw [evalF_var_any]; exact lk3)
    refine evalF_mul_nat cxDefs (F + 4) _ _ _ (2 * m + p) nwmv ?_
      (by rw [evalF_var_any]; exact lnwm3)
    exact evalF_add_nat cxDefs (F + 4) _ _ _ (2 * m) p
      (evalF_mul_nat cxDefs (F + 4) _ _ _ 2 m (evalF_lit_any cxDefs (F + 4) _ 2)
        (by rw [evalF_var_any]; exact lm3))
      (by rw [evalF_var_any]; exact lp3)

theorem measUnlookup_value_at (F : Nat) (c : Ctx) (A B : SExpr) (wwv wv : Nat)
    (hA : SExpr.evalF cxDefs (F + 2) c A = ((wwv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 2) c B = ((wv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 3) c (SExpr.app "measUnlookup" [A, B])
      = ((measUnlookupN wwv wv : ℕ) : ℂ) := by
  simp only [measUnlookupN]
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app2_unfold "measUnlookup" "ww" "w" _ measUnlookup_lookup (F + 2) c A B, hA, hB]
  set c1 : Ctx := { c with vars := ("ww", ((wwv : ℕ) : ℂ)) :: ("w", ((wv : ℕ) : ℂ))
      :: c.vars } with hc1
  have lww : c1.lookupVar "ww" = ((wwv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lw : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat cxDefs (F + 2) c1 _ _ (wwv + measPPReleaseN (halfLoN wv))
    (measPPReleaseN (halfHiN wv))
    (evalF_add_nat cxDefs (F + 2) c1 _ _ wwv (measPPReleaseN (halfLoN wv))
      (by rw [evalF_var_any]; exact lww)
      (measPPRelease_value_at F c1 (.app "halfLo" [.var "w"]) (halfLoN wv)
        (halfLo_value_at F c1 (.var "w") wv (by rw [evalF_var_any]; exact lw))))
    (measPPRelease_value_at F c1 (.app "halfHi" [.var "w"]) (halfHiN wv)
      (halfHi_value_at F c1 (.var "w") wv (by rw [evalF_var_any]; exact lw)))

theorem measLookupAdd_value_at (F : Nat) (c : Ctx) (A B : SExpr) (wv wwv : Nat)
    (hA : SExpr.evalF cxDefs (F + 3) c A = ((wv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 3) c B = ((wwv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 4) c (SExpr.app "measLookupAdd" [A, B])
      = ((measLookupAddN wv wwv : ℕ) : ℂ) := by
  simp only [measLookupAddN]
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app2_unfold "measLookupAdd" "w" "ww" _ measLookupAdd_lookup (F + 3) c A B, hA, hB]
  set c1 : Ctx := { c with vars := ("w", ((wv : ℕ) : ℂ)) :: ("ww", ((wwv : ℕ) : ℂ))
      :: c.vars } with hc1
  have lw : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lww : c1.lookupVar "ww" = ((wwv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat cxDefs (F + 3) c1 _ _ (qromN wv) (measUnlookupN wwv wv)
    (qromLike_value_at "measQROM" (F + 2) c1 (.var "w") wv measQROM_lookup
      (by rw [evalF_var_any]; exact lw))
    (measUnlookup_value_at F c1 (.var "ww") (.var "w") wwv wv
      (by rw [evalF_var_any]; exact lww) (by rw [evalF_var_any]; exact lw))

theorem measLaChain_value_at (F : Nat) (c : Ctx) (A B C D E : SExpr)
    (wev wmv wwv nmv nwmv : Nat)
    (hA : SExpr.evalF cxDefs (F + 4) c A = ((wev : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 4) c B = ((wmv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 4) c C = ((wwv : ℕ) : ℂ))
    (hD : SExpr.evalF cxDefs (F + 4) c D = ((nmv : ℕ) : ℂ))
    (hE : SExpr.evalF cxDefs (F + 4) c E = ((nwmv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 5) c (SExpr.app "measLaChain" [A, B, C, D, E])
      = ((measLaChainN wev wmv wwv nmv nwmv : ℕ) : ℂ) := by
  simp only [measLaChainN]
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app5_unfold "measLaChain" "we" "wm" "ww" "nm" "nwm" _ measLaChain_lookup
        (F + 4) c A B C D E, hA, hB, hC, hD, hE]
  set c1 : Ctx := { c with vars := ("we", ((wev : ℕ) : ℂ)) :: ("wm", ((wmv : ℕ) : ℂ))
      :: ("ww", ((wwv : ℕ) : ℂ)) :: ("nm", ((nmv : ℕ) : ℂ)) :: ("nwm", ((nwmv : ℕ) : ℂ))
      :: c.vars } with hc1
  have lwe : c1.lookupVar "we" = ((wev : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lwm : c1.lookupVar "wm" = ((wmv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lww : c1.lookupVar "ww" = ((wwv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lnm : c1.lookupVar "nm" = ((nmv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lnwm : c1.lookupVar "nwm" = ((nwmv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat cxDefs (F + 4) c1 _ _ (2 * nmv * nwmv) (measLookupAddN (wev + wmv) wwv)
    (evalF_mul_nat cxDefs (F + 4) c1 _ _ (2 * nmv) nwmv
      (evalF_mul_nat cxDefs (F + 4) c1 _ _ 2 nmv (evalF_lit_any cxDefs (F + 4) c1 2)
        (by rw [evalF_var_any]; exact lnm))
      (by rw [evalF_var_any]; exact lnwm))
    (measLookupAdd_value_at F c1 (.add (.var "we") (.var "wm")) (.var "ww") (wev + wmv) wwv
      (evalF_add_nat cxDefs (F + 3) c1 _ _ wev wmv (by rw [evalF_var_any]; exact lwe)
        (by rw [evalF_var_any]; exact lwm))
      (by rw [evalF_var_any]; exact lww))

theorem regWidth_value_at (F : Nat) (c : Ctx) (A B C : SExpr) (bv sv pv : Nat)
    (hA : SExpr.evalF cxDefs (F + 2) c A = ((bv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 2) c B = ((sv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 2) c C = ((pv : ℕ) : ℂ))
    (hbs : 1 ≤ bv + sv) :
    SExpr.evalF cxDefs (F + 3) c (SExpr.app "regWidth" [A, B, C])
      = ((regWidthN bv sv pv : ℕ) : ℂ) := by
  simp only [regWidthN, pieceCountN]
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app3_unfold "regWidth" "b" "sep" "plen" _ regWidth_lookup (F + 2) c A B C,
      hA, hB, hC]
  set c1 : Ctx := { c with vars := ("b", ((bv : ℕ) : ℂ)) :: ("sep", ((sv : ℕ) : ℂ))
      :: ("plen", ((pv : ℕ) : ℂ)) :: c.vars } with hc1
  have lb : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lsep : c1.lookupVar "sep" = ((sv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lplen : c1.lookupVar "plen" = ((pv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat cxDefs (F + 2) c1 _ _ ((bv + sv - 1) / sv) (2 * pv + 1)
    (pieceCount_value_at F c1 (.var "b") (.var "sep") bv sv
      (by rw [evalF_var_any]; exact lb) (by rw [evalF_var_any]; exact lsep) hbs)
    (evalF_add_nat cxDefs (F + 2) c1 _ _ (2 * pv) 1
      (evalF_mul_nat cxDefs (F + 2) c1 _ _ 2 pv (evalF_lit_any cxDefs (F + 2) c1 2)
        (by rw [evalF_var_any]; exact lplen))
      (evalF_lit_any cxDefs (F + 2) c1 1))

/-- ⚠ THE ℕ SUBTRACTION IS GUARDED BY `Nat.div_mul_le_self`, not by a hypothesis: `(m·we // na)·na`
    never exceeds `m·we`, so the ℂ and ℕ readings agree at EVERY point.  Had it needed a side
    condition, that condition would have had to be checked against the program's own `requires`. -/
theorem ladderLen_value_at (F : Nat) (c : Ctx) (A B C D : SExpr) (wev nav mv iv : Nat)
    (hA : SExpr.evalF cxDefs F c A = ((wev : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs F c B = ((nav : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs F c C = ((mv : ℕ) : ℂ))
    (hD : SExpr.evalF cxDefs F c D = ((iv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app "ladderLen" [A, B, C, D])
      = ((ladderLenN wev nav mv iv : ℕ) : ℂ) := by
  simp only [ladderLenN]
  rw [evalF_app4_unfold "ladderLen" "we" "na" "m" "i" _ ladderLen_lookup F c A B C D,
      hA, hB, hC, hD]
  set c1 : Ctx := { c with vars := ("we", ((wev : ℕ) : ℂ)) :: ("na", ((nav : ℕ) : ℂ))
      :: ("m", ((mv : ℕ) : ℂ)) :: ("i", ((iv : ℕ) : ℂ)) :: c.vars } with hc1
  have lwe : c1.lookupVar "we" = ((wev : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lna : c1.lookupVar "na" = ((nav : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lm : c1.lookupVar "m" = ((mv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have li : c1.lookupVar "i" = ((iv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have hguard : mv * wev / nav * nav ≤ mv * wev + iv :=
    le_trans (Nat.div_mul_le_self _ _) (Nat.le_add_right _ _)
  exact evalF_sub_nat cxDefs F c1 _ _ (mv * wev + iv) (mv * wev / nav * nav) hguard
    (evalF_add_nat cxDefs F c1 _ _ (mv * wev) iv
      (evalF_mul_nat cxDefs F c1 _ _ mv wev (by rw [evalF_var_any]; exact lm)
        (by rw [evalF_var_any]; exact lwe))
      (by rw [evalF_var_any]; exact li))
    (evalF_mul_nat cxDefs F c1 _ _ (mv * wev / nav) nav
      (evalF_fdiv_nat cxDefs F c1 _ _ (mv * wev) nav
        (evalF_mul_nat cxDefs F c1 _ _ mv wev (by rw [evalF_var_any]; exact lm)
          (by rw [evalF_var_any]; exact lwe))
        (by rw [evalF_var_any]; exact lna))
      (by rw [evalF_var_any]; exact lna))

theorem tIdealRead_value_at (F : Nat) (c : Ctx) (A B C : SExpr) (wev nav mv : Nat)
    (hA : SExpr.evalF cxDefs (F + 1) c A = ((wev : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 1) c B = ((nav : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 1) c C = ((mv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 2) c (SExpr.app "tIdealRead" [A, B, C])
      = ((tIdealReadN wev nav mv : ℕ) : ℂ) := by
  simp only [tIdealReadN]
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app3_unfold "tIdealRead" "we" "na" "m" _ tIdealRead_lookup (F + 1) c A B C,
      hA, hB, hC]
  set c1 : Ctx := { c with vars := ("we", ((wev : ℕ) : ℂ)) :: ("na", ((nav : ℕ) : ℂ))
      :: ("m", ((mv : ℕ) : ℂ)) :: c.vars } with hc1
  have lwe : c1.lookupVar "we" = ((wev : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lna : c1.lookupVar "na" = ((nav : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lm : c1.lookupVar "m" = ((mv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  refine evalF_mul_nat cxDefs (F + 1) c1 _ _ 2
    (∑ i ∈ Finset.range wev, min (ladderLenN wev nav mv i) 1)
    (evalF_lit_any cxDefs (F + 1) c1 2) ?_
  refine evalF_sum_finset (F + 1) c1 "i" (.var "we") _ wev
    (fun i => min (ladderLenN wev nav mv i) 1)
    (by rw [evalF_var_any, lwe]; exact toN_of_natCast _) ?_
  intro i _
  refine evalF_min_nat (F + 1) _ _ _ (ladderLenN wev nav mv i) 1 ?_
    (evalF_lit_any cxDefs (F + 1) _ 1)
  exact ladderLen_value_at F _ (.var "we") (.var "na") (.var "m") (.var "i") wev nav mv i
    (by rw [evalF_var_any]; exact look_under c1 "i" "we" _ _ (by decide) lwe)
    (by rw [evalF_var_any]; exact look_under c1 "i" "na" _ _ (by decide) lna)
    (by rw [evalF_var_any]; exact look_under c1 "i" "m" _ _ (by decide) lm)
    (by rw [evalF_var_any]; exact look_self c1 "i" ((i : ℕ) : ℂ))

theorem rotIdealRead_value_at (F : Nat) (c : Ctx) (A B C : SExpr) (wev nav mv : Nat)
    (hA : SExpr.evalF cxDefs (F + 1) c A = ((wev : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 1) c B = ((nav : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 1) c C = ((mv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 2) c (SExpr.app "rotIdealRead" [A, B, C])
      = ((rotIdealReadN wev nav mv : ℕ) : ℂ) := by
  simp only [rotIdealReadN]
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app3_unfold "rotIdealRead" "we" "na" "m" _ rotIdealRead_lookup (F + 1) c A B C,
      hA, hB, hC]
  set c1 : Ctx := { c with vars := ("we", ((wev : ℕ) : ℂ)) :: ("na", ((nav : ℕ) : ℂ))
      :: ("m", ((mv : ℕ) : ℂ)) :: c.vars } with hc1
  have lwe : c1.lookupVar "we" = ((wev : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lna : c1.lookupVar "na" = ((nav : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lm : c1.lookupVar "m" = ((mv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  refine evalF_mul_nat cxDefs (F + 1) c1 _ _ 2
    (∑ i ∈ Finset.range wev, (ladderLenN wev nav mv i - 1))
    (evalF_lit_any cxDefs (F + 1) c1 2) ?_
  refine evalF_sum_finset (F + 1) c1 "i" (.var "we") _ wev
    (fun i => ladderLenN wev nav mv i - 1)
    (by rw [evalF_var_any, lwe]; exact toN_of_natCast _) ?_
  intro i _
  -- ⚠ `evalF_max_sub_one`, NOT `evalF_sub_nat`: without the `max` the two sides disagree at `L = 0`.
  refine evalF_max_sub_one (F + 1) _ _ (ladderLenN wev nav mv i) ?_
  exact ladderLen_value_at F _ (.var "we") (.var "na") (.var "m") (.var "i") wev nav mv i
    (by rw [evalF_var_any]; exact look_under c1 "i" "we" _ _ (by decide) lwe)
    (by rw [evalF_var_any]; exact look_under c1 "i" "na" _ _ (by decide) lna)
    (by rw [evalF_var_any]; exact look_under c1 "i" "m" _ _ (by decide) lm)
    (by rw [evalF_var_any]; exact look_self c1 "i" ((i : ℕ) : ℂ))

theorem cliffIdealRead_value_at (F : Nat) (c : Ctx) (A B C : SExpr) (wev nav mv : Nat)
    (hA : SExpr.evalF cxDefs (F + 1) c A = ((wev : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 1) c B = ((nav : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 1) c C = ((mv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 2) c (SExpr.app "cliffIdealRead" [A, B, C])
      = ((cliffIdealReadN wev nav mv : ℕ) : ℂ) := by
  simp only [cliffIdealReadN]
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app3_unfold "cliffIdealRead" "we" "na" "m" _ cliffIdealRead_lookup (F + 1) c A B C,
      hA, hB, hC]
  set c1 : Ctx := { c with vars := ("we", ((wev : ℕ) : ℂ)) :: ("na", ((nav : ℕ) : ℂ))
      :: ("m", ((mv : ℕ) : ℂ)) :: c.vars } with hc1
  have lwe : c1.lookupVar "we" = ((wev : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lna : c1.lookupVar "na" = ((nav : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lm : c1.lookupVar "m" = ((mv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  refine evalF_add_nat cxDefs (F + 1) c1 _ _ wev
    (2 * ∑ i ∈ Finset.range wev, ladderLenN wev nav mv i)
    (by rw [evalF_var_any]; exact lwe) ?_
  refine evalF_mul_nat cxDefs (F + 1) c1 _ _ 2
    (∑ i ∈ Finset.range wev, ladderLenN wev nav mv i)
    (evalF_lit_any cxDefs (F + 1) c1 2) ?_
  refine evalF_sum_finset (F + 1) c1 "i" (.var "we") _ wev
    (fun i => ladderLenN wev nav mv i)
    (by rw [evalF_var_any, lwe]; exact toN_of_natCast _) ?_
  intro i _
  exact ladderLen_value_at F _ (.var "we") (.var "na") (.var "m") (.var "i") wev nav mv i
    (by rw [evalF_var_any]; exact look_under c1 "i" "we" _ _ (by decide) lwe)
    (by rw [evalF_var_any]; exact look_under c1 "i" "na" _ _ (by decide) lna)
    (by rw [evalF_var_any]; exact look_under c1 "i" "m" _ _ (by decide) lm)
    (by rw [evalF_var_any]; exact look_self c1 "i" ((i : ℕ) : ℂ))

/-! ### §21f THE CONTEXT, THE PARSE PIN AND THE COST WITNESS

⚠ `cxCtxTop` binds the FOURTEEN names the program's `resource` line mentions, and — unlike every
other context in this file — it also binds the two ARRAYS.  `ctxOf` cannot: it builds `arrs := []`,
which is exactly the all-zero table §20 measured at.  Carrying `tf`/`tbf` is what makes §21h's
column a statement about the lookup data rather than about one instance of it. -/

noncomputable def cxCtxTop (dim bits cm nn ninv gSep pieceLen lgPiece wExp wMul W
    numMults numWinMul tSize nA : Nat) (tf tbf : ℕ → ℕ) : Ctx :=
  { ctxOf cxTopReq dim
      [ ("bits", bits), ("cm", cm), ("N", nn), ("Ninv", ninv), ("gSep", gSep)
      , ("pieceLen", pieceLen), ("lgPiece", lgPiece), ("wExp", wExp), ("wMul", wMul)
      , ("W", W), ("numMults", numMults), ("numWinMul", numWinMul), ("tSize", tSize)
      , ("nA", nA) ] with
    arrs := [("T", fun i => ((tf i : ℕ) : ℂ)), ("Tbar", fun i => ((tbf i : ℕ) : ℂ))] }

theorem cxCtxTop_vars (dim bits cm nn ninv gSep pieceLen lgPiece wExp wMul W
    numMults numWinMul tSize nA : Nat) (tf tbf : ℕ → ℕ) :
    (cxCtxTop dim bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul
        tSize nA tf tbf).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("bits", ((bits : ℕ) : ℂ)), ("cm", ((cm : ℕ) : ℂ))
      , ("N", ((nn : ℕ) : ℂ)), ("Ninv", ((ninv : ℕ) : ℂ)), ("gSep", ((gSep : ℕ) : ℂ))
      , ("pieceLen", ((pieceLen : ℕ) : ℂ)), ("lgPiece", ((lgPiece : ℕ) : ℂ))
      , ("wExp", ((wExp : ℕ) : ℂ)), ("wMul", ((wMul : ℕ) : ℂ)), ("W", ((W : ℕ) : ℂ))
      , ("numMults", ((numMults : ℕ) : ℂ)), ("numWinMul", ((numWinMul : ℕ) : ℂ))
      , ("tSize", ((tSize : ℕ) : ℂ)), ("nA", ((nA : ℕ) : ℂ)) ] := rfl

theorem cxCtxTop_T (dim bits cm nn ninv gSep pieceLen lgPiece wExp wMul W
    numMults numWinMul tSize nA : Nat) (tf tbf : ℕ → ℕ) :
    (cxCtxTop dim bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul
        tSize nA tf tbf).lookupArr "T" = fun i => ((tf i : ℕ) : ℂ) := rfl

theorem cxCtxTop_Tbar (dim bits cm nn ninv gSep pieceLen lgPiece wExp wMul W
    numMults numWinMul tSize nA : Nat) (tf tbf : ℕ → ℕ) :
    (cxCtxTop dim bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul
        tSize nA tf tbf).lookupArr "Tbar" = fun i => ((tbf i : ℕ) : ℂ) := rfl

/-- ⚠ FIVE keys only — the program block writes no `depth`/`width`/`ops`/`qubits`, so unlike the
    gadget columns above there are no `True` entries to skip past.  Every key `specCostOK`
    constrains is constrained here. -/
theorem cainxu2026_resource_is_the_parse :
    cxTopReq.resource =
      [ (ResKey.toffoli,
          .add (.mul (.lit 2) (.app "toffCosetPrep" [.var "bits", .var "cm"]))
               (.app "toffLaChain"
                 [.var "wExp", .var "wMul", .var "bits", .var "gSep", .var "pieceLen",
                  .var "lgPiece", .var "numMults", .var "numWinMul"]))
      , (ResKey.t,
          .add (.mul (.lit 7)
                 (.add (.mul (.lit 2) (.app "toffCosetPrep" [.var "bits", .var "cm"]))
                       (.app "toffLaChain"
                         [.var "wExp", .var "wMul", .var "bits", .var "gSep", .var "pieceLen",
                          .var "lgPiece", .var "numMults", .var "numWinMul"])))
               (.sum "m" (.var "numMults")
                 (.app "tIdealRead" [.var "wExp", .var "nA", .var "m"])))
      , (ResKey.clifford,
          .add (.add (.add (.add (.add
            (.add (.app "cliffCosetPrep"
                    [.var "bits", .var "cm", .var "N", .var "Ninv", .lit 1])
                  (.app "cliffCosetPrep"
                    [.var "bits", .var "cm", .var "N", .var "Ninv", .lit 0]))
            (.mul (.var "numMults") (.var "wExp")))
            (.lit 1))
            (.app "cliffLaChain"
              [.var "wExp", .var "wMul", .var "W", .var "bits", .var "gSep", .var "pieceLen",
               .var "numMults", .var "numWinMul", .var "tSize"]))
            (.sum "m" (.var "numMults")
              (.app "cliffIdealRead" [.var "wExp", .var "nA", .var "m"])))
            (.mul (.mul (.lit 2) (.var "numMults")) (.var "wExp")))
      , (ResKey.rot,
          .sum "m" (.var "numMults")
            (.app "rotIdealRead" [.var "wExp", .var "nA", .var "m"]))
      , (ResKey.meas,
          .add (.add (.app "measLaChain"
                       [.var "wExp", .var "wMul", .var "W", .var "numMults", .var "numWinMul"])
                     (.mul (.var "numMults") (.var "wExp")))
               (.app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"])) ] := rfl

/-- The Toffoli column, which the `t` column repeats verbatim under a `7·`. -/
def cxTopToffN (bits cm gSep pieceLen lgPiece wExp wMul numMults numWinMul : Nat) : Nat :=
  2 * ((cm * (2 * bits) + bits * (2 * bits)) + 2 * bits)
    + toffLaChainN wExp wMul bits gSep pieceLen lgPiece numMults numWinMul

/-- The Clifford cost of one `cosetPrepFromZero` at offset `k`, as §19d's chain reads it.
    ⚠ `mulFromLowCost` at `low = cm`, NOT `mulInPlaceCost` — `00143407`. -/
def cxCosetCliffN (bits cm nn ninv k : Nat) : Nat :=
  (cm + (mulFromLowCost bits cm nn ninv).cliff) + (2 * popCount k bits + 4 * bits)

/-- ★★★★★ **THE WHOLE PROGRAM'S COST VECTOR, AS THE PARSED LINE READS IT.**  Every summand is a
    §21d/§21e closed form; nothing is a numeral, so this is the line at ARBITRARY parameters. -/
def cxTopCost (tf tbf : ℕ → ℕ)
    (bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul tSize nA : Nat) :
    Cost :=
  { toff := cxTopToffN bits cm gSep pieceLen lgPiece wExp wMul numMults numWinMul
  , t := 7 * cxTopToffN bits cm gSep pieceLen lgPiece wExp wMul numMults numWinMul
           + ∑ m ∈ Finset.range numMults, tIdealReadN wExp nA m
  , cliff :=
      (((((cxCosetCliffN bits cm nn ninv 1 + cxCosetCliffN bits cm nn ninv 0)
            + numMults * wExp) + 1)
          + cliffLaChainN tf tbf wExp wMul W bits gSep pieceLen numMults numWinMul tSize)
        + ∑ m ∈ Finset.range numMults, cliffIdealReadN wExp nA m)
      + 2 * numMults * wExp
  , rot := ∑ m ∈ Finset.range numMults, rotIdealReadN wExp nA m
  , meas := (measLaChainN wExp wMul W numMults numWinMul + numMults * wExp)
              + regWidthN bits gSep pieceLen }

/-! ### §21g ★★★★★★ **THE SPEC HALF — `cainxu2026`'s `resource` LINE HOLDS OF `cxTopCost`**

★★ Stated at an ARBITRARY `Ctx` that binds the fourteen names and the two tables, so it is a fact
about the LINE, not about one instantiation.  ⚠ The five side conditions are exactly the ℕ-vs-ℂ
subtraction guards the chain needs — `ninv ≤ 2^bits` (`cliffMulInPlace` computes `2^bits − cstInv`),
`1 ≤ bits + gSep` (`ceilDiv`), and `ipToff`'s three at the PIECE width.  All five are implied by
`cainxu2026`'s own `requires` (`0 < cm ∧ … ∧ Ninv < 2^bits ∧ 0 < gSep ∧ 2 < pieceLen ∧
2^lgPiece ≤ pieceLen < 2·2^lgPiece`), so nothing has been assumed that the artifact does not
already demand. -/

set_option maxHeartbeats 1000000 in
theorem cainxu2026_R_count_at (C : Ctx) (tf tbf : ℕ → ℕ)
    (bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul tSize nA : Nat)
    (LT : C.lookupArr "T" = fun i => ((tf i : ℕ) : ℂ))
    (LTb : C.lookupArr "Tbar" = fun i => ((tbf i : ℕ) : ℂ))
    (Lbits : C.lookupVar "bits" = ((bits : ℕ) : ℂ))
    (Lcm : C.lookupVar "cm" = ((cm : ℕ) : ℂ))
    (LN : C.lookupVar "N" = ((nn : ℕ) : ℂ))
    (LNinv : C.lookupVar "Ninv" = ((ninv : ℕ) : ℂ))
    (LgSep : C.lookupVar "gSep" = ((gSep : ℕ) : ℂ))
    (LpieceLen : C.lookupVar "pieceLen" = ((pieceLen : ℕ) : ℂ))
    (LlgPiece : C.lookupVar "lgPiece" = ((lgPiece : ℕ) : ℂ))
    (LwExp : C.lookupVar "wExp" = ((wExp : ℕ) : ℂ))
    (LwMul : C.lookupVar "wMul" = ((wMul : ℕ) : ℂ))
    (LW : C.lookupVar "W" = ((W : ℕ) : ℂ))
    (LnumMults : C.lookupVar "numMults" = ((numMults : ℕ) : ℂ))
    (LnumWinMul : C.lookupVar "numWinMul" = ((numWinMul : ℕ) : ℂ))
    (LtSize : C.lookupVar "tSize" = ((tSize : ℕ) : ℂ))
    (LnA : C.lookupVar "nA" = ((nA : ℕ) : ℂ))
    (hninv : ninv ≤ 2 ^ bits) (hbs : 1 ≤ bits + gSep) (hpl : 2 < pieceLen)
    (hlo : 2 ^ lgPiece ≤ pieceLen) (hhi : pieceLen < 2 * 2 ^ lgPiece) :
    specCostOK cxTopReq cxDefs 64 C
      (cxTopCost tf tbf bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul
        tSize nA) := by
  intro key val hmem
  rw [cainxu2026_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  -- ── the Toffoli column, which the `t` column repeats under a `7·`
  have htoff : SExpr.evalF cxDefs 64 C
      (.add (.mul (.lit 2) (.app "toffCosetPrep" [.var "bits", .var "cm"]))
            (.app "toffLaChain"
              [.var "wExp", .var "wMul", .var "bits", .var "gSep", .var "pieceLen",
               .var "lgPiece", .var "numMults", .var "numWinMul"]))
      = ((cxTopToffN bits cm gSep pieceLen lgPiece wExp wMul numMults numWinMul : ℕ) : ℂ) := by
    simp only [cxTopToffN]
    refine evalF_add_nat cxDefs 64 C _ _
      (2 * ((cm * (2 * bits) + bits * (2 * bits)) + 2 * bits))
      (toffLaChainN wExp wMul bits gSep pieceLen lgPiece numMults numWinMul) ?_ ?_
    · refine evalF_mul_nat cxDefs 64 C _ _ 2
        ((cm * (2 * bits) + bits * (2 * bits)) + 2 * bits)
        (evalF_lit_any cxDefs 64 C 2) ?_
      rw [show (64 : Nat) = 60 + 4 from rfl]
      exact toffCosetPrep_value_at 60 C (.var "bits") (.var "cm") bits cm
        (by rw [evalF_var_any]; exact Lbits) (by rw [evalF_var_any]; exact Lcm)
    · rw [show (64 : Nat) = 56 + 8 from rfl]
      exact toffLaChain_value_at 56 C (.var "wExp") (.var "wMul") (.var "bits") (.var "gSep")
        (.var "pieceLen") (.var "lgPiece") (.var "numMults") (.var "numWinMul")
        wExp wMul bits gSep pieceLen lgPiece numMults numWinMul
        (by rw [evalF_var_any]; exact LwExp) (by rw [evalF_var_any]; exact LwMul)
        (by rw [evalF_var_any]; exact Lbits) (by rw [evalF_var_any]; exact LgSep)
        (by rw [evalF_var_any]; exact LpieceLen) (by rw [evalF_var_any]; exact LlgPiece)
        (by rw [evalF_var_any]; exact LnumMults) (by rw [evalF_var_any]; exact LnumWinMul)
        hbs hpl hlo hhi
  -- ── the two coset preparations
  have hcp1 : SExpr.evalF cxDefs 64 C
      (.app "cliffCosetPrep" [.var "bits", .var "cm", .var "N", .var "Ninv", .lit 1])
      = ((cxCosetCliffN bits cm nn ninv 1 : ℕ) : ℂ) := by
    simp only [cxCosetCliffN]
    rw [show (64 : Nat) = 58 + 6 from rfl]
    exact cliffCosetPrep_value_at 58 C (.var "bits") (.var "cm") (.var "N") (.var "Ninv")
      (.lit 1) bits cm nn ninv 1 (by rw [evalF_var_any]; exact Lbits)
      (by rw [evalF_var_any]; exact Lcm) (by rw [evalF_var_any]; exact LN)
      (by rw [evalF_var_any]; exact LNinv) (evalF_lit_any cxDefs 63 C 1) hninv
  have hcp0 : SExpr.evalF cxDefs 64 C
      (.app "cliffCosetPrep" [.var "bits", .var "cm", .var "N", .var "Ninv", .lit 0])
      = ((cxCosetCliffN bits cm nn ninv 0 : ℕ) : ℂ) := by
    simp only [cxCosetCliffN]
    rw [show (64 : Nat) = 58 + 6 from rfl]
    exact cliffCosetPrep_value_at 58 C (.var "bits") (.var "cm") (.var "N") (.var "Ninv")
      (.lit 0) bits cm nn ninv 0 (by rw [evalF_var_any]; exact Lbits)
      (by rw [evalF_var_any]; exact Lcm) (by rw [evalF_var_any]; exact LN)
      (by rw [evalF_var_any]; exact LNinv) (evalF_lit_any cxDefs 63 C 0) hninv
  -- ── the lookup-addition chain
  have hla : SExpr.evalF cxDefs 64 C
      (.app "cliffLaChain"
        [.var "wExp", .var "wMul", .var "W", .var "bits", .var "gSep", .var "pieceLen",
         .var "numMults", .var "numWinMul", .var "tSize"])
      = ((cliffLaChainN tf tbf wExp wMul W bits gSep pieceLen numMults numWinMul tSize
            : ℕ) : ℂ) := by
    rw [show (64 : Nat) = 58 + 6 from rfl]
    exact cliffLaChain_value_at 58 C (.var "wExp") (.var "wMul") (.var "W") (.var "bits")
      (.var "gSep") (.var "pieceLen") (.var "numMults") (.var "numWinMul") (.var "tSize")
      tf tbf wExp wMul W bits gSep pieceLen numMults numWinMul tSize LT LTb
      (by rw [evalF_var_any]; exact LwExp) (by rw [evalF_var_any]; exact LwMul)
      (by rw [evalF_var_any]; exact LW) (by rw [evalF_var_any]; exact Lbits)
      (by rw [evalF_var_any]; exact LgSep) (by rw [evalF_var_any]; exact LpieceLen)
      (by rw [evalF_var_any]; exact LnumMults) (by rw [evalF_var_any]; exact LnumWinMul)
      (by rw [evalF_var_any]; exact LtSize) hbs hpl
  -- ── the three `Σ m < numMults` read-out columns
  have hsumT : SExpr.evalF cxDefs 64 C
      (.sum "m" (.var "numMults") (.app "tIdealRead" [.var "wExp", .var "nA", .var "m"]))
      = (((∑ m ∈ Finset.range numMults, tIdealReadN wExp nA m : ℕ)) : ℂ) := by
    refine evalF_sum_finset 64 C "m" (.var "numMults") _ numMults
      (fun m => tIdealReadN wExp nA m)
      (by rw [evalF_var_any, LnumMults]; exact toN_of_natCast _) ?_
    intro m _
    rw [show (64 : Nat) = 62 + 2 from rfl]
    exact tIdealRead_value_at 62 _ (.var "wExp") (.var "nA") (.var "m") wExp nA m
      (by rw [evalF_var_any]; exact look_under C "m" "wExp" _ _ (by decide) LwExp)
      (by rw [evalF_var_any]; exact look_under C "m" "nA" _ _ (by decide) LnA)
      (by rw [evalF_var_any]; exact look_self C "m" ((m : ℕ) : ℂ))
  have hsumRot : SExpr.evalF cxDefs 64 C
      (.sum "m" (.var "numMults") (.app "rotIdealRead" [.var "wExp", .var "nA", .var "m"]))
      = (((∑ m ∈ Finset.range numMults, rotIdealReadN wExp nA m : ℕ)) : ℂ) := by
    refine evalF_sum_finset 64 C "m" (.var "numMults") _ numMults
      (fun m => rotIdealReadN wExp nA m)
      (by rw [evalF_var_any, LnumMults]; exact toN_of_natCast _) ?_
    intro m _
    rw [show (64 : Nat) = 62 + 2 from rfl]
    exact rotIdealRead_value_at 62 _ (.var "wExp") (.var "nA") (.var "m") wExp nA m
      (by rw [evalF_var_any]; exact look_under C "m" "wExp" _ _ (by decide) LwExp)
      (by rw [evalF_var_any]; exact look_under C "m" "nA" _ _ (by decide) LnA)
      (by rw [evalF_var_any]; exact look_self C "m" ((m : ℕ) : ℂ))
  have hsumCl : SExpr.evalF cxDefs 64 C
      (.sum "m" (.var "numMults") (.app "cliffIdealRead" [.var "wExp", .var "nA", .var "m"]))
      = (((∑ m ∈ Finset.range numMults, cliffIdealReadN wExp nA m : ℕ)) : ℂ) := by
    refine evalF_sum_finset 64 C "m" (.var "numMults") _ numMults
      (fun m => cliffIdealReadN wExp nA m)
      (by rw [evalF_var_any, LnumMults]; exact toN_of_natCast _) ?_
    intro m _
    rw [show (64 : Nat) = 62 + 2 from rfl]
    exact cliffIdealRead_value_at 62 _ (.var "wExp") (.var "nA") (.var "m") wExp nA m
      (by rw [evalF_var_any]; exact look_under C "m" "wExp" _ _ (by decide) LwExp)
      (by rw [evalF_var_any]; exact look_under C "m" "nA" _ _ (by decide) LnA)
      (by rw [evalF_var_any]; exact look_self C "m" ((m : ℕ) : ℂ))
  -- ── the measurement column
  have hmeas : SExpr.evalF cxDefs 64 C
      (.add (.add (.app "measLaChain"
                    [.var "wExp", .var "wMul", .var "W", .var "numMults", .var "numWinMul"])
                  (.mul (.var "numMults") (.var "wExp")))
            (.app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"]))
      = (((measLaChainN wExp wMul W numMults numWinMul + numMults * wExp)
            + regWidthN bits gSep pieceLen : ℕ) : ℂ) := by
    refine evalF_add_nat cxDefs 64 C _ _
      (measLaChainN wExp wMul W numMults numWinMul + numMults * wExp)
      (regWidthN bits gSep pieceLen) ?_ ?_
    · refine evalF_add_nat cxDefs 64 C _ _ (measLaChainN wExp wMul W numMults numWinMul)
        (numMults * wExp) ?_
        (evalF_mul_nat cxDefs 64 C _ _ numMults wExp (by rw [evalF_var_any]; exact LnumMults)
          (by rw [evalF_var_any]; exact LwExp))
      rw [show (64 : Nat) = 59 + 5 from rfl]
      exact measLaChain_value_at 59 C (.var "wExp") (.var "wMul") (.var "W") (.var "numMults")
        (.var "numWinMul") wExp wMul W numMults numWinMul
        (by rw [evalF_var_any]; exact LwExp) (by rw [evalF_var_any]; exact LwMul)
        (by rw [evalF_var_any]; exact LW) (by rw [evalF_var_any]; exact LnumMults)
        (by rw [evalF_var_any]; exact LnumWinMul)
    · rw [show (64 : Nat) = 61 + 3 from rfl]
      exact regWidth_value_at 61 C (.var "bits") (.var "gSep") (.var "pieceLen")
        bits gSep pieceLen (by rw [evalF_var_any]; exact Lbits)
        (by rw [evalF_var_any]; exact LgSep) (by rw [evalF_var_any]; exact LpieceLen) hbs
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq htoff
  · refine toI_of_natCast_eq (m := 7 * cxTopToffN bits cm gSep pieceLen lgPiece wExp wMul
      numMults numWinMul + ∑ m ∈ Finset.range numMults, tIdealReadN wExp nA m) ?_
    exact evalF_add_nat cxDefs 64 C _ _ _ _
      (evalF_mul_nat cxDefs 64 C _ _ 7 _ (evalF_lit_any cxDefs 64 C 7) htoff) hsumT
  · refine toI_of_natCast_eq
      (m := (((((cxCosetCliffN bits cm nn ninv 1 + cxCosetCliffN bits cm nn ninv 0)
                  + numMults * wExp) + 1)
              + cliffLaChainN tf tbf wExp wMul W bits gSep pieceLen numMults numWinMul tSize)
            + ∑ m ∈ Finset.range numMults, cliffIdealReadN wExp nA m)
            + 2 * numMults * wExp) ?_
    refine evalF_add_nat cxDefs 64 C _ _ _ (2 * numMults * wExp) ?_
      (evalF_mul_nat cxDefs 64 C _ _ (2 * numMults) wExp
        (evalF_mul_nat cxDefs 64 C _ _ 2 numMults (evalF_lit_any cxDefs 64 C 2)
          (by rw [evalF_var_any]; exact LnumMults))
        (by rw [evalF_var_any]; exact LwExp))
    refine evalF_add_nat cxDefs 64 C _ _ _ _ ?_ hsumCl
    refine evalF_add_nat cxDefs 64 C _ _ _ _ ?_ hla
    refine evalF_add_nat cxDefs 64 C _ _ _ 1 ?_ (evalF_lit_any cxDefs 64 C 1)
    refine evalF_add_nat cxDefs 64 C _ _ _ (numMults * wExp) ?_
      (evalF_mul_nat cxDefs 64 C _ _ numMults wExp (by rw [evalF_var_any]; exact LnumMults)
        (by rw [evalF_var_any]; exact LwExp))
    exact evalF_add_nat cxDefs 64 C _ _ _ _ hcp1 hcp0
  · exact toI_of_natCast_eq hsumRot
  · exact toI_of_natCast_eq hmeas

/-- The instance at `cxCtxTop` — the context §21h welds at. -/
theorem cainxu2026_R_count_parsed (dim bits cm nn ninv gSep pieceLen lgPiece wExp wMul W
    numMults numWinMul tSize nA : Nat) (tf tbf : ℕ → ℕ)
    (hninv : ninv ≤ 2 ^ bits) (hbs : 1 ≤ bits + gSep) (hpl : 2 < pieceLen)
    (hlo : 2 ^ lgPiece ≤ pieceLen) (hhi : pieceLen < 2 * 2 ^ lgPiece) :
    specCostOK cxTopReq cxDefs 64
      (cxCtxTop dim bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul
        tSize nA tf tbf)
      (cxTopCost tf tbf bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul
        tSize nA) :=
  cainxu2026_R_count_at _ tf tbf bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults
    numWinMul tSize nA (cxCtxTop_T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (cxCtxTop_Tbar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (by simp [Ctx.lookupVar, cxCtxTop_vars]) (by simp [Ctx.lookupVar, cxCtxTop_vars])
    (by simp [Ctx.lookupVar, cxCtxTop_vars]) (by simp [Ctx.lookupVar, cxCtxTop_vars])
    (by simp [Ctx.lookupVar, cxCtxTop_vars]) (by simp [Ctx.lookupVar, cxCtxTop_vars])
    (by simp [Ctx.lookupVar, cxCtxTop_vars]) (by simp [Ctx.lookupVar, cxCtxTop_vars])
    (by simp [Ctx.lookupVar, cxCtxTop_vars]) (by simp [Ctx.lookupVar, cxCtxTop_vars])
    (by simp [Ctx.lookupVar, cxCtxTop_vars]) (by simp [Ctx.lookupVar, cxCtxTop_vars])
    (by simp [Ctx.lookupVar, cxCtxTop_vars]) (by simp [Ctx.lookupVar, cxCtxTop_vars])
    hninv hbs hpl hlo hhi

/-! ### §21h ★★★★★★ **THE WELD — `cainxu2026`'s COLUMN, AT §20's POINT**

★ `SpecCost.intro` of §20a's `rfl` (the circuit prices) and §21g (the line reads the same five
numbers).  ⚠⚠ THE `∃` IS LOAD-BEARING and is doing work here: `cainxu2026_program_at_thirty_peels_refuses`
shows the same subject at 30 peels is `none`, so a `∀`-shaped wrapper would have been satisfied by a
program that refuses to price. -/

/-- The bridge from §21f's closed forms to the five numerals §20a measured.  ⚠ `decide`, not
    `rfl`: `binWeight` is `(Nat.digits 2 ·).sum` and the three `Σ`s are `Finset.range` folds. -/
theorem cxTopCost_at_the_point :
    cxTopCost (fun _ => 0) (fun _ => 0) 3 2 3 3 4 5 2 1 1 1 1 1 2 1
      = { t := 826, toff := 118, cliff := 321, rot := 0, meas := 20 } := by decide

set_option maxHeartbeats 4000000 in
/-- ★★★★★★ **THE `cainxu2026` COLUMN, WELDED.**  The subject is `prog_def cxProgC` — the whole
    program's own circuit, elaborated against `cxGadgets` — and the obligation is the artifact's own
    `resource` block, read off disk by `qparmspec_def`.

⚠⚠ AT ONE POINT, AND SAYING SO IS THE POINT.  The 31 gadget columns above are `∀`-quantified in
their gadget's arguments; this one is not, because `Circ.cost?` only returns a vector once every
`.call` has been peeled, and peeling them symbolically is §20's fourteen missing pricing lemmas.
What §21g adds is that the SPEC side is now general — §21e is stated at an arbitrary lookup table —
so the residue is entirely on the circuit side. -/
theorem cainxu2026_R_count_parsed_holds :
    SpecCost cxProgEnv [] (elabAt cxGadgets [] 40 cxProgEnv cxProgC) cxTopReq cxDefs 64
      (cxCtxTop 4096 3 2 3 3 4 5 2 1 1 1 1 1 2 1 (fun _ => 0) (fun _ => 0)) := by
  refine Meaning.SpecCost.intro cainxu2026_program_prices_at_forty_peels ?_
  have h := cainxu2026_R_count_parsed 4096 3 2 3 3 4 5 2 1 1 1 1 1 2 1
    (fun _ => 0) (fun _ => 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rwa [cxTopCost_at_the_point] at h

/-! ### §21i ⚠⚠ THE CONTROLS — INCLUDING THE ONE THAT REFUTES THE POINT

★ These are not decoration.  The first two show the column is not vacuous in the lookup DATA; the
third RETRACTS any reading of §21h as an anti-vacuity certificate. -/

/-- ⚠ THE LOOKUP TABLE IS LOAD-BEARING.  A `T ≡ 1` table adds one Clifford per address per output
    bit — `2^d · ww` of them — so the QROM column is genuinely a function of the data.
    ⚠ The `+8` is the invariant here; the BASE moved from `349` to `321` at `00143407`. -/
theorem cliffQROM_sees_the_table :
    cliffQROMN (fun _ => 0) 2 1 0 0 = 21 ∧ cliffQROMN (fun _ => 1) 2 1 0 0 = 25 :=
  ⟨by decide, by decide⟩

/-- …and it moves the WHOLE-PROGRAM Clifford column: the chain runs two lookup-additions at this
    point, so a `T ≡ 1` table costs `2 · 4 = 8` Cliffords more.  ⚠ §20 reported `321` at
    `aenv = []` and warned the reading was DEGENERATE; this is the measurement that says how. -/
theorem cxTopCost_sees_the_table :
    (cxTopCost (fun _ => 0) (fun _ => 0) 3 2 3 3 4 5 2 1 1 1 1 1 2 1).cliff = 321
      ∧ (cxTopCost (fun _ => 1) (fun _ => 0) 3 2 3 3 4 5 2 1 1 1 1 1 2 1).cliff = 329 :=
  ⟨by decide, by decide⟩

/-- ⚠⚠⚠ **THE POINT §21h WELDS AT DOES NOT SATISFY `cainxu2026`'s OWN `requires`.**  Three
    conjuncts are FALSE there, and they are stated rather than hidden:

* `numWinMul·wMul ≥ pieceCount(bits, gSep)·pieceLen` — `1 · 1 = 1` but `1 · 5 = 5`;
* `numWinMul = ceilDiv(pieceCount(bits, gSep)·pieceLen, wMul)` — the line demands `5`, the point
  supplies `1`;
* `recSlots = measLaChain(…) + numMults·wExp + regWidth(…)` — the line demands `20`, `cxProgEnv`
  binds `64`.

`specCostOK` is not conditioned on `requires`, so §21h is a true and non-trivial claim; but it is
NOT the `*_column_is_satisfiable` certificate the other 31 columns ship, and it must not be read as
one.  ⚠⚠⚠ **THE SENTENCE THAT USED TO STAND HERE — "making the point admissible needs `wMul ≥ 5`,
hence a `2^6`-address QROM, hence out of reach of `rfl`" — IS RETRACTED.  §21j measures it and it is
false in both halves: the count of failing conjuncts (five, not three) and the obstruction (none —
an admissible point exists at a `2^3`-address QROM and prices by `rfl` in ninety seconds).**  Read
§21j before citing anything in this docstring.
✅ **AND THE MISSING CERTIFICATE NOW EXISTS — §21k, `cainxu2026_column_is_satisfiable`**, welded at
that admissible point with every `requires` conjunct evaluated numerically
(`cainxu2026_admissible_point_satisfies_its_requires`) and a NONZERO cost on all five keys.  This
theorem is kept because it is still the honest reading of §21h's point, which remains
inadmissible. -/
theorem cainxu2026_point_violates_its_own_requires :
    (1 : Nat) * 1 < pieceCountN 3 4 * 5
      ∧ (1 : Nat) ≠ (pieceCountN 3 4 * 5 + 1 - 1) / 1
      ∧ (64 : Nat) ≠ (measLaChainN 1 1 1 1 1 + 1 * 1) + regWidthN 3 4 5 :=
  ⟨by decide, by decide, by decide⟩

/-- ★ …and the three sub-counts that verdict rests on, so the numbers above are not hearsay. -/
theorem cainxu2026_point_subcounts :
    pieceCountN 3 4 = 1 ∧ measLaChainN 1 1 1 1 1 = 8 ∧ regWidthN 3 4 5 = 11
      ∧ cxTopToffN 3 2 4 5 2 1 1 1 1 = 118 :=
  ⟨by decide, by decide, by decide, by decide⟩


/-! ### §21j ⚠⚠⚠ **THE ADMISSIBILITY QUESTION, MEASURED — §21i RETRACTED TWICE, TWO REAL
DIVERGENCES FOUND BY STEPPING OFF THE DEGENERATE POINT, AND BOTH SINCE DISCHARGED BY A `.prog` FIX**
(measured 2026-08-25 · discharged 2026-08-25)

⚠⚠⚠ **READ THIS PARAGRAPH BEFORE ANY TABLE BELOW.**  When this section was written, the whole-program
line and the whole-program circuit DISAGREED on three of five keys at the first admissible point.
That refutation was correct, it was load-bearing, and it is what found the defect.  Both divergences
have since been traced to two independent transcription errors in `80_CainXu2026.prog`'s `define`s
and FIXED THERE; the column now HOLDS at the admissible point on all five keys
(`cainxu2026_line_and_circuit_agree_at_the_admissible_point`).  **The measurement tables in this
header are kept AS HISTORY** — they are what the file read BEFORE the fix — and every theorem below
now states the post-fix number.  Nothing here has been deleted, because the trail is why the defect
was found at all.

★ §21i asserted two things about `cxProgEnv`: that THREE `requires` conjuncts are false there, and
that making the point admissible "forces `wMul ≥ 5`, hence a `2^6`-address QROM, hence a circuit out
of reach of `rfl`".  **Both are wrong.**  Both were settled by MEASUREMENT
(`scripts/ProbeCxAdmissiblePoint.lean`, `scripts/ProbeCxLayoutFail.lean`,
`scripts/ProbeCxTopDivergence.lean`), not by argument — and the measurement then found something
neither §20 nor §21 had: the whole-program column's agreement at §21h's point was an ARTIFACT OF
THAT POINT, because §21h's point is exactly where BOTH defects happen to evaluate to zero.

## ⚠⚠⚠ RETRACTION 1 — FIVE CONJUNCTS FAIL AT `cxProgEnv`, NOT THREE

The two `cainxu2026_point_violates_its_own_requires` does not name:

* **`1 < ehFactorLow(ehD, N)`.**  `ehRootEq(p, d, nn)` is `p·p + nn = d·p`, i.e. `p·(d − p) = nn`,
  so `ehFactorLow`/`ehFactorHigh` are the two factors of `N` summing to `ehD`, and `1 < ehFactorLow`
  says BOTH are non-trivial: **`N` must be an odd COMPOSITE.**  `N = 3` is PRIME.  Swept over every
  `d < 64`, the set `{d | 4N ≤ d² ∧ ehRootEq(ehFactorLow(d,N), d, N) ∧ 1 < ehFactorLow(d,N)}` is
  **`∅` at `N = 3`**, `{6}` at `N = 9`, `{8}` at `N = 15`.  ⇒ the `eh` block ALONE forces `N ≥ 9`
  and hence `bits ≥ 4`, INDEPENDENTLY of the window parameters §21i blamed.
* **`cxLayout`'s fourth conjunct, `addrZone + numWinMul·zoneStride(wExp, wMul) ≤ accBase`.**  At
  `cxProgEnv` that reads `200 + 1·8 = 208 ≤ 100` — FALSE.  The other eight layout conjuncts hold;
  `scripts/ProbeCxLayoutFail.lean` prints all nine one by one.

## ⚠⚠⚠ RETRACTION 2 — `wMul ≥ 5` IS NOT FORCED, AND THE ADMISSIBLE POINT IS *IN* `rfl` REACH

§21i's arithmetic held `(gSep, pieceLen) = (4, 5)` fixed; nothing requires that.  At `bits = 4`,
`gSep = pieceLen = 4` the demand is `numWinMul·wMul ≥ pieceCount(4,4)·4 = 4` with
`numWinMul = ceilDiv(4, wMul)`, met by `wMul = 2, numWinMul = 2` — a `2^(wExp+wMul) = 8`-address
QROM, not `2^6 = 64`.  The point

    bits=4, cm=2, N=Ninv=9, gSep=4, pieceLen=4, lgPiece=2, wExp=1, wMul=2, W=1,
    numMults=3, numWinMul=2, tSize=2, nA=3   (ehM=3, ehL=0, ehD=6),  recSlots=120,
    pBase=0 wBase=22 ancZone=44 addrZone=200 accBase=300 addBase=310 expWire=320
    recBase=330 ctrlWire=340 dim=4096

satisfies **every** conjunct of `spec cainxu2026`'s `requires` (arithmetic AND layout), and the
whole program still inlines at 40 peels and prices — `rfl`, ninety seconds, no `native_decide`.

## ⚠⚠⚠ THE COLUMN DID **NOT** HOLD THERE — TWO DIVERGENCES, SEPARATED BY A SWEEP  *(HISTORY)*

At the admissible point the CIRCUIT read `{t := 2300, toff := 328, cliff := 1389, rot := 2}` and
the LINE read `{t := 2302, toff := 328, cliff := 1365, rot := 9}`.  `toffoli` and `meas` agreed;
`t`, `clifford` and `rot` did not.  A one-parameter-at-a-time sweep separated them into **two
independent defects**, and BOTH turned out to be on the LINE:

**AXIS `nA` — the readout ladder (`tIdealRead` / `rotIdealRead`), the LINE OVER-COUNTED.**
At `bits=3, wMul=1, numWinMul=1, numMults=3` (circuit ‖ line, BEFORE the fix):

| `nA` | `t` | `rot` | `clifford` |
|---|---|---|---|
| 1 | 1470 ‖ 1470 | 0 ‖ 0 | 561 ‖ 561 |
| 2 | 1472 ‖ 1473 | 0 ‖ **3** | 563 ‖ 563 |
| 3 | 1474 ‖ 1476 | 2 ‖ **9** | 567 ‖ 567 |

…and AFTER (`cainxu2026_ladder_columns_agree_on_the_nA_axis` pins the two extreme rows):

| `nA` | `t` | `rot` | `clifford` |
|---|---|---|---|
| 1 | 1470 ‖ 1470 | 0 ‖ 0 | 561 ‖ 561 |
| 3 | 1474 ‖ **1474** | 2 ‖ **2** | 567 ‖ 567 |

⚠⚠ **RETRACTED — §20's DIAGNOSIS OF THIS AXIS NAMED THE WRONG SUSPECT.**  §20 (and the first
draft of this section) blamed `ladderLen`'s `//`-valued TRIP COUNT: "the inner ladder runs
`(m·wExp // nA)·nA ≤ u < m·wExp + i`, a `//`-valued bound".  **That was never the hazard.**  Both
rails compute the trip count with the SAME `ladderLen`, and `ladderLen` was correct at every point
measured; `cliffIdealRead = we + 2·Σ L` — which is a pure function of that same trip count —
AGREED on every row of the table above, including the ones where `t` and `rot` diverged.  A defect
in the trip count could not have produced that pattern.  What was wrong was the PER-TRIP PRICE:
`cxIQFTRead`'s inner trip `k` sits at `u = lo + k`, so its `Rz` index is `d = L − k`, running
`L, L−1, …, 1` and never `0`, and `crzCost` charges `{t := 2, cliff := 2}` at `d = 1` and
`{rot := 2, cliff := 2}` above it.  The line billed `3` per site (a transcription of
`00_GRAMMAR.md` §9.4's three-rotation ruling, where the frozen cost model charges two) and billed
the `d = 1` site under `rot` as well as under `t`.  Both halves are now
`2*(Σ min(L,1))` and `2*(Σ max(L−1,0))` in the artifact.

**AXIS `wMul` — the lookup-addition chain (`cliffLaChain`), the LINE UNDER-COUNTED.**
At `bits=4, numMults=1, numWinMul=2`, changing ONLY `wMul` (BEFORE ‖ AFTER on the line side):

| `wMul` | `clifford` circuit | line BEFORE | line AFTER |
|---|---|---|---|
| 1 | 515 | 515 | 515 |
| 2 | 663 | **655** | **663** |

`−8` per multiplication window at `wMul = 2`, `0` at `wMul = 1`; at `numMults = 3` that was the
`−24` seen above.  ⇒ the two axes were ORTHOGONAL and their gaps ADDED.  ★ The root cause is **the
CZ, for the third time in this campaign**: `CZ(a,b)` parses to `Circ.ctrl a (Circ.Rz b (.lit 0))`
and the frozen leaf price is `crzCost 0 = { cliff := 3 }` (`CZ = H·CX·H`), and TWO `define`s in
`80_CainXu2026.prog` charged it ONE — `cliffPPRelease(k) = 3*toffPP(k) + …` (now `5*`, since the
release cell is `H ⨾ measure ⨾ when(CZ ⨾ X)` = `1 + 3 + 1`) and `cliffUnlookup`'s
`czUnlookup(ww,w,tOff)` term (now `3*czUnlookup(…)`).  The `wMul` axis sees only the FIRST of the
two: `wMul : 1 → 2` moves `w = wExp + wMul` from `2` to `3`, and `toffPP(halfHi(3)) = toffPP(2) = 1`
is the first non-zero release trip.  ⚠⚠ **THE SECOND IS LATENT AT `Tbar ≡ 0`**, which is where every
number in §20/§21 was measured, so it contributed `0` to every table on this page and had to be
exercised on purpose — see `cliffUnlookup_charges_three_per_CZ`.

## ⇒ WHAT THIS MEANS FOR §21h

`cainxu2026_R_count_parsed_holds` was TRUE THROUGHOUT — but at the time it was written it held at a
point where **both** defects vanish (`nA = 1` kills the ladder gap, `wMul = 1` kills the chain gap,
`Tbar ≡ 0` kills the second CZ half), and that point is also INADMISSIBLE.  §20 wrote that `rot = 0`
there was "degenerate" and that a future column "must not be validated only there".  That warning was
right, and the divergence measured in this section is what proved it.  ⇒ **The verdict for
`cainxu2026` is now: the row is REACHED, and its whole-program column HOLDS on all five keys at the
first ADMISSIBLE point** (`cainxu2026_column_is_satisfiable`), not only at the degenerate one.  The
residue is again exactly the fourteen symbolic pricing lemmas §20 names — the two arithmetic
disagreements are gone, and they are gone because the artifact line moved, not because a `requires`
was narrowed to dodge them. -/

/-- The ADMISSIBLE point.  Every `requires` conjunct holds here — see §21j's header and
    `scripts/ProbeCxAdmissiblePoint.lean`, which prints the arithmetic and layout halves. -/
def cxProgEnvAdm : VarEnv :=
  [ ("bits", 4), ("cm", 2), ("N", 9), ("Ninv", 9), ("gSep", 4), ("pieceLen", 4)
  , ("lgPiece", 2), ("wExp", 1), ("wMul", 2), ("W", 1), ("numMults", 3), ("numWinMul", 2)
  , ("tSize", 2), ("nA", 3), ("pBase", 0), ("wBase", 22), ("accBase", 300), ("addBase", 310)
  , ("ancZone", 44), ("addrZone", 200), ("expWire", 320), ("recBase", 330), ("ctrlWire", 340)
  , ("dim", 4096), ("recSlots", 120) ]

set_option maxHeartbeats 8000000 in
/-- ★★★★★ **THE ADMISSIBLE POINT PRICES.**  This alone refutes §21i's "out of reach of `rfl`". -/
theorem cainxu2026_prices_at_the_admissible_point :
    Circ.cost? cxProgEnvAdm [] (elabAt cxGadgets [] 40 cxProgEnvAdm cxProgC)
      = some { t := 2300, toff := 328, cliff := 1389, rot := 2, meas := 120 } := rfl

/-- …and the LINE now reads THE SAME vector there.  ⚠ THIS NUMERAL MOVED at the 2026-08-25 `.prog`
    fix: it read `{ t := 2302, toff := 328, cliff := 1365, rot := 9, meas := 120 }` before, which is
    the divergence §21j's header records as history. -/
theorem cxTopCost_at_the_admissible_point :
    cxTopCost (fun _ => 0) (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3
      = { t := 2300, toff := 328, cliff := 1389, rot := 2, meas := 120 } := by decide

/-- ⚠⚠⚠ **WHAT USED TO BE A REFUTATION, RESTATED AS THE EQUALITY IT HAS BECOME.**

★★ THE PREDECESSOR OF THIS THEOREM WAS `cainxu2026_line_and_circuit_disagree_at_the_admissible_point`,
and it was a TRUE, load-bearing refutation of a real defect.  It asserted, key by key:

    toff = 328   meas = 120   t = 2300 + 2   cliff + 24 = 1389   rot = 2 + 7
    ∧ cxTopCost … ≠ { t := 2300, toff := 328, cliff := 1389, rot := 2, meas := 120 }

Three of those five keys were WRONG on the line side, the `.prog` was repaired, and the `≠` is now
FALSE.  It has been restated rather than deleted — the row's history is that the disagreement was
made, measured, localised to two `define`s on two orthogonal axes, and then discharged by a fix to
the artifact.  ⚠ Deleting it would delete the reason the defect was ever found.  (§9c did the same
when the FIRST CZ fix made its own `¬ SpecCost` theorem false.)

★ Stated key by key, exactly as its predecessor was, so the five agreements are not hearsay. -/
theorem cainxu2026_line_and_circuit_agree_at_the_admissible_point :
    (cxTopCost (fun _ => 0) (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3).toff = 328
      ∧ (cxTopCost (fun _ => 0) (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3).meas = 120
      ∧ (cxTopCost (fun _ => 0) (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3).t = 2300
      ∧ (cxTopCost (fun _ => 0) (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3).cliff = 1389
      ∧ (cxTopCost (fun _ => 0) (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3).rot = 2
      ∧ cxTopCost (fun _ => 0) (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3
          = { t := 2300, toff := 328, cliff := 1389, rot := 2, meas := 120 } := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- ⚠ …AND THE THREE OLD DELTAS ARE STILL RECORDED, as the arithmetic they were: `+2` on `t`,
    `−24` on `clifford`, `+7` on `rot`.  Keeping the numbers means a future reader can check that
    the fix moved the line by exactly the amount that was measured, rather than by "some amount". -/
theorem cainxu2026_the_deltas_the_fix_closed :
    (2302 : Nat) = 2300 + 2 ∧ (1365 : Nat) + 24 = 1389 ∧ (9 : Nat) = 2 + 7 :=
  ⟨by decide, by decide, by decide⟩

/-! #### §21j′ THE `nA` AXIS — the readout ladder, isolated

⚠ `numMults = 3` in BOTH rows; only `nA` moves.  This pair is what SEPARATED the readout defect from
the chain defect: at `nA = 1` the two rails agreed even before the fix, and at `nA = 3` the line read
`rot = 9` where the circuit lays down `2`, and `t = 1476` where the circuit reads `1474`.  **A column
validated only at `nA = 1` would never have seen it**, which is precisely why §20's warning about
the degenerate point mattered.

★ AFTER the `.prog` fix both rows AGREE, and the pair is kept as a REGRESSION PIN: the `nA = 3` row
is the only place in this file where `tIdealRead`'s `min` and `rotIdealRead`'s `max` are both
exercised at a NON-ZERO ladder length (`L` runs `0, 1, 2` over `m < 3`), so it is what would fail
first if either multiplier drifted back to `3`. -/

def cxProgEnvNAone : VarEnv :=
  [ ("bits", 3), ("cm", 2), ("N", 3), ("Ninv", 3), ("gSep", 4), ("pieceLen", 5)
  , ("lgPiece", 2), ("wExp", 1), ("wMul", 1), ("W", 1), ("numMults", 3), ("numWinMul", 1)
  , ("tSize", 2), ("nA", 1), ("pBase", 0), ("wBase", 22), ("accBase", 300), ("addBase", 310)
  , ("ancZone", 44), ("addrZone", 200), ("expWire", 320), ("recBase", 330), ("ctrlWire", 340)
  , ("dim", 4096), ("recSlots", 64) ]

def cxProgEnvNAthree : VarEnv :=
  [ ("bits", 3), ("cm", 2), ("N", 3), ("Ninv", 3), ("gSep", 4), ("pieceLen", 5)
  , ("lgPiece", 2), ("wExp", 1), ("wMul", 1), ("W", 1), ("numMults", 3), ("numWinMul", 1)
  , ("tSize", 2), ("nA", 3), ("pBase", 0), ("wBase", 22), ("accBase", 300), ("addBase", 310)
  , ("ancZone", 44), ("addrZone", 200), ("expWire", 320), ("recBase", 330), ("ctrlWire", 340)
  , ("dim", 4096), ("recSlots", 64) ]

set_option maxHeartbeats 8000000 in
theorem cainxu2026_prices_at_nA_one :
    Circ.cost? cxProgEnvNAone [] (elabAt cxGadgets [] 40 cxProgEnvNAone cxProgC)
      = some { t := 1470, toff := 210, cliff := 561, rot := 0, meas := 38 } := rfl

set_option maxHeartbeats 8000000 in
theorem cainxu2026_prices_at_nA_three :
    Circ.cost? cxProgEnvNAthree [] (elabAt cxGadgets [] 40 cxProgEnvNAthree cxProgC)
      = some { t := 1474, toff := 210, cliff := 567, rot := 2, meas := 38 } := rfl

/-- ★★★★ **THE LADDER COLUMNS AGREE ON BOTH ROWS OF THE `nA` AXIS.**  Same `numMults`, same widths:
    the line matches `cainxu2026_prices_at_nA_one` and `cainxu2026_prices_at_nA_three` exactly.

⚠⚠ ITS PREDECESSOR WAS `cainxu2026_ladder_gap_opens_with_nA`, and it was TRUE when written: the
second row then read `{ t := 1476, toff := 210, cliff := 567, rot := 9, meas := 38 }` — `+2` on `t`
and `+7` on `rot` against the circuit.  That gap is what localised the defect to `tIdealRead` /
`rotIdealRead` and OFF `ladderLen`, because `clifford = 567` (a pure function of the same trip
count) agreed on BOTH rows even while `t` and `rot` diverged. -/
theorem cainxu2026_ladder_columns_agree_on_the_nA_axis :
    cxTopCost (fun _ => 0) (fun _ => 0) 3 2 3 3 4 5 2 1 1 1 3 1 2 1
        = { t := 1470, toff := 210, cliff := 561, rot := 0, meas := 38 }
      ∧ cxTopCost (fun _ => 0) (fun _ => 0) 3 2 3 3 4 5 2 1 1 1 3 1 2 3
        = { t := 1474, toff := 210, cliff := 567, rot := 2, meas := 38 } :=
  ⟨by decide, by decide⟩

/-- ⚠⚠⚠ **AND THE `ladderLen` DIAGNOSIS IS RETRACTED, AS A NUMBER.**  §20 named the `//`-valued trip
    count as the hazard on this axis.  It is not: at `nA = 3, wExp = 1` the trip lengths over
    `m < 3` are `0, 1, 2` and BOTH the old (wrong) and the new (right) readout columns are computed
    from those same three numbers — the old ones as `3·Σ min(L,1) = 6` and `3·Σ L = 9`, the new as
    `2·Σ min(L,1) = 4` and `2·Σ max(L−1,0) = 2`.  A wrong trip count could not have left
    `cliffIdealRead = we + 2·Σ L` correct throughout, and it did. -/
theorem ladderLen_was_never_the_hazard :
    (List.range 3).map (fun m => ladderLenN 1 3 m 0) = [0, 1, 2]
      ∧ (∑ m ∈ Finset.range 3, cliffIdealReadN 1 3 m) = 9
      ∧ (∑ m ∈ Finset.range 3, tIdealReadN 1 3 m) = 4
      ∧ (∑ m ∈ Finset.range 3, rotIdealReadN 1 3 m) = 2 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-! #### §21j″ THE `wMul` AXIS — the lookup-addition chain, isolated

⚠ ONE parameter moves (`wMul : 1 → 2`); `numMults = 1` throughout, so the readout ladder is
silent (`rot = 0` on both rails, both rows) and this pair sees ONLY the chain defect.  Before the
fix the Clifford column agreed at `wMul = 1` and the line was `8` SHORT at `wMul = 2`; after it,
both rows agree.

★ WHY `wMul` IS THE AXIS THAT EXPOSES IT: `w = wExp + wMul`, so `wMul : 1 → 2` moves `w` from `2`
to `3`, and `toffPP(halfHi(3)) = toffPP(2) = 1` is the FIRST non-zero release trip — at `w = 2` both
halves are `toffPP(1) = 0` and the `3 → 5` correction to `cliffPPRelease` multiplies zero. -/

def cxProgEnvWMone : VarEnv :=
  [ ("bits", 4), ("cm", 2), ("N", 9), ("Ninv", 9), ("gSep", 4), ("pieceLen", 4)
  , ("lgPiece", 2), ("wExp", 1), ("wMul", 1), ("W", 1), ("numMults", 1), ("numWinMul", 2)
  , ("tSize", 2), ("nA", 1), ("pBase", 0), ("wBase", 22), ("accBase", 300), ("addBase", 310)
  , ("ancZone", 44), ("addrZone", 200), ("expWire", 320), ("recBase", 330), ("ctrlWire", 340)
  , ("dim", 4096), ("recSlots", 64) ]

def cxProgEnvWMtwo : VarEnv :=
  [ ("bits", 4), ("cm", 2), ("N", 9), ("Ninv", 9), ("gSep", 4), ("pieceLen", 4)
  , ("lgPiece", 2), ("wExp", 1), ("wMul", 2), ("W", 1), ("numMults", 1), ("numWinMul", 2)
  , ("tSize", 2), ("nA", 1), ("pBase", 0), ("wBase", 22), ("accBase", 300), ("addBase", 310)
  , ("ancZone", 44), ("addrZone", 200), ("expWire", 320), ("recBase", 330), ("ctrlWire", 340)
  , ("dim", 4096), ("recSlots", 64) ]

set_option maxHeartbeats 8000000 in
theorem cainxu2026_prices_at_wMul_one :
    Circ.cost? cxProgEnvWMone [] (elabAt cxGadgets [] 40 cxProgEnvWMone cxProgC)
      = some { t := 1148, toff := 164, cliff := 515, rot := 0, meas := 26 } := rfl

set_option maxHeartbeats 8000000 in
theorem cainxu2026_prices_at_wMul_two :
    Circ.cost? cxProgEnvWMtwo [] (elabAt cxGadgets [] 40 cxProgEnvWMtwo cxProgC)
      = some { t := 1288, toff := 184, cliff := 663, rot := 0, meas := 46 } := rfl

/-- ★★★★ **THE CHAIN COLUMN AGREES ON BOTH ROWS OF THE `wMul` AXIS.**  `515` at `wMul = 1`,
    `663` at `wMul = 2` — matching `cainxu2026_prices_at_wMul_one` / `_two` exactly.

⚠⚠ ITS PREDECESSOR WAS `cainxu2026_chain_gap_opens_with_wMul`, whose second conjunct read
`… .cliff + 8 = 663` — i.e. the line was EIGHT SHORT of the circuit at `wMul = 2`.  That `+8` is
`4` lookup-additions (`m < 1`, `p < 2`, `k < 2`) × `2` Cliffords each, and the `2` is
`2·toffPP(halfHi(3)) = 2·toffPP(2)`, the `3 → 5` correction on `cliffPPRelease`.  Stated as an
equality now; the `+8` survives in `cliffPPRelease_costs_five_per_release_trip` below. -/
theorem cainxu2026_chain_column_agrees_on_the_wMul_axis :
    (cxTopCost (fun _ => 0) (fun _ => 0) 4 2 9 9 4 4 2 1 1 1 1 2 2 1).cliff = 515
      ∧ (cxTopCost (fun _ => 0) (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 1 2 2 1).cliff = 663
      ∧ (cxTopCost (fun _ => 0) (fun _ => 0) 4 2 9 9 4 4 2 1 1 1 1 2 2 1).rot = 0
      ∧ (cxTopCost (fun _ => 0) (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 1 2 2 1).rot = 0 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- ★ THE `+8`, DECOMPOSED — so the fix is not a number that happened to land.  `4` lookup-additions
    at this point, `2` extra Cliffords each, and the `2` is `2·toffPP(2)`.  ⚠ At `w = 2` (i.e.
    `wMul = 1`) BOTH halves are `toffPP(1) = 0`, which is exactly why that row never moved. -/
theorem cliffPPRelease_costs_five_per_release_trip :
    cliffPPReleaseN 1 = 2 ∧ cliffPPReleaseN 2 = 8
      ∧ (5 * toffPPN 2 + 2 + 1) - (3 * toffPPN 2 + 2 + 1) = 2
      ∧ 4 * ((5 * toffPPN (halfHiN 3) + halfHiN 3 + 1)
              - (3 * toffPPN (halfHiN 3) + halfHiN 3 + 1)) = 8 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- ⚠⚠⚠ **THE SECOND CZ HALF, EXERCISED ON PURPOSE — IT IS INVISIBLE AT `Tbar ≡ 0`.**
    `cliffUnlookup`'s `3*czUnlookup(…)` term contributes NOTHING at the all-zero table, which is
    where §20, §21h and every divergence table on this page were measured.  A verification run only
    at `Tbar ≡ 0` re-certifies that blindness instead of testing it, so the correction is exercised
    here at `Tbar ≡ 1` and `Tbar ≡ 3` as well.

★ At `(ww, w) = (1, 3)`: `halfLo(3) = 1`, `halfHi(3) = 2`, so `czMasked` sweeps `2^1 · 2^2 = 8`
    (mL, mH) pairs and counts set bits of `Tbar[…]`.  `Tbar ≡ 0` ⇒ `0` CZs; `Tbar ≡ 1` ⇒ `2`
    (bit 0 of each of the two `mL` rows); `Tbar ≡ 3` ⇒ `4`.  The Clifford column moves by `3` per
    CZ — `17 / 23 / 29` — where the old line moved by one, `15 / 17 / 19`. -/
theorem cliffUnlookup_charges_three_per_CZ :
    czUnlookupN (fun _ => 0) 1 3 0 = 0
      ∧ czUnlookupN (fun _ => 1) 1 3 0 = 2
      ∧ czUnlookupN (fun _ => 3) 1 3 0 = 4
      ∧ cliffUnlookupN (fun _ => 0) 1 3 0 = 17
      ∧ cliffUnlookupN (fun _ => 1) 1 3 0 = 23
      ∧ cliffUnlookupN (fun _ => 3) 1 3 0 = 29 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- ⚠ AND THE TWO GAPS ADDED: `3 × 8 = 24` was exactly the Clifford delta at the admissible point,
    where `numMults = 3` and `wMul = 2`.  Kept because it is the arithmetic that showed the two
    axes were ORTHOGONAL — one defect per axis, gaps composing by addition, not one defect seen
    twice. -/
theorem cainxu2026_the_two_gaps_added : (3 : Nat) * 8 = 24 := by decide

/-- ⚠⚠ `N = 3` CANNOT BE MADE ADMISSIBLE.  `ehRootEq(p,d,N) ∧ 1 < ehFactorLow(d,N)` says `N` has
    two factors both `> 1`; `3` has none.  ★ The sqrt-valued `ehFactorLow` is NOT reduced here —
    `decide` gets stuck on `Nat.sqrt` — so this states the arithmetic core, and the sweep over
    `d < 64` that closes the gap lives in `scripts/ProbeCxAdmissiblePoint.lean`.  ⚠ That sweep is a
    MEASUREMENT, not a proof: `a-tally-is-not-a-text` applies to it exactly as §20 said of its own
    hand computation. -/
theorem three_has_no_nontrivial_factor_pair :
    ∀ p ∈ Finset.range 4, ∀ q ∈ Finset.range 4, p * q = 3 → p ≤ 1 ∨ q ≤ 1 := by decide

/-- …and `9` does, which is why the admissible point uses `N = 9` and `ehD = 3 + 3 = 6`. -/
theorem nine_has_a_nontrivial_factor_pair : (3 : Nat) * 3 = 9 ∧ (3 : Nat) + 3 = 6 := by decide


/-! ### §21k ★★★★★★ **THE ANTI-VACUITY CERTIFICATE THIS COLUMN NEVER HAD**  (2026-08-25)

⚠⚠⚠ THE OTHER 32 COLUMNS EACH SHIP A `*_column_is_satisfiable`; `cainxu2026` shipped none, and that
is not a bookkeeping omission — it is exactly how §21h read as CLOSED for hours while being welded at
a point that violates **FIVE conjuncts of the program's own `requires`** (§21i names three;
§21j found two more).  `specCostOK` is not conditioned on `requires`, so a weld at an inadmissible
point is a TRUE theorem about a point the artifact forbids, and `unsatisfiable-hypothesis-passes-
every-gate` is the failure mode it invites.

★ THIS SECTION CLOSES THAT.  The witness is §21j's admissible point, every `requires` conjunct is
evaluated NUMERICALLY below rather than asserted, and the resulting cost vector is NONZERO on all
five keys (`{ t := 2300, toff := 328, cliff := 1389, rot := 2, meas := 120 }` — in particular
`rot = 2 ≠ 0`, where §21h's point had `rot = 0` and §20 warned that reading was degenerate). -/

/-- `zoneStride(we, wm)`, the one `define` in `cxLayout` that §21b did not already need. -/
def zoneStrideN (we wm : Nat) : Nat :=
  2 * (we + wm) + 2 ^ halfLoN (we + wm) + 2 ^ halfHiN (we + wm)

/-- ⚠ `isqrt` at the ONE argument the admissible point needs.  `decide` cannot reduce `Nat.sqrt`
    (well-founded recursion), so the discriminant is settled as a lemma and the two `ehFactor*`
    values fall out by `norm_num`.  At `ehD = 6, N = 9` the discriminant is `36 − 36 = 0`, i.e. the
    admissible point sits exactly on the double root `p = q = 3` — which is why `N = 9` works and
    `N = 3` (`three_has_no_nontrivial_factor_pair`) cannot. -/
theorem ehDiscriminant_at_the_admissible_point : Nat.sqrt (6 * 6 - 4 * 9) = 0 := by norm_num

/-- ★★★★★★ **EVERY CONJUNCT OF `spec cainxu2026`'s `requires`, AT THE ADMISSIBLE POINT, AS A
    NUMBER.**  Transcribed conjunct-for-conjunct from `80_CainXu2026.prog:315-333`, in the order
    written there, at

        bits=4 cm=2 N=Ninv=9 gSep=4 pieceLen=4 lgPiece=2 wExp=1 wMul=2 W=1
        numMults=3 numWinMul=2 tSize=2 nA=3  (ehM=3 ehL=0 ehD=6)  recSlots=120
        pBase=0 wBase=22 ancZone=44 addrZone=200 accBase=300 addBase=310
        expWire=320 recBase=330 ctrlWire=340 dim=4096

⚠ THE `define`-VALUED CONJUNCTS USE §21b's ℕ MODEL (`pieceCountN`, `regWidthN`, `measLaChainN`,
`zoneStrideN`), each of which a §21d lemma proves IS what the parsed body evaluates to — so this is
not a second transcription of the arithmetic, it is the same one the `resource` proof runs on.
★ The three that §21i proved FALSE at `cxProgEnv` are conjuncts 20, 21 and 22 here, and the two
§21j added are 28 (`1 < ehFactorLow`) and the fourth layout conjunct. -/
theorem cainxu2026_admissible_point_satisfies_its_requires :
    -- 1-5: the five positivity conjuncts
    (0 < 1) ∧ (0 < 2) ∧ (0 < 3) ∧ (0 < 2) ∧ (0 < 3)
    -- 6: nA % wExp = 0
    ∧ (3 % 1 = 0)
    -- 7-8: 0 < cm ∧ cm ≤ bits
    ∧ (0 < 2) ∧ (2 ≤ 4)
    -- 9-11: 0 < gSep ∧ 2 < pieceLen ∧ gSep ≤ pieceLen
    ∧ (0 < 4) ∧ (2 < 4) ∧ (4 ≤ 4)
    -- 12-13: 2^lgPiece ≤ pieceLen < 2·2^lgPiece
    ∧ (2 ^ 2 ≤ 4) ∧ (4 < 2 * 2 ^ 2)
    -- 14-17: N odd, N < 2^bits, N·Ninv ≡ 1, Ninv < 2^bits
    ∧ (9 % 2 = 1) ∧ (9 < 2 ^ 4) ∧ (9 * 9 % 2 ^ 4 = 1) ∧ (9 < 2 ^ 4)
    -- 18-19: tSize = 2^W ∧ 0 < W
    ∧ (2 = 2 ^ 1) ∧ (0 < 1)
    -- 20: numWinMul·wMul ≥ pieceCount(bits,gSep)·pieceLen   ⚠ FALSE at cxProgEnv
    ∧ (pieceCountN 4 4 * 4 ≤ 2 * 2)
    -- 21: numWinMul = ceilDiv(pieceCount·pieceLen, wMul)     ⚠ FALSE at cxProgEnv
    ∧ (2 = (pieceCountN 4 4 * 4 + 2 - 1) / 2)
    -- 22: recSlots = measLaChain + numMults·wExp + regWidth  ⚠ FALSE at cxProgEnv
    ∧ (120 = (measLaChainN 1 2 1 3 2 + 3 * 1) + regWidthN 4 4 4)
    -- 23-24: 2 ≤ ehM ∧ ehD < 2^ehM
    ∧ (2 ≤ 3) ∧ (6 < 2 ^ 3)
    -- 25-26: nA = ehL + ehM ∧ numMults·wExp − nA = ehL
    ∧ (3 = 0 + 3) ∧ (3 * 1 - 3 = 0)
    -- 27: 4N ≤ ehD²
    ∧ (4 * 9 ≤ 6 * 6)
    -- 28-30: the two ehRootEq roots and 1 < ehFactorLow  ⚠ FALSE at cxProgEnv (N = 3 is PRIME)
    ∧ ((6 + Nat.sqrt (6 * 6 - 4 * 9)) / 2 = 3) ∧ ((6 - Nat.sqrt (6 * 6 - 4 * 9)) / 2 = 3)
    ∧ (3 * 3 + 9 = 6 * 3) ∧ (1 < (3 : Nat))
    -- 31-39: cxLayout's nine conjuncts  ⚠ the FOURTH is FALSE at cxProgEnv (208 ≤ 100)
    ∧ (0 + regWidthN 4 4 4 ≤ 22) ∧ (22 + regWidthN 4 4 4 ≤ 44)
    ∧ (44 + regWidthN 4 4 4 ≤ 200) ∧ (200 + 2 * zoneStrideN 1 2 ≤ 300)
    ∧ (300 + 4 ≤ 310) ∧ (310 + 4 + 1 ≤ 320)
    ∧ (320 + 3 * 1 ≤ 330) ∧ (330 + 3 * 1 ≤ 340) ∧ (340 < 4096) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide,
    by norm_num [ehDiscriminant_at_the_admissible_point],
    by norm_num [ehDiscriminant_at_the_admissible_point], by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩

/-- ★ AND THE SUB-COUNTS THE THREE `define`-VALUED CONJUNCTS REST ON, so they are not hearsay:
    one piece at `(bits, gSep) = (4, 4)`, a nine-wire runway register, a `108`-measurement lookup
    chain and a `12`-wire address zone stride. -/
theorem cainxu2026_admissible_point_subcounts :
    pieceCountN 4 4 = 1 ∧ regWidthN 4 4 4 = 9 ∧ measLaChainN 1 2 1 3 2 = 108
      ∧ zoneStrideN 1 2 = 12 ∧ measLookupAddN 3 1 = 9
      ∧ cxTopToffN 4 2 4 4 2 1 2 3 2 = 328 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

set_option maxHeartbeats 8000000 in
/-- ★★★★★★ **`cainxu2026`'s COLUMN, WELDED AT AN ADMISSIBLE POINT WITH A NONZERO COST.**  This is
    the certificate the other 32 columns carry and this one never had.

⚠⚠ WHAT MAKES IT DIFFERENT FROM `cainxu2026_R_count_parsed_holds`, which is NOT superseded and is
kept: that weld is at `cxProgEnv`, where five `requires` conjuncts are FALSE
(`cainxu2026_point_violates_its_own_requires` + §21j) and where `rot = 0` because `nA = 1`,
`clifford` misses the release trips because `wMul = 1`, and the second CZ half is silenced by
`Tbar ≡ 0`.  THIS weld is at `cxProgEnvAdm`, where
`cainxu2026_admissible_point_satisfies_its_requires` evaluates every conjunct and all of them hold,
and where the priced vector is `{ t := 2300, toff := 328, cliff := 1389, rot := 2, meas := 120 }` —
nonzero on all five constrained keys, `rot` included.

★ THE `∃` IS STILL LOAD-BEARING: `cainxu2026_program_at_thirty_peels_refuses` shows the same shape
of subject is `none` at 30 peels, so a `∀`-shaped wrapper would have been satisfied by a program
that refuses to price. -/
theorem cainxu2026_column_is_satisfiable :
    SpecCost cxProgEnvAdm [] (elabAt cxGadgets [] 40 cxProgEnvAdm cxProgC) cxTopReq cxDefs 64
      (cxCtxTop 4096 4 2 9 9 4 4 2 1 2 1 3 2 2 3 (fun _ => 0) (fun _ => 0)) := by
  refine Meaning.SpecCost.intro cainxu2026_prices_at_the_admissible_point ?_
  have h := cainxu2026_R_count_parsed 4096 4 2 9 9 4 4 2 1 2 1 3 2 2 3
    (fun _ => 0) (fun _ => 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rwa [cxTopCost_at_the_admissible_point] at h

/-- ⚠ AND THE WITNESS IS NOT THE ZERO VECTOR ON ANY CONSTRAINED KEY.  `a-tally-is-not-a-text`: a
    column welded at a point where every key reads `0` would pass `specCostOK` and mean nothing. -/
theorem cainxu2026_admissible_cost_is_nonzero :
    0 < (cxTopCost (fun _ => 0) (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3).t
      ∧ 0 < (cxTopCost (fun _ => 0) (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3).toff
      ∧ 0 < (cxTopCost (fun _ => 0) (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3).cliff
      ∧ 0 < (cxTopCost (fun _ => 0) (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3).rot
      ∧ 0 < (cxTopCost (fun _ => 0) (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3).meas :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩


/-! ## §10 ⚠ WHAT REMAINS, AND WHY — THE COLUMN-BY-COLUMN LEDGER

**PROVED (33 of 33) — but the last one AT ONE POINT, see the ⚠ below.**

`qclaInitG`, `qclaInitP`, `hadamards` (§6); `qclaSumOut`, `qclaSumIn`,
`qclaNotB`, `qclaMask` (§7); `cuccaroMAJ`, `cuccaroUMA`, `qclaFanout` (§9); `cxExpMeasure` (§11);
`relocAdder` (§12); `cPrepConst`, `cPrepMasked` (§13); `qclaFanoutInv` (§14); `qclaCarry`,
`qclaCarryInv` (§15); `qclaCompute`, `qclaComputeInv`, `qclaOutOfPlace`, `qclaOutOfPlaceStd`
(§16); `qclaInPlace`, `qclaInPlaceStd`, `qclaPieceAdd`, `qclaPieceAddC`, `qclaCtrlInPlace`,
`qclaCtrlInPlaceStd` (§17); **`qclaRunwayAdd`, `qclaRunwayAddC` (§18); `mulInPlaceConst`,
`mulFromLowConst`, `cosetPrepFromZero` (§19)**.  Every one is WELDED: the
subject is `elabAt cxGadgets` of the gadget's own CALL at polymorphic fuel, and the obligation is the
artifact's own `resource` line read off disk by `qparmspec_def`.

**⚠⚠⚠ AND THIS PASS DID NOT ONLY ADD A COLUMN — IT RE-CLOSED §19 AND §21.**  `00143407` narrowed
`cosetPrepFromZero`'s first multiply-accumulate loop and `cc420f0f` (§21) was written on TOP of a
STALE `ProgramProof` olean, so seven `rfl` pins in this file were about a `.prog` that no longer
exists: `cosetPrepFromZero_defines`, `toffCosetPrep_lookup`, `cliffCosetPrep_lookup`,
`cosetPrepFromZero_resource_is_the_parse`, `cosetPrepFromZero_at_twenty_peels_reads_the_vector`,
`cainxu2026_program_prices_at_forty_peels` and `cainxu2026_resource_is_the_parse`.  The FILE WAS
RED, not green-and-hollow, and every one of the seven has been re-measured against the artifact on
disk.  ★ `a-prog-edit-does-not-invalidate-the-olean` is the memory hook, and this is its third
instance: **a `.prog` edit does not rebuild the module that parses it**, so §21's numbers replayed
for hours against a parse that had been superseded.  The numbers that moved:
`toffCosetPrep(b) = 4b² + 2b` → `toffCosetPrep(b, cmm) = 2b(cmm + b + 1)`;
`cosetPrepFromZero` at `(3,2)` `42 → 36` Toffoli and `115 → 101` Clifford; the whole program
`910/130/349` → `826/118/321`.

**`cainxu2026` (§21) — CLOSED AT ONE POINT.**  `cainxu2026_R_count_parsed_holds` is the weld:
`Circ.cost? cxProgEnv [] (elabAt cxGadgets [] 40 cxProgEnv cxProgC)` returns a vector and the
artifact's own five-key `resource` block reads to it.  ⚠⚠ THREE THINGS MUST BE READ WITH IT:

1. **It is NOT `∀`-quantified in the program's parameters.**  The other 31 are, in their gadget's
   own arguments.  This one is at `bits = 3, cm = 2, N = Ninv = 3, gSep = 4, pieceLen = 5,
   lgPiece = 2, wExp = wMul = W = numMults = numWinMul = 1, tSize = 2, nA = 1` only, because
   `Circ.cost?` is `none` until every `.call` is peeled and peeling them SYMBOLICALLY is exactly
   §20's fourteen missing pricing lemmas.  Those fourteen are still missing.
2. **The SPEC half IS general** — `cainxu2026_R_count_at` holds at any `Ctx` binding the fourteen
   names, at ARBITRARY lookup tables `T`/`Tbar`, under five side conditions all implied by the
   program's own `requires`.  §20's warning that the numbers were taken at a DEGENERATE `aenv = []`
   is therefore discharged on the spec side and only on the spec side;
   `cxTopCost_sees_the_table` shows the Clifford column really does move with the data (`321` at
   `T ≡ 0`, `329` at `T ≡ 1`).
3. **⚠⚠⚠ THE POINT IS NOT ADMISSIBLE — §21j SHOWED THE COLUMN WAS *REFUTED* WHERE IT IS, AND §21k
   RE-WELDS IT WHERE IT IS NOT.**
   `cainxu2026_point_violates_its_own_requires` proves three conjuncts FALSE there; §21j finds
   **two more** (`1 < ehFactorLow(ehD, N)`, which forces `N` to be an odd COMPOSITE, and
   `cxLayout`'s `addrZone + numWinMul·zoneStride ≤ accBase`, which reads `208 ≤ 100`).  At the
   first ADMISSIBLE point — `bits=4, N=Ninv=9, gSep=pieceLen=4, wExp=1, wMul=2, numMults=3,
   numWinMul=2, nA=3` — the whole program STILL PRICES by `rfl` (so the old "out of reach"
   verdict is retracted) and the line and the circuit **DISAGREED**, when §21j was written, on
   three of the five constrained keys: `t` `2302` vs `2300`, `clifford` `1365` vs `1389`, `rot`
   `9` vs `2`.  A one-parameter sweep separated that into TWO orthogonal defects — the readout
   ladder on the `nA` axis (zero at `nA = 1`, `+7` rot at `nA = 3`) and the lookup-addition chain
   on the `wMul` axis (zero at `wMul = 1`, `−8` clifford per window at `wMul = 2`).  §21h's
   agreement was therefore an ARTIFACT of a point where BOTH defects vanish.

   ✅ **BOTH DEFECTS WERE ON THE LINE, AND BOTH ARE NOW FIXED IN `80_CainXu2026.prog`.**  The
   readout half was a per-trip PRICE error (`3` where `crzCost` charges `2`, plus the `d = 1` site
   billed under `rot` as well as `t`); the chain half was **the CZ, for the third time in this
   campaign** — `crzCost 0 = { cliff := 3 }` charged as one in `cliffPPRelease` and in
   `cliffUnlookup`'s `czUnlookup` term.  ⚠ The second of those is LATENT at `Tbar ≡ 0` and had to be
   exercised on purpose (`cliffUnlookup_charges_three_per_CZ`).  The column now HOLDS on all five
   keys at the admissible point, and §21k ships
   `cainxu2026_column_is_satisfiable` — the anti-vacuity certificate this row never had, with every
   `requires` conjunct evaluated numerically and a NONZERO cost including `rot = 2`.
   ⇒ **the whole-program row is REACHED and CLOSED AT AN ADMISSIBLE POINT**; the residue is again
   exactly §20's fourteen symbolic pricing lemmas.
   ⚠⚠ §20's diagnosis that `ladderLen`'s `//`-valued trip count was the hazard is RETRACTED — see
   `ladderLen_was_never_the_hazard`.  The stale text below is kept only so the older retraction is
   legible:
   "Making the point admissible forces `wMul ≥ 5`, hence a `2^6`-address QROM, hence out of reach
   of `rfl`.  ⇒ **The honest verdict is that the whole-program row is REACHED, not FINISHED.**

★ THE THREE NEW SHAPES, so the next agent knows what is already walked:
* §11 `cxExpMeasure` — a MEASURING cell (`measure ⨾ cif (CX ⨾ X)`), and the first context bound to
  the gadget's own parameters (`numMults`, `wExp`) rather than to `n`.
* §12 `relocAdder` — the first `⨾` of two gadget CALLS (`Grover.cost_seq`), the first `ite` cell
  whose two arms are DIFFERENT circuits with the same cost (`Core.Ledger.elab_ite_any`), and the
  first obligation written in `define`s (`toffRelocAdder(n)`, through `QParamEval.evalF_app_any`).
* §13 `cPrepConst` / `cPrepMasked` — the first DATA-DEPENDENT columns: the cell's cost is a bit of
  a compile-time constant, so this is the file's first consumer of
  `Grover.cost_call_forRange_sum`, and the parsed line is `popCount(cst, n)` — two `define`s deep.

**BLOCKED — and the blockers are NAMED, none of them is effort:**

1. ✅ `qclaFanoutInv` — **CLOSED, §14.**  Both blockers this list named were real and both are
   discharged: the varying cell by `Grover.cost_call_forRange_sum`'s machinery, the descending
   unroller by `Grover.cost_unrollDown_sum` — BUILT for it, in `Grover.lean` §13.2a′ next to the
   ascending rule and NOT in this audit file.
2. ✅ `qclaCarry` / `qclaCarryInv` — **CLOSED, §15.**  Both blockers this list named were real and
   both are discharged.  The weight identity `Σ_{i≥1} ⌊n/2^i⌋ = n − w(n)` (`log-adder.tex:137-138`,
   eq. `wn-eqn`) was NOT in fact absent — `CorpusRail` §8b′ already had it — but two things it needs
   to reach a `.prog` line WERE: the bridge from the corpus `popCount(n, n)` (the only popcount the
   grammar can express) to `binWeight`, and the three ROUND sums in the shapes the loops actually
   produce.  Both are now `CorpusRail` §8b″, where they belong, and NOT in this audit file.
   ⚠ The `ilog2` half needed nothing new: `QParamEval.evalF_ilog2_any` plus the gadget's own
   `requires 2^lg ≤ n < 2·2^lg` pins `⌊log n⌋ = lg`.
   ★ THE SECOND BLOCKER — a three-deep nest with a trip count varying in the OUTER index — needed no
   new rule either: `Grover.cost_call_forRange_sum` applies at a cell that is itself a CALL whose
   loop rule is already discharged.  What it needed was to be WRITTEN, which §15c/§15d do.

2b. ✅ `qclaCompute` / `qclaComputeInv` / `qclaOutOfPlace` / `qclaOutOfPlaceStd` — **CLOSED, §16.**

2c. ✅ `qclaInPlace` / `qclaInPlaceStd` / `qclaPieceAdd` / `qclaPieceAddC` / `qclaCtrlInPlace` /
   `qclaCtrlInPlaceStd` — **CLOSED, §17**, including the `lgM1` side condition the earlier note in
   this list called "a real side condition with two cases".  It was, and both cases are discharged.

2d. ✅ `qclaRunwayAdd` / `qclaRunwayAddC` — **CLOSED, §18.**  The predicted work was right in shape
   and smaller than predicted in size: both are a `for` over `pieceCount(bits, gSep)` trips of a
   CONSTANT cell, so `Grover.cost_call_forRange_const` at a cell that is itself a CALL WITH A
   PROVED COST LEMMA does the whole circuit half.  The `define` chain (i) was
   `toffRunwayQ`/`cliffRunwayQ` only — `ipToff`/`ipCliffD` were already §17e's, needing only to be
   GENERALISED from `.var "n"` to an arbitrary argument (`ipToff_value_at`), because the runway line
   calls them at `plen`.
   ★ AND THE `costN?_env_congr` WARNING DID NOT BITE.  `CostCallLoop.lean` bills that lemma as "the
   hole under every loop whose cell is a call"; it is — for a `<g>_cost` lemma stated with ONE
   environment in both positions.  **Every `*_elab_cost` in THIS file takes `(eenv lenv : VarEnv)`
   separately**, so `hcell` instantiates verbatim.  ⚠ A consolidation that collapses `eenv`/`lenv`
   into one would BREAK §18; that asymmetry is load-bearing and must not be "simplified".

2f. ✅ `mulInPlaceConst` / `cosetPrepFromZero` — **CLOSED, §19**, and item 3's diagnosis below was
   right about the shape and wrong about the rule.  It said they were "blocked on `ResourceSumOver`
   at a per-trip context" and named `SpecCost.unrollAscSum` / `resourceSumOver_of_sum_line` as what
   to consume.  **NEITHER WAS NEEDED.**  `Grover.cost_call_forRange_sum` prices the loop and
   `QParamEval.evalF_sum_nat` evaluates the line's `Σ`; what was actually missing was that the two
   sums be shown to have the SAME SUMMAND, which is `evalF_mod_nat` applied pointwise at
   `(cst·2^i) mod 2^bits` (§19d).  ⚠ RETRACTED: the "blocked on a per-trip `ResourceSumOver`"
   reading in item 3.

2e. ⚠ ON THE COLUMNS A PREVIOUS LANE FLAGGED AS DIVERGENT (`qclaInPlace`'s Toffoli column,
   `qclaOutOfPlace`'s and `qclaInPlace`'s flat Clifford gaps): the `.prog` records that THE CIRCUIT
   MOVED and the lines did not — `qclaInPlace` is now `mod-2n-sec`'s own ten steps and
   `qclaOutOfPlace`'s two `qclaInitP` calls now run `1 ≤ i < n`.  Those gaps are recorded as CLOSED
   on the circuit rail at every `n = 3..64`; this file has not yet re-measured them symbolically.
   ★ `qclaCtrlInPlace` remains OURS WITH NO PAPER ANCHOR — `extensions-sec` builds no controlled
   adder — and its line is labelled as ours in the `.prog`.
3. `mulInPlaceConst`, `cosetPrepFromZero` and the PROGRAM column `cainxu2026` — composites over
   `Σ`-shaped lines (`cliffMulAccConst`, `cliffLaChain`, `czUnlookup`, …) whose SUMMAND is itself a
   `define` call over a constant that CHANGES with the index (`(cst*2^i)%2^b`).  ⚠ These are NOT
   blocked on the loop rule any more — §13 spends `Grover.cost_call_forRange_sum` and
   `QParamEval.evalF_sum_nat` on exactly that shape — they are blocked on `relocAdder` being
   reachable at a MOVING constant, i.e. on `ResourceSumOver` at a per-trip context.
   `SpecCost.unrollAscSum` (`QParamCompose.lean` §3) is the rule; `Corpus/Rail.lean`'s
   `resourceSumOver_of_sum_line` is the side condition.  Both exist; consuming them is a lane.
4. The nine carry-tree internals (`qclaPLevel`/`GLevel`/`CLevel` and the six round families) ship with
   **NO `spec` by design** (`ProgramProof.lean` header) — they have no column to prove and are OUT OF
   SCOPE rather than blocked.  Do not invent specs for them.

⚠ AND ACROSS ALL FIFTEEN PROVED COLUMNS, `depth` / `toffdepth` / `width` / `ops` / `qubits` REMAIN
UNPROVED: `specCostOK` reads them as `True`.  `depth` has a checker (`specLayeringOK`,
`MeasAdderParsed.ma_R_depth_parsed_holds` is the worked example); the other four have none today. -/

#print axioms qclaInitG_defines
#print axioms qclaInitP_defines
#print axioms hadamards_defines
#print axioms qclaInitG_elab_cost
#print axioms qclaInitP_elab_cost
#print axioms hadamards_elab_cost
#print axioms qclaInitG_R_count_parsed_holds
#print axioms qclaInitP_R_count_parsed_holds
#print axioms hadamards_R_count_parsed_holds
#print axioms qclaInitG_column_is_satisfiable
#print axioms qclaInitP_column_is_satisfiable
#print axioms hadamards_column_is_satisfiable
#print axioms qclaInitG_unelaborated_call_refuses_to_price
#print axioms qclaInitP_unelaborated_call_refuses_to_price
#print axioms hadamards_unelaborated_call_refuses_to_price
#print axioms qclaInitG_prices_at_two_peels_with_symbolic_wires
#print axioms qclaSumOut_R_count_parsed_holds
#print axioms qclaSumIn_R_count_parsed_holds
#print axioms qclaNotB_R_count_parsed_holds
#print axioms qclaMask_R_count_parsed_holds
#print axioms qclaSumOut_column_is_satisfiable
#print axioms qclaSumIn_column_is_satisfiable
#print axioms qclaNotB_column_is_satisfiable
#print axioms qclaMask_column_is_satisfiable
#print axioms cuccaroMAJ_defines
#print axioms cuccaroUMA_defines
#print axioms qclaFanout_defines
#print axioms cuccaroMAJ_R_count_parsed_holds
#print axioms cuccaroUMA_R_count_parsed_holds
#print axioms qclaFanout_R_count_parsed_holds
#print axioms cuccaroMAJ_column_is_satisfiable
#print axioms cuccaroUMA_column_is_satisfiable
#print axioms qclaFanout_column_is_satisfiable
#print axioms qclaFanout_at_zero_costs_one_not_zero
#print axioms qclaFanout_unelaborated_call_refuses_to_price
#print axioms cxExpMeasure_defines
#print axioms cxExpMeasure_elab_cost
#print axioms cxExpMeasure_R_count_parsed
#print axioms cxExpMeasure_R_count_parsed_holds
#print axioms cxExpMeasure_column_is_satisfiable
#print axioms cxExpMeasure_unelaborated_call_refuses_to_price
#print axioms relocAdder_defines
#print axioms toffRelocAdder_value
#print axioms cliffRelocAdder_value
#print axioms relocMajChain_elab_cost
#print axioms relocUmaChainRev_elab_cost
#print axioms relocAdder_elab_cost
#print axioms relocAdder_R_count_parsed
#print axioms relocAdder_R_count_parsed_holds
#print axioms relocAdder_column_is_satisfiable
#print axioms toffRelocAdder_at_empty_defenv_reads_zero
#print axioms popCount_app_value
#print axioms cPrepConst_defines
#print axioms cPrepMasked_defines
#print axioms cPrepConst_elab_cost
#print axioms cPrepMasked_elab_cost
#print axioms cPrepConst_R_count_parsed
#print axioms cPrepMasked_R_count_parsed
#print axioms cPrepConst_R_count_parsed_holds
#print axioms cPrepMasked_R_count_parsed_holds
#print axioms cPrepConst_column_is_satisfiable
#print axioms cPrepMasked_column_is_satisfiable
#print axioms cPrepConst_at_two_peels_reads_five_not_three
#print axioms cPrepConst_at_four_peels_reads_three
#print axioms qclaFanoutInv_defines
#print axioms qclaFanoutInv_elab_cost
#print axioms qclaFanoutInv_R_count_parsed
#print axioms qclaFanoutInv_R_count_parsed_holds
#print axioms qclaFanoutInv_column_is_satisfiable
#print axioms qclaFanoutInv_at_three_peels_reads_one_not_five
#print axioms qclaFanoutInv_at_five_peels_reads_five
#print axioms qclaPLevel_defines
#print axioms qclaGLevel_defines
#print axioms qclaCLevel_defines
#print axioms qclaCarry_defines
#print axioms qclaCarryInv_defines
#print axioms qclaPLevel_elab_cost
#print axioms qclaGLevel_elab_cost
#print axioms qclaCLevel_elab_cost
#print axioms qclaPRounds_elab_cost
#print axioms qclaPRoundsInv_elab_cost
#print axioms qclaGRounds_elab_cost
#print axioms qclaGRoundsInv_elab_cost
#print axioms qclaCRounds_elab_cost
#print axioms qclaCRoundsInv_elab_cost
#print axioms qclaCarry_elab_cost
#print axioms qclaCarryInv_elab_cost
#print axioms wgt_value
#print axioms pToff_value
#print axioms gToff_value
#print axioms cToff_value
#print axioms carryToff_value
#print axioms qclaCarry_R_count_parsed
#print axioms qclaCarryInv_R_count_parsed
#print axioms qclaCarry_R_count_parsed_holds
#print axioms qclaCarryInv_R_count_parsed_holds
#print axioms qclaCarry_column_is_satisfiable
#print axioms qclaCarryInv_column_is_satisfiable
#print axioms qclaCarry_at_seven_peels_refuses
#print axioms qclaCarry_at_ten_peels_reads_seven_toffolis
#print axioms qclaCompute_defines
#print axioms qclaComputeInv_defines
#print axioms qclaOutOfPlace_defines
#print axioms qclaOutOfPlaceStd_defines
#print axioms qclaCompute_elab_cost
#print axioms qclaComputeInv_elab_cost
#print axioms qclaOutOfPlace_elab_cost
#print axioms qclaOutOfPlaceStd_elab_cost
#print axioms oopToff_value
#print axioms oopCliffD_value
#print axioms qclaCompute_R_count_parsed
#print axioms qclaComputeInv_R_count_parsed
#print axioms qclaOutOfPlace_R_count_parsed
#print axioms qclaOutOfPlaceStd_R_count_parsed
#print axioms qclaCompute_R_count_parsed_holds
#print axioms qclaComputeInv_R_count_parsed_holds
#print axioms qclaOutOfPlace_R_count_parsed_holds
#print axioms qclaOutOfPlaceStd_R_count_parsed_holds
#print axioms qclaCompute_column_is_satisfiable
#print axioms qclaOutOfPlace_column_is_satisfiable
#print axioms qclaOutOfPlaceStd_column_is_satisfiable
#print axioms qclaOutOfPlaceStd_at_sixteen_peels_reads_the_vector
#print axioms lgM1_bounds
#print axioms qclaInPlace_defines
#print axioms qclaCtrlInPlace_defines
#print axioms qclaInPlace_elab_cost
#print axioms qclaInPlaceStd_elab_cost
#print axioms qclaPieceAdd_elab_cost
#print axioms qclaPieceAddC_elab_cost
#print axioms qclaCtrlInPlace_elab_cost
#print axioms qclaCtrlInPlaceStd_elab_cost
#print axioms ipToff_value
#print axioms ipCliffD_value
#print axioms ctrlToff_value
#print axioms ctrlCliffD_value
#print axioms qclaInPlace_R_count_parsed_holds
#print axioms qclaInPlaceStd_R_count_parsed_holds
#print axioms qclaPieceAdd_R_count_parsed_holds
#print axioms qclaPieceAddC_R_count_parsed_holds
#print axioms qclaCtrlInPlace_R_count_parsed_holds
#print axioms qclaCtrlInPlaceStd_R_count_parsed_holds
#print axioms qclaInPlaceStd_column_is_satisfiable
#print axioms qclaCtrlInPlaceStd_column_is_satisfiable
#print axioms qclaInPlaceStd_at_twentytwo_peels_reads_the_vector
-- §18 — the runway adders
#print axioms qclaRunwayAdd_defines
#print axioms qclaRunwayAddC_defines
#print axioms qclaRunwayAdd_elab_cost
#print axioms qclaRunwayAddC_elab_cost
#print axioms pieceCount_value_at
#print axioms toffRunwayQ_at_ctx
#print axioms cliffRunwayQ_at_ctx
#print axioms runway_spec_half
#print axioms qclaRunwayAdd_R_count_parsed_holds
#print axioms qclaRunwayAddC_R_count_parsed_holds
#print axioms qclaRunwayAdd_column_is_satisfiable
#print axioms qclaRunwayAddC_column_is_satisfiable
#print axioms qclaRunwayAdd_at_twenty_peels_refuses
#print axioms qclaRunwayAdd_at_twentyone_peels_reads_two_pieces
-- §19 — the multiplier and the coset preparation
#print axioms ctrlAddConst_defines
#print axioms mulAccConst_defines
#print axioms mulInPlaceConst_defines
#print axioms cosetPrepFromZero_defines
#print axioms ctrlAddConst_elab_cost
#print axioms addConstInto_elab_cost
#print axioms mulAccConst_elab_cost
#print axioms cxCascade_elab_cost
#print axioms accYSwapG_elab_cost
#print axioms mulInPlaceConst_elab_cost
#print axioms cosetPrepFromZero_elab_cost
#print axioms toffMulInPlace_value_at
#print axioms toffCosetPrep_value_at
#print axioms cliffAddLike_value_at
#print axioms cliffMulAccConst_value_at
#print axioms cliffMulInPlace_value_at
#print axioms cliffCosetPrep_value_at
#print axioms mulInPlaceConst_R_count_parsed
#print axioms cosetPrepFromZero_R_count_parsed
#print axioms mulInPlaceConst_R_count_parsed_holds
#print axioms cosetPrepFromZero_R_count_parsed_holds
#print axioms mulInPlaceConst_column_is_satisfiable
#print axioms cosetPrepFromZero_column_is_satisfiable
#print axioms the_moving_constant_moves
#print axioms mulInPlaceConst_at_seventeen_peels_reads_the_vector
#print axioms cosetPrepFromZero_at_twenty_peels_reads_the_vector
-- §20 — the whole-program row's MEASURED blocker
#print axioms cainxu2026_is_not_a_gadget
#print axioms cainxu2026_program_prices_at_forty_peels
#print axioms cainxu2026_program_at_thirty_peels_refuses
-- §21 — the whole-program column
#print axioms cainxu2026_resource_is_the_parse
#print axioms halfLo_value_at
#print axioms halfHi_value_at
#print axioms toffPP_value_at
#print axioms cliffPP_value_at
#print axioms cliffPPRelease_value_at
#print axioms measPPRelease_value_at
#print axioms qromLike_value_at
#print axioms toffPhaseup_value_at
#print axioms toffRunwayQ_value_at
#print axioms cliffRunwayQ_value_at
#print axioms toffLookupAdd_value_at
#print axioms toffLaChain_value_at
#print axioms cliffQROM_value_at
#print axioms czMasked_value_at
#print axioms czUnlookup_value_at
#print axioms cliffUnlookup_value_at
#print axioms cliffLookupAdd_value_at
#print axioms cliffLaChain_value_at
#print axioms measUnlookup_value_at
#print axioms measLookupAdd_value_at
#print axioms measLaChain_value_at
#print axioms regWidth_value_at
#print axioms ladderLen_value_at
#print axioms tIdealRead_value_at
#print axioms rotIdealRead_value_at
#print axioms cliffIdealRead_value_at
#print axioms cxTopCost_at_the_point
#print axioms cainxu2026_R_count_at
#print axioms cainxu2026_R_count_parsed
#print axioms cainxu2026_R_count_parsed_holds
#print axioms cliffQROM_sees_the_table
#print axioms cxTopCost_sees_the_table
#print axioms cainxu2026_point_violates_its_own_requires
#print axioms cainxu2026_point_subcounts

-- §21j — the admissibility question, the two divergences it exposed, and their discharge
-- (measured 2026-08-25 · discharged 2026-08-25 by the `.prog` fix)
#print axioms evalF_max_sub_one
#print axioms cainxu2026_prices_at_the_admissible_point
#print axioms cxTopCost_at_the_admissible_point
#print axioms cainxu2026_line_and_circuit_agree_at_the_admissible_point
#print axioms cainxu2026_the_deltas_the_fix_closed
#print axioms cainxu2026_prices_at_nA_one
#print axioms cainxu2026_prices_at_nA_three
#print axioms cainxu2026_ladder_columns_agree_on_the_nA_axis
#print axioms ladderLen_was_never_the_hazard
#print axioms cainxu2026_prices_at_wMul_one
#print axioms cainxu2026_prices_at_wMul_two
#print axioms cainxu2026_chain_column_agrees_on_the_wMul_axis
#print axioms cliffPPRelease_costs_five_per_release_trip
#print axioms cliffUnlookup_charges_three_per_CZ
#print axioms cainxu2026_the_two_gaps_added
#print axioms three_has_no_nontrivial_factor_pair
#print axioms nine_has_a_nontrivial_factor_pair

-- §21k — the anti-vacuity certificate at the ADMISSIBLE point (2026-08-25)
#print axioms ehDiscriminant_at_the_admissible_point
#print axioms cainxu2026_admissible_point_satisfies_its_requires
#print axioms cainxu2026_admissible_point_subcounts
#print axioms cainxu2026_column_is_satisfiable
#print axioms cainxu2026_admissible_cost_is_nonzero

-- §19a′–§19g — the `low`-wide family, and the re-closed coset preparation (2026-08-25)
#print axioms mulAccConstLow_defines
#print axioms mulFromLowConst_defines
#print axioms mulAccConstLow_elab_cost
#print axioms mulFromLowConst_elab_cost
#print axioms toffMulAccConstLow_lookup
#print axioms toffMulFromLow_lookup
#print axioms cliffMulAccConstLow_lookup
#print axioms cliffMulFromLow_lookup
#print axioms toffMulAccConstLow_value_at
#print axioms toffMulFromLow_value_at
#print axioms cliffMulAccConstLow_value_at
#print axioms cliffMulFromLow_value_at
#print axioms mulFromLowConst_resource_is_the_parse
#print axioms mulFromLowConst_R_count_parsed
#print axioms mulFromLowConst_R_count_parsed_holds
#print axioms mulFromLowConst_column_is_satisfiable
#print axioms mulFromLowConst_requires_holds_at_the_witness
#print axioms mulFromLowConst_circuit_costs_thirty_toffoli
#print axioms mulFromLowConst_unelaborated_call_refuses_to_price
#print axioms mulFromLowConst_refutes_a_wrong_clifford
#print axioms mulFromLowConst_refutes_eightyfour
#print axioms mulFromLowConst_refutes_the_full_width_clifford
#print axioms mulFromLow_cliffords_at_three
#print axioms mulFromLow_at_full_width_is_mulInPlace
#print axioms cosetPrep_toff_at_two_widths

end FormalRV.Audit.CainXu2026.ResourceProof
