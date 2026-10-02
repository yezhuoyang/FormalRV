/-
  FormalRV.Audit.SpecLinesThatBindNothing —
  ★★★★★★★★ **THE HOLE THIS FILE WAS OPENED FOR IS CLOSED.  THIS IS THE RECORD AND THE GUARD.**

  THE RULE.  Nothing may be proved that is not read from the `.prog`; and equally, nothing may be
  WRITTEN in the `.prog` that is not proved.  A line a reviewer checks against the paper, that binds
  nothing, is the same defect as a hidden Lean obligation — it just points the other way.

  ⚠⚠ WHAT WAS WRONG (2026-08-30).  `specCostOK` prices five `ResKey`s and ends `| _ => True`, and
  `specSat` — the whole obligation — could not conjoin the other two checkers, because it lived in
  `QParamMeaning` while BOTH of them (`specLayeringOK`, `resourceIsFullyMeant`) live in
  `QParamLayering`, which imports it.  FILE ORDER, not oversight.  The consequence, measured over
  the shipped artifacts, was 321 written lines that no obligation read:

        depth 78 · ops 122 · qubits 74 · toffdepth 25 · width 22

  ★ WHAT FIXED IT.  `specSat` moved DOWNSTREAM of every column checker
  (`QParamSpec/ProgramSatisfiesItsSpec.lean`) and now conjoins all three resource checkers.  The
  column is closed in BOTH directions:
    * a backed key must MATCH (`specCostOK`, `specLayeringOK`);
    * an UNBACKED key may not be written at all (`resourceIsFullyMeant`), so a `.prog` carrying
      `qubits:` cannot satisfy its spec — a build failure, not an audit finding.

  ★★ §1 KEEPS THE HISTORICAL FACT, ACCURATELY RENAMED.  `specCostOK` *alone* still ignores those
  keys, and saying so is true and useful — it is exactly why the other two checkers must be
  conjoined and must never be dropped.  §2 is the guard: the WHOLE obligation does read them.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.ProgramSatisfiesItsSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.SpecLinesThatBindNothing

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang

/-! ## §1 WHAT `specCostOK` ALONE DOES NOT SEE

⚠ These do NOT say the artifact's lines are decorative — §2 shows they are not.  They say that
`specCostOK` BY ITSELF is blind to these keys, which is precisely why `specSat` must conjoin the
other two checkers.  If anyone ever treats `specCostOK` as "the resource column", these are the
theorems that say why that is wrong. -/

/-- ★★ **THE GENERAL SHAPE.**  A key whose `specCostOK` arm is the catch-all contributes nothing
*to `specCostOK`*: prepending it to a parsed block's `resource` leaves that predicate unchanged. -/
theorem specCostOK_alone_is_blind_to (k : ResKey)
    (hk : ∀ (cost : Cost) (x : ℤ),
      (match k with
        | .toffoli  => (cost.toff  : ℤ) = x
        | .t        => (cost.t     : ℤ) = x
        | .clifford => (cost.cliff : ℤ) = x
        | .rot      => (cost.rot   : ℤ) = x
        | .meas     => (cost.meas  : ℤ) = x
        | _         => True))
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (cost : Cost) (v : SExpr) :
    specCostOK { b with resource := (k, v) :: b.resource } de fuel c cost
      ↔ specCostOK b de fuel c cost := by
  constructor
  · intro h key val hmem
    exact h key val (List.mem_cons_of_mem _ hmem)
  · intro h key val hmem
    rcases List.mem_cons.mp hmem with heq | hmem'
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ heq
      exact hk cost (toI (SExpr.evalF de fuel c val))
    · exact h key val hmem'

theorem specCostOK_alone_is_blind_to_depth (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (cost : Cost) (v : SExpr) :
    specCostOK { b with resource := (ResKey.depth, v) :: b.resource } de fuel c cost
      ↔ specCostOK b de fuel c cost :=
  specCostOK_alone_is_blind_to ResKey.depth (fun _ _ => trivial) b de fuel c cost v

theorem specCostOK_alone_is_blind_to_toffdepth (b : SpecBlock) (de : DefEnv) (fuel : Nat)
    (c : Ctx) (cost : Cost) (v : SExpr) :
    specCostOK { b with resource := (ResKey.toffdepth, v) :: b.resource } de fuel c cost
      ↔ specCostOK b de fuel c cost :=
  specCostOK_alone_is_blind_to ResKey.toffdepth (fun _ _ => trivial) b de fuel c cost v

theorem specCostOK_alone_is_blind_to_qubits (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (cost : Cost) (v : SExpr) :
    specCostOK { b with resource := (ResKey.qubits, v) :: b.resource } de fuel c cost
      ↔ specCostOK b de fuel c cost :=
  specCostOK_alone_is_blind_to ResKey.qubits (fun _ _ => trivial) b de fuel c cost v

/-! ## §2 ★★★★★★★★ THE GUARD — THE WHOLE OBLIGATION DOES READ THEM

⚠⚠ IF EITHER THEOREM BELOW STOPS COMPILING, A RESOURCE CHECKER HAS BEEN DROPPED FROM `specSat` AND
THE 321 LINES ARE DECORATIVE AGAIN.  That is why they are kept: the build reports the regression,
so nobody has to re-run an audit. -/

/-- ★★★★★★★★ **A WRITTEN `depth:` LINE CONSTRAINS THE PROGRAM.**  From `specSat` alone — no extra
hypothesis — the elaborated circuit's scheduled depth must EQUAL the value the artifact writes.

★ This replaces the `depth_line_binds_nothing` tripwire, which was TRUE until today.  It could not
even be stated while `specSat` lived upstream of `specLayeringOK`. -/
theorem depth_line_constrains_the_program
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (genv : GadgetEnv) (aenv : ArrEnv)
    (prog : Circ) (efuel : Nat) (v : SExpr) (dim : Nat) (env : VarEnv)
    (hpre : SpecBlock.pre { b with resource := (ResKey.depth, v) :: b.resource } de fuel
      (blockCtx { b with resource := (ResKey.depth, v) :: b.resource } de fuel dim env))
    (h : specSat { b with resource := (ResKey.depth, v) :: b.resource }
      de fuel genv aenv prog efuel) :
    ((FormalRV.QParam.ExH.circDepth env aenv
        (FormalRV.QParam.elabAt genv aenv efuel env prog) : Nat) : ℤ)
      = toI (SExpr.evalF de fuel
          (blockCtx { b with resource := (ResKey.depth, v) :: b.resource } de fuel dim env) v) := by
  obtain ⟨_, _, _, _, hlay, _, _⟩ := h dim env hpre
  exact hlay ResKey.depth v (List.mem_cons_self ..)

/-- ★★★★★★★★ **AND A KEY NOTHING CHECKS CANNOT BE WRITTEN AT ALL.**  `qubits`/`ops`/`width` make
the block unsatisfiable outright, so the 218 unbacked lines are a build failure now. -/
theorem unbacked_key_cannot_be_written
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (genv : GadgetEnv) (aenv : ArrEnv)
    (prog : Circ) (efuel : Nat) (v : SExpr) (dim : Nat) (env : VarEnv)
    (hpre : SpecBlock.pre { b with resource := (ResKey.qubits, v) :: b.resource } de fuel
      (blockCtx { b with resource := (ResKey.qubits, v) :: b.resource } de fuel dim env)) :
    ¬ specSat { b with resource := (ResKey.qubits, v) :: b.resource }
        de fuel genv aenv prog efuel :=
  unbacked_resource_key_makes_the_spec_unsatisfiable b de fuel genv aenv prog efuel
    ResKey.qubits v rfl dim env hpre


/-! ## §3 ⚠⚠ `ops` HAS A DETERMINATE MEANING, MEASURED — AND CLOSING IT COSTS 64 SITES

★ THE SEMANTICS IS NOT A CHOICE, IT IS A MEASUREMENT.  Over every `resource` block in the corpus
whose six values are integer literals (38 of 250):

      ops = toffoli + clifford + rot + meas      38 / 38
      ops = toffoli + t + clifford + rot + meas  16 / 38
      ops = t + clifford + rot + meas            16 / 38

So a Toffoli counts ONCE and its seven `t`s are not added again, and the test DISCRIMINATES (the
three hypotheses disagree on 22 blocks).  `ops` is therefore REDUNDANT given the other four — which
is exactly why backing it is worth doing: it is a consistency check on the artifact's own numbers,
and it needs no new circuit analysis, only `Cost`.

⚠ THE ARM THAT CLOSES IT (tried, measured, then REVERTED — see below):

      | .ops => ((cost.toff + cost.cliff + cost.rot + cost.meas : Nat) : ℤ)
                  = toI (SExpr.evalF de fuel c v)

  plus `.ops` moved to `true` in `resKeyHasMeaning`.

⚠⚠ WHY IT IS NOT IN YET: **64 proof sites** carry the bullet `· trivial  -- `ops` is NOT a
`specCostOK` key`, across ~15 files.  In the literal lanes (`Primer/Resource`, `Gidney2025/
Resource/Leaves`) each becomes a one-line `exact`.  In the `Arithmetic/Corpus/*` lanes the cost
values are SYMBOLIC, so each needs its own arithmetic identity on the parsed expression — a focused
pass, not a sweep.  `SpecCost.unrollAscSum` also needs one extra branch, because the `ops` arm is a
SUM OF FOUR FIELDS and the composed cost gives `∑toff + ∑cliff + ∑rot + ∑meas` where the cell gives
`∑(toff+cliff+rot+meas)`; three `← Finset.sum_add_distrib` close it (verified).

★ `width` AND `qubits` ARE A DIFFERENT PROBLEM AND MUST NOT BE GUESSED.  Of the 17 blocks writing
both as literals they AGREE in only 7 — so they are two distinct quantities, and no measurement here

determines either.  Backing them needs a semantics decision first, then a wire-footprint function. -/

end FormalRV.Audit.SpecLinesThatBindNothing
