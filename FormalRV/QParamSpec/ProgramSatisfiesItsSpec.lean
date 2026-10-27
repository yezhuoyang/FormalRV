/-
  FormalRV.QParamSpec.ProgramSatisfiesItsSpec —
  ★★★★★★★★ **PROGRAM ⊨ SPEC — THE WHOLE OBLIGATION, DOWNSTREAM OF EVERY COLUMN CHECKER.**

  ⚠⚠⚠ WHY THIS FILE EXISTS AND `QParamMeaning` NO LONGER DEFINES `specSat`.

  A meaning file cannot conjoin a checker it cannot see.  `specSat` used to live in
  `QParamMeaning`, and the two checkers for the `resource` column's remaining keys —
  `specLayeringOK` (prices `depth`/`toffdepth`) and `resourceIsFullyMeant` (FORBIDS writing a key
  nothing checks) — live in `QParamLayering`, which IMPORTS `QParamMeaning`.  So `specSat`
  structurally could not mention them, and 321 written `.prog` lines bound nothing:

        depth 78 · ops 122 · qubits 74 · toffdepth 25 · width 22

  That was not an oversight anyone could have fixed in place; it was the file order.

  ★ THE RULE THIS FILE ENCODES: **the whole obligation sits downstream of EVERY column checker**,
  so that adding a column can never be silently optional.  A new column's checker goes anywhere;
  this file imports it and conjoins it, and nothing else may claim "the spec is proved".

  ★★ AND THE `resource` COLUMN IS NOW CLOSED IN BOTH DIRECTIONS:
    * `specCostOK`          — the five `Cost` keys must MATCH the written value;
    * `specLayeringOK`      — `depth`/`toffdepth` must match the shipped schedulers;
    * `resourceIsFullyMeant`— and a key with NO checker (`width`/`ops`/`qubits`) may not be
                              written at all.  So a `.prog` line that binds nothing is no longer
                              possible: either a checker reads it, or the block cannot be satisfied.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.QParam.QParamLayering
import FormalRV.QParamSpec.Hoare.SourceRows

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.QParamSpec.Meaning

open FormalRV.Framework
open FormalRV.QParamSpec.Hoare (sourceStateColumn sourceClassicalColumn)
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

/-- ★★★★★★★★ **PROGRAM ⊨ SPEC**, over the parsed block and the canonical rail.

Read: at every `dim` and every elaboration environment the parsed `requires` admits, the program
LOWERS; its channel takes `assumes` to `ensures`; its priced cost matches the `resource` column's
five `Cost` keys AND its two scheduler keys; every key it writes is one something CHECKS; and its
measurement statistics match `outcomes`.

⚠ THE `outcomes` CONJUNCT (2026-08-29) exists because `SemanticEnforcement.
cskip_satisfies_the_gidney2025_row` proves the EMPTY CIRCUIT satisfies Gidney 2025's top-level
`specTriple` — that block's `ensures` is ancilla cleanliness and its ALGORITHMIC claim lives in
`outcomes`.

⚠ THE `specLayeringOK` AND `resourceIsFullyMeant` CONJUNCTS (2026-08-30) exist because without them
a reviewer reads `depth:`/`qubits:` lines in the artifact that no obligation touches.

⚠ `blockCtx` derives the context from the block AND the elaboration environment: its `vars` from
`env`, its record base from the unit's declared `q:` width.  Both halves were absent and both were
defects — see `blockCtx`'s docstring. -/
-- A source `given` clause selects both postcondition columns; outcomes stay unconditional.
noncomputable def specSat (b : SpecBlock) (de : DefEnv) (fuel : Nat)
    (genv : GadgetEnv) (aenv : ArrEnv) (prog : Circ) (efuel : Nat) : Prop :=
  ∀ (dim : Nat) (env : VarEnv),
    b.pre de fuel (blockCtx b de fuel dim env) →
      ∃ C : BaseCom dim,
        (elabAt genv aenv efuel env prog).toBaseCom aenv dim env 0 = some C
        ∧ sourceStateColumn b de fuel (blockCtx b de fuel dim env) dim C
        ∧ (∀ cost, Circ.cost? env aenv (elabAt genv aenv efuel env prog) = some cost →
            specCostOK b de fuel (blockCtx b de fuel dim env) cost)
        ∧ specLayeringOK b de fuel (blockCtx b de fuel dim env) env aenv
            (elabAt genv aenv efuel env prog)
        ∧ resourceIsFullyMeant b
        ∧ specOutcomesOf b de fuel (blockCtx b de fuel dim env) dim C
        -- ★★★ 2026-08-31 — THE CLASSICAL COLUMN.  `ensures` may now say what the RECORD holds,
        -- as an EQUATION (`c[lo,hi) = e`), not as a ket.  ⚠ A block naming no record has
        -- `creg = []`, so this conjunct is vacuous for it and nothing already proved is disturbed.
        ∧ sourceClassicalColumn b de fuel (blockCtx b de fuel dim env) dim C

/-! ## §2 ★★★★★★ THE `resource` COLUMN IS CLOSED IN BOTH DIRECTIONS

These are the theorems the five `<key>_line_binds_nothing` tripwires were waiting to be killed by.
Each says the artifact can no longer carry a line that costs nothing. -/

/-- ★★★★★★ **A KEY NOTHING CHECKS CANNOT BE WRITTEN.**  A block whose `resource` mentions
`qubits`/`ops`/`width` fails `resourceIsFullyMeant`, hence fails `specSat` outright — at every
`dim`, `env` and program.  So the 218 unbacked lines are now a BUILD failure, not an audit finding.

★ Stated on a PARSED block with a line added, never on a hand-built one. -/
theorem unbacked_resource_key_makes_the_spec_unsatisfiable
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (genv : GadgetEnv) (aenv : ArrEnv)
    (prog : Circ) (efuel : Nat) (k : ResKey) (v : SExpr)
    (hk : resKeyHasMeaning k = false)
    (dim : Nat) (env : VarEnv)
    (hpre : SpecBlock.pre { b with resource := (k, v) :: b.resource } de fuel
      (blockCtx { b with resource := (k, v) :: b.resource } de fuel dim env)) :
    ¬ specSat { b with resource := (k, v) :: b.resource } de fuel genv aenv prog efuel := by
  intro h
  obtain ⟨_, _, _, _, _, hfull, _⟩ := h dim env hpre
  have := hfull k v (List.mem_cons_self ..)
  rw [hk] at this
  exact Bool.noConfusion this

/-- ★★ …and `qubits` is one such key, so the statement above is not about an empty set. -/
theorem qubits_is_an_unbacked_key : resKeyHasMeaning ResKey.qubits = false := rfl

/-- ★★ `ops` too. -/
theorem ops_is_an_unbacked_key : resKeyHasMeaning ResKey.ops = false := rfl

/-- ★★ and `width`. -/
theorem width_is_an_unbacked_key : resKeyHasMeaning ResKey.width = false := rfl

/-- ★★ ⚠ THE CONTRAST — `depth` IS backed, so it is not rejected; it is CHECKED, by
`specLayeringOK`.  Without this the three above would read as "the gate rejects everything". -/
theorem depth_is_a_backed_key : resKeyHasMeaning ResKey.depth = true := rfl

end FormalRV.QParamSpec.QParamSpec.Meaning
