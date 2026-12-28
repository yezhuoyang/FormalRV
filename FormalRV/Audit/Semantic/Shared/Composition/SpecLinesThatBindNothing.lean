import FormalRV.QParamSpec.ProgramSatisfiesItsSpec

/-!
# Every written resource line is read by `specSat`

The rule: nothing may be proved that is not read from the `.prog`, and nothing may be written in the
`.prog` that is not proved. This module records which resource keys `specCostOK` alone ignores and
proves that the whole obligation `specSat` reads them. `specCostOK_alone_is_blind_to` and its
instances `specCostOK_alone_is_blind_to_depth`, `specCostOK_alone_is_blind_to_toffdepth` and
`specCostOK_alone_is_blind_to_qubits` show that `specCostOK` by itself ignores a key whose arm is
the catch-all. The guard is `depth_line_constrains_the_program` (from `specSat` alone, the
elaborated circuit's scheduled depth equals the written `depth:` value) and
`unbacked_key_cannot_be_written` (a `qubits`/`ops`/`width` line makes the block unsatisfiable). If
either stops compiling, a resource checker has been dropped from `specSat`.

## How the column is closed

`specSat` (`QParamSpec/ProgramSatisfiesItsSpec.lean`) lies downstream of every column checker and
conjoins all three resource checkers: a backed key must match (`specCostOK`, `specLayeringOK`), and
an unbacked key may not be written at all (`resourceIsFullyMeant`).

## Open keys (§3)

`ops` has a determinate meaning measured over the literal `resource` blocks: a Toffoli counts once
and its `t`s are not added again, so `ops` is redundant given the other four keys and backing it is
a consistency check that needs only `Cost`. `ops` is not a `specCostOK` key.
`width` and `qubits` disagree on most blocks that write both, so they are distinct quantities;
backing them needs a semantics decision first, then a wire-footprint function.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.SpecLinesThatBindNothing

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang

/-! ## §1 What `specCostOK` alone does not see

`specCostOK` by itself ignores these keys, so it is not the whole resource column. `specSat`
conjoins the other two checkers, and §2 shows that it reads the keys. -/

/-- **The general shape.**  A key whose `specCostOK` arm is the catch-all contributes nothing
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

/-! ## §2 The guard — the whole obligation does read them

If either theorem below stops compiling, a resource checker has been dropped from `specSat`. -/

/-- **A written `depth:` line constrains the program.**  From `specSat` alone — no extra
hypothesis — the elaborated circuit's scheduled depth must equal the value the artifact writes.

 -/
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

/-- **And a key nothing checks cannot be written at all.**  The theorem is for `qubits`. Such a line
makes the block's `specSat` false. -/
theorem unbacked_key_cannot_be_written
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (genv : GadgetEnv) (aenv : ArrEnv)
    (prog : Circ) (efuel : Nat) (v : SExpr) (dim : Nat) (env : VarEnv)
    (hpre : SpecBlock.pre { b with resource := (ResKey.qubits, v) :: b.resource } de fuel
      (blockCtx { b with resource := (ResKey.qubits, v) :: b.resource } de fuel dim env)) :
    ¬ specSat { b with resource := (ResKey.qubits, v) :: b.resource }
        de fuel genv aenv prog efuel :=
  unbacked_resource_key_makes_the_spec_unsatisfiable b de fuel genv aenv prog efuel
    ResKey.qubits v rfl dim env hpre

/-! ## §3 `ops` has a determinate meaning; `width` and `qubits` do not

Over every `resource` block in the corpus whose six values are integer literals (38 of 250):

      ops = toffoli + clifford + rot + meas      38 / 38
      ops = toffoli + t + clifford + rot + meas  16 / 38
      ops = t + clifford + rot + meas            16 / 38

So a Toffoli counts once and its seven `t`s are not added again; the three hypotheses disagree on 22
blocks, so the test discriminates. `ops` is redundant given the other four keys, and backing it is a
consistency check on the artifact's own numbers that needs only `Cost`. The arm that backs it is

      | .ops => ((cost.toff + cost.cliff + cost.rot + cost.meas : Nat) : ℤ)
                  = toI (SExpr.evalF de fuel c v)

with `.ops` set to `true` in `resKeyHasMeaning`. The arm is not part of `specCostOK`, and existing
proofs treat `ops` as a key that it ignores.

`width` and `qubits` agree in only 7 of the 17 blocks that write both as literals, so they are
distinct quantities and no measurement here determines either. Backing them needs a semantics
decision first, then a wire-footprint function. -/

end FormalRV.Audit.SpecLinesThatBindNothing
