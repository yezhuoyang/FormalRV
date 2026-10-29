import FormalRV.Examples.Lookup.GadgetSpec.SpecFields

/-!
# Lookup spec: the compiled controls and the obligations

This part holds the compiled controls on the statements: `lookupW_is_inhabited` and
`lookupW_refusals_are_attributable`, `lookupCost_sees_the_table`, `lookup_N_refuted`, the vacuity of
`loopsLive` (`lookup_loopsLive_is_vacuous`), the degeneracies and truncation traps
(`d_zero_is_a_real_degeneracy`, `short_table_is_indistinguishable`, `stride_zero_collides`), and the
fuel threshold. It then lists `LookupObligations`, assembles `lookupSpec`, gives the ∀-`d` reading
`lookup_R_count_at_every_d`, and names the obligations `lookup_W` through `lookup_N`, with
`lookup_N_iff_moves`.
-/

open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Lookup.Spec

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.QParam (elabAt)
open FormalRV.Shor.Program.Layering (toffoliDepth maxLayerWidth opSupports)
open FormalRV.Shor.ProgramAdapters.CircBornRail (outcomeProb)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.QParamSpec (GadgetSpec comOps loopsRun)
open Matrix

/-! ## §8. The compiled controls — the only proofs in this file.

Every one is a fact the statements above depend on, compiled so that the resource closed form, the
fuel law, the three truncation traps, the two degeneracies and the two residuals cannot drift into
prose.

The two censuses below are `Nat`-valued SYNTACTIC walks used ONLY by the `#guard`s and by
`lookup_release_measures_the_address`.  They appear in no obligation, define no semantics and no
cost model, and evaluate index expressions with EMPTY environments — sound because they are only
ever applied to a GROUND elaborate (`lookup_fuel_threshold`). -/

/-- Which wires does a ground program MEASURE (computational basis)? -/
def measuredWires : Circ → List Nat
  | .measure q _ => [q.eval [] []]
  | .seq a b     => measuredWires a ++ measuredWires b
  | .ite _ a b   => measuredWires a ++ measuredWires b
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => measuredWires b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => measuredWires b
  | _            => []

/-- The control PAIR of every `CCX` whose target is wire `w`, in a ground program. -/
def ccxControlsOn (w : Nat) : Circ → List (Nat × Nat)
  | .CCX a b c   => if c.eval [] [] == w then [(a.eval [] [], b.eval [] [])] else []
  | .seq a b     => ccxControlsOn w a ++ ccxControlsOn w b
  | .ite _ a b   => ccxControlsOn w a ++ ccxControlsOn w b
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => ccxControlsOn w b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => ccxControlsOn w b
  | _            => []

/-- **PROVED — `pureVec` IS THE SHIPPED `pureOf`, NOT A SECOND RAIL.**  By `rfl`. -/
theorem pureVec_is_pureOf (dim : Nat) (f : Nat → Bool) :
    pureVec dim (f_to_vec dim f) = pureOf dim f := rfl

/-- **PROVED — THE UNELABORATED PROGRAM IS NOT `comReady`** (disjunct 1 of `lookupNfalse`). -/
theorem lookupProg_is_not_comReady : lookupProg.comReady = false := by rfl

/-- **PROVED — `W` IS SATISFIABLE, AND AT THE POINT `N` USES.**  `LoweringCert`'s lesson: a
precondition nothing can meet blocks every defect by blocking everything.  This is exactly
`lookupNmoves`'s configuration. -/
theorem lookupW_is_inhabited :
    LookupW demoTbl 5 1 1 0 1 2 1 3 ∧ lookupW 1 demoTbl 5 demoEnv :=
  have h : LookupW demoTbl 5 1 1 0 1 2 1 3 :=
    LookupW.mk (by omega) (by omega) (by norm_num [demoTbl])
      (by intro k hk; interval_cases k <;> norm_num [demoTbl])
      (by omega) (by omega) (by omega) (by omega) (by norm_num)
  ⟨h, ⟨1, 0, 1, 2, 1, 3, rfl, h⟩⟩

/-- **PROVED — AND THE THREE REFUSALS ARE ATTRIBUTABLE.**  Each configuration differs from an
admissible one in exactly ONE clause, so `lookupNfalse`'s disjuncts 2–4 are caused by the clause
named and not by a pile-up.  (`negative-control-must-be-attributable`.) -/
theorem lookupW_refusals_are_attributable :
    ¬ LookupW [1, 2, 3] 10 2 2 0 2 4 1 6
      ∧ ¬ LookupW [1, 2, 3, 0] 10 2 2 0 2 4 0 6
      ∧ ¬ LookupW [5, 2, 3, 0] 10 2 2 0 2 4 1 6
      ∧ LookupW [1, 2, 3, 0] 10 2 2 0 2 4 1 6 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, ?_⟩
  · have := h.hlen; norm_num at this
  · have := h.hstride; omega
  · have := h.hword 0 (by norm_num); norm_num at this
  · exact LookupW.mk (by omega) (by omega) (by norm_num)
            (by intro k hk; interval_cases k <;> norm_num)
            (by omega) (by omega) (by omega) (by omega) (by norm_num)

/-- **PROVED — THE COUNT SEES THE TABLE** (disjunct 5 of `lookupNfalse`).  Two one-bit tables at
`d = 1, W = 1` differ by two Cliffords, so no table-blind cost expression can satisfy
`lookupRcount`. -/
theorem lookupCost_sees_the_table :
    (lookupCost 1 1 [1, 1]).cliff = 10 ∧ (lookupCost 1 1 [0, 0]).cliff = 8 := by
  constructor <;> rfl

/-- **PROVED — `N_refuted`.  All five named configurations are false, so this is not an
obligation.**

`lookupSpec` supplies `N_refuted` itself from this theorem, so `LookupObligations` has seven
fields (§9: `lowers`, `loopsLive`, `S_holds`, `A_holds`, `R_holds`, `R_depth_holds`,
`N_moves_holds`).  A record that claims to owe more than it does makes `lookupSpec` look further
from applicable than it is.

The five disjuncts are discharged one theorem each, and this assembles them.

* (1) `lookupProg_is_not_comReady` — the unelaborated program is not `comReady`.
* (2)(3)(4) `lookupW_refusals_are_attributable` — the arity, stride and word traps, each refused by
  the one clause it violates.
* (5) `lookupCost_sees_the_table` — `cliff` `10` vs `8`, so the two `Cost` records differ and no
  table-blind cost expression can satisfy `lookupRcount`.

Note (5) is discharged through `congrArg Cost.cliff`: the disjunct is an equation between `Cost`
RECORDS and the control gives one FIELD, so the step that refutes it is projection — not `decide` on
a structure, which is what a `Cost`-level equality invites. -/
theorem lookup_N_refuted : ¬ lookupNfalse := by
  rintro (h | h | h | h | h)
  · rw [lookupProg_is_not_comReady] at h; exact Bool.noConfusion h
  · exact lookupW_refusals_are_attributable.1 h
  · exact lookupW_refusals_are_attributable.2.1 h
  · exact lookupW_refusals_are_attributable.2.2.1 h
  · have hc := congrArg Cost.cliff h
    rw [lookupCost_sees_the_table.1, lookupCost_sees_the_table.2] at hc
    omega

/-- **PROVED — THE RELEASE MEASURES THE ADDRESS.**  On OUR elaborate, at `d = 1`:

* the program measures exactly one wire, `1` — which is `ancBase`;
* the only `CCX` writing wire `1` has controls `(3, 0)` — which are `ctrl` and `addrBase`;
* and `X(ctrl)` holds wire `3` at `|1⟩`.

⇒ the measured wire carries `ctrl ∧ addr₀ = addr₀`.  This is the address-collapse defect of a Z-basis release, as a
fact about the exercise's own circuit rather than about a gadget in another file.  The channel-level
half is `GE2021QROMReleaseDefect.release_hypothesis_fails` and
`…any_two_selected_branches_with_different_addr_decohere`. -/
theorem lookup_release_measures_the_address :
    measuredWires (lookupElab demoTbl 1 1 0 1 2 1 3) = [1]
      ∧ ccxControlsOn 1 (lookupElab demoTbl 1 1 0 1 2 1 3) = [(3, 0)] := by
  constructor <;> rfl

/-- **PROVED — RESIDUAL (b): `GadgetSpec.loopsLive` IS VACUOUS, ON THE ELABORATE *AND* ON THE
SOURCE.**  A third instance of `SPECS.md` (D3).

**THE TWO CONJUNCTS HAVE DIFFERENT CAUSES, AND ONLY ONE OF THEM IS ABOUT `lookup`.**
* Conjuncts 1–2 (SOURCE, at `d = 0` and at `W = 0`): `lookup`'s only loop is inside a gadget BODY,
  and `loopsRun`'s catch-all returns `true` on `.call` — so the source-level repair DJ and Shor use
  cannot see either degenerate point HERE.  This one is lookup-specific.
* Conjunct 3 (ELABORATE): **this is not about `lookup` at all.**  `Circ.instantiate` unrolls
  every loop into a `seq` chain, so a fully-fuelled elaborate has no loop node and
  `loopsRun … (elabAt …)` is `true` for EVERY program — `GadgetSpec.loopsLive` as written can never
  fail for any lane.  Stating it as a lookup finding would be a category error.

The guard that bites here is `W` (`hd`, `hW`). -/
theorem lookup_loopsLive_is_vacuous :
    loopsRun (lookupAenv demoTbl) (lookupEnv 0 0 0 0 0 1 0) lookupProg = true
      ∧ loopsRun (lookupAenv demoTbl) (lookupEnv 2 0 0 2 4 1 6) lookupProg = true
      ∧ loopsRun (lookupAenv demoTbl) (lookupEnv 2 0 0 2 4 1 6)
          (lookupElab demoTbl 2 0 0 2 4 1 6) = true := by
  refine ⟨by rfl, by rfl, by rfl⟩

/-- **PROVED — `d = 0` IS A REAL DEGENERACY, NOT AN ASSUMED ONE.**  The elaborate has ZERO
Toffoli and ZERO measurements: no unary tree, no ancilla, no release.  There is ONE address, so `S`
is a claim about a single branch and its coherence content is empty.  This is why `LookupW.hd` is
a clause and not a convenience — the standing rule that a zero-trip witness must be SHOWN to
degenerate. -/
theorem d_zero_is_a_real_degeneracy :
    (Circ.cost? (lookupEnv 0 2 0 0 0 1 2) (lookupAenv demoTbl)
        (lookupElab demoTbl 0 2 0 0 0 1 2)).map (fun c => (c.toff, c.meas)) = some (0, 0) := by
  rfl

/-- **PROVED — `W = 0` IS A REAL DEGENERACY TOO.**  At `W = 0` the elaborate is the SAME TERM for
two tables with nothing in common, and the cost agrees: the read writes nothing, so every `S` would
hold of a circuit that never touched the data.  At `W = 1` the same two tables already cost
DIFFERENTLY (`24` vs `22` Cliffords), so the degeneracy is exactly at `W = 0` and not a general
insensitivity.  Hence `LookupW.hW`. -/
theorem W_zero_is_table_blind :
    lookupElab [1, 2, 3, 0] 2 0 0 2 4 1 6 = lookupElab [0, 0, 0, 0] 2 0 0 2 4 1 6
      ∧ (lookupCost 2 0 [1, 2, 3, 0]).cliff = (lookupCost 2 0 [0, 0, 0, 0]).cliff
      ∧ (lookupCost 2 1 [1, 2, 3, 0]).cliff = 24
      ∧ (lookupCost 2 1 [0, 0, 0, 0]).cliff = 22 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **PROVED — SHARPENING 1: THE LANGUAGE CANNOT SEE A SHORT TABLE.**  `[1,2,3]` and
`[1,2,3,0]` elaborate to the SAME TERM at `d = 2`, because `List.getD` pads with `0`.  So
`LookupW.hlen` is refusing something that is genuinely invisible downstream — the arity-truncation
class, on this program. -/
theorem short_table_is_indistinguishable :
    lookupElab [1, 2, 3] 2 2 0 2 4 1 6 = lookupElab [1, 2, 3, 0] 2 2 0 2 4 1 6 := by rfl

/-- **PROVED — SHARPENING 2: THE SECOND TRUNCATION TRAP.**  `T[0] = 5` and `T[0] = 1` elaborate
to the SAME TERM at `W = 2`: bit 2 of `5` is silently dropped.  Hence `LookupW.hword`. -/
theorem overwide_word_is_indistinguishable :
    lookupElab [5, 2, 3, 0] 2 2 0 2 4 1 6 = lookupElab [1, 2, 3, 0] 2 2 0 2 4 1 6 := by rfl

/-- **PROVED — SHARPENING 3: `posStride = 0` COLLAPSES THE TARGET BAND.**  At stride `0` the wire
`posBase + 1` is never touched, so both word bits land on `posBase` and cancel.  Hence
`LookupW.hstride`. -/
theorem stride_zero_collides :
    ((Circ.wires (lookupEnv 2 2 0 2 4 0 6) (lookupAenv [3, 3, 3, 3])
        (lookupElab [3, 3, 3, 3] 2 2 0 2 4 0 6)).contains 5 = false)
      ∧ ((Circ.wires (lookupEnv 2 2 0 2 4 1 6) (lookupAenv [3, 3, 3, 3])
          (lookupElab [3, 3, 3, 3] 2 2 0 2 4 1 6)).contains 5 = true) := by
  refine ⟨by rfl, by rfl⟩

/-- **PROVED — THE FUEL IS NOT ARBITRARY, AND IT IS LINEAR IN `d`.**

The threshold `Circ.toBaseCom` actually needs is `comReady` (no `.call`, no `.inv`, no `.prim` —
`Circ.comReady` in `FormalRV/Shor/Program/GateLangLower.lean`); the elaborate at `6d + 10` is additionally `isGround`, and that stronger
margin is what `lookupFuel` takes.  Below: at `6d + 3` the program is NOT `comReady` — an
under-fuelled elaboration would make `lookup_W` FAIL, not weaken it.

What this theorem does not say.  It brackets the `comReady` threshold between `6d + 3`
(insufficient) and `6d + 10` (sufficient) at two widths, and nothing more; the exact threshold is
not pinned here or in §10b.  The `isGround` half is a theorem, ∀-parametric:
`Examples/Lookup/Structure.lean`'s `segCall_OKb` / `lookupElab_isGround` prove it by induction on
the recursion at abstract `d`, `W`, layout and table.  This theorem is the kernel-checked negative
control (`comReady` fails at `6d + 3`), which `lookupElab_isGround` does not give. -/
theorem lookup_fuel_threshold :
    (Circ.instantiate lookupGenv (lookupAenv demoTbl) 3
        (lookupEnv 0 2 0 0 0 1 2) lookupProg).comReady = false
      ∧ (lookupElab demoTbl 0 2 0 0 0 1 2).comReady = true
      ∧ (Circ.instantiate lookupGenv (lookupAenv demoTbl) 9
          (lookupEnv 1 1 0 1 2 1 3) lookupProg).comReady = false
      ∧ (lookupElab demoTbl 1 1 0 1 2 1 3).comReady = true := by
  refine ⟨by rfl, by rfl, by rfl, by rfl⟩

/-- **PROVED — RESIDUAL (a): `rknown` MUST CARRY `d`, AND `W` MUST NOT BE IN IT.**

* With `rknown = []` the partial evaluation still contains a `.call` (the recursion cannot unfold)
  and `Circ.costSym` is therefore `none` — `R_holds` would be unsatisfiable.
* With `rknown = [("d", d)]` it is call-free and the symbolic cost EXISTS.
* And the resulting `CostExpr` is NOT `d`-independent: evaluated at an environment binding a
  different `d` it gives a different number.  That is why `lookupRcount` fixes the environment's
  `"d"` instead of quantifying over it. -/
theorem rknown_must_carry_d :
    (Circ.costSym (Circ.pevalAt lookupGenv (lookupAenv demoTbl) [] (lookupRfuel 1) lookupProg)).isNone
        = true
      ∧ (Circ.costSym (Circ.pevalAt lookupGenv (lookupAenv demoTbl) (lookupRknown 1)
          (lookupRfuel 1) lookupProg)).isSome = true := by
  refine ⟨by rfl, by rfl⟩

/-! ## §9. The obligations and the assembler

The assembler compiles with no `sorry`: the obligations are hypotheses, not axioms, and their types
are the record's field types at Lookup's field values.  A missing or mis-quantified line would be a
type error here.

It is not applied: `S_holds` is the record-sliced load ∀ `dim`, ∀ layout, ∀ `W`, and not one point
is proved.  `lookupS` itself is unsatisfiable by any recording release, and `lookupS_recorded`
(§4-bis) is the line a proof should aim at. -/

/-- **THE OBLIGATION BUNDLE** — the honest ledger of what is NOT proved.  One field per PROOF field
of `GadgetSpec`, and nothing else.  There is deliberately NO `loopsLiveSource` field: DJ and Shor
add one because their source-level guard bites, and §8 proves that here it does not. -/
structure LookupObligations (d : Nat) (tbl : List Nat) : Prop where
  /-- `GadgetSpec.lowers` — the program LOWERS at every `W`-admitted point, and does ≥ 1 operation. -/
  lowers : ∀ (dim : Nat) (env : VarEnv), lookupW d tbl dim env →
    ∃ C : BaseCom dim,
      (elabAt lookupGenv (lookupAenv tbl) (lookupFuel d env) env lookupProg).toBaseCom
        (lookupAenv tbl) dim env 0 = some C ∧ 0 < comOps C
  /-- `GadgetSpec.loopsLive`.  VACUOUS — `lookup_loopsLive_is_vacuous`. -/
  loopsLive : ∀ (dim : Nat) (env : VarEnv), lookupW d tbl dim env →
    loopsRun (lookupAenv tbl) env
      (elabAt lookupGenv (lookupAenv tbl) (lookupFuel d env) env lookupProg) = true
  /-- `GadgetSpec.S_holds` — §4-bis's RECORD-SLICED coherent load.  OPEN, and NOT PROVED AT ANY
      POINT.

      The field is `lookupS_recorded`, not `lookupS`.  `lookupS_fails_at_the_shipped_lowering` and
      `lookupS_holds_is_refuted_at_demoTbl` (`Examples/Lookup/Structure.lean`) prove `lookupS`
      uninhabited at `(d, tbl) = (1, demoTbl)`, and the reason is structural — Gidney's X-basis
      measured AND-uncompute performs `2^d − 1` measurements, `Circ` keeps record slots and qubit
      wires in one index space, so the output is rank `≥ 2` on the record band while `lookupS`
      demands a rank-one density whose record wires read `f`.  `lookupS_recorded` is the reading a
      recording release can meet, at the band the release writes.  It is not a weakening: the
      data content — same `α`, same phases, same cross-address coherences, one rank-one `outVec`
      per record pattern — is the same, and §4-bis says why a decoherent loader still fails it. -/
  S_holds : ∀ (dim : Nat) (env : VarEnv), lookupW d tbl dim env → ∀ C : BaseCom dim,
    (elabAt lookupGenv (lookupAenv tbl) (lookupFuel d env) env lookupProg).toBaseCom
      (lookupAenv tbl) dim env 0 = some C → lookupS_recorded d tbl dim env C
  /-- `GadgetSpec.A_holds` — §5, all three clauses including the not-clean one. -/
  A_holds : ∀ (dim : Nat) (env : VarEnv), lookupW d tbl dim env → lookupA d tbl dim env
  /-- `GadgetSpec.R_holds` — the symbolic cost exists and is §6's closed form.  Unlike Grover and
      Shor, this one is SATISFIABLE: `rknown_must_carry_d` shows the walk succeeds. -/
  R_holds : ∃ ce : CostExpr,
    Circ.costSym (Circ.pevalAt lookupGenv (lookupAenv tbl) (lookupRknown d) (lookupRfuel d)
      lookupProg) = some ce ∧ lookupRcount d tbl ce
  /-- `GadgetSpec.R_depth_holds` — §6's no-parallelism claim. -/
  R_depth_holds : lookupRdepth d tbl
  /-- `GadgetSpec.N_moves_holds` — §7's address-dependent movement.

  There is no `N_refuted` field: it is the theorem `lookup_N_refuted` (§8) and `lookupSpec`
  supplies it directly, so the bundle is seven fields.

  Discharged elsewhere: `lowers` and `loopsLive` ∀-parametrically (`Examples/Lookup/Structure.lean`,
  off an induction on the `unaryQROMSegCoh` recursion), `N_moves_holds` outright (which closes
  `lookup_N`), `A_holds` given `S_holds` (`lookup_A_holds_of_S`), and `R_holds`
  (`Examples/Lookup/Resource.lean`, `lookup_R_holds`).  `loopsLive` is bookkeeping (§8 proves the
  field cannot fail) and `A_holds` is a corollary.  Open: `S_holds` and `R_depth_holds`. -/
  N_moves_holds : lookupNmoves

/-- **The lookup specification** as an inhabitant of the spec record —
modulo exactly the obligations above, and nothing else.  A FAMILY indexed by the address width and
the table (residual (a)); every one of the five categories is a FIELD. -/
noncomputable def lookupSpec (d : Nat) (tbl : List Nat) (h : LookupObligations d tbl) :
    GadgetSpec where
  name          := "lookup"
  prog          := lookupProg
  genv          := lookupGenv
  aenv          := lookupAenv tbl
  fuel          := lookupFuel d
  W             := lookupW d tbl
  -- the `S` column is `lookupS_recorded`, not `lookupS`; see `LookupObligations.S_holds` for the
  -- refutation of `lookupS`, which is kept in §4 with its four refutations attached.
  S             := lookupS_recorded d tbl
  lowers        := h.lowers
  loopsLive     := h.loopsLive
  S_holds       := h.S_holds
  A             := lookupA d tbl
  A_holds       := h.A_holds
  rknown        := lookupRknown d
  rfuel         := lookupRfuel d
  R_count       := lookupRcount d tbl
  R_holds       := h.R_holds
  R_depth       := lookupRdepth d tbl
  R_depth_holds := h.R_depth_holds
  N_moves       := lookupNmoves
  N_moves_holds := h.N_moves_holds
  N_false_at    := lookupNfalse
  N_refuted     := lookup_N_refuted

/-- **PROVED — THE SPEC CARRIES *THIS* CIRCUIT.**  By `rfl`, so no restatement can drift. -/
theorem lookupSpec_prog (d : Nat) (tbl : List Nat) (h : LookupObligations d tbl) :
    (lookupSpec d tbl h).prog = FormalRV.QParamSpec.Programs.lookup := rfl

/-- **PROVED — AND *THIS* TABLE.**  `aenv` is a field, so the table is part of the spec rather than
an assumption about an unnamed environment — the field `CircuitCert` has and `LoweringCert` needed
(`loopsRun_of_isGround` in `FormalRV/QParamSpec/LoweringDomain.lean`). -/
theorem lookupSpec_aenv (d : Nat) (tbl : List Nat) (h : LookupObligations d tbl) :
    (lookupSpec d tbl h).aenv = lookupAenv tbl := rfl

/-- **Not a payoff — a conditional whose antecedent is unproved.**

At every `W`-admitted point the elaboration of `FormalRV.QParamSpec.Programs.lookup` lowers, does
at least one operation, and satisfies `lookupS_recorded` — *given* `h : LookupObligations d tbl`.
`LookupObligations` contains `S_holds`, which is unproved, so `h` cannot be supplied and this
theorem (like `lookupSpec_prog` and `lookupSpec_aenv`) says nothing about the program.  It is kept
because it type-checks the record's field shapes; it is not evidence.  Three of the
`#verify_clean` accepts below are these three conditionals
(`bundle-inhabited-but-step-unsatisfiable`). -/
theorem lookupSpec_S_on_the_circuit (d : Nat) (tbl : List Nat) (h : LookupObligations d tbl)
    (dim : Nat) (env : VarEnv) (hw : lookupW d tbl dim env) :
    ∃ C : BaseCom dim,
      (elabAt lookupGenv (lookupAenv tbl) (lookupFuel d env) env lookupProg).toBaseCom
          (lookupAenv tbl) dim env 0 = some C
        ∧ 0 < comOps C ∧ lookupS_recorded d tbl dim env C :=
  GadgetSpec.S_on_the_circuit (lookupSpec d tbl h) dim env hw

/-! ## §10. The ∀-`d` reading, and the `#guard` sanity checks

`#guard` at small scale is the sanity check the spec is NOT stated as (`SPEC_NORM.md` rule 1); the
`def`s of §2–§7 are the claim. -/

/-- **THE ∀-`d` RESOURCE READING, RECOVERED BY QUANTIFYING OVER THE FAMILY.**  Residual (a) fixes
`d` inside one record; this states what the family says.  Its hypothesis is the whole family of
`R_holds`, so it is not free — it is the shape a ∀-`d` proof must deliver.

It is proved: `Examples/Lookup/Resource.lean`'s `lookup_R_count_at_every_d_holds`.  The two
hypotheses (`1 ≤ d`, `tbl.length = 2^d`) are not used: the proof holds at every `d` including `0`
and at every `tbl` including a short one, because `R` reads the table only through `lookupAenv`'s
total padding function.  They are kept in the statement, unweakened. -/
def lookup_R_count_at_every_d : Prop :=
  ∀ (d : Nat) (tbl : List Nat), 1 ≤ d → tbl.length = 2 ^ d →
    ∃ ce : CostExpr,
      Circ.costSym (Circ.pevalAt lookupGenv (lookupAenv tbl) (lookupRknown d) (lookupRfuel d)
        lookupProg) = some ce ∧ lookupRcount d tbl ce

/-! ### §10a. The five obligations, named per `SPEC_NORM.md` §7.

Each is the record's field type at Lookup's field values; a proof lane turns each `def … : Prop`
into a `theorem` of the same name-stem. -/

/-- **`lookup_W`** — the program lowers and does something at every `W`-admitted point, and no loop
is empty.  The second conjunct is vacuous here (residual (b)). -/
def lookup_W (d : Nat) (tbl : List Nat) : Prop :=
  ∀ (dim : Nat) (env : VarEnv), lookupW d tbl dim env →
    (∃ C : BaseCom dim,
        (elabAt lookupGenv (lookupAenv tbl) (lookupFuel d env) env lookupProg).toBaseCom
          (lookupAenv tbl) dim env 0 = some C ∧ 0 < comOps C)
      ∧ loopsRun (lookupAenv tbl) env
          (elabAt lookupGenv (lookupAenv tbl) (lookupFuel d env) env lookupProg) = true

/-- **`lookup_S`** — the RECORD-SLICED coherent load, on the program's own lowering.  OPEN AT
EVERY POINT.

It targets `lookupS_recorded` (§4-bis), not `lookupS`.  `lookupS` is refuted at `(1, demoTbl)` on
the shipped lowering (`LookupStructure.lookupS_fails_at_the_shipped_lowering`) and on the
superseded one (`lookupOLD_S_false_at_demo`), for two different reasons; the first is structural
and no layout repairs it.  `lookupS_recorded` is false of the superseded Z-basis program —
`lookupS_recorded_fails_at_the_old_lowering` (§10a-bis) is the attributable negative control that
this `def` has content at `d = 1`, and `lookupW_is_inhabited` stops that control from being read
at an empty premise. -/
def lookup_S (d : Nat) (tbl : List Nat) : Prop :=
  ∀ (dim : Nat) (env : VarEnv), lookupW d tbl dim env → ∀ C : BaseCom dim,
    (elabAt lookupGenv (lookupAenv tbl) (lookupFuel d env) env lookupProg).toBaseCom
      (lookupAenv tbl) dim env 0 = some C → lookupS_recorded d tbl dim env C

/-- **`lookup_A`** — the unary ancillas are clean, and the held control wire is honestly NOT. -/
def lookup_A (d : Nat) (tbl : List Nat) : Prop :=
  ∀ (dim : Nat) (env : VarEnv), lookupW d tbl dim env → lookupA d tbl dim env

/-- **`lookup_R_count`** — the record's `R_holds` shape: one symbolic expression, the closed form of
§6 at every word width and every layout.

It is proved, ∀ `d` and ∀ `tbl`: `lookup_R_count_holds` (`Examples/Lookup/Resource.lean`).  The
`CostExpr` is the output of `Circ.costSym` on
`Circ.pevalAt … (lookupRknown d) (lookupRfuel d) lookupProg`; nothing here is pinned, sliced or
restated.  `lookupSpec_fiveSlotsFilled` (same file) uses it and owes `hS` and `hRdepth` only. -/
def lookup_R_count (d : Nat) (tbl : List Nat) : Prop :=
  ∃ ce : CostExpr,
    Circ.costSym (Circ.pevalAt lookupGenv (lookupAenv tbl) (lookupRknown d) (lookupRfuel d)
      lookupProg) = some ce ∧ lookupRcount d tbl ce

/-- **`lookup_R_depth`** — depth equals the Toffoli count; no layer holds two gates. -/
def lookup_R_depth (d : Nat) (tbl : List Nat) : Prop := lookupRdepth d tbl

/-- **`lookup_N`** — a state the gadget moves, AND all five named configurations are false. -/
def lookup_N : Prop := lookupNmoves ∧ ¬ lookupNfalse

/-- **PROVED — HALF OF `lookup_N` IS CLOSED, AND THE OTHER HALF IS NAMED.**

`lookup_N` is a conjunction and exactly one conjunct is still owed.  Stating that as an `Iff` rather
than leaving it to be re-derived is what stops the `N` line from reading as one undifferentiated
obligation: `lookup_N_refuted` (§8) discharges the whole `N_false_at` half outright, so `lookup_N` is
`lookupNmoves` and nothing else.

This does NOT make `N` cheap.  `lookupNmoves` is the semantic half — it asserts an `outcomeProb` of
`0` on one input and `1` on another, on the real lowering — and it is the half that needs `c_eval`.
The point of the `Iff` is that the two halves have completely different costs and the conjunction hid
that. -/
theorem lookup_N_iff_moves : lookup_N ↔ lookupNmoves :=
  ⟨fun h => h.1, fun h => ⟨h, lookup_N_refuted⟩⟩

end FormalRV.Examples.Lookup.Spec
