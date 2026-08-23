/-
  FormalRV.QParamSpec.Norm — **THE OUTDATED SPEC RECORD.  THIS FILE IS A DELETION TARGET.**

  ⚠⚠★★★★★★ **OWNER'S RULING, 2026-08-21:** *"Norm.lean is outdated, please delete it.  Use our
  QParamSpec language/Semantics instead.  For each spec there's `ensure`, `assume`, etc. — THEY are
  the proof obligations (parsed from the `.prog` file)."*

  **THE RULING IS CORRECT AND FOLLOWS FROM L1.**  `GadgetSpec` below declares six obligation
  fields — `W`, `S`, `A`, `R_count`, `R_depth`, `N_moves` — as Lean `Prop`s.  An obligation
  written in Lean says whatever its author decided it should say, so discharging it proves nothing
  about the `.prog` file the program is actually parsed from.  The replacement already exists and
  is live: the five SURFACE LINES of a `spec` block — `requires` / `assumes` / `ensures` /
  `outcomes` / `resource` — read by the five meaning functions `SpecBlock.pre`, `specTriple`,
  `specOutcomes`, `specCostOK`, `specLayeringOK`.

  | this record's field | the parsed obligation that replaces it | meaning function |
  |---|---|---|
  | `W`        | `requires` | `SpecBlock.pre` |
  | `S`        | `assumes` + `ensures` | `specTriple` |
  | `A`        | `assumes` + `ensures` (the ancilla bands) | `specTriple` |
  | `R_count`  | `resource` (5 `Cost` keys) | `specCostOK` |
  | `R_depth`  | `resource` (`depth` / `toffdepth`) | `specLayeringOK` |
  | `N_moves`  | `outcomes` | `specOutcomes` |

  ⚠⚠ **WHAT STILL BLOCKS THE DELETION, STATED HONESTLY.**  The parsed rail does not yet cover
  every cell this record holds.  Deleting today would destroy PROVED results with no parsed
  replacement — principally the `S` and `A` cells, which are blocked on ONE missing meaning:
  `specTriple`'s general-ket branch demands a RANK-ONE `v * vᴴ`, and four of the five lanes
  specify a MIXTURE over measurement outcomes.  That is a SEMANTICS gap, not a syntax gap, and
  the owner has sanctioned closing it (*"you might need to add some semantic (not redefining)"*)
  — exactly as `specLayeringOK` was added for the depth keys without touching the grammar.

  ★ **THE ORDER OF WORK**, so the deletion is a subtraction and never a loss:
    1. add the mixture meaning function over the EXISTING `SProp'` syntax;
    2. port each lane's `assumes`/`ensures` and re-prove `S`/`A` as parses;
    3. re-point every `*Spec` assembler consumer at the parsed obligations;
    4. delete `GadgetSpec`, the assemblers, and this file.

  ★ **ALREADY DONE (2026-08-21):** the 1014 lines of this file that were NOT the record — the
  lowering domain and the cost walk's totality, including `cost_is_total_on_lowerable` — moved to
  `FormalRV/QParamSpec/LoweringDomain.lean`.  They are L2's canonical path, not a spec, and must survive
  the deletion.  What remains below is the record and nothing else.
-/
import FormalRV.QParamSpec.LoweringDomain
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParam (elabAt comUnitary c_eval_of_comUnitary)
open Matrix

/-! ## §2. THE RECORD -/

/-- **★★★★★★ ONE GADGET, ONE SPEC, FIVE CATEGORIES, EVERY LINE A FIELD.**

`SPEC_NORM.md`'s priority order, top to bottom.  `none` is expressible (`W := fun _ _ => True`,
`A := fun _ _ => True` for "none borrowed") but OMISSION IS NOT: a lane that skips `A` cannot
construct the record.

The circuit is a field, and so is the environment that resolves its `call`s — that second half is
what `LoweringCert` got wrong by baking in `envReady`. -/
structure GadgetSpec where
  /-- The gadget's name.  The norm's theorem names are `<name>_W` … `<name>_N`. -/
  name : String
  /-- ★ **THE CIRCUIT.**  A field, not an afterthought. -/
  prog : Circ
  /-- ★ **WHERE ITS `call`s RESOLVE.**  A field — `LoweringCert` hard-coded this and became
      uninhabitable outside one column. -/
  genv : GadgetEnv
  /-- ★ Array parameters (`§4 Lookup`'s table `T`).  A field for the same reason. -/
  aenv : ArrEnv
  /-- Elaboration fuel at each parameter point.  `Lang.circUnitary?`'s proved-sufficient default is
      `depth prog`; a lane that needs more says so HERE rather than inside a proof. -/
  fuel : VarEnv → Nat

  -- ══ `W` — WELL-FORMEDNESS, HIGHEST PRIORITY ══
  /-- ★ **THE PRECONDITION**, as a FIELD over `(dim, env)`: reading the record tells you which
      parameter points the spec claims, without reading any proof (`GadgetCert`'s one good idea).
      Wire distinctness, band-fits-`dim`, arity, `n ≥ 1` all live here.  The language cannot state
      them, so absent from this field means absent, full stop. -/
  W : Nat → VarEnv → Prop

  -- ══ `S` — SEMANTIC ACTION, ON THE CANONICAL PATH ══
  /-- ★ **THE GUARANTEE**, about the LOWERING of `prog` — not about a map that happens to be
      mentioned nearby.  `CircuitCert.realizes` is the precedent: the obligation's type names the
      circuit, so the circuit cannot be decoration. -/
  S : ∀ dim : Nat, VarEnv → BaseCom dim → Prop
  /-- ⚠ **THE ANTI-VACUITY GUARD FOR `S`, AND IT IS MANDATORY.**  `S_holds` alone is vacuous if the
      lowering is `none` (`LoweringCert` D1: `none = none`) or `cskip` (D2/D3: a zero-trip loop, and
      a `useq` chain of `cskip`s passes both retired shape tests). -/
  lowers : ∀ (dim : Nat) (env : VarEnv), W dim env →
    ∃ C : BaseCom dim,
      (elabAt genv aenv (fuel env) env prog).toBaseCom aenv dim env 0 = some C ∧ 0 < comOps C
  /-- ⚠ **AND NO LOOP IS EMPTY AT A `W`-ADMITTED POINT** (`LoweringCert` D5).  Without this a lane
      can take `W := True` and "prove" `S` at `n = 0`, where four of the repo's six G25 loops already
      succeed vacuously.  This is what forces `W` to exclude the degenerate parameter points. -/
  loopsLive : ∀ (dim : Nat) (env : VarEnv), W dim env →
    loopsRun aenv env (elabAt genv aenv (fuel env) env prog) = true
  /-- **THE `S` OBLIGATION.**  ∀-parametric in `dim` and `env` by construction. -/
  S_holds : ∀ (dim : Nat) (env : VarEnv), W dim env → ∀ C : BaseCom dim,
    (elabAt genv aenv (fuel env) env prog).toBaseCom aenv dim env 0 = some C → S dim env C

  -- ══ `A` — ANCILLA CLEANLINESS, MANDATORY, NEVER FOLDED INTO `S` ══
  /-- ★ **WHAT MUST BE CLEAN.**  Its own field because no value proof detects its failure.
      "None borrowed" is written `fun _ _ => True` — explicitly.  Omission is not the same as none,
      and here omission does not typecheck. -/
  A : Nat → VarEnv → Prop
  A_holds : ∀ (dim : Nat) (env : VarEnv), W dim env → A dim env

  -- ══ `R` — RESOURCE, AN INDEPENDENT PATH SHARING ONLY THE PROGRAM ══
  /-- Parameters fixed at compile time for costing (window widths; `§4 Lookup`'s recursion guard).
      ⚠ **THE LOOP BOUNDS MUST NOT BE HERE** — `peval1` folds only `known`-decidable `ite`s and
      leaves every loop symbolic, which is what keeps `R` a spec rather than a per-size test. -/
  rknown : VarEnv
  /-- Call-inlining fuel for `pevalAt`.  Unrelated to `fuel`: that one elaborates, this one does not. -/
  rfuel : Nat
  /-- ★ **THE COUNT**, as a predicate on the SYMBOLIC cost.  Nothing in this field's type mentions
      `BaseCom`, `c_eval` or a matrix — that is the independence of the two paths, structurally. -/
  R_count : CostExpr → Prop
  R_holds : ∃ ce : CostExpr,
    Circ.costSym (Circ.pevalAt genv aenv rknown rfuel prog) = some ce ∧ R_count ce
  /-- ★ **DEPTH IS A PARALLELISM CLAIM** and gets its own field, because where depth is below the
      gate count the wire-disjointness argument IS the obligation.  `ExG_NestedShape.lean:1181` and
      `ExI_Adder`'s two-sided layering model are the shapes to reuse; "none claimed" is `True`. -/
  R_depth : Prop
  R_depth_holds : R_depth

  -- ══ `N` — NON-VACUITY, GUARDS ALL OF THE ABOVE ══
  /-- ★ **A STATE THE GADGET MOVES.**  An ∃-statement; a `∀ f, f = f` here is the defect
      `GadgetSpecLedger.lean:305` documents. -/
  N_moves : Prop
  N_moves_holds : N_moves
  /-- ★ **A NAMED CONFIGURATION WHERE THE SPEC IS FALSE**, stated so that the FIELD IS ITS REFUTATION
      (`G25ProgramSpec`'s `hHead_can_fail`, `flipCert_does_not_match_itself`).  A lane that cannot
      name one has not written a spec. -/
  N_false_at : Prop
  N_refuted : ¬ N_false_at

/-! ## §3. THE RECORD IS LOAD-BEARING — what any `GadgetSpec` yields, with no extra hypothesis -/

/-- **★★★★★ `S` HOLDS ON THE PROGRAM'S OWN LOWERING, AND THAT LOWERING DOES SOMETHING.**

From an ARBITRARY `GadgetSpec` at any `W`-admitted point: the elaboration of `prog` lowers, the
result performs at least one operation, and `S` holds of it.  This is the theorem that cannot be
stated for `GadgetCert` — it has no circuit to name — and it is the formal content of "the spec is
proved on the real circuit". -/
theorem GadgetSpec.S_on_the_circuit (G : GadgetSpec) (dim : Nat) (env : VarEnv)
    (hw : G.W dim env) :
    ∃ C : BaseCom dim,
      (elabAt G.genv G.aenv (G.fuel env) env G.prog).toBaseCom G.aenv dim env 0 = some C
        ∧ 0 < comOps C
        ∧ G.S dim env C := by
  obtain ⟨C, hC, hops⟩ := G.lowers dim env hw
  exact ⟨C, hC, hops, G.S_holds dim env hw C hC⟩

/-- **★★★★★ THE `R` FIELD IS ∀-PARAMETRIC BY CONSTRUCTION.**

One symbolic cost expression satisfies `R_count`, and it computes the shipped concrete count
`Circ.costN?` at EVERY environment and EVERY array environment.  So an R-spec discharged through
this field is a statement about all sizes, not a measurement at one.

REUSE: `CostSym.costSymN_sound`, unchanged.  Nothing here elaborates. -/
theorem GadgetSpec.R_holds_at_every_env (G : GadgetSpec) :
    ∃ ce : CostExpr, G.R_count ce ∧
      ∀ (env' : VarEnv) (aenv' : ArrEnv),
        Circ.costN? 0 env' aenv' (Circ.pevalAt G.genv G.aenv G.rknown G.rfuel G.prog)
          = some (ce.eval env' aenv') := by
  obtain ⟨ce, hsym, hR⟩ := G.R_holds
  exact ⟨ce, hR, fun env' aenv' =>
    costSymN_sound aenv' (Circ.pevalAt G.genv G.aenv G.rknown G.rfuel G.prog) 0 ce env' hsym⟩

/-! ## §4. NON-VACUITY — the bar admits a real gadget

⚠ `LoweringCert`'s lesson: a structure nothing can satisfy blocks defects by blocking everything.
The witness below is deliberately the SMALLEST honest one — one `CNOT`, at ABSTRACT `dim`, mirroring
`SignedLoweringCert.lean:185`'s `cxCert`.  It is an INHABITATION check, not a spec: rule 3 says
instantiation is a sanity check and never the claim. -/

/-- The probe program: one `CNOT`, wires `0` and `1`. -/
def probeProg : Circ := Circ.CX (.lit 0) (.lit 1)

/-- **★★★★★ EVERY FIELD DISCHARGED, INCLUDING THE FOUR ANTI-VACUITY ONES.**

`lowers` needs a concrete `BaseCom` with `0 < comOps` — a `cskip` or a gateless `useq` cannot supply
it.  `N_refuted` needs a configuration that is actually false. -/
noncomputable def probeSpec : GadgetSpec where
  name := "probe"
  prog := probeProg
  genv := []
  aenv := []
  fuel := fun _ => 1
  W := fun dim _ => 0 < dim
  S := fun dim _ C => ∀ ρ : DensityMat dim,
    c_eval C ρ = uc_eval (BaseUCom.CNOT 0 1) * ρ * (uc_eval (BaseUCom.CNOT 0 1))ᴴ
  lowers := fun _ _ _ => ⟨Com.embedU (BaseUCom.CNOT 0 1), rfl, Nat.zero_lt_one⟩
  loopsLive := fun _ _ _ => rfl
  S_holds := fun dim _ hw C hC => by
    have hCe : (Com.embedU (BaseUCom.CNOT 0 1) : BaseCom dim) = C := Option.some.inj hC
    subst hCe
    exact c_eval_of_comUnitary hw _ _ rfl
  A := fun _ _ => True                     -- none borrowed, written explicitly
  A_holds := fun _ _ _ => trivial
  rknown := []
  rfuel := 0
  R_count := fun ce => ce.eval [] [] = { cliff := 1 }
  R_holds := ⟨.lit { cliff := 1 }, rfl, rfl⟩
  R_depth := True                          -- one gate: no parallelism claimed
  R_depth_holds := trivial
  -- ⚠ A PROBE STANDS IN FOR THE STATE-MOVEMENT CLAIM.  A real lane MUST state `N_moves` on
  -- `c_eval` (or on `uc_eval` through `Lang.circUnitary?`).  Here it is only "the lowering is not
  -- the empty program", which is the weakest honest reading and is marked as such.
  -- ★ `Circ.applyNat` is DELIBERATELY not used: `SEMANTICS_ALLOWLIST` tags it LEGACY and
  -- `ExI_Adder.lean:56` records that no legacy rail may appear in an obligation.
  N_moves := ∃ C : BaseCom 2,
    (elabAt [] [] 1 [] probeProg).toBaseCom [] 2 [] 0 = some C ∧ 0 < comOps C
  N_moves_holds := ⟨Com.embedU (BaseUCom.CNOT 0 1), rfl, Nat.zero_lt_one⟩
  -- ★ THE DISCRIMINATION CHECK ON `R_count`: it must NOT also accept a two-Clifford cost.
  N_false_at := (CostExpr.lit { cliff := 2 }).eval [] [] = ({ cliff := 1 } : Cost)
  N_refuted := by
    intro h
    have h1 : (2 : Nat) = 1 := congrArg Cost.cliff h
    omega

/-- …and the witness really is the probe program, not a lookalike. -/
theorem probeSpec_prog : probeSpec.prog = probeProg := rfl

/-- ⚠ **THE GUARD FIELDS ARE NOT FREE.**  The degenerate witnesses that fooled earlier rounds —
`cskip`, and a `useq` chain of `cskip`s — both have `comOps = 0`, so neither can supply `lowers`;
and a zero-trip loop fails `loopsLive`.  This is the bar `SignedLoweringCert` set, re-erected here. -/
theorem probeSpec_guards_are_real {dim : Nat} :
    comOps (Com.cskip : BaseCom dim) = 0
      ∧ comOps (Com.useq (Com.useq Com.cskip Com.cskip) Com.cskip : BaseCom dim) = 0
      ∧ loopsRun [] [] (Circ.forRange "i" (.lit 0) (.lit 0) (Circ.X (.lit 0))) = false
      ∧ loopsRun [] [] (Circ.forRange "i" (.lit 0) (.lit 1) (Circ.X (.lit 0))) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## §5. ⚠ THE THREE RESIDUALS THE LANES INHERIT — stated, not implied

**(a) `S` FOR A MEASURED PROGRAM HAS NO HELPER YET.**  `§1 DJ`, `§3 MeasAdder` and `§5 Shor` all
measure, so their `S` is a probability statement over `c_eval` on a density operator, not a ket
equation.  `circUnitary?` returns `none` on them BY DESIGN (`Unitary.lean:781`, `:789` — `.cif`
lowers to `Com.meas`).  The `S` field's type admits it (`c_eval` is a channel), but `FormalRV/QParam/`
ships no probability read-off, so the S-lane must build one AS A MERGE.

**(b) ✅ CLOSED 2026-08-17 — `R` IS NO LONGER BLOCKED BY `.inv`.**  This residual used to read:
*"`Circ.costSymN` returns `none` on `.inv`, so `Circ.costSym (Circ.pevalAt …) = none` for Grover at
every `rknown`/`rfuel`"* — Grover's `mcz` uncomputes its AND chain with `Circ.inv`
(`FormalRV/QParamSpec/Oracles.lean`).  That refusal is GONE: `Circ.costN?`, `Circ.costSymN` and
`Layering.opSupports` now charge an `.inv` its BODY'S tally, in lockstep, under the single guard
`Circ.revCostOk` (`GateLang.lean` §8b).  `costSymN_sound` is re-proved through the paired arm, so
the two walks still agree.

⚠ THE PAIRING IS THE WHOLE POINT: widening one side alone would have made `costSymN_sound` FALSE,
not merely unproved.  And the guard is load-bearing rather than decorative — a NESTED `.inv` fails
it (`Circ.reverse` PEELS the node, so the tallies genuinely differ), which
`nested_inv_still_blocks_the_symbolic_cost` compiles.

⚠ `Circ.peval1` STILL PRESERVES `.inv` (`GateLang.lean:493`), and that is now a feature rather than
the blocker: the node survives partial evaluation and is COSTED where it stands, instead of having
to be unrolled by `Circ.instantiate` first.

**(c) ALL FIVE PROGRAMS HAVE `Circ.costSym = none` AS WRITTEN**, because `costSymN` refuses `.call`
and all five are call-based — which is exactly why `R_holds` is stated on `Circ.pevalAt … prog` and
not on `prog`. -/

/-- ⚠ **RESIDUAL (c), AS A COMPILED FACT.**  A `.call` has no symbolic cost, so `R` must be stated
downstream of `pevalAt` — the reason the record carries `rknown` and `rfuel` at all. -/
theorem call_blocks_the_symbolic_cost :
    Circ.costSym (Circ.call "anything" [] MapExpr.idM) = none := rfl

#verify_clean FormalRV.QParamSpec.loopsRun_of_isGround
#verify_clean FormalRV.QParamSpec.comReady_does_not_imply_lowering
#verify_clean FormalRV.QParamSpec.ctrlFree_is_the_missing_conjunct
#verify_clean FormalRV.QParamSpec.toBaseCom_isSome_of_comReady_ctrlFree
#verify_clean FormalRV.QParamSpec.lower_skip
#verify_clean FormalRV.QParamSpec.lower_X
#verify_clean FormalRV.QParamSpec.lower_CX
#verify_clean FormalRV.QParamSpec.lower_CCX
#verify_clean FormalRV.QParamSpec.lower_H
#verify_clean FormalRV.QParamSpec.lower_Rz
#verify_clean FormalRV.QParamSpec.lower_measure
#verify_clean FormalRV.QParamSpec.lower_seq
#verify_clean FormalRV.QParamSpec.lower_cif
#verify_clean FormalRV.QParamSpec.lower_embed
#verify_clean FormalRV.QParamSpec.lower_ite
#verify_clean FormalRV.QParamSpec.lower_ctrl
#verify_clean FormalRV.QParamSpec.lower_forRange
#verify_clean FormalRV.QParamSpec.lower_forRangeH
#verify_clean FormalRV.QParamSpec.lower_forRangeDown
#verify_clean FormalRV.QParamSpec.lower_call_never
#verify_clean FormalRV.QParamSpec.lower_prim_never
#verify_clean FormalRV.QParamSpec.lower_seq_eq
#verify_clean FormalRV.QParamSpec.lower_unrollAsc
#verify_clean FormalRV.QParamSpec.lower_unrollHead
#verify_clean FormalRV.QParamSpec.lower_downFrom
#verify_clean FormalRV.QParamSpec.lower_unrollDown
#verify_clean FormalRV.QParamSpec.control?_isSome_of_fresh
#verify_clean FormalRV.QParamSpec.lower_ctrl_of_fresh
#verify_clean FormalRV.QParamSpec.lower_ctrl_Rz
#verify_clean FormalRV.QParamSpec.cost_is_total_on_lowerable
#verify_clean FormalRV.QParamSpec.costN?_isSome_of_lowers
#verify_clean FormalRV.QParamSpec.measFree_of_control?
#verify_clean FormalRV.QParamSpec.ctrl_body_lowers
#verify_clean FormalRV.QParamSpec.GadgetSpec.S_on_the_circuit
#verify_clean FormalRV.QParamSpec.GadgetSpec.R_holds_at_every_env
#verify_clean FormalRV.QParamSpec.probeSpec_prog
#verify_clean FormalRV.QParamSpec.probeSpec_guards_are_real
#verify_clean FormalRV.QParamSpec.call_blocks_the_symbolic_cost


end FormalRV.QParamSpec
