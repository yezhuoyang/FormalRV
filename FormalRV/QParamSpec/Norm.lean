import FormalRV.QParamSpec.LoweringDomain

/-!
# The `GadgetSpec` record of Lean-stated gadget obligations

This module defines `GadgetSpec`, a record holding a gadget's circuit, its call environment and six
obligations stated as Lean propositions (`W`, `S`, `A`, `R_count`, `R_depth`, `N_moves`). It proves
what any instance yields (`GadgetSpec.S_on_the_circuit`, `GadgetSpec.R_holds_at_every_env`),
exhibits an instance on a probe program (`probeSpec`), and records that a gadget call blocks the
symbolic cost (`call_blocks_the_symbolic_cost`). Spec obligations parsed from a `.prog` spec block
are the `QParamSpec` alternative to this record.

An obligation written in Lean says whatever its author chose, so discharging it proves nothing about
the `.prog` file the program is parsed from. The parsed spec lines and their meaning functions cover
the same fields:

| field | parsed spec line | meaning function |
|---|---|---|
| `W` | `requires` | `SpecBlock.pre` |
| `S`, `A` | `assumes` + `ensures` (the ancilla bands for `A`) | `specTriple` |
| `R_count` | `resource` (the five `Cost` keys) | `specCostOK` |
| `R_depth` | `resource` (`depth`, `toffdepth`) | `specLayeringOK` |
| `N_moves` | `outcomes` | `specOutcomes` |
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParam (elabAt comUnitary c_eval_of_comUnitary)
open Matrix

/-! ## §2. The record -/

/-- **One gadget, one spec, five categories, every line a field.**

`SPEC_NORM.md`'s priority order, top to bottom.  `none` is expressible (`W := fun _ _ => True`,
`A := fun _ _ => True` for "none borrowed") but omission is not: a lane that skips `A` cannot
construct the record.

The circuit is a field, and so is the environment that resolves its `call`s — that second half is
what `LoweringCert` got wrong by baking in `envReady`. -/
structure GadgetSpec where
  /-- The gadget's name.  The norm's theorem names are `<name>_W` … `<name>_N`. -/
  name : String
  /-- **The circuit.**  A field, not an afterthought. -/
  prog : Circ
  /-- **Where its `call`s resolve.**  A field — `LoweringCert` hard-coded this and became
      uninhabitable outside one column. -/
  genv : GadgetEnv
  /-- Array parameters (`§4 Lookup`'s table `T`).  A field for the same reason. -/
  aenv : ArrEnv
  /-- Elaboration fuel at each parameter point.  `Lang.circUnitary?`'s proved-sufficient default is
      `depth prog`; a lane that needs more says so here rather than inside a proof. -/
  fuel : VarEnv → Nat

  -- ══ `W` — well-formedness, highest priority ══
  /-- **The precondition**, as a field over `(dim, env)`: reading the record tells you which
      parameter points the spec claims, without reading any proof (`GadgetCert`'s one good idea).
      Wire distinctness, band-fits-`dim`, arity, `n ≥ 1` all live here.  The language cannot state
      them, so absent from this field means absent, full stop. -/
  W : Nat → VarEnv → Prop

  -- ══ `S` — semantic action, on the canonical path ══
  /-- **The guarantee**, about the lowering of `prog` — not about a map that happens to be
      mentioned nearby.  `CircuitCert.realizes` is the precedent: the obligation's type names the
      circuit, so the circuit cannot be decoration. -/
  S : ∀ dim : Nat, VarEnv → BaseCom dim → Prop
  /-- **The anti-vacuity guard for `S`, and it is mandatory.**  `S_holds` alone is vacuous if the
      lowering is `none` (`LoweringCert` D1: `none = none`) or `cskip` (D2/D3: a zero-trip loop, and
      a `useq` chain of `cskip`s passes both retired shape tests). -/
  lowers : ∀ (dim : Nat) (env : VarEnv), W dim env →
    ∃ C : BaseCom dim,
      (elabAt genv aenv (fuel env) env prog).toBaseCom aenv dim env 0 = some C ∧ 0 < comOps C
  /-- **And no loop is empty at a `W`-admitted point** (`LoweringCert` D5).  Without this a lane
      can take `W := True` and "prove" `S` at `n = 0`, where four of the repo's six G25 loops
      already succeed vacuously.  This is what forces `W` to exclude the degenerate parameter
      points. -/
  loopsLive : ∀ (dim : Nat) (env : VarEnv), W dim env →
    loopsRun aenv env (elabAt genv aenv (fuel env) env prog) = true
  /-- **The `S` obligation.**  ∀-parametric in `dim` and `env` by construction. -/
  S_holds : ∀ (dim : Nat) (env : VarEnv), W dim env → ∀ C : BaseCom dim,
    (elabAt genv aenv (fuel env) env prog).toBaseCom aenv dim env 0 = some C → S dim env C

  -- ══ `A` — ancilla cleanliness, mandatory, never folded into `S` ══
  /-- **What must be clean.**  Its own field because no value proof detects its failure.
      "None borrowed" is written `fun _ _ => True` — explicitly.  Omission is not the same as none,
      and here omission does not typecheck. -/
  A : Nat → VarEnv → Prop
  A_holds : ∀ (dim : Nat) (env : VarEnv), W dim env → A dim env

  -- ══ `R` — resource, an independent path sharing only the program ══
  /-- Parameters fixed at compile time for costing (window widths; `§4 Lookup`'s recursion guard).
      **The loop bounds must not be here** — `peval1` folds only `known`-decidable `ite`s and
      leaves every loop symbolic, which is what keeps `R` a spec rather than a per-size test. -/
  rknown : VarEnv
  /-- Call-inlining fuel for `pevalAt`.  Unrelated to `fuel`: that one elaborates, this one does
  not. -/
  rfuel : Nat
  /-- **The count**, as a predicate on the symbolic cost.  Nothing in this field's type mentions
      `BaseCom`, `c_eval` or a matrix — that is the independence of the two paths, structurally. -/
  R_count : CostExpr → Prop
  R_holds : ∃ ce : CostExpr,
    Circ.costSym (Circ.pevalAt genv aenv rknown rfuel prog) = some ce ∧ R_count ce
  /-- **Depth is a parallelism claim** and gets its own field, because where depth is below the
      gate count the wire-disjointness argument is the obligation.  `nested_R_depth` in
      `FormalRV/QParam/ExG_NestedShape.lean` and `ExI_Adder`'s two-sided layering model are the
      shapes to reuse; "none claimed" is `True`. -/
  R_depth : Prop
  R_depth_holds : R_depth

  -- ══ `N` — non-vacuity, guards all of the above ══
  /-- **A state the gadget moves.**  An ∃-statement; a `∀ f, f = f` here is the defect
      `GadgetSpecLedger.lean:305` documents. -/
  N_moves : Prop
  N_moves_holds : N_moves
  /-- **A named configuration where the spec is false**, stated so that the field is its refutation
      (`G25ProgramSpec`'s `hHead_can_fail`, `flipCert_does_not_match_itself`).  A lane that cannot
      name one has not written a spec. -/
  N_false_at : Prop
  N_refuted : ¬ N_false_at

/-! ## §3. The record is load-bearing — what any `GadgetSpec` yields, with no extra hypothesis -/

/-- **`S` holds on the program's own lowering, and that lowering does something.**

From an arbitrary `GadgetSpec` at any `W`-admitted point: the elaboration of `prog` lowers, the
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

/-- **The `R` field is ∀-parametric by construction.**

One symbolic cost expression satisfies `R_count`, and it computes the shipped concrete count
`Circ.costN?` at every environment and every array environment.  So an R-spec discharged through
this field is a statement about all sizes, not a measurement at one.

Reuse: `CostSym.costSymN_sound`, unchanged.  Nothing here elaborates. -/
theorem GadgetSpec.R_holds_at_every_env (G : GadgetSpec) :
    ∃ ce : CostExpr, G.R_count ce ∧
      ∀ (env' : VarEnv) (aenv' : ArrEnv),
        Circ.costN? 0 env' aenv' (Circ.pevalAt G.genv G.aenv G.rknown G.rfuel G.prog)
          = some (ce.eval env' aenv') := by
  obtain ⟨ce, hsym, hR⟩ := G.R_holds
  exact ⟨ce, hR, fun env' aenv' =>
    costSymN_sound aenv' (Circ.pevalAt G.genv G.aenv G.rknown G.rfuel G.prog) 0 ce env' hsym⟩

/-! ## §4. Non-vacuity — the bar admits a real gadget

`LoweringCert`'s lesson: a structure nothing can satisfy blocks defects by blocking everything.
The witness below is deliberately the smallest honest one — one `CNOT`, at abstract `dim`, mirroring
`SignedLoweringCert.lean:185`'s `cxCert`.  It is an inhabitation check, not a spec: rule 3 says
instantiation is a sanity check and never the claim. -/

/-- The probe program: one `CNOT`, wires `0` and `1`. -/
def probeProg : Circ := Circ.CX (.lit 0) (.lit 1)

/-- **Every field discharged, including the four anti-vacuity ones.**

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
  -- A probe stands in for the state-movement claim.  A real lane must state `N_moves` on
  -- `c_eval` (or on `uc_eval` through `Lang.circUnitary?`).  Here it is only "the lowering is not
  -- the empty program", which is the weakest honest reading and is marked as such.
  -- `Circ.applyNat` is deliberately not used: `SEMANTICS_ALLOWLIST` tags it legacy and
  -- `ExI_Adder.lean:56` records that no legacy rail may appear in an obligation.
  N_moves := ∃ C : BaseCom 2,
    (elabAt [] [] 1 [] probeProg).toBaseCom [] 2 [] 0 = some C ∧ 0 < comOps C
  N_moves_holds := ⟨Com.embedU (BaseUCom.CNOT 0 1), rfl, Nat.zero_lt_one⟩
  -- The discrimination check on `R_count`: it must not also accept a two-Clifford cost.
  N_false_at := (CostExpr.lit { cliff := 2 }).eval [] [] = ({ cliff := 1 } : Cost)
  N_refuted := by
    intro h
    have h1 : (2 : Nat) = 1 := congrArg Cost.cliff h
    omega

/-- …and the witness really is the probe program, not a lookalike. -/
theorem probeSpec_prog : probeSpec.prog = probeProg := rfl

/-- **The guard fields are not free.**  The degenerate witnesses that fooled earlier rounds —
`cskip`, and a `useq` chain of `cskip`s — both have `comOps = 0`, so neither can supply `lowers`;
and a zero-trip loop fails `loopsLive`.  This is the bar `SignedLoweringCert` set, re-erected
here. -/
theorem probeSpec_guards_are_real {dim : Nat} :
    comOps (Com.cskip : BaseCom dim) = 0
      ∧ comOps (Com.useq (Com.useq Com.cskip Com.cskip) Com.cskip : BaseCom dim) = 0
      ∧ loopsRun [] [] (Circ.forRange "i" (.lit 0) (.lit 0) (Circ.X (.lit 0))) = false
      ∧ loopsRun [] [] (Circ.forRange "i" (.lit 0) (.lit 1) (Circ.X (.lit 0))) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## §5. The three residuals the lanes inherit — stated, not implied

**(a) `S` for a measured program.**  `§1 DJ`, `§3 MeasAdder` and `§5 Shor` all measure, so their
`S` is a probability statement over `c_eval` on a density operator, not a ket equation.
`circUnitary?` returns `none` on them by design (`Unitary.lean` — `.cif` lowers to `Com.meas`).
The `S` field's type admits it (`c_eval` is a channel), but `FormalRV/QParam/` has no probability
read-off; that is `QParamMeaning`'s `eventProb` / `bandReadsProb`.

**(b) Uncomputation is not a residual for `R`.**  An uncompute is a reversed call
(`Circ.callRev`), which `Circ.instantiate` and `Circ.peval1` resolve by reversing the substituted
body, so the cost walks see ordinary gates.

**(c) All five programs have `Circ.costSym = none` as written**, because `costSymN` refuses `.call`
and all five are call-based — which is why `R_holds` is stated on `Circ.pevalAt … prog` and not on
`prog`. -/

/-- **Residual (c), as a compiled fact.**  A `.call` has no symbolic cost, so `R` must be stated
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
