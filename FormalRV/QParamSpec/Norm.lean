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

/-- The specification of one gadget: its circuit, the environment that resolves its calls, and the
obligations of `SPEC_NORM.md`, in its order, each as a field.

A category that claims nothing is written `fun _ _ => True`. It cannot be left out. -/
structure GadgetSpec where
  /-- The gadget's name.  The norm's theorem names are `<name>_W` … `<name>_N`. -/
  name : String
  /-- The circuit. -/
  prog : Circ
  /-- The gadget environment in which the `call`s of `prog` resolve. -/
  genv : GadgetEnv
  /-- Array parameters, such as the table `T` of a lookup. -/
  aenv : ArrEnv
  /-- Elaboration fuel at each parameter point. `Lang.circUnitary?` uses `depth prog`; a program
  that needs more gives it here. -/
  fuel : VarEnv → Nat

  -- `W` — well-formedness, highest priority
  /-- The precondition on `(dim, env)`: distinct wires, bands inside `dim`, arity, `n ≥ 1`. The
  language cannot state these, so a condition absent here is not assumed. -/
  W : Nat → VarEnv → Prop

  -- `S` — semantic action, on the canonical path
  /-- The guarantee, a statement about the lowering of `prog`. -/
  S : ∀ dim : Nat, VarEnv → BaseCom dim → Prop
  /-- The program lowers to a command with at least one operation. Without this field `S_holds` is
  vacuous when the lowering is `none`, and says nothing when it is a chain of `cskip`s. -/
  lowers : ∀ (dim : Nat) (env : VarEnv), W dim env →
    ∃ C : BaseCom dim,
      (elabAt genv aenv (fuel env) env prog).toBaseCom aenv dim env 0 = some C ∧ 0 < comOps C
  /-- Every loop of the elaborated circuit has a positive trip count.

  An elaborated ground circuit has no loop left, so the field then holds for every `W`
  (`loopsRun_of_isGround`). To exclude zero-trip loops, state `loopsRun` on the source program as
  well. -/
  loopsLive : ∀ (dim : Nat) (env : VarEnv), W dim env →
    loopsRun aenv env (elabAt genv aenv (fuel env) env prog) = true
  /-- **The `S` obligation.**  ∀-parametric in `dim` and `env` by construction. -/
  S_holds : ∀ (dim : Nat) (env : VarEnv), W dim env → ∀ C : BaseCom dim,
    (elabAt genv aenv (fuel env) env prog).toBaseCom aenv dim env 0 = some C → S dim env C

  -- `A` — ancilla cleanliness, mandatory, never folded into `S`
  /-- What must be clean. It is a separate field because no value proof detects its failure. A
  gadget that borrows nothing writes `fun _ _ => True`. -/
  A : Nat → VarEnv → Prop
  A_holds : ∀ (dim : Nat) (env : VarEnv), W dim env → A dim env

  -- `R` — resource, an independent path sharing only the program
  /-- Parameters fixed at compile time for costing (window widths; `§4 Lookup`'s recursion guard).
      The loop bounds must not be here: `peval1` folds only the `ite`s that these values decide and
      leaves every loop symbolic, so `R` holds for all sizes. -/
  rknown : VarEnv
  /-- Call-inlining fuel for `pevalAt`.  Unrelated to `fuel`: that one elaborates, this one does
  not. -/
  rfuel : Nat
  /-- The count, as a predicate on the symbolic cost. Its type mentions no `BaseCom`, `c_eval` or
  matrix, so it is independent of the semantics. -/
  R_count : CostExpr → Prop
  R_holds : ∃ ce : CostExpr,
    Circ.costSym (Circ.pevalAt genv aenv rknown rfuel prog) = some ce ∧ R_count ce
  /-- The depth claim. Where the depth is below the gate count, the obligation is that the
  operations act on disjoint wires; `nested_R_depth` in `FormalRV/QParam/ExG_NestedShape.lean` is an
  example. `True` claims nothing. -/
  R_depth : Prop
  R_depth_holds : R_depth

  -- `N` — non-vacuity, guards all of the above
  /-- A state that the gadget moves, as an existential statement. -/
  N_moves : Prop
  N_moves_holds : N_moves
  /-- A configuration at which the spec is false. The next field, `N_refuted`, is its refutation. -/
  N_false_at : Prop
  N_refuted : ¬ N_false_at

/-! ## §3. What any `GadgetSpec` yields -/

/-- `S` holds on the program's own lowering. For any `GadgetSpec` and any `W`-admitted point, the
elaboration of `prog` lowers, the result has at least one operation, and `S` holds of it. -/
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

/-! ## §4. Non-vacuity: the record is inhabited

The witness is one `CNOT`. It is an inhabitation check, not a spec. -/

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
  -- For the probe, `N_moves` says only that the lowering is not empty. A real gadget states it on
  -- `c_eval`, or on `uc_eval` through `circUnitary?`.
  N_moves := ∃ C : BaseCom 2,
    (elabAt [] [] 1 [] probeProg).toBaseCom [] 2 [] 0 = some C ∧ 0 < comOps C
  N_moves_holds := ⟨Com.embedU (BaseUCom.CNOT 0 1), rfl, Nat.zero_lt_one⟩
  -- The discrimination check on `R_count`: it must not also accept a two-Clifford cost.
  N_false_at := (CostExpr.lit { cliff := 2 }).eval [] [] = ({ cliff := 1 } : Cost)
  N_refuted := by
    intro h
    have h1 : (2 : Nat) = 1 := congrArg Cost.cliff h
    omega

/-- The witness is the test program itself. -/
theorem probeSpec_prog : probeSpec.prog = probeProg := rfl

/-- What the guard fields exclude. `cskip` and a `useq` chain of `cskip`s have `comOps = 0`, so they
cannot supply `lowers`, and a source loop with no trips fails `loopsRun`. -/
theorem probeSpec_guards_are_real {dim : Nat} :
    comOps (Com.cskip : BaseCom dim) = 0
      ∧ comOps (Com.useq (Com.useq Com.cskip Com.cskip) Com.cskip : BaseCom dim) = 0
      ∧ loopsRun [] [] (Circ.forRange "i" (.lit 0) (.lit 0) (Circ.X (.lit 0))) = false
      ∧ loopsRun [] [] (Circ.forRange "i" (.lit 0) (.lit 1) (Circ.X (.lit 0))) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## §5. Remarks on use

(a) A measured program needs `S` as a probability statement over `c_eval`, because `circUnitary?` is
    `none` on it. The probabilities `eventProb` and `bandReadsProb` are defined in `QParamMeaning`.

(b) An uncompute is a reversed call (`Circ.callRev`). `Circ.instantiate` and `Circ.peval1` resolve
    it by reversing the substituted body, so the cost walks see ordinary gates.

(c) `costSymN` refuses `.call`, so `R_holds` is stated on `Circ.pevalAt … prog` and not on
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
