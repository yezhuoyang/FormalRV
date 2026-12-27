import FormalRV.QParamPPM.Ast
import FormalRV.QEC.Semantics.CanonicalSurgery

/-!
# Branch-sensitive semantics of parametric PPM programs

This module gives branch-sensitive semantics for the existing parametric PPM syntax. `eval` interprets a
`QParamPPMAST` over a `LeafAlgebra` and a `CallAlgebra`, producing a list of `State` branches or an
explicit `Error`; `eval_congr` and `eval_contract` show that local leaf contracts (`LeafAgreement`,
`LeafContract`) lift to the whole existing AST. The quantum payload is abstract in the compositional
theorem and is instantiated in the `Density` section by density matrices, where `densityLeaves`,
`eval_density_surgery`, `eval_density_surgery_codespace` and `eval_checked_density_surgery` interpret
surgery measurements through a `SurgeryPlan`.

## Conventions and scope

Records in `c` and `m` remain distinct. A branch contains an unnormalized quantum state, so measurement
probabilities and coherence are retained; this is not a computational-basis interpreter. Call fuel
bounds call nesting only. Exhaustion, missing gadgets, and arity mismatches are explicit errors. Loops,
parameter guards, runtime record guards, argument environments, and placement are interpreted directly
from `QParamPPMAST`. This structural result does not itself certify a parser or an external compiler's
output.
-/

namespace FormalRV.QParamPPM.Instrument

open FormalRV.Shor.Program.GateLang
open FormalRV.QEC.Semantics.CanonicalSurgery
open FormalRV.PauliRotation

/-- Errors are observable; an unresolved operation never becomes `nop`. -/
inductive Error where
  | callFuel (name : String)
  | missingGadget (name : String)
  | callArity (name : String) (expected actual : Nat)
  | invalidPlacement (index : Nat)
  | unsupportedLeaf
  deriving Repr, DecidableEq

/-- Data placement is partial, so an out-of-range table map cannot alias wire zero.
Ancilla and record registers are not transformed by data placement. -/
structure Context where
  env : VarEnv := []
  aenv : ArrEnv := []
  place : Nat → Option Nat := some

def Context.index (ctx : Context) (e : GExpr) : Nat := e.eval ctx.env ctx.aenv

def mapAt (ctx : Context) : MapExpr → Nat → Option Nat
  | .gen e, i => some (e.eval ((idxVar, i) :: ctx.env) ctx.aenv)
  | .table es, i => (es[i]?).map ctx.index

def Context.embedded (ctx : Context) (off : GExpr) : Context :=
  { ctx with place := fun i ↦ ctx.place (ctx.index off + i) }

/-- Call arguments and the placement map are evaluated in the caller's environment.
Formal scalar bindings shadow ambient names; no syntactic substitution can capture a loop binder. -/
def Context.called (ctx : Context) (g : PPMGadget) (args : List GExpr) (m : MapExpr) : Context :=
  { ctx with
    env := g.params.zip (args.map ctx.index) ++ ctx.env
    place := fun i ↦ (mapAt ctx m i).bind ctx.place }

def Context.site (ctx : Context) (reg : PReg) (e : GExpr) : Except Error Nat :=
  match reg with
  | .anc => .ok (ctx.index e)
  | .q => match ctx.place (ctx.index e) with
    | some i => .ok i
    | none => .error (.invalidPlacement (ctx.index e))

/-- Classical records are per quantum branch, including the distinct PPM outcome register. -/
structure State (α : Type*) where
  quantum : α
  records : CReg → Nat → Bool

def State.write (s : State α) (reg : CReg) (i : Nat) (b : Bool) : State α :=
  { s with records := fun r j ↦ if r = reg ∧ j = i then b else s.records r j }

@[simp] theorem State.write_same (s : State α) (r : CReg) (i : Nat) (b : Bool) :
    (s.write r i b).records r i = b := by simp [State.write]

theorem State.write_other_register (s : State α) (r r' : CReg) (i j : Nat) (b : Bool)
    (h : r' ≠ r) : (s.write r i b).records r' j = s.records r' j := by
  simp [State.write, h]

abbrev Result (α : Type*) := Except Error (List (State α))
abbrev Step (α : Type*) := State α → Result α
abbrev LeafAlgebra (α : Type*) := Context → QParamPPMAST → Step α
abbrev CallAlgebra (α : Type*) := Context → String → List GExpr → MapExpr → Step α

def pureStep (s : State α) : Result α := .ok [s]

/-- Execute a continuation on every branch in order and concatenate its output branches. -/
def collect (f : Step α) : List (State α) → Result α
  | [] => .ok []
  | s :: ss => match f s with
    | .error e => .error e
    | .ok out => match collect f ss with
      | .error e => .error e
      | .ok rest => .ok (out ++ rest)

/-- Execute the continuation separately on every measurement branch. Any error propagates. -/
def follow (xs : Result α) (f : Step α) : Result α :=
  match xs with
  | .error e => .error e
  | .ok ss => collect f ss

/-- Following a single branch runs the continuation on it. -/
theorem pureStep_follow (s : State α) (f : Step α) : follow (pureStep s) f = f s := by
  simp only [pureStep, follow, collect]
  cases f s <;> simp

def runIndices (body : Nat → Step α) : List Nat → Step α
  | [], s => pureStep s
  | i :: is, s => follow (body i s) (runIndices body is)

theorem runIndices_congr (f g : Nat → Step α) (h : ∀ i, f i = g i) (is : List Nat) :
    runIndices f is = runIndices g is := by
  have heq : f = g := funext h
  rw [heq]

/-- Exactly the executable leaves of the existing syntax. Structural nodes are not leaf contracts. -/
def IsLeaf : QParamPPMAST → Prop
  | .gate _ | .rot _ | .meas _ _ | .measP _ _ | .frameP _ | .frameC _ |
      .prepMagic _ _ | .ppmRot _ _ _ _ _ _ _ _ | .parityC _ _ _ _ _ | .prepAutoCcz _ => True
  | _ => False

/-- Structural interpretation. Every executable leaf is delegated explicitly to the algebra. -/
def evalBody (leaf : LeafAlgebra α) (call : CallAlgebra α) (ctx : Context) :
    QParamPPMAST → Step α
  | .nop, s => pureStep s
  | .app a b, s => follow (evalBody leaf call ctx a s) (evalBody leaf call ctx b)
  | .cond dst body, s =>
      if s.records dst.reg (ctx.index dst.idx) then evalBody leaf call ctx body s else pureStep s
  | .condNot dst body, s =>
      if s.records dst.reg (ctx.index dst.idx) then pureStep s else evalBody leaf call ctx body s
  | .embed off body, s => evalBody leaf call (ctx.embedded off) body s
  | .ite pred a b, s =>
      if pred.eval ctx.env ctx.aenv then evalBody leaf call ctx a s else evalBody leaf call ctx b s
  | .forRange v lo hi body, s =>
      runIndices (fun i ↦ evalBody leaf call { ctx with env := (v, ctx.index lo + i) :: ctx.env }
        body) (List.range (ctx.index hi - ctx.index lo)) s
  | .forRangeH v lo hi body, s =>
      runIndices (fun i ↦ evalBody leaf call { ctx with env := (v, ctx.index lo + i) :: ctx.env }
        body) (List.range (ctx.index hi - ctx.index lo)) s
  | .forRangeDown v hi body, s =>
      runIndices (fun i ↦ evalBody leaf call { ctx with env := (v, i) :: ctx.env } body)
        (List.range (ctx.index hi)).reverse s
  | .call name args m, s => call ctx name args m s
  | p, s => leaf ctx p s

/-- The required compiler contracts are pointwise at leaves, including their records and errors. -/
def LeafAgreement (a b : LeafAlgebra α) : Prop :=
  ∀ ctx p, IsLeaf p → a ctx p = b ctx p

theorem evalBody_congr (a b : LeafAlgebra α) (ca cb : CallAlgebra α)
    (hleaf : LeafAgreement a b) (hcall : ∀ ctx name args m, ca ctx name args m = cb ctx name args m)
    (ctx : Context) (p : QParamPPMAST) : evalBody a ca ctx p = evalBody b cb ctx p := by
  induction p generalizing ctx with
  | nop => rfl
  | app p q ihp ihq => simp only [evalBody, ihp, ihq]
  | cond c p ih => simp only [evalBody, ih]
  | embed off p ih => exact ih _
  | ite pred p q ihp ihq => simp only [evalBody, ihp, ihq]
  | forRange v lo hi p ih => simp only [evalBody, ih]
  | forRangeH v lo hi p ih => simp only [evalBody, ih]
  | forRangeDown v hi p ih => simp only [evalBody, ih]
  | call name args m => exact hcall ctx name args m
  | gate g => exact hleaf ctx _ trivial
  | rot r => exact hleaf ctx _ trivial
  | meas q c => exact hleaf ctx _ trivial
  | measP ps c => exact hleaf ctx _ trivial
  | frameP ps => exact hleaf ctx _ trivial
  | frameC r => exact hleaf ctx _ trivial
  | prepMagic sp dst => exact hleaf ctx _ trivial
  | ppmRot ng ps exp magic al ah cl ch => exact hleaf ctx _ trivial
  | parityC v n src q dst => exact hleaf ctx _ trivial
  | prepAutoCcz a => exact hleaf ctx _ trivial
  | condNot c p ih => simp only [evalBody, ih]

/-- A fuel unit is consumed only when entering a resolved gadget body. Every other constructor,
including every loop iteration, uses the current call-depth budget. -/
def eval (leaf : LeafAlgebra α) (gadgets : PPMGadgetEnv) : Nat → Context → QParamPPMAST → Step α
  | 0, ctx, p => evalBody leaf (fun _ name _ _ _ ↦ .error (.callFuel name)) ctx p
  | fuel + 1, ctx, p => evalBody leaf (fun caller name args m s ↦
      match gadgets.find? (fun g ↦ g.name == name) with
      | none => .error (.missingGadget name)
      | some g =>
          if g.params.length = args.length then
            eval leaf gadgets fuel (caller.called g args m) g.body s
          else .error (.callArity name g.params.length args.length)) ctx p

/-- Local leaf contracts suffice for every program, parameter environment, runtime state and
finite call budget. This includes recursive gadgets up to that budget and their explicit errors. -/
theorem eval_congr (a b : LeafAlgebra α) (hleaf : LeafAgreement a b)
    (gadgets : PPMGadgetEnv) (fuel : Nat) (ctx : Context) (p : QParamPPMAST) :
    eval a gadgets fuel ctx p = eval b gadgets fuel ctx p := by
  induction fuel generalizing ctx p with
  | zero => exact evalBody_congr a b _ _ hleaf (by intros; rfl) ctx p
  | succ fuel ih =>
      apply evalBody_congr a b _ _ hleaf
      intro caller name args m
      funext s
      split
      · rfl
      · split
        · exact congrFun (ih _ _) s
        · rfl

/-- Every successful output branch satisfies the stated invariant. Errors remain explicit. -/
def Valid (inv : State α → Prop) : Result α → Prop
  | .error _ => True
  | .ok ss => ∀ s ∈ ss, inv s

/-- A local compiler contract supplies equality and preservation of the admissible state set.
It cannot assume that later code states satisfy an invariant without proving preservation. -/
def Related (inv : State α → Prop) (x y : Result α) : Prop := x = y ∧ Valid inv x

def StepContract (inv : State α → Prop) (a b : Step α) : Prop :=
  ∀ s, inv s → Related inv (a s) (b s)

theorem pureStep_contract (inv : State α → Prop) : StepContract inv pureStep pureStep := by
  intro s hs
  exact ⟨rfl, by simpa [pureStep, Valid] using! hs⟩

theorem collect_contract (inv : State α → Prop) (f g : Step α)
    (hfg : StepContract inv f g) (ss : List (State α))
    (hss : ∀ s ∈ ss, inv s) : Related inv (collect f ss) (collect g ss) := by
  induction ss with
  | nil => exact ⟨rfl, by simp [collect, Valid]⟩
  | cons s ss ih =>
      obtain ⟨heq, hvalid⟩ := hfg s (hss s (by simp))
      obtain ⟨htail, hvTail⟩ := ih (fun t ht ↦ hss t (by simp [ht]))
      simp only [collect, ← heq, ← htail]
      cases hf : f s with
      | error e => exact ⟨rfl, trivial⟩
      | ok out =>
          cases ht : collect f ss with
          | error e => exact ⟨rfl, trivial⟩
          | ok rest =>
              refine ⟨rfl, ?_⟩
              have ho : ∀ t ∈ out, inv t := by simpa [hf, Valid] using! hvalid
              have hr : ∀ t ∈ rest, inv t := by simpa [ht, Valid] using! hvTail
              intro t hmem
              rcases List.mem_append.mp hmem with h | h
              · exact ho t h
              · exact hr t h

theorem follow_contract (inv : State α → Prop) (x y : Result α) (f g : Step α)
    (hxy : Related inv x y) (hfg : StepContract inv f g) :
    Related inv (follow x f) (follow y g) := by
  obtain ⟨rfl, hx⟩ := hxy
  cases x with
  | error e => exact ⟨rfl, trivial⟩
  | ok ss => exact collect_contract inv f g hfg ss hx

theorem runIndices_contract (inv : State α → Prop) (f g : Nat → Step α)
    (hfg : ∀ i, StepContract inv (f i) (g i)) (is : List Nat) :
    StepContract inv (runIndices f is) (runIndices g is) := by
  induction is with
  | nil => exact pureStep_contract inv
  | cons i is ih =>
      intro s hs
      exact follow_contract inv _ _ _ _ (hfg i s hs) ih

def LeafContract (inv : State α → Prop) (a b : LeafAlgebra α) : Prop :=
  ∀ ctx p, IsLeaf p → StepContract inv (a ctx p) (b ctx p)

theorem evalBody_contract (inv : State α → Prop) (a b : LeafAlgebra α)
    (ca cb : CallAlgebra α) (hleaf : LeafContract inv a b)
    (hcall : ∀ ctx name args m, StepContract inv (ca ctx name args m) (cb ctx name args m))
    (ctx : Context) (p : QParamPPMAST) :
    StepContract inv (evalBody a ca ctx p) (evalBody b cb ctx p) := by
  induction p generalizing ctx with
  | nop => exact pureStep_contract inv
  | app p q ihp ihq =>
      intro s hs
      exact follow_contract inv _ _ _ _ (ihp ctx s hs) (ihq ctx)
  | cond c p ih =>
      intro s hs
      simp only [evalBody]
      split
      · exact ih ctx s hs
      · exact pureStep_contract inv s hs
  | embed off p ih => exact ih _
  | ite pred p q ihp ihq =>
      intro s hs
      simp only [evalBody]
      split
      · exact ihp ctx s hs
      · exact ihq ctx s hs
  | forRange v lo hi p ih => exact runIndices_contract inv _ _ (fun _ ↦ ih _) _
  | forRangeH v lo hi p ih => exact runIndices_contract inv _ _ (fun _ ↦ ih _) _
  | forRangeDown v hi p ih => exact runIndices_contract inv _ _ (fun _ ↦ ih _) _
  | call name args m => exact hcall ctx name args m
  | gate g => exact hleaf ctx _ trivial
  | rot r => exact hleaf ctx _ trivial
  | meas q c => exact hleaf ctx _ trivial
  | measP ps c => exact hleaf ctx _ trivial
  | frameP ps => exact hleaf ctx _ trivial
  | frameC r => exact hleaf ctx _ trivial
  | prepMagic sp dst => exact hleaf ctx _ trivial
  | ppmRot ng ps exp magic al ah cl ch => exact hleaf ctx _ trivial
  | parityC v n src q dst => exact hleaf ctx _ trivial
  | prepAutoCcz a => exact hleaf ctx _ trivial
  | condNot c p ih =>
      intro s hs
      simp only [evalBody]
      split
      · exact pureStep_contract inv s hs
      · exact ih ctx s hs

/-- The admissible-state version of compositional correctness: every local contract proves
both its branch instrument and preservation, so the premises remain available after sequencing,
measurement-controlled branches, loops, and finite-fuel gadget calls. -/
theorem eval_contract (inv : State α → Prop) (a b : LeafAlgebra α)
    (hleaf : LeafContract inv a b) (gadgets : PPMGadgetEnv) (fuel : Nat)
    (ctx : Context) (p : QParamPPMAST) :
    StepContract inv (eval a gadgets fuel ctx p) (eval b gadgets fuel ctx p) := by
  induction fuel generalizing ctx p with
  | zero =>
      apply evalBody_contract inv a b _ _ hleaf
      intro _ _ _ _ _ _
      exact ⟨rfl, trivial⟩
  | succ fuel ih =>
      apply evalBody_contract inv a b _ _ hleaf
      intro caller name args m s hs
      split
      · exact ⟨rfl, trivial⟩
      · split
        · exact ih _ _ s hs
        · exact ⟨rfl, trivial⟩

section Density

variable {d : Type*} [Fintype d] [DecidableEq d]

abbrev Density (d : Type*) := Matrix d d ℂ

/-- The checked local surgery descriptor supplies these mathematical parameters. Earlier
connection/bare outcomes are summed internally before either public outcome branch is returned. -/
structure SurgeryPlan (d : Type*) where
  observable : Density d
  parents : List (Density d)
  parentRounds : Nat
  precedingRounds : Nat

def SurgeryPlan.ValidFor (plan : SurgeryPlan d) (ρ : Density d) : Prop :=
  plan.observable.conjTranspose = plan.observable ∧ plan.observable * plan.observable = 1 ∧
    ∀ S ∈ plan.parents, S.conjTranspose = S ∧ S * ρ = ρ ∧ ρ * S = ρ ∧
      S * plan.observable = plan.observable * S

/-- The nondestructive measurement output records its outcome and retains the projected density
matrix on the same data space, including any entangled spectator factors. -/
def measuredState (s : State (Density d)) (reg : CReg) (i : Nat) (b : Bool)
    (ρ : Density d) : State (Density d) := { s.write reg i b with quantum := ρ }

noncomputable def sourceMeasurement (plan : SurgeryPlan d) (reg : CReg) (i : Nat) :
    Step (Density d) := fun s ↦ .ok ([false, true].map fun b ↦
      measuredState s reg i b (projHalf plan.observable b * s.quantum * projHalf plan.observable b))

noncomputable def surgeryMeasurement (plan : SurgeryPlan d) (reg : CReg) (i : Nat) :
    Step (Density d) := fun s ↦ .ok ([false, true].map fun b ↦
      measuredState s reg i b (runRepeatedThenParents
        (List.replicate plan.parentRounds plan.parents).flatten plan.precedingRounds
        plan.observable s.quantum b))

/-- Equality includes both public branch records, rather than merely the sum of their states. -/
theorem surgeryMeasurement_eq_source (plan : SurgeryPlan d) (reg : CReg) (i : Nat)
    (s : State (Density d)) (h : plan.ValidFor s.quantum) :
    surgeryMeasurement plan reg i s = sourceMeasurement plan reg i s := by
  unfold surgeryMeasurement sourceMeasurement
  congr 1
  apply List.map_congr_left
  intro b _
  rw [runRepeatedThenParentRounds_eq_source plan.parents plan.parentRounds
    plan.precedingRounds plan.observable s.quantum h.1 h.2.1 b h.2.2]

/-- This contract separates local instrument correctness from the invariant-preservation
obligation needed by composition. Neither is assumed for the entire program. -/
theorem measurement_contract (inv : State (Density d) → Prop) (plan : SurgeryPlan d)
    (reg : CReg) (i : Nat)
    (hvalid : ∀ s, inv s → plan.ValidFor s.quantum)
    (hpreserve : ∀ s, inv s → ∀ b, inv (measuredState s reg i b
      (projHalf plan.observable b * s.quantum * projHalf plan.observable b))) :
    StepContract inv (sourceMeasurement plan reg i) (surgeryMeasurement plan reg i) := by
  intro s hs
  refine ⟨(surgeryMeasurement_eq_source plan reg i s (hvalid s hs)).symm, ?_⟩
  intro t ht
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp ht
  exact hpreserve s hs b

/-- An example of the needed invariant: a density matrix is in the +1 space of each parent
check on both sides. It imposes no product-state restriction on spectators. -/
def CodeSpace (checks : List (Density d)) (s : State (Density d)) : Prop :=
  ∀ S ∈ checks, S * s.quantum = s.quantum ∧ s.quantum * S = s.quantum

theorem measuredState_preserves_codespace (checks : List (Density d)) (P : Density d)
    (s : State (Density d)) (reg : CReg) (i : Nat) (b : Bool)
    (hs : CodeSpace checks s) (hcomm : ∀ S ∈ checks, S * P = P * S) :
    CodeSpace checks (measuredState s reg i b (projHalf P b * s.quantum * projHalf P b)) := by
  intro S hS
  exact source_branch_stabilized P S s.quantum b (hs S hS).1 (hs S hS).2 (hcomm S hS)

/-- A checked local plan can be plugged in at either source measurement constructor.
Every other executable leaf remains a separate, explicit interpretation obligation. -/
noncomputable def densityLeaves
    (resolve : Context → List PFactorS → Except Error (SurgeryPlan d))
    (measurement : SurgeryPlan d → CReg → Nat → Step (Density d))
    (other : LeafAlgebra (Density d)) : LeafAlgebra (Density d) := fun ctx p s ↦
  match p with
  | .meas q c => match resolve ctx [⟨q, .z, .q⟩] with
    | .error e => .error e
    | .ok plan => measurement plan .c (ctx.index c) s
  | .measP ps dst => match resolve ctx ps with
    | .error e => .error e
    | .ok plan => measurement plan dst.reg (ctx.index dst.idx) s
  | _ => other ctx p s

theorem densityLeaves_contract (inv : State (Density d) → Prop)
    (resolve : Context → List PFactorS → Except Error (SurgeryPlan d))
    (otherSource otherTarget : LeafAlgebra (Density d))
    (hother : LeafContract inv otherSource otherTarget)
    (hmeasure : ∀ ctx ps plan, resolve ctx ps = .ok plan → ∀ reg i,
      StepContract inv (sourceMeasurement plan reg i) (surgeryMeasurement plan reg i)) :
    LeafContract inv (densityLeaves resolve sourceMeasurement otherSource)
      (densityLeaves resolve surgeryMeasurement otherTarget) := by
  intro ctx p hp
  cases p <;> try { exact hother ctx _ hp }
  case meas q c =>
    intro s hs
    simp only [densityLeaves]
    cases hr : resolve ctx [⟨q, .z, .q⟩] with
    | error e => exact ⟨rfl, trivial⟩
    | ok plan => exact hmeasure ctx _ plan hr .c (ctx.index c) s hs
  case measP ps dst =>
    intro s hs
    simp only [densityLeaves]
    cases hr : resolve ctx ps with
    | error e => exact ⟨rfl, trivial⟩
    | ok plan => exact hmeasure ctx ps plan hr dst.reg (ctx.index dst.idx) s hs

/-- Pointwise checked surgery plans, plus contracts for the remaining leaves, give a
branch-sensitive whole-program refinement of the original parametric PPM program. -/
theorem eval_density_surgery (inv : State (Density d) → Prop)
    (resolve : Context → List PFactorS → Except Error (SurgeryPlan d))
    (otherSource otherTarget : LeafAlgebra (Density d))
    (hother : LeafContract inv otherSource otherTarget)
    (hmeasure : ∀ ctx ps plan, resolve ctx ps = .ok plan → ∀ reg i,
      StepContract inv (sourceMeasurement plan reg i) (surgeryMeasurement plan reg i))
    (gadgets : PPMGadgetEnv) (fuel : Nat) (ctx : Context) (p : QParamPPMAST) :
    StepContract inv (eval (densityLeaves resolve sourceMeasurement otherSource) gadgets fuel ctx p)
      (eval (densityLeaves resolve surgeryMeasurement otherTarget) gadgets fuel ctx p) :=
  eval_contract inv _ _ (densityLeaves_contract inv resolve otherSource otherTarget hother hmeasure)
    gadgets fuel ctx p

/-- A concrete codespace instantiation discharges the measurement contracts from algebraic
conditions on each resolved plan. Other operations (including magic preparation and symbolic
rotation) still require their own local contracts and are never erased. -/
theorem eval_density_surgery_codespace (checks : List (Density d))
    (resolve : Context → List PFactorS → Except Error (SurgeryPlan d))
    (otherSource otherTarget : LeafAlgebra (Density d))
    (hother : LeafContract (CodeSpace checks) otherSource otherTarget)
    (hplans : ∀ ctx ps plan, resolve ctx ps = .ok plan →
      plan.observable.conjTranspose = plan.observable ∧ plan.observable * plan.observable = 1 ∧
      (∀ S ∈ plan.parents, S ∈ checks ∧ S.conjTranspose = S) ∧
      ∀ S ∈ checks, S * plan.observable = plan.observable * S)
    (gadgets : PPMGadgetEnv) (fuel : Nat) (ctx : Context) (p : QParamPPMAST) :
    StepContract (CodeSpace checks)
      (eval (densityLeaves resolve sourceMeasurement otherSource) gadgets fuel ctx p)
      (eval (densityLeaves resolve surgeryMeasurement otherTarget) gadgets fuel ctx p) := by
  apply eval_density_surgery (CodeSpace checks) resolve otherSource otherTarget hother
  intro caller ps plan hresolve reg i
  obtain ⟨hherm, hinv, hparents, hcomm⟩ := hplans caller ps plan hresolve
  apply measurement_contract
  · intro s hs
    refine ⟨hherm, hinv, ?_⟩
    intro S hS
    obtain ⟨hmem, hHermS⟩ := hparents S hS
    exact ⟨hHermS, (hs S hmem).1, (hs S hmem).2, hcomm S hmem⟩
  · intro s hs b
    exact measuredState_preserves_codespace checks plan.observable s reg i b hs hcomm

/-- Source measurement semantics depends only on the source observable, without referring to
a target surgery descriptor. The unused resource fields are deliberately empty here. -/
def sourcePlan (P : Density d) : SurgeryPlan d := ⟨P, [], 0, 0⟩

noncomputable def observableLeaves
    (source : Context → List PFactorS → Except Error (Density d))
    (other : LeafAlgebra (Density d)) : LeafAlgebra (Density d) :=
  densityLeaves (fun ctx ps ↦ (source ctx ps).map sourcePlan) sourceMeasurement other

/-- The source Pauli interpretation and the target plan resolver must agree on observables
and errors. This is a pointwise checker obligation, not an assumed whole-program equality. -/
theorem observableLeaves_eq
    (source : Context → List PFactorS → Except Error (Density d))
    (target : Context → List PFactorS → Except Error (SurgeryPlan d))
    (hresolve : ∀ ctx ps, source ctx ps = (target ctx ps).map SurgeryPlan.observable)
    (other : LeafAlgebra (Density d)) :
    observableLeaves source other = densityLeaves target sourceMeasurement other := by
  funext ctx p s
  cases p <;> try rfl
  case meas q c =>
    simp only [observableLeaves, densityLeaves, hresolve]
    cases target ctx [⟨q, .z, .q⟩] <;> rfl
  case measP ps dst =>
    simp only [observableLeaves, densityLeaves, hresolve]
    cases target ctx ps <;> rfl

/-- A bridge with independent source and target interpretations. An output checker must
establish `hresolve` from the actual source factors and emitted target descriptors, and prove
each target plan's algebraic conditions. Composition then handles the original program's full
control structure. Successful execution/fuel sufficiency is a separate obligation. -/
theorem eval_checked_density_surgery (checks : List (Density d))
    (source : Context → List PFactorS → Except Error (Density d))
    (target : Context → List PFactorS → Except Error (SurgeryPlan d))
    (hresolve : ∀ ctx ps, source ctx ps = (target ctx ps).map SurgeryPlan.observable)
    (otherSource otherTarget : LeafAlgebra (Density d))
    (hother : LeafContract (CodeSpace checks) otherSource otherTarget)
    (hplans : ∀ ctx ps plan, target ctx ps = .ok plan →
      plan.observable.conjTranspose = plan.observable ∧ plan.observable * plan.observable = 1 ∧
      (∀ S ∈ plan.parents, S ∈ checks ∧ S.conjTranspose = S) ∧
      ∀ S ∈ checks, S * plan.observable = plan.observable * S)
    (gadgets : PPMGadgetEnv) (fuel : Nat) (ctx : Context) (p : QParamPPMAST) :
    StepContract (CodeSpace checks)
      (eval (observableLeaves source otherSource) gadgets fuel ctx p)
      (eval (densityLeaves target surgeryMeasurement otherTarget) gadgets fuel ctx p) := by
  rw [observableLeaves_eq source target hresolve otherSource]
  exact eval_density_surgery_codespace checks target otherSource otherTarget hother hplans
    gadgets fuel ctx p

end Density

#verify_clean State.write_other_register
#verify_clean evalBody_congr
#verify_clean eval_congr
#verify_clean eval_contract
#verify_clean surgeryMeasurement_eq_source
#verify_clean measuredState_preserves_codespace
#verify_clean eval_density_surgery
#verify_clean eval_density_surgery_codespace
#verify_clean eval_checked_density_surgery

end FormalRV.QParamPPM.Instrument
