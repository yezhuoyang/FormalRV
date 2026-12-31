import FormalRV.QParamSpec.Hoare.KetTactic
import FormalRV.QParamSpec.FromProg
import FormalRV.QParam.Elab.Rules
import FormalRV.Shor.Program.GateLangLower

/-!
# A `.prog` program as a command on kets

`ket_program name : dim := circuit at sizes` reads an unrolled circuit of the source language into a
command `name` built from gates, `measureInto` and `onRecord`, for the tactic `kets`. It also proves
`name_is_program`: the command that the language's own lowering `Circ.toBaseCom` gives for the
circuit has the same meaning as `name`. So a triple about `name` is a triple about the program
(`Does.of`).

The records follow the qubits: record `c[j]` of a program on `n` qubits is wire `n + j`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Core
open FormalRV.Core.BaseCom (c_eval)

variable {dim : Nat}

/-- Two commands with the same meaning. -/
def Same (C D : BaseCom dim) : Prop := ∀ ρ, c_eval C ρ = c_eval D ρ

namespace Same

variable {C C' D D' : BaseCom dim}

theorem refl (C : BaseCom dim) : Same C C := fun _ ↦ rfl

theorem seq (h₁ : Same C C') (h₂ : Same D D') : Same (Com.useq C D) (Com.useq C' D') := fun ρ ↦ by
  rw [BaseCom.c_eval_useq, BaseCom.c_eval_useq, h₁, h₂]

theorem skipLeft (h₁ : Same C Com.cskip) (h₂ : Same D D') : Same (Com.useq C D) D' := fun ρ ↦ by
  rw [BaseCom.c_eval_useq, h₁, h₂]; rfl

theorem skipRight (h₁ : Same C C') (h₂ : Same D Com.cskip) : Same (Com.useq C D) C' := fun ρ ↦ by
  rw [BaseCom.c_eval_useq, h₂]; exact h₁ ρ

theorem onRecord {r : Nat} (h : Same C C') :
    Same (Com.meas r C Com.cskip) (Hoare.onRecord r C') := fun ρ ↦ by
  rw [Hoare.onRecord, BaseCom.c_eval_meas, BaseCom.c_eval_meas, h]

/-- What is proved about a command holds for every command with the same meaning. -/
theorem triple {P Q : Predicate dim} (h : Same C D) (t : {{ P }} D {{ Q }}) : {{ P }} C {{ Q }} :=
  Triple.of_eval_eq h t

end Same

/-- The triple of a lowered program: the lowering gives a command, and the command satisfies it. -/
def Does (lowered : Option (BaseCom dim)) (P Q : Predicate dim) : Prop :=
  ∃ C, lowered = some C ∧ Triple P C Q

theorem Does.of {lowered : Option (BaseCom dim)} {D : BaseCom dim} {P Q : Predicate dim}
    (read : ∃ C, lowered = some C ∧ Same C D) (t : {{ P }} D {{ Q }}) : Does lowered P Q :=
  let ⟨C, h, same⟩ := read
  ⟨C, h, same.triple t⟩

namespace Kets

open Lean Meta Elab Term Command
open FormalRV.QParam FormalRV.QParam.GateLang

/-- A command as the lowering writes it, the same one without idle steps (`none` if nothing is
left), and the proof that the two have the same meaning. -/
structure Reading where
  raw : Expr
  tidy : Option Expr
  same : Expr

/-- Read a circuit whose loops and calls are unrolled. -/
partial def readCircuit (dim : Expr) (sizes : VarEnv) (circuit : Circ) (shift : Nat) :
    MetaM Reading := do
  let skip := mkApp2 (mkConst ``Com.cskip) (mkConst ``BaseUnitary) dim
  let atom (raw : Expr) : MetaM Reading := do
    return { raw, tidy := some raw, same := ← mkAppM ``Same.refl #[raw] }
  let gate (name : Name) (args : Array Expr) : MetaM Reading := do
    atom (← mkAppM ``Com.embedU #[mkAppN (mkConst name) (#[dim] ++ args)])
  let wire (q : GExpr) : Expr := mkNatLit (shift + q.eval sizes [])
  let number (k : GExpr) : Expr := mkNatLit (k.eval sizes [])
  match circuit with
  | .skip => return { raw := skip, tidy := none, same := ← mkAppM ``Same.refl #[skip] }
  | .X q => gate ``BaseUCom.X #[wire q]
  | .H q => gate ``BaseUCom.H #[wire q]
  | .CX a b => gate ``BaseUCom.CNOT #[wire a, wire b]
  | .CCX a b c => gate ``BaseUCom.CCX #[wire a, wire b, wire c]
  | .Rz q k => gate ``Hoare.phase #[wire q, number k]
  | .ctrl a (.Rz b k) => gate ``Hoare.cphase #[wire a, wire b, number k]
  | .measure q c => atom (mkApp3 (mkConst ``Hoare.measureInto) dim (wire q) (number c))
  | .cif c body =>
      let inner ← readCircuit dim sizes body shift
      let branch := inner.tidy.getD skip
      return {
        raw := mkAppN (mkConst ``Com.meas) #[mkConst ``BaseUnitary, dim, number c, inner.raw, skip]
        tidy := some (mkApp3 (mkConst ``Hoare.onRecord) dim (number c) branch)
        same := ← mkAppOptM ``Same.onRecord #[dim, inner.raw, branch, number c, inner.same] }
  | .embed o body => readCircuit dim sizes body (shift + o.eval sizes [])
  | .ite p yes no => readCircuit dim sizes (if p.eval sizes [] then yes else no) shift
  | .seq a b =>
      let one ← readCircuit dim sizes a shift
      let two ← readCircuit dim sizes b shift
      let raw ← mkAppM ``Com.useq #[one.raw, two.raw]
      let result (tidy : Option Expr) (rule : Name) : MetaM Reading := do
        let claim := mkApp3 (mkConst ``Same) dim raw (tidy.getD skip)
        let same ← mkExpectedTypeHint (← mkAppM rule #[one.same, two.same]) claim
        return { raw, tidy, same }
      match one.tidy, two.tidy with
      | none, _ => result two.tidy ``Same.skipLeft
      | _, none => result one.tidy ``Same.skipRight
      | some x, some y => result (some (← mkAppM ``Com.useq #[x, y])) ``Same.seq
  | .call name _ _ | .prim name _ =>
      throwError "`{name}` has no body, so there is no ket after it"
  | .ctrl .. => throwError "a controlled block is followed on kets only if it is one `Rz`"
  | _ => throwError "a loop of this program is not unrolled"

/-- The value of a closed term; only the search for the command uses it, and the kernel checks what
is found. -/
unsafe def valueUnsafe (α : Type) (type : Name) (e : Expr) : MetaM α := evalExpr α (mkConst type) e

@[implemented_by valueUnsafe]
opaque value (α : Type) (type : Name) (e : Expr) : MetaM α

/-- `ket_program name : dim := circuit at sizes` defines the command `name` of a circuit on `dim`
wires, and proves `name_is_program`. -/
syntax (name := ketProgram)
  "ket_program " ident " : " num " := " term:max " at " term:max : command

@[command_elab ketProgram, inherit_doc ketProgram]
def elabKetProgram : CommandElab := fun stx ↦ do
  let `(ket_program $name : $dim := $circuit at $sizes) := stx | throwUnsupportedSyntax
  liftTermElabM do
    let lowered ← elabTermAndSynthesize (← `(Circ.toBaseCom [] $dim $circuit $sizes 0)) none
    let #[_, width, circuit, sizes, _] := lowered.getAppArgs | throwUnsupportedSyntax
    let found ← readCircuit width (← value VarEnv ``VarEnv sizes) (← value Circ ``Circ circuit) 0
    let command := found.tidy.getD (mkApp2 (mkConst ``Com.cskip) (mkConst ``BaseUnitary) width)
    let type ← inferType command
    let full := (← getCurrNamespace) ++ name.getId
    addDecl <| .defnDecl <| ← mkDefinitionValInferringUnsafe full [] type command .abbrev
    setReducibleAttribute full
    let claim ← withLocalDeclD `C type fun C ↦ do
      let equation ← mkEq lowered (← mkAppM ``Option.some #[C])
      mkLambdaFVars #[C] <| mkAnd equation (mkApp3 (mkConst ``Same) width C (mkConst full))
    let proof ← mkAppOptM ``Exists.intro #[type, claim, found.raw,
      ← mkAppM ``And.intro #[← mkEqRefl lowered, found.same]]
    addDecl <| .thmDecl {
      name := full.appendAfter "_is_program", levelParams := []
      type := ← mkAppM ``Exists #[claim], value := proof }

end Kets

end FormalRV.QParamSpec.Hoare
