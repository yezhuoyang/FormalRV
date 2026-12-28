import FormalRV.Compile.Admission.QecFamilyScope

/-!
# Scalar scope on the original QEC syntax

This module checks scalar scope on the original QEC syntax, before arithmetic simplification or
erasure. Every statement payload and every syntactic body is checked: `check` is sound and complete
for the predicate `Scoped` (`check_sound`, `check_complete`), a scoped statement evaluates the same
under agreeing environments (`eval_congr`, `statement_eval_congr`), and `checkFile` gives `Scoped`
for the program and every declared gadget body (`checked_program`, `checked_gadget`,
`every_declared_body`). Table availability, numeric operand bounds and historical allocation
uniqueness are separate obligations.
-/

namespace FormalRV.Compile.QecScalarScope
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)

def closed (scope : List String) : IdxExpr → Bool
  | .lit _ => true
  | .var name => scope.contains name
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .pow a b =>
      closed scope a && closed scope b
  | .arr _ i | .tableMax _ i => closed scope i
  | .ifLt x y a b => closed scope x && closed scope y && closed scope a && closed scope b
  | .recBand lo hi st => closed scope lo && closed scope hi && closed scope st

theorem eval_congr {scope : List String} {e : IdxExpr} (accepted : closed scope e = true)
    (a b : String → Nat) (arrays : FormalRV.Core.Symbolic.ArrEnv)
    (agree : ∀ name ∈ scope, a name = b name) : e.eval a arrays = e.eval b arrays := by
  induction e with
  | var name => exact agree name (by simpa [closed] using accepted)
  | _ => simp_all [closed, nexpr_eval]

def band (b : Band) : List IdxExpr := [b.lo, b.hi]
def factor (f : LFactor) : List IdxExpr := [f.patch, f.logical]
def target (t : LTarget) : List IdxExpr := t.flatMap factor
def selector : CSel → List IdxExpr
  | .seam => [] | .bits _ b _ => band b | .src _ i => [i] | .not s => selector s
def selectors (ss : List CSel) : List IdxExpr := ss.flatMap selector
def optional {α : Type} (f : α → List IdxExpr) (x : Option α) : List IdxExpr :=
  x.toList.flatMap f

def statement : Stmt → List IdxExpr
  | .alloc _ b | .prepPlus b | .prepState _ b => band b
  | .request (.cells sites) => sites.flatMap (fun (a, b) ↦ [a, b])
  | .request (.rect a b c) => [a, b, c]
  | .mergeOp t m => target t ++ optional
      (fun m ↦ band m.manc ++ band m.mcheckAnc ++ band m.mout) m
  | .condMerge s a b => selectors s ++ target a ++ target b
  | .mergeBatch ts => ts.flatMap target
  | .extract r s => r :: optional (fun s ↦ [s.eblk.blk, s.eblk.log] ++ band s.edst ++
      optional band s.eanc ++ optional target s.eparents) s
  | .split s => optional (fun s ↦ target s.yields) s
  | .release => []
  | .decode r b => r :: optional (fun (_, b) ↦ band b) b
  | .magic _ n b => n :: optional band b
  | .frame t => target t
  | .condFrame s t => selectors s ++ target t
  | .measLogical f b => factor f ++ band b
  | .ppmRot r => [r.rexp, r.rmagic, r.rrounds] ++ target r.raxis ++ band r.ranc ++ band r.rbits
  | .storeSrc _ i s => i :: selectors [s]
  | .transversal _ bs => target bs

def expressions (scope : List String) (es : List IdxExpr) : Bool := es.all (closed scope)
def totals (t : Totals) : List IdxExpr := [t.tBits, t.tAnc, t.tQubits]
def extents (fs : List Formal) : List IdxExpr :=
  fs.filterMap (fun f ↦ match f with | .idx _ => none | .fam _ count _ => some count)

def check (gadgets : List Gadget) (scope : List String) : Prog → Bool
  | .skip => true
  | .stmt s => expressions scope (statement s)
  | .seq a b => check gadgets scope a && check gadgets scope b
  | .guard ss b => expressions scope (selectors ss) && check gadgets scope b
  | .forRange v lo hi b => !scope.contains v && expressions scope [lo, hi] &&
      check gadgets (v :: scope) b
  | .call name args => match gadgets.find? (fun g ↦ g.gname == name) with
      | none => false
      | some g => match QecFamilyScope.project g.gformals args with
          | none => false
          | some bindings => expressions scope (bindings.map Prod.snd)

inductive Scoped (gadgets : List Gadget) : List String → Prog → Prop
  | skip {scope} : Scoped gadgets scope .skip
  | stmt {scope s} (accepted : expressions scope (statement s) = true) :
      Scoped gadgets scope (.stmt s)
  | seq {scope a b} (left : Scoped gadgets scope a) (right : Scoped gadgets scope b) :
      Scoped gadgets scope (.seq a b)
  | guard {scope ss b} (reads : expressions scope (selectors ss) = true)
      (body : Scoped gadgets scope b) : Scoped gadgets scope (.guard ss b)
  | loop {scope v lo hi b} (fresh : scope.contains v = false)
      (bounds : expressions scope [lo, hi] = true) (body : Scoped gadgets (v :: scope) b) :
      Scoped gadgets scope (.forRange v lo hi b)
  | call {scope name args g bindings}
      (found : gadgets.find? (fun g ↦ g.gname == name) = some g)
      (projected : QecFamilyScope.project g.gformals args = some bindings)
      (actuals : expressions scope (bindings.map Prod.snd) = true) :
      Scoped gadgets scope (.call name args)

theorem check_sound {gadgets : List Gadget} {scope : List String} {p : Prog}
    (accepted : check gadgets scope p = true) : Scoped gadgets scope p := by
  induction p generalizing scope with
  | skip => exact .skip
  | stmt s => exact .stmt accepted
  | seq a b ia ib =>
      exact .seq (ia (Bool.and_eq_true_iff.mp accepted).1)
        (ib (Bool.and_eq_true_iff.mp accepted).2)
  | guard ss b ih =>
      exact .guard (Bool.and_eq_true_iff.mp accepted).1
        (ih (Bool.and_eq_true_iff.mp accepted).2)
  | forRange v lo hi b ih =>
      simp only [check, Bool.and_eq_true, Bool.not_eq_true'] at accepted
      exact .loop accepted.1.1 accepted.1.2 (ih accepted.2)
  | call name args =>
      unfold check at accepted
      split at accepted
      · contradiction
      · rename_i g found
        split at accepted
        · contradiction
        · exact .call found (by assumption) accepted

theorem check_complete {gadgets : List Gadget} {scope : List String} {p : Prog}
    (valid : Scoped gadgets scope p) : check gadgets scope p = true := by
  induction valid with
  | skip => rfl
  | stmt accepted => exact accepted
  | seq _ _ ia ib => simp [check, ia, ib]
  | guard reads _ ih => simp [check, reads, ih]
  | loop fresh bounds _ ih =>
      simp only [check, fresh, Bool.not_false, Bool.true_and, bounds, ih]
  | call found projected actuals => simp [check, found, projected, actuals]

def signature (scope : List String) (fs : List Formal) : Bool :=
  decide ((fs.map QecCallProjection.formalName).Nodup) && expressions scope (extents fs)

def gadget (globals : List String) (gadgets : List Gadget) (g : Gadget) : Bool :=
  let scope := QecCallProjection.scalarNames g.gformals ++ globals
  signature scope g.gformals && expressions scope (totals g.gtotals) && check gadgets scope g.gbody

def checkFile (file : File) : Bool :=
  decide file.params.Nodup && decide ((file.witness.map Prod.fst).Nodup) &&
    (file.witness.map Prod.fst).all file.params.contains &&
    decide ((file.gadgets.map Gadget.gname).Nodup) &&
    file.gadgets.all (gadget file.params file.gadgets) &&
    signature file.params file.progFormals &&
    (QecCallProjection.scalarNames file.progFormals).all file.params.contains &&
    expressions file.params (totals file.ftotals ++ file.progQ.toList ++
      file.progC.toList ++ file.progAnc.toList) && check file.gadgets file.params file.body

theorem checked_program {file : File} (accepted : checkFile file = true) :
    Scoped file.gadgets file.params file.body :=
  check_sound (Bool.and_eq_true_iff.mp accepted).2

theorem checked_gadget {file : File} (accepted : checkFile file = true)
    {g : Gadget} (member : g ∈ file.gadgets) :
    Scoped file.gadgets (QecCallProjection.scalarNames g.gformals ++ file.params) g.gbody := by
  simp only [checkFile, Bool.and_eq_true] at accepted
  have localCheck := List.all_eq_true.mp accepted.1.1.1.1.2 g member
  exact check_sound (Bool.and_eq_true_iff.mp localCheck).2

theorem statement_eval_congr {scope : List String} {s : Stmt}
    (accepted : expressions scope (statement s) = true) {e : IdxExpr}
    (member : e ∈ statement s) (a b : String → Nat) (arrays : FormalRV.Core.Symbolic.ArrEnv)
    (agree : ∀ name ∈ scope, a name = b name) : e.eval a arrays = e.eval b arrays :=
  eval_congr (List.all_eq_true.mp accepted e member) a b arrays agree

theorem every_declared_body {file : File} (accepted : checkFile file = true) :
    Scoped file.gadgets file.params file.body ∧
      ∀ g ∈ file.gadgets,
        Scoped file.gadgets (QecCallProjection.scalarNames g.gformals ++ file.params) g.gbody :=
  ⟨checked_program accepted, fun _ member ↦ checked_gadget accepted member⟩

#verify_clean eval_congr
#verify_clean check_sound
#verify_clean check_complete
#verify_clean checked_program
#verify_clean checked_gadget
#verify_clean statement_eval_congr
#verify_clean every_declared_body
end FormalRV.Compile.QecScalarScope
