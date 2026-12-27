import FormalRV.QParamPPM.Instrument
import FormalRV.Verifier.ProofGate

/-!
# The clone pass: soundness

OCaml: `compiler/lib/qppm_passes/clone_by_family.ml` (`Lower_passes.compile`, automatic under a layout).

A gadget that two code families need is copied, once per family, under new names `g__F`, and each
call site is sent to the copy of its own family.  Every copy has its source's parameters and its
source's body (with its own calls renamed in turn).  This is an α-renaming of the gadget library:

* `origin` sends a name of the cloned library to the name it stands for (`origin (g__F) = g`, the
  identity on every other name);
* `eraseCalls origin p` renames every call of `p` through `origin`: the program the clone pass'
  output stands for, in the source library;
* `LibRel origin src tgt`: a name resolves in the cloned library `tgt` exactly when its origin
  resolves in `src`, and then to a gadget with the same parameters whose body renames, through
  `origin`, to the source's body.

`eval_rename`: the evaluation of a program under the cloned library is the evaluation of its
renaming under the source library, except that an error names a gadget by its origin.  The
site-dependent choice of the copy (which family a call needs) is not part of the statement: any
program that renames to the source program under `origin` is covered, whatever picked its copies.

The error names are mapped by `Error.rename`.  The leaf algebra is a hypothesis: its errors carry
no gadget name (`LeafNoName`); gadget errors arise only at calls.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace FormalRV.Compile.Passes.ClonePass

open FormalRV.QParamPPM FormalRV.QParamPPM.Instrument

variable {α : Type*}

/-- An error names a gadget by its origin. -/
def Error.rename (o : String → String) : Error → Error
  | .callFuel n => .callFuel (o n)
  | .missingGadget n => .missingGadget (o n)
  | .callArity n a b => .callArity (o n) a b
  | e => e

def Result.rename (o : String → String) : Result α → Result α
  | .error e => .error (Error.rename o e)
  | .ok l => .ok l

/-- Every call of a body, renamed through `origin`. -/
def eraseCalls (o : String → String) : QParamPPMAST → QParamPPMAST
  | .app a b => .app (eraseCalls o a) (eraseCalls o b)
  | .cond d b => .cond d (eraseCalls o b)
  | .condNot d b => .condNot d (eraseCalls o b)
  | .embed off b => .embed off (eraseCalls o b)
  | .ite c a b => .ite c (eraseCalls o a) (eraseCalls o b)
  | .forRange v lo hi b => .forRange v lo hi (eraseCalls o b)
  | .forRangeH v lo hi b => .forRangeH v lo hi (eraseCalls o b)
  | .forRangeDown v hi b => .forRangeDown v hi (eraseCalls o b)
  | .call n args m => .call (o n) args m
  | p => p

/-- The library relation: names resolve together, to gadgets of one signature whose bodies rename. -/
def LibRel (o : String → String) (src tgt : PPMGadgetEnv) : Prop :=
  ∀ n, match tgt.find? (fun g ↦ g.name == n), src.find? (fun g ↦ g.name == o n) with
    | none, none => True
    | some g', some g => g'.params = g.params ∧ g.body = eraseCalls o g'.body
    | _, _ => False

/-- The leaf algebra raises no error that names a gadget. -/
def LeafNoName (o : String → String) (leaf : LeafAlgebra α) : Prop :=
  ∀ ctx p s, Result.rename o (leaf ctx p s) = leaf ctx p s

theorem collect_rename (o : String → String) (f : Step α) (ss : List (State α)) :
    Result.rename o (collect f ss) = collect (fun s ↦ Result.rename o (f s)) ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
      have ih' : collect (fun s ↦ Result.rename o (f s)) ss = Result.rename o (collect f ss) :=
        ih.symm
      cases hf : f s with
      | error e =>
          have hg : Result.rename o (f s) = .error (Error.rename o e) := by rw [hf]; rfl
          simp only [collect, hf, hg]
          rfl
      | ok out =>
          have hg : Result.rename o (f s) = .ok out := by rw [hf]; rfl
          cases hc : collect f ss with
          | error e' =>
              have hc' : collect (fun s ↦ Result.rename o (f s)) ss = .error (Error.rename o e') := by
                rw [ih', hc]; rfl
              simp only [collect, hf, hc, hg, hc']
              rfl
          | ok rest =>
              have hc' : collect (fun s ↦ Result.rename o (f s)) ss = .ok rest := by
                rw [ih', hc]; rfl
              simp only [collect, hf, hc, hg, hc']
              rfl

theorem follow_rename (o : String → String) (xs : Result α) (f : Step α) :
    Result.rename o (follow xs f) = follow (Result.rename o xs) (fun s ↦ Result.rename o (f s)) := by
  cases xs with
  | error e => simp [follow, Result.rename]
  | ok ss => exact collect_rename o f ss

theorem runIndices_rename (o : String → String) (body : Nat → Step α) (is : List Nat)
    (s : State α) :
    Result.rename o (runIndices body is s)
      = runIndices (fun i s' ↦ Result.rename o (body i s')) is s := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
      simp only [runIndices]
      rw [follow_rename]
      congr 1
      funext s'
      exact ih s'

theorem evalBody_rename (o : String → String) (leaf : LeafAlgebra α) (call call' : CallAlgebra α)
    (hleaf : LeafNoName o leaf)
    (hcall : ∀ ctx n args m s, Result.rename o (call' ctx n args m s) = call ctx (o n) args m s)
    (p : QParamPPMAST) :
    ∀ ctx s, Result.rename o (evalBody leaf call' ctx p s)
      = evalBody leaf call ctx (eraseCalls o p) s := by
  induction p with
  | nop => intro ctx s; rfl
  | app p q ihp ihq =>
      intro ctx s
      simp only [evalBody, eraseCalls]
      rw [follow_rename, ihp ctx s]
      congr 1
      funext s'
      exact ihq ctx s'
  | cond c p ih =>
      intro ctx s
      simp only [evalBody, eraseCalls]
      split
      · exact ih ctx s
      · rfl
  | embed off p ih => intro ctx s; exact ih _ s
  | ite pred p q ihp ihq =>
      intro ctx s
      simp only [evalBody, eraseCalls]
      split
      · exact ihp ctx s
      · exact ihq ctx s
  | forRange v lo hi p ih =>
      intro ctx s
      simp only [evalBody, eraseCalls]
      rw [runIndices_rename]
      congr 1
      funext i s'
      exact ih _ s'
  | forRangeH v lo hi p ih =>
      intro ctx s
      simp only [evalBody, eraseCalls]
      rw [runIndices_rename]
      congr 1
      funext i s'
      exact ih _ s'
  | forRangeDown v hi p ih =>
      intro ctx s
      simp only [evalBody, eraseCalls]
      rw [runIndices_rename]
      congr 1
      funext i s'
      exact ih _ s'
  | call name args m => intro ctx s; exact hcall ctx name args m s
  | gate g => intro ctx s; exact hleaf ctx _ s
  | rot r => intro ctx s; exact hleaf ctx _ s
  | meas q c => intro ctx s; exact hleaf ctx _ s
  | measP ps c => intro ctx s; exact hleaf ctx _ s
  | frameP ps => intro ctx s; exact hleaf ctx _ s
  | frameC r => intro ctx s; exact hleaf ctx _ s
  | prepMagic sp dst => intro ctx s; exact hleaf ctx _ s
  | ppmRot ng ps exp magic al ah cl ch => intro ctx s; exact hleaf ctx _ s
  | parityC v n src q dst => intro ctx s; exact hleaf ctx _ s
  | prepAutoCcz a => intro ctx s; exact hleaf ctx _ s
  | condNot c p ih =>
      intro ctx s
      simp only [evalBody, eraseCalls]
      split
      · rfl
      · exact ih ctx s

/-- **Clone soundness.**  Under a cloned library, a program evaluates as its renaming evaluates
under the source library; an error names a gadget by its origin. -/
theorem eval_rename (o : String → String) (leaf : LeafAlgebra α) (hleaf : LeafNoName o leaf)
    (src tgt : PPMGadgetEnv) (hlib : LibRel o src tgt) (fuel : Nat) :
    ∀ (ctx : Context) (p : QParamPPMAST) (s : State α),
      Result.rename o (eval leaf tgt fuel ctx p s) = eval leaf src fuel ctx (eraseCalls o p) s := by
  induction fuel with
  | zero =>
      intro ctx p s
      exact evalBody_rename o leaf _ _ hleaf (fun _ _ _ _ _ ↦ rfl) p ctx s
  | succ fuel ih =>
      intro ctx p s
      apply evalBody_rename o leaf _ _ hleaf _ p ctx s
      intro ctx' name args m s'
      have h := hlib name
      cases ht : tgt.find? (fun g ↦ g.name == name) with
      | none =>
          cases hs : src.find? (fun g ↦ g.name == o name) with
          | none => simp [ht, hs, Result.rename, Error.rename]
          | some g => simp [ht, hs] at h
      | some g' =>
          cases hs : src.find? (fun g ↦ g.name == o name) with
          | none => simp [ht, hs] at h
          | some g =>
              simp only [ht, hs] at h
              obtain ⟨hp, hb⟩ := h
              by_cases hl : g'.params.length = args.length
              · have hl' : g.params.length = args.length := by rw [← hp]; exact hl
                simp only [ht, hs, hl, hl', ite_true]
                have hc : ctx'.called g' args m = ctx'.called g args m := by
                  simp [Context.called, hp]
                rw [hc, hb]
                exact ih (ctx'.called g args m) g'.body s'
              · have hl' : ¬ g.params.length = args.length := by rw [← hp]; exact hl
                simp [ht, hs, hl, hl', hp, Result.rename, Error.rename]

end FormalRV.Compile.Passes.ClonePass

open FormalRV.Compile.Passes.ClonePass in
#verify_clean eval_rename
