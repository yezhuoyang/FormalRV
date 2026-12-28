import FormalRV.Compile.Source.SourceFormalRenaming

/-!
# Independent check of loop-binder normalization

This module independently checks the loop-binder part of native source normalization. `check` and
`checkFile` compare the entire control tree (`Shape`, `shape`, `control_tree`) and every non-binder
field at every node (`nodes`, `localCheck`, `nodes_cover`, `every_node`, `local_fields`). Bounds use
the enclosing aliases; only loop bodies receive the new binding (`under`). Numeric preservation is
uniform in scalar values and arrays (`index_value`, `global_index`), and `header` and `program` lift
it to whole files. This is a source/resource pass, not another lowering compiler.
-/

namespace FormalRV.Compile.SourceLoopNormalization
open FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open FormalRV.Shor.Program.GateLang

abbrev Aliases := List (String × String)

inductive Shape where
  | leaf (tag : Nat)
  | one (tag : Nat) (body : Shape)
  | two (tag : Nat) (left right : Shape)
  deriving DecidableEq

def shape : QParamPPMAST → Shape
  | .nop => .leaf 0 | .gate _ => .leaf 1 | .rot _ => .leaf 2
  | .meas _ _ => .leaf 3 | .measP _ _ => .leaf 4 | .frameP _ => .leaf 5
  | .frameC _ => .leaf 6 | .call _ _ _ => .leaf 7 | .prepMagic _ _ => .leaf 8
  | .ppmRot _ _ _ _ _ _ _ _ => .leaf 9
  | .parityC _ _ _ _ _ => .leaf 10
  | .prepAutoCcz _ => .leaf 11
  | .app a b => .two 0 (shape a) (shape b)
  | .ite _ a b => .two 1 (shape a) (shape b)
  | .cond _ b => .one 0 (shape b) | .embed _ b => .one 1 (shape b)
  | .forRange _ _ _ b => .one 2 (shape b)
  | .forRangeH _ _ _ b => .one 3 (shape b)
  | .forRangeDown _ _ b => .one 4 (shape b)
  | .condNot _ b => .one 5 (shape b)

/-- Retain all local fields except the loop name; children have their own checks. -/
def head : QParamPPMAST → QParamPPMAST
  | .app _ _ => .app .nop .nop
  | .ite p _ _ => .ite p .nop .nop
  | .cond c _ => .cond c .nop | .embed e _ => .embed e .nop
  | .condNot c _ => .condNot c .nop
  | .forRange _ lo hi _ => .forRange "" lo hi .nop
  | .forRangeH _ lo hi _ => .forRangeH "" lo hi .nop
  | .forRangeDown _ hi _ => .forRangeDown "" hi .nop
  | p => p

def under (aliases : Aliases) (old fresh : String) : Aliases :=
  let rest := aliases.filter (fun p ↦ p.1 != old)
  if old == fresh then rest else (old, fresh) :: rest

structure Node where
  aliases : Aliases
  source : QParamPPMAST
  target : QParamPPMAST

def nodes (aliases : Aliases) (source target : QParamPPMAST) : List Node :=
  ⟨aliases, source, target⟩ :: (match source, target with
  | .app a b, .app x y | .ite _ a b, .ite _ x y =>
      nodes aliases a x ++ nodes aliases b y
  | .cond _ b, .cond _ q | .condNot _ b, .condNot _ q | .embed _ b, .embed _ q => nodes aliases b q
  | .forRange v _ _ b, .forRange w _ _ q
  | .forRangeH v _ _ b, .forRangeH w _ _ q
  | .forRangeDown v _ b, .forRangeDown w _ q => nodes (under aliases v w) b q
  | _, _ => [])
termination_by structural source

def sourceNodes (source : QParamPPMAST) : List QParamPPMAST :=
  source :: (match source with
  | .app a b | .ite _ a b => sourceNodes a ++ sourceNodes b
  | .cond _ b | .condNot _ b | .embed _ b | .forRange _ _ _ b | .forRangeH _ _ _ b
  | .forRangeDown _ _ b => sourceNodes b
  | _ => [])

def localCheck (reserved : List String) (n : Node) : Bool :=
  decide (n.aliases.map Prod.snd).Nodup &&
    n.aliases.all (fun p ↦ !(reserved ++ n.source.scalarNames).contains p.2) &&
    head n.target == head ((head n.source).substE (SourceFormalRenaming.substitution n.aliases))

def check (reserved : List String) (source target : QParamPPMAST) : Bool :=
  decide (shape source = shape target) &&
    ((nodes [] source target).map Node.source == sourceNodes source) &&
    (nodes [] source target).all (localCheck reserved)

theorem control_tree (accepted : check reserved source target = true) :
    shape source = shape target := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at accepted
  exact accepted.1.1

theorem nodes_cover (accepted : check reserved source target = true) :
    (nodes [] source target).map Node.source = sourceNodes source := by
  simp only [check, Bool.and_eq_true] at accepted
  exact beq_iff_eq.mp accepted.1.2

theorem every_node (accepted : check reserved source target = true)
    (member : n ∈ nodes [] source target) : localCheck reserved n = true := by
  simp only [check, Bool.and_eq_true] at accepted
  exact List.all_eq_true.mp accepted.2 n member

theorem local_fields (accepted : localCheck reserved n = true) :
    head n.target = head ((head n.source).substE
      (SourceFormalRenaming.substitution n.aliases)) := by
  simp only [localCheck, Bool.and_eq_true] at accepted
  exact beq_iff_eq.mp accepted.2

/-- Every scalar field at every checked node keeps its value under the paired bindings. -/
theorem index_value (accepted : localCheck reserved n = true) (e : GExpr)
    (within : ∀ name ∈ e.freeVars [], name ∈ n.source.scalarNames)
    (values : String → Nat) (env : VarEnv) (arrays : ArrEnv) :
    (e.subst (SourceFormalRenaming.substitution n.aliases)).eval
        (SourceFormalRenaming.bindings n.aliases values ++ env) arrays =
      e.eval (n.aliases.map (fun p ↦ (p.1, values p.1)) ++ env) arrays := by
  simp only [localCheck, Bool.and_eq_true] at accepted
  apply SourceFormalRenaming.simultaneous e n.aliases values env arrays
    (of_decide_eq_true accepted.1.1)
  intro name member captured
  obtain ⟨p, present, same⟩ := List.mem_map.mp captured
  have fresh := List.all_eq_true.mp accepted.1.2 p present
  have absent : p.2 ∉ reserved ++ n.source.scalarNames := by simpa using fresh
  exact absent (List.mem_append_right _ (same ▸ within name member))

/-- Renamed loop bindings cannot change ambient register-capacity expressions. -/
theorem global_index (accepted : localCheck reserved n = true) (e : GExpr)
    (within : ∀ name ∈ e.freeVars [], name ∈ reserved)
    (values : String → Nat) (env : VarEnv) (arrays : ArrEnv) :
    e.eval (SourceFormalRenaming.bindings n.aliases values ++ env) arrays = e.eval env arrays := by
  simp only [localCheck, Bool.and_eq_true] at accepted
  apply SourceFormalRenaming.global_capacity
  intro name member captured
  obtain ⟨p, present, same⟩ := List.mem_map.mp captured
  have fresh := List.all_eq_true.mp accepted.1.2 p present
  have absent : p.2 ∉ reserved ++ n.source.scalarNames := by simpa using fresh
  exact absent (List.mem_append_left _ (same ▸ within name member))

def checkFile (source target : SourceFile) : Bool :=
  ({ target with gadgets := source.gadgets, progBody := source.progBody } == source) &&
    source.gadgets.length == target.gadgets.length &&
    (source.gadgets.zip target.gadgets).all (fun (a, b) ↦
      a.name == b.name && a.params == b.params && check (source.params ++ a.params) a.body
        b.body) &&
    (match source.progBody, target.progBody with
      | none, none => true
      | some a, some b => check source.params a b
      | _, _ => false)

theorem header (accepted : checkFile source target = true) :
    { target with gadgets := source.gadgets, progBody := source.progBody } = source := by
  simp only [checkFile, Bool.and_eq_true] at accepted
  exact beq_iff_eq.mp accepted.1.1.1

theorem program (accepted : checkFile source target = true)
    (original : source.progBody = some p) (normalized : target.progBody = some q) :
    check source.params p q = true := by
  simp only [checkFile, original, normalized, Bool.and_eq_true] at accepted
  exact accepted.2

theorem gadget (accepted : checkFile source target = true)
    (member : (a, b) ∈ source.gadgets.zip target.gadgets) :
    a.name = b.name ∧ a.params = b.params ∧ check (source.params ++ a.params) a.body b.body =
    true := by
  simp only [checkFile, Bool.and_eq_true] at accepted
  have h := List.all_eq_true.mp accepted.1.2 (a, b) member
  simpa only [Bool.and_eq_true, beq_iff_eq, and_assoc] using h

#verify_clean control_tree
#verify_clean nodes_cover
#verify_clean every_node
#verify_clean local_fields
#verify_clean index_value
#verify_clean global_index
#verify_clean header
#verify_clean program
#verify_clean gadget
end FormalRV.Compile.SourceLoopNormalization
