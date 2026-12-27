import FormalRV.Compile.NativePlan.NativeLoweringPlan
import FormalRV.Compile.Lowering.Walk.ProductionPredicate
import FormalRV.Compile.Admission.QecScalarScope

/-!
# Structural admission of native lowering plans

This module defines structural admission of actual native lowering plans: `localCheck` checks every recorded
source child, sequence seam, control wrapper and call of a plan node (`emitted`, `sourceChildren`), and
`check` and `checkFile` apply it to every node of the plans of a file. Loop relocation is checked only for
instruction shape (`shape`, `measurementShape`, `preparationShape`); operand placement and local protocol
correctness are separate obligations. No loop or call is expanded and no quantum replay history is an input.
`every_node`, `source_children`, `emission`, `file_roots`, `file_scope` and `program_scope` state what an
accepted check gives.
-/

namespace FormalRV.Compile.NativePlanCoverage
open NativeLoweringPlan FormalRV.QParamQEC.Syntax FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)

def sourceChildren : QParamPPMAST → Option (List QParamPPMAST)
  | .app a b => some [a, b]
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b
  | .embed _ b => some [b]
  | .ite predicate a b => do
      let index ← ProductionPredicate.lower predicate
      return match index with | .lit 0 => [b] | .lit 1 => [a] | _ => [a, b]
  | .cond _ (.measP _ _) | .cond _ (.frameP _) => some []
  | .cond _ b => some [b]
  | .condNot _ b => some [b]
  | _ => some []

def instructionTag : Stmt → Nat
  | .alloc _ _ => 0 | .prepPlus _ => 1 | .request _ => 2
  | .mergeOp _ _ => 3 | .condMerge _ _ _ => 4 | .mergeBatch _ => 5
  | .extract _ _ => 6 | .split _ => 7 | .release => 8 | .decode _ _ => 9
  | .magic .tState _ _ => 10 | .magic .cczState _ _ => 16 | .magic .autoCczState _ _ => 18
  | .prepState _ _ => 11 | .frame _ => 12
  | .condFrame _ _ => 13 | .measLogical _ _ => 14 | .ppmRot _ => 15
  | .storeSrc _ _ _ => 17
  | .transversal _ _ => 19

inductive Shape where
  | skip | stmt (tag : Nat) (resources : List IdxExpr) | seq (a b : Shape)
  | loop (name : String) (lo hi : IdxExpr) (body : Shape)
  | call (name : String) (arity : Nat) (args : List IdxExpr)
  | guard (arity : Nat) (body : Shape)
  deriving DecidableEq

def instructionResources : Stmt → List IdxExpr
  | .extract rounds _ | .decode rounds _ => [rounds]
  | .magic _ count _ => [count]
  | .ppmRot s => [s.rexp, s.rmagic, s.rrounds]
  | _ => []

def shape : Prog → Shape
  | .skip => .skip
  | .stmt s => .stmt (instructionTag s) (instructionResources s)
  | .seq a b => .seq (shape a) (shape b)
  | .forRange v lo hi b => .loop v lo hi (shape b)
  | .call name args => .call name args.length (args.take (args.length - 7))
  | .guard selectors b => .guard selectors.length (shape b)

def sequence (a b : Prog) : Prog :=
  match a, b with | .skip, p => p | p, .skip => p | _, _ => .seq a b

def sameIndex (source : FormalRV.Shor.Program.GateLang.GExpr) (target : IdxExpr) : Bool :=
  (SourceIndex.lower source).any fun index ↦
    ArtifactSurface.foldIndex index == ArtifactSurface.foldIndex target

theorem sameIndex_sound {source : FormalRV.Shor.Program.GateLang.GExpr} {target : IdxExpr}
    (accepted : sameIndex source target = true)
    (vars : FormalRV.Shor.Program.GateLang.VarEnv)
    (arrays : FormalRV.Shor.Program.GateLang.ArrEnv) :
    source.eval vars arrays = target.eval
      (fun name ↦ ((vars.find? (fun pair ↦ pair.1 == name)).map Prod.snd).getD 0) arrays := by
  cases found : SourceIndex.lower source with
  | none => simp [sameIndex, found] at accepted
  | some index =>
    have same : ArtifactSurface.foldIndex index = ArtifactSurface.foldIndex target := by
      simpa [sameIndex, found] using! accepted
    have values := congrArg (fun e : IdxExpr ↦ e.eval
      (fun name ↦ ((vars.find? (fun pair ↦ pair.1 == name)).map Prod.snd).getD 0) arrays) same
    simp only [ArtifactSurface.foldIndex_correct] at values
    exact (SourceIndex.sound source index vars arrays found).trans values

def measurementShape (arity : Nat) (p : Prog) : Bool :=
  match p.spine with
  | [.stmt (.alloc .phys helper), .stmt (.prepPlus prepared), .stmt (.alloc .phys checks),
      .stmt (.mergeOp factors (some merged)), .stmt (.extract rounds (some extraction)),
      .stmt (.decode dr (some (.cSyn, syndrome))),
      .stmt (.decode cr (some (.cRec, records))), .stmt (.split (some split))] =>
    helper == prepared && helper == merged.manc && checks == merged.mcheckAnc &&
      factors.length == arity && extraction.eblocks == arity &&
      extraction.eparents == some factors && extraction.eblk.fam == merged.mname &&
      extraction.edst == syndrome && rounds == dr && rounds == cr &&
      records == merged.mout && split.sblk == merged.mname && split.yields == factors
  | _ => false

def preparationShape (species : MagicSpecies) (p : Prog) : Bool :=
  match species, p.spine with
  | .tState, [.stmt (.alloc .logical band), .stmt (.magic .tState (.lit 1) (some dst))]
  | .cczState, [.stmt (.alloc .logical band), .stmt (.magic .cczState (.lit 1) (some dst))] =>
      band == dst
  | .yState, [.stmt (.alloc .logical band), .stmt (.prepState state dst)] =>
      band == dst && state == PrepState.yPlus
  | _, _ => false

def emitted (s : Step) (children : List Plan) : Bool :=
  match s.source, children with
  | .app _ _, [a, b] => decide (s.target = sequence a.step.target b.step.target ∧
      s.before = a.step.before ∧ a.step.after = b.step.before ∧ s.after = b.step.after ∧
      s.serialBefore = a.step.serialBefore ∧ a.step.serialAfter = b.step.serialBefore ∧
      s.serialAfter = b.step.serialAfter)
  | .embed _ _, [child] => s.target == child.step.target
  | .cond _ _, [child] => match s.target with
      | .guard [_] body => body == child.step.target
      | _ => false
  | .ite predicate _ _, [child] =>
      (ProductionPredicate.lower predicate).any (fun p ↦ p == .lit 0 || p == .lit 1) &&
        s.target == child.step.target
  | .ite predicate _ _, [a, b] => match ProductionPredicate.lower predicate, s.target with
      | some p, .seq (.forRange _ (.lit 0) yes x) (.forRange _ (.lit 0) no y) =>
        p == yes && no == FormalRV.QParamQEC.File.notI p &&
          x == a.step.target && y == b.step.target
      | _, _ => false
  | .forRange v lo hi _, [child] | .forRangeH v lo hi _, [child] =>
      match s.target with
      | .forRange w low high body => v == w && sameIndex lo low && sameIndex hi high &&
          shape body == shape child.step.target
      | _ => false
  | .forRangeDown v hi _, [child] => match s.target with
      | .forRange counter (.lit 0) high (.forRange w low upper body) =>
        v == w && sameIndex hi high &&
          low == .sub (.sub high (.lit 1)) (.var counter) &&
          upper == .add low (.lit 1) && shape body == shape child.step.target
      | _ => false
  | .call name args _, [] => match s.target, s.callee with
      | .call actual actuals, some callee => name == actual && callee.name == name &&
          actuals.length == args.length + 7 &&
          (args.zip actuals).all (fun (source, target) ↦ sameIndex source target)
      | _, _ => false
  | .nop, [] => s.target == .skip && s.before == s.after
  | .meas _ _, [] => measurementShape 1 s.target
  | .measP factors _, [] => measurementShape factors.length s.target
  | .prepMagic species _, [] => preparationShape species s.target
  | .ppmRot negative _ exponent magic _ _ _ _, [] => match s.target with
      | .stmt (.ppmRot spec) => spec.rneg == negative && sameIndex exponent spec.rexp &&
          sameIndex magic spec.rmagic
      | _ => false
  | .frameP factors, [] => match s.target with
      | .stmt (.frame actual) => actual.length == factors.length
      | _ => false
  | .cond _ (.measP factors _), [] => match s.target with
      | .guard [_] body => measurementShape factors.length body
      | _ => false
  | .cond _ (.frameP factors), [] => match s.target with
      | .stmt (.condFrame [_] actual) => actual.length == factors.length
      | _ => false
  | .gate _, _ | .rot _, _ | .frameC _, _ => false
  | _, _ => false

def localCheck (p : Plan) : Bool :=
  sourceChildren p.step.source == some (p.children.map (fun c ↦ c.step.source)) &&
    emitted p.step p.children &&
    (match p.step.source with
      | .forRange _ _ _ _ | .forRangeH _ _ _ _ | .forRangeDown _ _ _ =>
          p.step.loopPitch.isSome
      | _ => p.step.loopPitch.isNone) &&
    (match p.step.source with
      | .call _ _ _ => p.step.callee.isSome
      | _ => p.step.callee.isNone)

noncomputable def nodes : Plan → List Plan :=
  Plan.rec (motive_1 := fun _ ↦ List Plan) (motive_2 := fun _ ↦ List Plan)
    (fun s children found ↦ .node s children :: found) []
    (fun _ _ head tail ↦ head ++ tail)

noncomputable def check (p : Plan) : Bool := (nodes p).all localCheck

def codeRounds (rounds : Nat) : Prog → Bool
  | .stmt (.extract r _) | .stmt (.decode r _) =>
      ArtifactSurface.foldIndex r == .lit rounds
  | .stmt (.ppmRot spec) => ArtifactSurface.foldIndex spec.rrounds == .lit rounds
  | .seq a b => codeRounds rounds a && codeRounds rounds b
  | .forRange _ _ _ body | .guard _ body => codeRounds rounds body
  | _ => true

noncomputable def checkFile (source : SourceFile) (target : File)
    (roots : List (Option String × Plan)) : Bool :=
  checkRoots source target roots && roots.all (fun entry ↦ check entry.2) &&
    (match target.codes with
      | [code] => 0 < code.d && codeRounds code.d target.body &&
          target.gadgets.all (fun g ↦ codeRounds code.d g.gbody)
      | _ => false) &&
    source.params == target.params && ValidationTraversal.sourceNamespaceValid source &&
    QecScalarScope.checkFile target

theorem every_node {root p : Plan} (accepted : check root = true) (member : p ∈ nodes root) :
    localCheck p = true := List.all_eq_true.mp accepted p member

theorem source_children {root p : Plan} (accepted : check root = true)
    (member : p ∈ nodes root) :
    sourceChildren p.step.source = some (p.children.map (fun c ↦ c.step.source)) := by
  have h := every_node accepted member
  simp only [localCheck, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1

theorem emission {root p : Plan} (accepted : check root = true) (member : p ∈ nodes root) :
    emitted p.step p.children = true := by
  have h := every_node accepted member
  simp only [localCheck, Bool.and_eq_true] at h
  exact h.1.1.2

theorem file_roots {source : SourceFile} {target : File} {roots : List (Option String × Plan)}
    (accepted : checkFile source target roots = true) :
    checkRoots source target roots = true ∧ ∀ entry ∈ roots, check entry.2 = true := by
  simp only [checkFile, Bool.and_eq_true] at accepted
  simpa only [List.all_eq_true] using! accepted.1.1.1.1

/-- Emitted bodies have explicit scalar inputs and fresh loop binders. This also covers
the one-trip binders introduced for parameter branches and descending loops. -/
theorem file_scope {source : SourceFile} {target : File} {roots : List (Option String × Plan)}
    (accepted : checkFile source target roots = true) :
    source.params = target.params ∧ ValidationTraversal.sourceNamespaceValid source = true ∧
      QecScalarScope.checkFile target = true := by
  simp only [checkFile, Bool.and_eq_true, beq_iff_eq] at accepted
  exact ⟨accepted.1.1.2, accepted.1.2, accepted.2⟩

theorem program_scope {source : SourceFile} {target : File} {roots : List (Option String × Plan)}
    (accepted : checkFile source target roots = true) :
    QecScalarScope.Scoped target.gadgets source.params target.body := by
  obtain ⟨parameters, _, scopeChecked⟩ := file_scope accepted
  rw [parameters]
  exact QecScalarScope.checked_program scopeChecked

#verify_clean every_node
#verify_clean sameIndex_sound
#verify_clean source_children
#verify_clean emission
#verify_clean file_roots
#verify_clean file_scope
#verify_clean program_scope
end FormalRV.Compile.NativePlanCoverage
