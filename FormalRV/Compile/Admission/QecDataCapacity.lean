import FormalRV.Compile.Artifact.ArtifactSurface

/-!
# Data-register capacity of a QEC file

This module resolves one data-register capacity before maintenance and physical totals are derived.
`admit` returns the `Resolved` family and block count: the typed family is authoritative, and a
redundant header must agree with it for every valuation (`equal`, `equal_eval`); an untyped
library retains an explicitly unknown capacity (`admit_untyped`). `typed`, `missing_typed`,
`checked` and `physical_exact` state what `admit`, `checkFile` and `physical` return.
-/

namespace FormalRV.Compile.QecDataCapacity
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)

structure Resolved where
  family : String
  blocks : Option IdxExpr
  deriving DecidableEq

def declared (fs : List Formal) : List (String × IdxExpr) :=
  fs.filterMap (fun f ↦ match f with
    | .fam _ count name => if name == "LogicalAncilla" then none else some (name, count)
    | .idx _ => none)

def equal (a b : IdxExpr) : Bool :=
  a == b || ArtifactSurface.foldIndex a == ArtifactSurface.foldIndex b

theorem equal_eval {a b : IdxExpr} (accepted : equal a b = true)
    (env : String → Nat) (arrays : FormalRV.Core.Symbolic.ArrEnv) :
    a.eval env arrays = b.eval env arrays := by
  rcases Bool.or_eq_true_iff.mp accepted with direct | folded
  · exact congrArg (fun e : IdxExpr ↦ e.eval env arrays) (beq_iff_eq.mp direct)
  · have same := congrArg (fun e : IdxExpr ↦ e.eval env arrays) (beq_iff_eq.mp folded)
    simpa only [ArtifactSurface.foldIndex_correct] using same

def admit (file : File) : Option Resolved :=
  match declared file.progFormals with
  | [] => some ⟨"LogicData", file.progQ⟩
  | [(name, count)] =>
      if file.progQ.all (equal · count) then some ⟨name, some count⟩ else none
  | _ => none

theorem typed {file : File} {resolved : Resolved} {name : String} {count : IdxExpr}
    (declaration : declared file.progFormals = [(name, count)])
    (accepted : admit file = some resolved) :
    resolved.family = name ∧ resolved.blocks = some count ∧
      ∀ header ∈ file.progQ, ∀ env arrays, header.eval env arrays = count.eval env arrays := by
  simp only [admit, declaration] at accepted
  split at accepted
  · rename_i agrees
    cases Option.some.inj accepted
    refine ⟨rfl, rfl, fun header member env arrays ↦ ?_⟩
    exact equal_eval ((Option.all_eq_true _ _).mp agrees header member) env arrays
  · contradiction

theorem missing_typed {file : File} {name : String} {count : IdxExpr}
    (declaration : declared file.progFormals = [(name, count)]) (missing : file.progQ = none) :
    admit file = some ⟨name, some count⟩ := by simp [admit, declaration, missing]

theorem admit_untyped {file : File} (untyped : declared file.progFormals = []) :
    admit file = some ⟨"LogicData", file.progQ⟩ := by simp [admit, untyped]

def physical (resolved : Resolved) (codeSize : Nat) : Option IdxExpr :=
  resolved.blocks.map (fun count ↦ .mul count (.lit codeSize))

def checkFile (file : File) : Bool := (admit file).any (fun resolved ↦ resolved.blocks.isSome)

theorem checked {file : File} (accepted : checkFile file = true) :
    ∃ resolved count, admit file = some resolved ∧ resolved.blocks = some count := by
  cases found : admit file with
  | none => simp [checkFile, found] at accepted
  | some resolved =>
      cases width : resolved.blocks with
      | none => simp [checkFile, found, width] at accepted
      | some count => exact ⟨resolved, count, rfl, width⟩

theorem physical_exact {file : File} {resolved : Resolved} {name : String} {count : IdxExpr}
    (declaration : declared file.progFormals = [(name, count)])
    (accepted : admit file = some resolved) (codeSize : Nat) (env : String → Nat)
    (arrays : FormalRV.Core.Symbolic.ArrEnv) :
    (physical resolved codeSize).map (fun e ↦ e.eval env arrays) =
      some (count.eval env arrays * codeSize) := by
  simp [physical, (typed declaration accepted).2.1, nexpr_eval]

#verify_clean equal_eval
#verify_clean typed
#verify_clean missing_typed
#verify_clean admit_untyped
#verify_clean physical_exact
#verify_clean checked
end FormalRV.Compile.QecDataCapacity
