import FormalRV.Compile.Admission.RecursiveResourceCheck

/-!
# Native lowering plan exported by the OCaml walk

This module defines the data exported from the actual OCaml lowering walk: `Resources`, the private
record and port metadata `RecordExport` and `PortExport`, entry and exit `State` snapshots,
`Losses`, callee summaries `Callee`, and the `Plan` tree of `Step`s with loop pitches and the
selected finite call summaries. The root-link check `checkRoots` (with `linked`) only associates
this evidence with source and emitted bodies; it is not semantic validation.
-/

namespace FormalRV.Compile.NativeLoweringPlan

open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)

structure Resources where
  syndrome : IdxExpr
  physical : IdxExpr
  logical : IdxExpr
  records : IdxExpr
  deriving DecidableEq, Repr

structure RecordExport where
  source : IdxExpr
  register : FormalRV.QParamPPM.CReg
  maybeWritten : Bool
  isOpaque : Bool
  unsupportedEscape : Option String
  binder : Option (String × IdxExpr × IdxExpr)
  band : Band
  depth : Nat
  deriving DecidableEq, Repr

inductive PortExport where
  | prepared (source patch : IdxExpr) (depth : Nat)
  | uncertain (source : Option IdxExpr) (reason : String)
  deriving DecidableEq, Repr

structure State where
  resources : Resources
  recordSlots : List (String × CSel)
  recordExports : List RecordExport
  ports : List PortExport
  binders : List (String × IdxExpr × IdxExpr)
  wireOffset : IdxExpr
  depth : Nat
  blockNext : Nat
  deriving DecidableEq, Repr

structure Losses where
  mixedAxis : Nat
  axisErased : Nat
  outcomeSlot : Nat
  condMerged : Nat
  condFlattened : Nat
  magicSiteErased : Nat
  ancUnprepared : Nat
  yPrepUnfreed : Nat
  prepStateErased : Nat
  rotDetail : Nat
  frameP : Nat
  frameC : Nat
  deriving DecidableEq, Repr

structure Callee where
  name : String
  formals : List String
  body : Prog
  losses : Losses
  widths : Resources
  records : List RecordExport
  ports : List PortExport
  selfRank : Option String
  recursion : Option RecursiveResourceCheck.Report
  deriving DecidableEq

structure Step where
  source : FormalRV.QParamPPM.QParamPPMAST
  target : Prog
  before : State
  after : State
  serialBefore : Nat
  serialAfter : Nat
  losses : Losses
  loopPitch : Option Resources
  callee : Option Callee
  deriving DecidableEq

inductive Plan where
  | node (step : Step) (children : List Plan)

def Plan.step : Plan → Step
  | .node step _ => step

def Plan.children : Plan → List Plan
  | .node _ children => children

def linked (source : SourceFile) (target : File) (owner : Option String) (plan : Plan) : Bool :=
  match owner with
  | none => decide (source.progBody = some plan.step.source ∧ target.body = plan.step.target)
  | some name =>
      match source.gadgets.find? (fun g ↦ g.name == name),
          target.gadgets.find? (fun g ↦ g.gname == name) with
      | some s, some t => decide (s.body = plan.step.source ∧ t.gbody = plan.step.target)
      | _, _ => false

def checkRoots (source : SourceFile) (target : File) (roots : List (Option String × Plan)) : Bool :=
  let owners := roots.map Prod.fst
  decide owners.Nodup && roots.all (fun (owner, plan) ↦ linked source target owner plan) &&
    source.gadgets.all (fun g ↦ owners.contains (some g.name)) &&
    target.gadgets.all (fun g ↦ owners.contains (some g.gname)) &&
    (source.progBody.isSome == owners.contains none)

end FormalRV.Compile.NativeLoweringPlan
