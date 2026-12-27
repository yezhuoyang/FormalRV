import FormalRV.Compile.SyntaxComparison.ProtocolSyntaxComparison
import FormalRV.Compile.Lowering.Walk.Local.LocalLowering
import FormalRV.Compile.SyntaxComparison.PrimitiveSyntaxComparison

/-!
# Syntax comparison of straight-line target bodies

This module compares straight-line preparation, surgery and primitive bodies without evaluating
parameters. The finite matcher `generate` returns a `Compared` derivation (with `Compared.budget`) that
retains exact delivery species, all eight protocol instructions and the continuation, and
`Compared.construct` turns it into a `Certificate`; `delivery` handles the preparation step. Control
constructs are explicitly outside this syntax-matching fragment.
-/

namespace FormalRV.Compile.FlatBodyComparison

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM (MagicSpecies)
open TranslationValidation ValidationTraversal
open GuardedTargetExecution (Action)
open DynamicPreparationMatch (spine)

inductive Compared : List Prog → List Prog → Type where
  | nil : Compared [] []
  | protocol (pair : ProtocolSyntaxComparison.Certificate p q) (tail : Compared left right) :
      Compared (p.instructions ++ left) (q.instructions ++ right)
  | primitive (pair : PrimitiveSyntaxComparison.Certificate a b) (tail : Compared left right) :
      Compared (.stmt a :: left) (.stmt b :: right)
  | preparation (species : MagicSpecies)
      (bands : FramedOperandNormalization.band a = FramedOperandNormalization.band b)
      (tail : Compared left right) :
      Compared (.stmt (.alloc .logical a) :: .stmt (LocalLowering.delivery species a) :: left)
        (.stmt (.alloc .logical b) :: .stmt (LocalLowering.delivery species b) :: right)

def preparation (allocation : Band) (delivery : Stmt) :
    Option (Σ species, PLift (delivery = LocalLowering.delivery species allocation)) :=
  if equal : delivery = LocalLowering.delivery .tState allocation then some ⟨.tState, ⟨equal⟩⟩
  else if equal : delivery = LocalLowering.delivery .cczState allocation then
    some ⟨.cczState, ⟨equal⟩⟩
  else if equal : delivery = LocalLowering.delivery .yState allocation then
    some ⟨.yState, ⟨equal⟩⟩
  else none

def generate : (fuel : Nat) → (left right : List Prog) → Option (Compared left right)
  | 0, _, _ => none
  | _ + 1, [], [] => some .nil
  | fuel + 1, left, right => do
      match lp : readPrefix left, rq : readPrefix right with
      | some (p, rest), some (q, other) =>
          let pair ← ProtocolSyntaxComparison.generate p q
          let tail ← generate fuel rest other
          return (by
            rw [readPrefix_sound left p rest lp, readPrefix_sound right q other rq]
            exact .protocol pair tail)
      | _, _ =>
          (match left, right with
          | .stmt (.alloc .logical a) :: .stmt da :: rest,
              .stmt (.alloc .logical b) :: .stmt db :: other => do
              let species ← preparation a da
              if delivered : db = LocalLowering.delivery species.1 b then
                if bands : FramedOperandNormalization.band a =
                    FramedOperandNormalization.band b then
                  let tail ← generate fuel rest other
                  return (by
                    rw [species.2.down, delivered]
                    exact .preparation species.1 bands tail)
                else none
              else none
          | .stmt a :: rest, .stmt b :: other => do
              let pair ← PrimitiveSyntaxComparison.generate a b
              let tail ← generate fuel rest other
              return .primitive pair tail
          | _, _ => none)

def Compared.budget : Compared left right → Nat
  | .nil => 1
  | .protocol _ tail | .primitive _ tail | .preparation _ _ tail => tail.budget + 1

theorem delivery (ctx : TargetExecution.Context) (species : MagicSpecies) (band : Band) :
    GuardedTargetExecution.atomic ctx
      [.stmt (.alloc .logical band), .stmt (LocalLowering.delivery species band)] =
      .ok (.atom (.preparation species ctx.logicalFamily
        ((offsetBand ctx.frame.logical band).at ctx.environment))) := by
  cases species <;> simp [GuardedTargetExecution.atomic, TargetExecution.expand, readPrefix,
    LocalLowering.delivery, Environment.eval, nexpr_eval] <;> exact ⟨(), rfl⟩

structure Certificate (d : Compared left right) (code : CodeBlock)
    (decls : List (String × String × Nat)) (gadgets : List Gadget) (fuel : Nat)
    (ctx : TargetExecution.Context) where
  first : Action
  second : Action
  firstDecoding : TargetComposition.Derivation gadgets d.budget fuel ctx left first
  secondDecoding : TargetComposition.Derivation gadgets d.budget fuel ctx right second
  compatible : List.Forall₂ (TargetReplayTransport.Relates code decls) (spine first) (spine second)
  flat : ∀ x ∈ spine first, ∃ a, x = Action.atom a

noncomputable def Compared.construct (d : Compared left right) (code : CodeBlock)
    (decls : List (String × String × Nat)) (gadgets : List Gadget) (fuel : Nat)
    (ctx : TargetExecution.Context) : Certificate d code decls gadgets fuel ctx := by
  induction d with
  | nil => exact ⟨.skip, .skip, .nil, .nil, .nil, by simp [spine]⟩
  | primitive pair tail ih =>
      refine ⟨.seq (.atom (pair.left.data.action ctx)) ih.first,
        .seq (.atom (pair.right.data.action ctx)) ih.second,
        .primitive (pair.left.equal.symm ▸ pair.left.data.kind)
          (by simpa only [pair.left.equal] using! pair.left.data.decoded ctx) ih.firstDecoding,
        .primitive (pair.right.equal.symm ▸ pair.right.data.kind)
          (by simpa only [pair.right.equal] using! pair.right.data.decoded ctx) ih.secondDecoding,
        .cons (.atom ?_) ih.compatible, ?_⟩
      · rw [pair.actions ctx]
        exact TargetReplayEquivalence.atom_refl _
      · intro x member
        rcases List.mem_cons.mp member with rfl | member
        · exact ⟨_, rfl⟩
        · exact ih.flat x member
  | @protocol p q left right pair tail ih =>
      refine ⟨.seq (.atom (.measurement ctx.environment
        (ctx.frame.protocol ctx.logicalFamily p))) ih.first,
        .seq (.atom (.measurement ctx.environment
          (ctx.frame.protocol ctx.logicalFamily q))) ih.second,
        .protocol p ih.firstDecoding, .protocol q ih.secondDecoding,
        .cons (.atom (pair.compatible ctx.frame ctx.logicalFamily ctx.environment code decls))
          ih.compatible, ?_⟩
      intro x member
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨_, rfl⟩
      · exact ih.flat x member
  | @preparation a b left right species bands tail ih =>
      have equal : (offsetBand ctx.frame.logical a).at ctx.environment =
          (offsetBand ctx.frame.logical b).at ctx.environment :=
        (FramedOperandNormalization.band_at ctx.environment ctx.frame.logical a).symm.trans
          ((congrArg (fun b ↦ (offsetBand ctx.frame.logical b).at ctx.environment) bands).trans
            (FramedOperandNormalization.band_at ctx.environment ctx.frame.logical b))
      refine ⟨.seq (.atom (.preparation species ctx.logicalFamily
        ((offsetBand ctx.frame.logical a).at ctx.environment))) ih.first,
        .seq (.atom (.preparation species ctx.logicalFamily
          ((offsetBand ctx.frame.logical b).at ctx.environment))) ih.second,
        .preparation (delivery ctx species a) ih.firstDecoding,
        .preparation (delivery ctx species b) ih.secondDecoding,
        .cons (.atom ⟨rfl, rfl, equal⟩) ih.compatible, ?_⟩
      intro x member
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨_, rfl⟩
      · exact ih.flat x member

#verify_clean preparation
#verify_clean generate
#verify_clean delivery
#verify_clean Compared.construct

end FormalRV.Compile.FlatBodyComparison
