import FormalRV.Compile.BodySyntaxComparison
import FormalRV.Compile.CallSyntaxComparison
import FormalRV.Compile.TargetShapeInversion

/-! Compare emitted programs containing both normalized surgery syntax and retained calls.
Successful source-side target decoding supplies the call bodies; the comparison transports
that derivation without assuming a second decoder result or changing either fuel budget. -/
namespace FormalRV.Compile.EmittedSyntaxComparison

open FormalRV.QParamQEC.Syntax
open GuardedTargetExecution (Action)
open DynamicPreparationMatch (spine)
open TargetComposition (Derivation)

inductive Compared : List Prog → List Prog → Type where
  | nil : Compared [] []
  | protocol (pair : ProtocolSyntaxComparison.Certificate p q) (tail : Compared left right) :
      Compared (p.instructions ++ left) (q.instructions ++ right)
  | primitive (pair : PrimitiveSyntaxComparison.Certificate a b) (tail : Compared left right) :
      Compared (.stmt a :: left) (.stmt b :: right)
  | preparation (species : FormalRV.QParamPPM.MagicSpecies)
      (bands : FramedOperandNormalization.band a = FramedOperandNormalization.band b)
      (tail : Compared left right) :
      Compared (.stmt (.alloc .logical a) :: .stmt (LocalLowering.delivery species a) :: left)
        (.stmt (.alloc .logical b) :: .stmt (LocalLowering.delivery species b) :: right)
  | guard (selected : SelectorSyntaxComparison.Certificate a b)
      (body : Compared p.spine q.spine) (tail : Compared left right) :
      Compared (.guard a p :: left) (.guard b q :: right)
  | range (binder : String)
      (lower : FramedOperandNormalization.index lo = FramedOperandNormalization.index otherLo)
      (upper : FramedOperandNormalization.index hi = FramedOperandNormalization.index otherHi)
      (body : Compared p.spine q.spine) (tail : Compared left right) :
      Compared (.forRange binder lo hi p :: left) (.forRange binder otherLo otherHi q :: right)
  | call (pair : CallSyntaxComparison.Certificate args other) (tail : Compared left right) :
      Compared (.call name args :: left) (.call name other :: right)

def generate : (fuel : Nat) → (left right : List Prog) → Option (Compared left right)
  | 0, _, _ => none
  | _ + 1, [], [] => some .nil
  | fuel + 1, left, right => do
      match lp : TranslationValidation.readPrefix left, rq : TranslationValidation.readPrefix right
        with
      | some (p, rest), some (q, other) =>
          let pair ← ProtocolSyntaxComparison.generate p q
          let tail ← generate fuel rest other
          return (by
            rw [TranslationValidation.readPrefix_sound left p rest lp,
              TranslationValidation.readPrefix_sound right q other rq]
            exact .protocol pair tail)
      | _, _ =>
          match left, right with
          | .stmt (.alloc .logical a) :: .stmt da :: rest,
              .stmt (.alloc .logical b) :: .stmt db :: other =>
              let species ← FlatBodyComparison.preparation a da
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
          | .guard a p :: rest, .guard b q :: other =>
              let selected ← SelectorSyntaxComparison.generate a b
              let body ← generate fuel p.spine q.spine
              let tail ← generate fuel rest other
              return .guard selected body tail
          | .forRange binder lo hi p :: rest, .forRange name otherLo otherHi q :: other =>
              if names : binder = name then
                if lower : FramedOperandNormalization.index lo =
                    FramedOperandNormalization.index otherLo then
                  if upper : FramedOperandNormalization.index hi =
                      FramedOperandNormalization.index otherHi then
                    let body ← generate fuel p.spine q.spine
                    let tail ← generate fuel rest other
                    return (by subst name; exact .range binder lower upper body tail)
                  else none
                else none
              else none
          | .call name args :: rest, .call other actuals :: more =>
              if names : name = other then
                let pair ← CallSyntaxComparison.generate args actuals
                let tail ← generate fuel rest more
                return (by subst other; exact .call pair tail)
              else none
          | _, _ => none

structure Result (code : CodeBlock) (decls : List (String × String × Nat))
    (gadgets : List Gadget) (budget fuel : Nat) (ctx : TargetExecution.Context)
    (source : Action) (right : List Prog) where
  tree : Action
  decoding : Derivation gadgets budget fuel ctx right tree
  compatible : List.Forall₂ (TargetReplayTransport.Relates code decls) (spine source) (spine tree)

theorem reflexive (tree : Action) :
    List.Forall₂ (TargetReplayTransport.Relates code decls) (spine tree) (spine tree) := by
  induction tree with
  | skip => exact .nil
  | atom a => exact .cons (.atom (TargetReplayEquivalence.atom_refl a)) .nil
  | seq a b ia ib => exact List.rel_append ia ib
  | guard pairs body ih => exact .cons (.guard ih rfl) .nil

theorem band_equal (same : FramedOperandNormalization.band a = FramedOperandNormalization.band b)
    (ctx : TargetExecution.Context) :
    (ValidationTraversal.offsetBand ctx.frame.logical a).at ctx.environment =
      (ValidationTraversal.offsetBand ctx.frame.logical b).at ctx.environment :=
  (FramedOperandNormalization.band_at ctx.environment ctx.frame.logical a).symm.trans
    ((congrArg (fun b ↦ (ValidationTraversal.offsetBand ctx.frame.logical b).at ctx.environment)
      same).trans (FramedOperandNormalization.band_at ctx.environment ctx.frame.logical b))

noncomputable def Compared.construct (c : Compared left right)
    (d : Derivation gadgets budget fuel ctx left tree) (code : CodeBlock)
    (decls : List (String × String × Nat)) : Result code decls gadgets budget fuel ctx tree right :=
  by
  apply Classical.choice
  induction c generalizing budget fuel ctx tree with
  | nil => cases d; exact ⟨⟨.skip, .nil, .nil⟩⟩
  | @protocol p q left right pair tail ih =>
      cases budget with
      | zero => cases d
      | succ budget =>
          obtain ⟨old, ⟨next⟩, rfl⟩ := TargetShapeInversion.protocol p d
          obtain ⟨out⟩ := ih next
          refine ⟨?_⟩
          exact ⟨.seq (.atom (.measurement ctx.environment
            (ctx.frame.protocol ctx.logicalFamily q))) out.tree, .protocol q out.decoding,
            .cons (.atom (pair.compatible ctx.frame ctx.logicalFamily ctx.environment code decls))
              out.compatible⟩
  | @primitive a b left right pair tail ih =>
      cases budget with
      | zero => cases d
      | succ budget =>
          have shaped : Derivation gadgets (budget + 1) fuel ctx
              (.stmt pair.left.data.statement :: left) tree := by
            simpa only [pair.left.equal] using d
          obtain ⟨old, ⟨next⟩, rfl⟩ := TargetShapeInversion.primitive pair.left.data shaped
          obtain ⟨out⟩ := ih next
          refine ⟨?_⟩
          refine ⟨.seq (.atom (pair.right.data.action ctx)) out.tree,
            .primitive (pair.right.equal.symm ▸ pair.right.data.kind)
              (by simpa only [pair.right.equal] using pair.right.data.decoded ctx) out.decoding,
            .cons (.atom ?_) out.compatible⟩
          rw [pair.actions ctx]
          exact TargetReplayEquivalence.atom_refl _
  | @preparation a b left right species bands tail ih =>
      cases budget with
      | zero => cases d
      | succ budget =>
          obtain ⟨old, ⟨next⟩, rfl⟩ := TargetShapeInversion.preparation species a d
          obtain ⟨out⟩ := ih next
          refine ⟨?_⟩
          exact ⟨.seq (.atom (.preparation species ctx.logicalFamily
            ((ValidationTraversal.offsetBand ctx.frame.logical b).at ctx.environment))) out.tree,
            .preparation (FlatBodyComparison.delivery ctx species b) out.decoding,
            .cons (.atom ⟨rfl, rfl, band_equal bands ctx⟩) out.compatible⟩
  | guard selected body tail ib it =>
      cases budget with
      | zero => cases d
      | succ budget =>
          obtain ⟨inner, old, ⟨inside⟩, ⟨next⟩, rfl⟩ := TargetShapeInversion.guard
            (SelectorSyntaxComparison.decoded ctx selected.first) d
          obtain ⟨a⟩ := ib inside
          obtain ⟨b⟩ := it next
          refine ⟨?_⟩
          exact ⟨.seq (.guard _ a.tree) b.tree,
            .guard (SelectorSyntaxComparison.decoded ctx selected.second) a.decoding b.decoding,
            .cons (.guard a.compatible (ScopedControlFraming.ceiling a.compatible)) b.compatible⟩
  | @range lo otherLo hi otherHi left right p q binder lower upper body tail ib it =>
      cases budget with
      | zero => cases d
      | succ budget =>
          obtain ⟨trees, old, steps, ⟨next⟩, rfl⟩ := TargetShapeInversion.range d
          let count := ctx.environment.eval hi - ctx.environment.eval lo
          let children := fun i (h : i < count) ↦
            Classical.choice (ib (Classical.choice (steps i h)))
          let output := fun i ↦ if h : i < count then (children i h).tree else Action.skip
          obtain ⟨out⟩ := it next
          refine ⟨?_⟩
          have lows := BodySyntaxComparison.bound_equal lower ctx.environment
          have highs := BodySyntaxComparison.bound_equal upper ctx.environment
          refine ⟨.seq (GuardedTargetExecution.sequence ((List.range count).map output)) out.tree,
            ?_, ?_⟩
          · have decoded : Derivation gadgets (budget + 1) fuel ctx
                (.forRange binder otherLo otherHi q :: right)
                (.seq (GuardedTargetExecution.sequence
                  ((List.range (ctx.environment.eval otherHi - ctx.environment.eval otherLo)).map
                    output)) out.tree) := by
              apply TargetComposition.Derivation.range output
              · intro i bound
                have h : i < count := by simpa only [count, lows, highs] using bound
                simpa only [output, dif_pos h, lows] using (children i h).decoding
              · exact out.decoding
            simpa only [count, lows, highs] using decoded
          · apply List.rel_append _ out.compatible
            apply CallRangeFraming.sequence_related
            intro i present
            have h : i < count := List.mem_range.mp present
            simpa only [output, dif_pos h] using (children i h).compatible
  | call pair tail ih =>
      cases budget with
      | zero => cases d
      | succ budget =>
          cases fuel with
          | zero => cases d
          | succ fuel =>
              obtain ⟨inside, gadget, inner, old, resolved, ⟨child⟩, ⟨next⟩, rfl⟩ :=
                TargetShapeInversion.call d
              obtain ⟨out⟩ := ih next
              refine ⟨?_⟩
              exact ⟨.seq inner out.tree,
                .call ((pair.called _ _ _).symm.trans resolved) child out.decoding,
                List.rel_append (reflexive inner) out.compatible⟩

#verify_clean generate
#verify_clean reflexive
#verify_clean band_equal
#verify_clean Compared.construct

end FormalRV.Compile.EmittedSyntaxComparison
