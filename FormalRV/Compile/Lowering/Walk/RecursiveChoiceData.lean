import FormalRV.Compile.Lowering.Walk.RecursiveChoice
import FormalRV.Compile.Lowering.Walk.HierarchicalFile

/-! Source-side data bounds include both parameter arms. The older local operand collector
does not inspect choices, so its bound alone cannot justify this larger accepted fragment. -/
namespace FormalRV.Compile.RecursiveChoice

open FormalRV.QParamPPM

def operands : QParamPPMAST → List PFactorS
  | .app first second | .ite _ first second => operands first ++ operands second
  | .cond _ body => operands body
  | .embed offset body => (operands body).map (LocalLowering.embeddedFactor offset)
  | source => LocalLowering.operands source

def DataWithin (width : Nat) (ctx : Instrument.Context) (source : QParamPPMAST) : Prop :=
  ∀ f ∈ operands source, f.reg = .q → ∃ i, ctx.site .q f.qubit = .ok i ∧ i < width

theorem local_operands (source : QParamPPMAST) :
    ∀ f ∈ LocalLowering.operands source, f ∈ operands source := by
  induction source with
  | app first second firstIH secondIH =>
      intro f member
      rcases List.mem_append.mp member with member | member
      · exact List.mem_append_left _ (firstIH f member)
      · exact List.mem_append_right _ (secondIH f member)
  | cond site body bodyIH => exact bodyIH
  | embed offset body bodyIH =>
      intro f member
      obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
      exact List.mem_map.mpr ⟨original, bodyIH original originalMember, rfl⟩
  | ite predicate first second firstIH secondIH => simp [LocalLowering.operands]
  | _ => exact fun f member ↦ member

theorem DataWithin.local (bounded : DataWithin width ctx source) :
    LocalLowering.DataWithin width ctx source :=
  fun f member ↦ bounded f (local_operands source f member)

theorem DataWithin.embedded (bounded : DataWithin width ctx (.embed offset body)) :
    DataWithin width (ctx.embedded offset) body := by
  intro factor member isData
  obtain ⟨i, placed, bound⟩ := bounded (LocalLowering.embeddedFactor offset factor)
    (List.mem_map.mpr ⟨factor, member, rfl⟩) isData
  refine ⟨i, ?_, bound⟩
  cases address : ctx.place (ctx.index offset + ctx.index factor.qubit) <;>
    simp_all [LocalLowering.embeddedFactor, Instrument.Context.site, Instrument.Context.embedded,
      Instrument.Context.index, nexpr_eval]

theorem Lowered.source_data (d : Lowered cfg state serial source result)
    (bounded : DataWithin width ctx source) :
    DynamicFileScope.sourceBounds width (SourceExecution.expand gadgets fuel ctx source) =
      true := by
  induction d generalizing ctx with
  | «local» accepted =>
      exact (HierarchicalLowering.derive _ _ _ _ accepted).source_data bounded.local
  | embed indexed inside insideIH =>
      simpa only [SourceComposition.expansion] using insideIH bounded.embedded
  | guard indexed selected inside insideIH =>
      simpa only [SourceComposition.expansion] using insideIH bounded
  | seq left right firstIH secondIH =>
      have first := firstIH (fun f member ↦ bounded f (List.mem_append_left _ member))
      have second := secondIH (fun f member ↦ bounded f (List.mem_append_right _ member))
      simpa only [SourceComposition.expansion] using Bool.and_eq_true_iff.mpr ⟨first, second⟩
  | @choice cfg state serial predicate guard first second a b indexed left right firstIH secondIH =>
      have first := firstIH (fun f member ↦ bounded f (List.mem_append_left _ member))
      have second := secondIH (fun f member ↦ bounded f (List.mem_append_right _ member))
      rw [SourceComposition.expansion] at first second
      rw [SourceComposition.expansion]
      cases selected : predicate.eval ctx.env ctx.aenv <;>
        simp only [SourceExecution.expandBody, selected, Bool.false_eq_true, if_false, if_true]
      · exact second
      · exact first

#verify_clean local_operands
#verify_clean DataWithin.local
#verify_clean DataWithin.embedded
#verify_clean Lowered.source_data

end FormalRV.Compile.RecursiveChoice
