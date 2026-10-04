import FormalRV.Compile.System.Physical.QecSystemControl

/-! Extending a QEC leaf interpreter preserves existing control proofs when the two
interpreters agree on the statements that actually occur. The obligation is local to the
source syntax, under arbitrary loop scopes. Opaque calls retain their original interface;
neither loop unrolling nor agreement on unrelated lowering branches is required. -/
namespace FormalRV.Compile.QecControlEffects
open FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open SystemInstrument QecSystemControl

def statements : Source → List Statement
  | .skip | .call _ _ => []
  | .stmt instruction => [instruction]
  | .seq first second => statements first ++ statements second
  | .guard _ body | .forRange _ _ _ body => statements body

theorem run_agree (left right : SourceLeaf α) (calls : SourceCalls α)
    (seam : Option FormalRV.System.SysProg.RecordBand) (source : Source)
    (same : ∀ scope instruction, instruction ∈ statements source →
      left scope instruction = right scope instruction) (env : Environment) :
    QecSystemControl.run left calls seam env source =
      QecSystemControl.run right calls seam env source := by
  induction source generalizing env with
  | skip => rfl
  | stmt instruction =>
    exact same env instruction (List.mem_singleton_self _)
  | seq first second ihFirst ihSecond =>
    have a := ihFirst (fun scope instruction member ↦ same scope instruction
      (List.mem_append_left _ member)) env
    have b := ihSecond (fun scope instruction member ↦ same scope instruction
      (List.mem_append_right _ member)) env
    funext state
    simp only [QecSystemControl.run, a, b]
  | guard selectors body ih =>
    funext state
    simp only [QecSystemControl.run, ih same env]
  | forRange name lo hi body ih =>
    apply indices_congr
    intro j member
    exact ih same _
  | call name args => rfl

#verify_clean run_agree
end FormalRV.Compile.QecControlEffects
