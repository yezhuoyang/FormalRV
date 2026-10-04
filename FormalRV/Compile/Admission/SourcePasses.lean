import FormalRV.Compile.Lowering.Walk.EffectInference
import Mathlib.Data.List.Nodup

/-! Contracts for source-interface admission and source-indexed write-effect analysis.
These use the actual QPPM AST and existing effect semantics. They do not assert that OCaml's
scope normalization preserves semantics, or that all subsequent lowering passes are verified. -/
namespace FormalRV.Compile.SourcePasses

open FormalRV.QParamPPM

def interfacesValid (source : QppmFile) : Prop :=
  source.params.Nodup ∧ (source.gadgets.map PPMGadget.name).Nodup ∧
    ∀ gadget ∈ source.gadgets, gadget.params.Nodup

def checkInterfaces (source : QppmFile) : Bool :=
  decide source.params.Nodup && decide (source.gadgets.map PPMGadget.name).Nodup &&
    source.gadgets.all (fun gadget ↦ decide gadget.params.Nodup)

theorem checkInterfaces_iff (source : QppmFile) :
    checkInterfaces source = true ↔ interfacesValid source := by
  simp [checkInterfaces, interfacesValid, List.all_eq_true, and_assoc]

structure Named where
  source : QppmFile
  valid : interfacesValid source

def admitInterfaces (source : QppmFile) : Option Named :=
  if h : checkInterfaces source = true then
    some ⟨source, (checkInterfaces_iff source).mp h⟩
  else none

theorem admitted_source (h : admitInterfaces source = some named) : named.source = source := by
  unfold admitInterfaces at h
  split at h
  · cases h
    rfl
  · contradiction

/-- An admitted formal name identifies one argument position, hence one resource parameter. -/
theorem formal_positions_unique (named : Named) (gadget : PPMGadget)
    (member : gadget ∈ named.source.gadgets)
    {i j : Nat} (hi : i < gadget.params.length) (hj : j < gadget.params.length) :
    gadget.params[i] = gadget.params[j] ↔ i = j := by
  exact (named.valid.2.2 gadget member).getElem_inj_iff

/-- Analysis is indexed by the exact source it describes, including normalized bodies. -/
structure Analyzed (source : QppmFile) where
  effects : EffectInference.Table
  checked : EffectInference.check source.gadgets effects = true

def analyze (source : QppmFile) : Analyzed source :=
  ⟨EffectInference.infer source.gadgets, EffectInference.infer_checked source.gadgets⟩

/-- Later passes consume the established effect invariant without repeating the analysis. -/
theorem Analyzed.sound (analysis : Analyzed source)
    (derivation : SourceComposition.Derivation code decls source.gadgets fuel ctx program
      before target after) :
    SourceEffects.Branches (SourceEffects.body (EffectInference.lookup analysis.effects) program)
      before after :=
  EffectInference.checked_sound analysis.effects analysis.checked derivation

#verify_clean checkInterfaces_iff
#verify_clean admitted_source
#verify_clean formal_positions_unique
#verify_clean Analyzed.sound

end FormalRV.Compile.SourcePasses
