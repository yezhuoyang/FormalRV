import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBackConditional.HoareModAddBackFootprint
import FormalRV.QParamSpec.Hoare.Record.RecordNormalization

/-!
# Add-back: prepared input to selected source ket

This module proves `prepared_selected`: the actual placed add-back command maps the proposed prepared input
to its selected source ket (`target_density`) after forgetting exactly the scratch band, consuming the
conditional-adder source row. It is a source-independent bridge; the canonical conditional row is not
installed here.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareModAddBackPrepared

open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open HoareModAddBackPlacement (Layout command)
open HoareModAddBackEnvelope (family target amplitude coeff)
open HoareModAddBackFamily (indices label)
open HoareModAddBackLabels (afterAdd)
open ModAddBackRow (flagW)
open ResourceProof (gDefs)

theorem target_density (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (h : Layout (v "dim") (v "base") (v "bits") (v "cb") (v "rOff")) :
    PreparedState gDefs (F + 1) c (v "dim") { ket := target } =
      (1 / 2 : ℂ) • FormalRV.Shor.ProgramAdapters.CircPairRail.superOf (v "dim")
        (indices (v "dim") (v "bits")) (coeff true c v)
        (fun i ↦ label (v "base") (v "bits") (v "cb") (v "rOff") i.1
          (HoareModAddBackChain.result (v "bits") (v "p") i.2) (v "m")) := by
  change Ket.toVec _ _ _ _ _ * (Ket.toVec _ _ _ _ _)ᴴ = _
  rw [HoareModAddBackEnvelope.target_vector,
    RecordPartition.density_sqrt_weight (1 / 2) (by norm_num)]
  change ((1 / 2 : ℝ) : ℂ) • PreparedState gDefs (F + 1) c (v "dim")
    { ket := family true } = _
  rw [HoareModAddBackEnvelope.family_density true F c v hv h]
  simp only [ite_true, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]

theorem prepared_selected (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (h : Layout (v "dim") (v "base") (v "bits") (v "cb") (v "rOff"))
    (rows : underBinders gDefs (F + 1) HoareConstAddCoherent.maskedRow.binders.tail
      (HoareConstAddCoherent.context c (v "dim") (v "base") (v "bits" + 1)
        (v "cb") (v "p") (flagW (v "bits"))) (fun cc ↦
        SProp'.holds gDefs (F + 1) cc HoareConstAddCoherent.maskedRow.requires →
          BlockAt HoareConstAddCoherent.maskedRow gDefs (F + 1) cc (v "dim")
            (HoareConditionalAddPlacement.command (v "dim") (v "base") (v "bits" + 1)
              (v "cb") (v "p") (flagW (v "bits")))))
    (m : Fin (2 ^ 1)) (hm : m.val = v "m") :
    let rs := restWires (v "dim") (Ket.wires gDefs (F + 1) c target)
    forgetRest (v "dim") rs (RecordPartition.branch (v "dim") (v "cb" + v "rOff") 1 m
      (c_eval (command (v "dim") (v "base") (v "bits") (v "p") (v "cb") (v "rOff"))
        (PreparedState gDefs (F + 1) c (v "dim") { ket := family false }))) =
      forgetRest (v "dim") rs
        (PreparedState gDefs (F + 1) c (v "dim") { ket := target }) := by
  dsimp only
  rw [HoareModAddBackEnvelope.family_density false F c v hv h, target_density F c v hv h]
  have ha : coeff false c v = amplitude c (v "dim") := by
    funext i
    simp [coeff]
  rw [ha]
  simp only [Bool.false_eq_true, ite_false]
  rw [HoareModAddBackChannel.command_selected (F + 1) (v "dim") (v "base") (v "bits")
    (v "p") (v "cb") (v "rOff") c h (indices (v "dim") (v "bits"))
    (amplitude c (v "dim")) Prod.snd (fun i ↦ label (v "base") (v "bits") (v "cb")
      (v "rOff") i.1 i.2 0)
    (fun i hi ↦ ((HoareModAddBackFamily.mem_indices _ _ i).mp hi).2)
    (fun i _ ↦ HoareModAddBackFamily.input_facts _ _ _ _ _ i.1 i.2 h) _
    (fun q hlo hhi ↦ (HoareModAddBackFootprint.output_rest (F + 1) c v hv h q).mpr ⟨hlo, hhi⟩)
    (by
      intro q hq
      have hq := (HoareModAddBackFootprint.output_rest (F + 1) c v hv h q).mp hq
      have hd := h.records_after
      have hp := h.persistent_after
      unfold flagW
      omega) rows m]
  rw [HoareModAddBackFamily.selected_family _ _ _ _ _ _ h, hm]
  rfl

#verify_clean target_density
#verify_clean prepared_selected

end FormalRV.Audit.Gidney2025.HoareModAddBackPrepared
