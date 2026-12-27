import FormalRV.Compile.Register.AmbientCommutation
import FormalRV.Compile.Code.LogicalCommutation
import FormalRV.Compile.Execution.AddressedExecution

/-!
# Observable action completeness from the code check

This module derives observable action completeness from the actual code check and logical operands. The placed
Pauli `word` of a ground factor is the code's exact operand (`word_exact`, `word_selected`, `word_real`), and
physical commutation and centralization follow from the code's symplectic table and an injective virtual
inventory layout (`word_commutes`, `word_centralizes`); `interpreted` and `checked` give the resulting action
facts. No dense-support quantum check is a premise.
-/

namespace FormalRV.Compile.AddressedActionComplete

open FormalRV.Framework.PauliSem
open FormalRV.QParamQEC.Syntax (CodeBlock)
open TranslationValidation CodeInterpretation AddressedPauliMatrix SignedPauliMatrix

def word (code : CodeBlock) (width : Nat) (place : Placement) (f : GroundFactor) : PauliString :=
  (addressedFactor code width place f).getD (PauliString.identity width)

theorem word_exact (code : CodeBlock) (f : GroundFactor) (p : PauliString)
    (selected : selectedLogical code f.2.2.2 f.2.2.1 = some p) :
    word code width place f = ambient width code.n (place (address f)) p := by
  simp [word, addressedFactor, selected]

theorem word_selected (code : CodeBlock) (checked : checkCode code = true)
    (f : GroundFactor) (logical : f.2.2.1 < code.k) :
    addressedFactor code width place f = some (word code width place f) := by
  obtain ⟨p, hp⟩ := LogicalCommutation.selected_exists code checked f.2.2.2 f.2.2.1 logical
  simp [word, addressedFactor, hp]

theorem word_real (code : CodeBlock) (checked : checkCode code = true)
    (f : GroundFactor) (logical : f.2.2.1 < code.k) :
    realAtWidth width (word code width place f) := by
  obtain ⟨p, hp⟩ := LogicalCommutation.selected_exists code checked f.2.2.2 f.2.2.1 logical
  rw [word_exact code f p hp]
  exact ⟨ambient_width .., checked_logical_real code checked _ _ logical p hp⟩

theorem word_commutes (code : CodeBlock) (checked : checkCode code = true)
    (layout : VirtualLayout.Valid width code.n place inventory)
    (a b : GroundFactor) (ha : address a ∈ addresses inventory)
    (hb : address b ∈ addresses inventory)
    (la : a.2.2.1 < code.k) (lb : b.2.2.1 < code.k) (allowed : factorsCommute a b) :
    (word code width place a).commutes (word code width place b) = true := by
  obtain ⟨p, hp⟩ := LogicalCommutation.selected_exists code checked a.2.2.2 a.2.2.1 la
  obtain ⟨q, hq⟩ := LogicalCommutation.selected_exists code checked b.2.2.2 b.2.2.1 lb
  rw [word_exact code a p hp, word_exact code b q hq]
  by_cases same : address a = address b
  · obtain ⟨c, hc, _, _⟩ := checkCode_sound code checked
    have wp := (checked_logical code checked c hc _ _ la p hp).2.1
    have wq := (checked_logical code checked c hc _ _ lb q hq).2.1
    rw [← same, AmbientCommutation.same_block p q wp wq
      (layout.bounded _ ha) (fun i hi j hj eq ↦ (layout.injective _ ha _ ha i hi j hj eq).2)]
    apply LogicalCommutation.compatible code checked _ _ la lb _ _ _ p q hp hq
    rcases allowed with axes | wires
    · exact Or.inl axes
    · right
      intro sameLogical
      apply wires
      have family := congrArg Prod.fst same
      have block := congrArg Prod.snd same
      exact Prod.ext family (Prod.ext block sameLogical)
  · apply AmbientCommutation.different_blocks
    intro i hi j hj equal
    exact same (layout.injective _ ha _ hb i hi j hj equal).1

theorem word_centralizes (code : CodeBlock) (checked : checkCode code = true)
    (layout : VirtualLayout.Valid width code.n place inventory)
    (f : GroundFactor) (hf : address f ∈ addresses inventory) (logical : f.2.2.1 < code.k)
    (a : Address) (ha : a ∈ addresses inventory) (g : FormalRV.QParamQEC.Syntax.CodeOper)
    (hg : g ∈ code.stabs) :
    (word code width place f).commutes
      (ambient width code.n (place a) (denseOper code.n g)) = true := by
  obtain ⟨p, hp⟩ := LogicalCommutation.selected_exists code checked f.2.2.2 f.2.2.1 logical
  rw [word_exact code f p hp]
  by_cases same : address f = a
  · obtain ⟨c, hc, _, _⟩ := checkCode_sound code checked
    obtain ⟨_, wp, central⟩ := checked_logical code checked c hc _ _ logical p hp
    rw [← same, AmbientCommutation.same_block p (denseOper code.n g) wp
      (by simp [denseOper]) (layout.bounded _ hf)
      (fun i hi j hj eq ↦ (layout.injective _ hf _ hf i hi j hj eq).2)]
    apply central
    rw [interpreted_checks code c hc]
    exact List.mem_map.mpr ⟨g, hg, rfl⟩
  · apply AmbientCommutation.different_blocks
    intro i hi j hj equal
    exact same (layout.injective _ hf _ ha i hi j hj equal).1

theorem interpreted (code : CodeBlock) (checked : checkCode code = true)
    (factors : List GroundFactor) (logical : ∀ f ∈ factors, f.2.2.1 < code.k) :
    interpret code width place factors = some
      ⟨factors.map (word code width place), parentPaulis code width place factors⟩ := by
  have mapped : factors.mapM (addressedFactor code width place) =
      some (factors.map (word code width place)) := by
    induction factors with
    | nil => rfl
    | cons f fs ih =>
      rw [List.mapM_cons, word_selected code checked f (logical f (by simp)),
        ih (fun g hg ↦ logical g (by simp [hg]))]
      rfl
  simp [interpret, mapped]

theorem checked (code : CodeBlock) (codeChecked : checkCode code = true)
    (layout : VirtualLayout.Valid width code.n place inventory)
    (factors : List GroundFactor) (logical : ∀ f ∈ factors, f.2.2.1 < code.k)
    (present : ∀ a ∈ addresses factors, a ∈ addresses inventory)
    (compatible : factors.Pairwise factorsCommute) :
    AddressedExecution.checkAction code width place inventory factors = true := by
  have member (f : GroundFactor) (hf : f ∈ factors) : address f ∈ addresses inventory := by
    apply present
    simp only [addresses, List.mem_eraseDups]
    exact List.mem_map.mpr ⟨f, hf, rfl⟩
  have real : ∀ p ∈ factors.map (word code width place), realAtWidth width p := by
    intro p hp
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hp
    exact word_real code codeChecked f (logical f hf)
  have commuting : (factors.map (word code width place)).Pairwise
      (fun p q ↦ p.commutes q = true) := by
    apply List.pairwise_map.mpr
    apply compatible.imp_of_mem
    intro f g hf hg allowed
    exact word_commutes code codeChecked layout f g (member f hf) (member g hg)
      (logical f hf) (logical g hg) allowed
  have parents : ∀ g ∈ parentPaulis code width place inventory,
      realAtWidth width g ∧ ∀ p ∈ factors.map (word code width place), p.commutes g = true := by
    intro g hg
    obtain ⟨a, ha, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hg
    refine ⟨⟨ambient_width .., denseOper_real code.n row⟩, ?_⟩
    intro p hp
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hp
    exact word_centralizes code codeChecked layout f (member f hf) (logical f hf) a ha row hr
  simp only [AddressedExecution.checkAction, codeChecked,
    (layout.extend factors present).checked, decide_eq_true present, Bool.true_and,
    interpreted code codeChecked factors logical, AddressedExecution.globalize, quantumCheck,
    Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨⟨real, decide_eq_true commuting⟩, parents⟩

#verify_clean word_exact
#verify_clean word_selected
#verify_clean word_real
#verify_clean word_commutes
#verify_clean word_centralizes
#verify_clean interpreted
#verify_clean checked

end FormalRV.Compile.AddressedActionComplete
