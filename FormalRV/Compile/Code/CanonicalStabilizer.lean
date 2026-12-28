import FormalRV.QEC.StabilizerCode
import FormalRV.PPM.Rules.PPMUpdateInvariants
import FormalRV.Verifier.ProofGate

/-!
# Canonical product surgery as an arbitrary Pauli stabilizer code

This module builds the merged code of canonical product surgery as an arbitrary Pauli stabilizer
code (`merged`): each original check receives an identity on the surgery ancilla (`appendAncilla`),
the connection check is `P ⊗ X` and the bare check is `I ⊗ X`. `merged_valid` shows the construction
is valid for centralizing targets with mixed axes, including Y, and `mergedOutcome_valid` does the
same for the signed outcome code; the merged code need not be CSS-shaped
(`fiveQubitY_merged_not_css`, `css_input_Y_merge_is_not_css`). `StabilizerCode.valid` certifies
check lengths and pairwise commutation; it does not certify sign consistency, independence, distance
or an instrument, which are separate obligations.
-/

namespace FormalRV.Compile.CanonicalStabilizer

open FormalRV.QEC FormalRV.Framework.PauliSem FormalRV.Framework.PPMOp
open FormalRV.Framework.PPMUpdate

/-- Append the specified Pauli on one new qubit, retaining the complete input phase. -/
def appendAncilla (p : PauliString) (a : Pauli) : PauliString :=
  ⟨p.phase, p.ops ++ [a]⟩

/-- Explicit merged generators, without a CSS-only cast or an asserted code parameter. -/
def merged (c : StabilizerCode) (p : PauliString) : StabilizerCode :=
  ⟨c.n + 1, c.checks.map (fun g ↦ appendAncilla g .I) ++
    [appendAncilla p .X, appendAncilla (PauliString.identity c.n) .X]⟩

theorem merged_n (c : StabilizerCode) (p : PauliString) : (merged c p).n = c.n + 1 := rfl

/-- Commuting appended letters preserve the commutation relation on the original register. -/
theorem appendAncilla_commutes (p q : PauliString) (a b : Pauli)
    (hlen : p.ops.length = q.ops.length) (hab : a.commutes b = true) :
    (appendAncilla p a).commutes (appendAncilla q b) = p.commutes q := by
  simp only [appendAncilla, PauliString.commutes]
  rw [List.zip_append hlen]
  simp [hab]

private theorem commutes_identity_right (p : PauliString) (n : Nat) :
    p.commutes (PauliString.identity n) = true := by
  have hzero : ∀ (ops : List Pauli) (k : Nat),
      (ops.zip (List.replicate k Pauli.I)).countP (fun ab ↦ !ab.1.commutes ab.2) = 0 := by
    intro ops
    induction ops with
    | nil => intro k; simp
    | cons a rest ih =>
      intro k
      cases k with
      | zero => simp
      | succ k =>
        simp only [List.replicate_succ, List.zip_cons_cons, List.countP_cons]
        rw [ih k]
        cases a <;> rfl
  simp [PauliString.commutes, PauliString.identity, hzero]

/-- A correctly sized centralizing target yields a structurally valid merged stabilizer code. -/
theorem merged_valid (c : StabilizerCode) (p : PauliString) (hc : c.valid = true)
    (hp : p.ops.length = c.n) (hcentral : ∀ g ∈ c.checks, p.commutes g = true) :
    (merged c p).valid = true := by
  simp only [StabilizerCode.valid, StabilizerState.valid, StabilizerState.valid_length,
    StabilizerState.valid_commuting, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hc ⊢
  have hlen := hc.1
  have hcomm := hc.2
  constructor
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨g, hgm, rfl⟩ := List.mem_map.mp hg
      simp [appendAncilla, hlen g hgm, merged]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> simp [appendAncilla, hp, PauliString.identity, merged]
  · intro g hg h hh
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨g, hgm, rfl⟩ := List.mem_map.mp hg
      rcases List.mem_append.mp hh with hh | hh
      · obtain ⟨h, hhm, rfl⟩ := List.mem_map.mp hh
        rw [appendAncilla_commutes _ _ _ _ ((hlen g hgm).trans (hlen h hhm).symm) rfl]
        exact hcomm g hgm h hhm
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl
        · rw [appendAncilla_commutes _ _ _ _ ((hlen g hgm).trans hp.symm) rfl,
            commutes_symm _ _ ((hlen g hgm).trans hp.symm)]
          exact hcentral g hgm
        · rw [appendAncilla_commutes _ _ _ _ (by simp [PauliString.identity, hlen g hgm]) rfl]
          exact commutes_identity_right g c.n
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · rcases List.mem_append.mp hh with hh | hh
        · obtain ⟨h, hhm, rfl⟩ := List.mem_map.mp hh
          rw [appendAncilla_commutes _ _ _ _ (hp.trans (hlen h hhm).symm) rfl]
          exact hcentral h hhm
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
          rcases hh with rfl | rfl
          · exact commutes_self _
          · rw [appendAncilla_commutes _ _ _ _ (by simp [PauliString.identity, hp]) rfl]
            exact commutes_identity_right p c.n
      · rw [commutes_symm]
        · rcases List.mem_append.mp hh with hh | hh
          · obtain ⟨h, hhm, rfl⟩ := List.mem_map.mp hh
            rw [appendAncilla_commutes _ _ _ _ (by simp [PauliString.identity, hlen h hhm]) rfl]
            exact commutes_identity_right h c.n
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
            rcases hh with rfl | rfl
            · rw [appendAncilla_commutes _ _ _ _ (by simp [PauliString.identity, hp]) rfl]
              exact commutes_identity_right p c.n
            · exact commutes_self _
        · rcases List.mem_append.mp hh with hh | hh
          · obtain ⟨h, hhm, rfl⟩ := List.mem_map.mp hh
            simp [appendAncilla, PauliString.identity, hlen h hhm]
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
            rcases hh with rfl | rfl <;> simp [appendAncilla, PauliString.identity, hp]

/-- Interpret a decoded negative outcome by negating that check's existing phase. -/
def outcomeSign (g : PauliString) (negative : Bool) : PauliString :=
  { g with phase := if negative then g.phase.neg else g.phase }

/-- The merged checks with their decoded syndrome signs. Original data-check phases are
preserved; only the connection and bare checks receive their own observed outcome sign. -/
def mergedOutcome (c : StabilizerCode) (p : PauliString) (connection bare : Bool) :
    StabilizerCode :=
  ⟨c.n + 1, c.checks.map (fun g ↦ appendAncilla g .I) ++
    [outcomeSign (appendAncilla p .X) connection,
      outcomeSign (appendAncilla (PauliString.identity c.n) .X) bare]⟩

/-- Structural validity is independent of decoded signs because it checks only lengths
and commutation. Inconsistent or impossible signed outcomes are not ruled out here. -/
theorem mergedOutcome_valid_eq (c : StabilizerCode) (p : PauliString)
    (connection bare : Bool) :
    (mergedOutcome c p connection bare).valid = (merged c p).valid := by
  simp [mergedOutcome, merged, outcomeSign, StabilizerCode.valid,
    StabilizerState.valid, StabilizerState.valid_length, StabilizerState.valid_commuting,
    List.all_append, List.all_map, PauliString.commutes]
  rfl

/-- Every signed branch has correctly shaped, commuting checks. This does not assert a
nonzero codespace for every outcome; the instrument theorem accounts for branch weights. -/
theorem mergedOutcome_valid (c : StabilizerCode) (p : PauliString) (connection bare : Bool)
    (hc : c.valid = true) (hp : p.ops.length = c.n)
    (hcentral : ∀ g ∈ c.checks, p.commutes g = true) :
    (mergedOutcome c p connection bare).valid = true := by
  rw [mergedOutcome_valid_eq]
  exact merged_valid c p hc hp hcentral

/-- A Y logical on the non-CSS five-qubit code, with its phase carried explicitly. -/
def fiveQubitY : PauliString := ⟨.plus, List.replicate 5 .Y⟩

theorem fiveQubitY_merged_valid : (merged code513 fiveQubitY).valid = true := by decide

theorem fiveQubitY_merged_not_css : (merged code513 fiveQubitY).isCSSShaped = false := by
  decide

/-- Steane's transversal Y centralizes its CSS checks; the appended X makes a mixed-axis
connection check. Its structural validity does not justify classifying the merge as CSS. -/
def steaneY : PauliString := ⟨.plus, List.replicate 7 .Y⟩

theorem css_input_Y_merge_is_not_css :
    steaneCSS.toStabilizerCode.isCSSShaped = true ∧
    (merged steaneCSS.toStabilizerCode steaneY).valid = true ∧
    (merged steaneCSS.toStabilizerCode steaneY).isCSSShaped = false := by decide

#verify_clean merged_n
#verify_clean appendAncilla_commutes
#verify_clean merged_valid
#verify_clean mergedOutcome_valid_eq
#verify_clean mergedOutcome_valid
#verify_clean fiveQubitY_merged_valid
#verify_clean fiveQubitY_merged_not_css
#verify_clean css_input_Y_merge_is_not_css

end FormalRV.Compile.CanonicalStabilizer
