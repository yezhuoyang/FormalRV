import FormalRV.Compile.Passes.Certify.CertifyDistinct
import FormalRV.Compile.Passes.Encoding.EncodingInstance

/-!
# One declared code: a syntactic test decides the model obligation

The single-code form of `CertifyDistinctM`. `codeLogicalB` multiplies out Pauli words over the whole
register for every target of the printed program; `distinctB` only reads the target's addresses.

* `codeLogicalB_of_layout`: a checked code on a valid layout represents every compatible target;
* `distinctB_sound`: `distinctB` implies `codeLogicalB` for `famPlacement`, the placement of the
  register `multiBlock` (data blocks of one family, then the logical-ancilla blocks);
* `qokB_of_distinct`: the obligation of `compile_sound_certified`, from the syntactic test.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes

open FormalRV.Compile.Passes.Layout (famPlacement)
open FormalRV.Compile.Passes.QecSemantics (Env GroundFactor Delivery)
open FormalRV.QParamQEC.Syntax (CodeBlock Gadget Prog)
open FormalRV.Compile.AddressedPauliMatrix
open FormalRV.Compile.CodeInterpretation (checkCode denseOper_real)
open FormalRV.Compile.TranslationValidation (factorsCommute)

/-- **A checked code on a valid layout represents every compatible target.** -/
theorem codeLogicalB_of_layout {code : CodeBlock} (hc : checkCode code = true) {width : Nat}
    {place : Placement} {t : List GroundFactor}
    (layout : VirtualLayout.Valid width code.n place t) (logical : ∀ f ∈ t, f.2.2.1 < code.k)
    (compatible : t.Pairwise factorsCommute) : codeLogicalB code width place t = true := by
  have hmem : ∀ f ∈ t, address f ∈ addresses t := fun f hf ↦ by
    simp only [addresses, List.mem_eraseDups]
    exact List.mem_map.mpr ⟨f, hf, rfl⟩
  unfold codeLogicalB
  rw [AddressedActionComplete.interpreted code hc t logical]
  simp only [quantumCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hp
    exact AddressedActionComplete.word_real code hc f (logical f hf)
  · refine List.pairwise_map.mpr (compatible.imp_of_mem fun {f g} hf hg allowed ↦ ?_)
    exact AddressedActionComplete.word_commutes code hc layout f g (hmem f hf) (hmem g hg)
      (logical f hf) (logical g hg) allowed
  · intro g hg
    obtain ⟨a, ha, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hg
    refine ⟨⟨ambient_width .., denseOper_real code.n row⟩, ?_⟩
    intro p hp
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hp
    exact AddressedActionComplete.word_centralizes code hc layout f (hmem f hf) (logical f hf) a ha
      row hrow

/-- **The syntactic test**: every factor is a logical qubit of one of the `cd` data blocks of family
`fam` or of the `ca` logical-ancilla blocks, and factors on one logical qubit are of one kind. -/
def distinctB (fam : String) (k cd ca : Nat) (t : List GroundFactor) : Bool :=
  t.all (fun f ↦ decide (f.2.2.1 < k) &&
      ((f.1 == "LogicalAncilla" && decide (f.2.1 < ca)) || (f.1 == fam && decide (f.2.1 < cd)))) &&
    decide (t.Pairwise factorsCommute)

/-- `distinctB` implies the check over the register's Pauli words. -/
theorem distinctB_sound {fam : String} (hfam : fam ≠ "LogicalAncilla") {code : CodeBlock}
    (hc : checkCode code = true) {cd ca : Nat} (t : List GroundFactor)
    (h : distinctB fam code.k cd ca t = true) :
    codeLogicalB code (code.n * (cd + ca)) (famPlacement code.n cd) t = true := by
  simp only [distinctB, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨hall, hpair⟩ := h
  have hadr : ∀ a ∈ addresses t,
      (a.1 = "LogicalAncilla" ∧ a.2 < ca) ∨ (a.1 = fam ∧ a.2 < cd) := by
    intro a ha
    obtain ⟨f, hf, rfl⟩ := mem_addresses ha
    exact (hall f hf).2
  -- the block of an address, counted over the whole register
  have hblk : ∀ a ∈ addresses t, ∀ i,
      famPlacement code.n cd a i = code.n * (if a.1 = "LogicalAncilla" then cd + a.2 else a.2) +
      i :=
    fun _ _ _ ↦ rfl
  refine codeLogicalB_of_layout hc ⟨?_, ?_⟩ (fun f hf ↦ (hall f hf).1) hpair
  · intro a ha i hi
    rw [hblk a ha]
    have hb : (if a.1 = "LogicalAncilla" then cd + a.2 else a.2) < cd + ca := by
      rcases hadr a ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [ite_eq_left h1]; omega
      · rw [ite_eq_right (by rw [h1]; exact hfam)]; omega
    calc _ < code.n * ((if a.1 = "LogicalAncilla" then cd + a.2 else a.2) + 1) := by
            rw [Nat.mul_succ]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ hb
  · intro a ha b hb i hi j hj heq
    rw [hblk a ha, hblk b hb] at heq
    have hij : i = j := by
      have := congrArg (· % code.n) heq
      simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using this
    subst hij
    have hab := Nat.eq_of_mul_eq_mul_left (by omega : 0 < code.n) (Nat.add_right_cancel heq)
    refine ⟨?_, rfl⟩
    rcases hadr a ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hadr b hb with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [ite_eq_left h1, ite_eq_left h3] at hab
      exact Prod.ext (h1.trans h3.symm) (by omega)
    · rw [ite_eq_left h1, ite_eq_right (by rw [h3]; exact hfam)] at hab
      omega
    · rw [ite_eq_right (by rw [h1]; exact hfam), ite_eq_left h3] at hab
      omega
    · rw [ite_eq_right (by rw [h1]; exact hfam), ite_eq_right (by rw [h3]; exact hfam)] at hab
      exact Prod.ext (h1.trans h3.symm) hab

/-- **The model obligation of `compile_sound_certified`, from the syntactic test.** -/
theorem qokB_of_distinct {fam : String} (hfam : fam ≠ "LogicalAncilla") {code : CodeBlock}
    (hc : checkCode code = true) {cd ca : Nat} {db : Delivery → String × Nat × Nat → Bool}
    {qgs : List Gadget} {fuel : Nat} {env : Env} {body : Prog}
    (h : qokB (distinctB fam code.k cd ca) db qgs fuel env body = true) :
    qokB (codeLogicalB code (code.n * (cd + ca)) (famPlacement code.n cd)) db qgs fuel env body =
      true :=
  qokB_mono (distinctB_sound hfam hc) (fun _ _ h ↦ h) h

#verify_clean qokB_of_distinct

end FormalRV.Compile.Passes
