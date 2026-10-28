import FormalRV.Compile.Passes.Certify.CertifyDistinctM

/-!
# The syntactic model test for a register of segments

Design: `compiler/_scratch/l5-multifamily-20261003/DESIGN.md` §4 (Stage F).

`SegLay` is the placement of homogeneous segments (a family, one code, `count` blocks, a physical
offset) and one ancilla register past them, abstractly: only the offsets, the bounds and the
separation of distinct families are used.  `distinctBS` reads the target and the segment table
only (never an operator of a code): every factor's logical index is below its family's `k` and its
block below the family's count, and two factors on one block commute.  `distinctBS_sound`: it
implies `codeLogicalB` for the table of the segments' codes, for every table of checked codes.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open FormalRV.QParamQEC.Syntax (CodeBlock)
open FormalRV.Compile.AddressedPauliMatrix
open FormalRV.Compile.CodeInterpretation (checkCode)
open FormalRV.Compile.TranslationValidation (factorsCommute)
open FormalRV.Compile.Passes.QecSemantics (GroundFactor)

/-- The segments of a register: for each data family, its physical offset, its code and its block
count; the physical width of the data segments. -/
structure SegLay where
  find : String → Option (Nat × CodeBlock × Nat)
  total : Nat
  bound : ∀ F nb code count, find F = some (nb, code, count) → nb + code.n * count ≤ total
  apart : ∀ F F' nb nb' code code' count count', F ≠ F' → find F = some (nb, code, count) →
    find F' = some (nb', code', count') →
      nb + code.n * count ≤ nb' ∨ nb' + code'.n * count' ≤ nb
  names : ∀ F nb code count, find F = some (nb, code, count) → F ≠ "LogicalAncilla"
  checked : ∀ F nb code count, find F = some (nb, code, count) → checkCode code = true

namespace SegLay

variable (S : SegLay) (anc : CodeBlock) (ca : Nat)

/-- The code of a family: the ancilla code for `LogicalAncilla`, else the segment's. -/
def code : CodeTable := fun F ↦
  if F = "LogicalAncilla" then some anc else (S.find F).map (·.2.1)

/-- Block `(F, b)` of a data segment on the physical wires `nb + n·b + i`; ancilla block `b` on
`total + n_anc·b + i`. -/
def place : Placement := fun a i ↦
  if a.1 = "LogicalAncilla" then S.total + (anc.n * a.2 + i)
  else match S.find a.1 with
    | some (nb, code, _) => nb + (code.n * a.2 + i)
    | none => 0

/-- The logical qubits per block of a family (zero when it has no code). -/
def k : String → Nat := fun F ↦ ((S.code anc F).map (·.k)).getD 0

/-- The number of blocks of a family. -/
def count : String → Nat := fun F ↦
  if F = "LogicalAncilla" then ca else ((S.find F).map (·.2.2)).getD 0

/-- The physical offset of a family's first block. -/
def lo : String → Nat := fun F ↦
  if F = "LogicalAncilla" then S.total else match S.find F with
    | some (nb, _, _) => nb
    | none => 0

theorem code_of {F : String} {c : CodeBlock} (h : S.code anc F = some c) :
    (F = "LogicalAncilla" ∧ c = anc) ∨
      (F ≠ "LogicalAncilla" ∧ ∃ nb count, S.find F = some (nb, c, count)) := by
  unfold SegLay.code at h
  split at h
  · rename_i hF
    exact Or.inl ⟨hF, (Option.some.inj h).symm⟩
  · rename_i hF
    obtain ⟨⟨nb, c', count⟩, hf, hc⟩ := Option.map_eq_some_iff.mp h
    exact Or.inr ⟨hF, nb, count, by simpa [← hc] using hf⟩

theorem place_eq {a : Address} {c : CodeBlock} (h : S.code anc a.1 = some c) (i : Nat) :
    S.place anc a i = S.lo a.1 + (c.n * a.2 + i) ∧
      S.lo a.1 + c.n * S.count ca a.1 ≤ S.total + anc.n * ca := by
  rcases S.code_of anc h with ⟨hF, hc⟩ | ⟨hF, nb, count, hf⟩
  · rw [hc]
    refine ⟨?_, ?_⟩ <;> simp [SegLay.place, SegLay.lo, SegLay.count, hF]
  · have hb := S.bound _ _ _ _ hf
    refine ⟨?_, ?_⟩
    · simp [SegLay.place, SegLay.lo, hF, hf]
    · simp only [SegLay.lo, SegLay.count, hF, if_false, hf, Option.map_some, Option.getD_some]
      omega

end SegLay

section test

variable (S : SegLay) (anc : CodeBlock) (ca : Nat)

/-- **The syntactic test for a register of segments.**  Every factor's logical index is below its
family's `k` and its block below the family's count; two factors on one block commute by the
symplectic table (the same kind, or distinct logical qubits). -/
def distinctBS (t : List GroundFactor) : Bool :=
  t.all (fun f ↦ decide (f.2.2.1 < S.k anc f.1 ∧ f.2.1 < S.count ca f.1)) &&
    decide (t.Pairwise fun f g ↦ address f = address g → factorsCommute f g)

/-- Two blocks of different families are apart. -/
theorem SegLay.family_apart {a b : Address} {ca' cb : CodeBlock} (ha : S.code anc a.1 = some ca')
    (hb : S.code anc b.1 = some cb) (hne : a.1 ≠ b.1) :
    S.lo a.1 + ca'.n * S.count ca a.1 ≤ S.lo b.1 ∨ S.lo b.1 + cb.n * S.count ca b.1 ≤ S.lo a.1 := by
  rcases S.code_of anc ha with ⟨hFa, -⟩ | ⟨hFa, nba, counta, hfa⟩ <;>
    rcases S.code_of anc hb with ⟨hFb, -⟩ | ⟨hFb, nbb, countb, hfb⟩
  · exact absurd (hFa.trans hFb.symm) hne
  · have hbd := S.bound _ _ _ _ hfb
    right
    simp only [SegLay.lo, SegLay.count, hFa, hFb, if_true, if_false, hfb, Option.map_some,
      Option.getD_some]
    omega
  · have hbd := S.bound _ _ _ _ hfa
    left
    simp only [SegLay.lo, SegLay.count, hFa, hFb, if_true, if_false, hfa, Option.map_some,
      Option.getD_some]
    omega
  · have hap := S.apart _ _ _ _ _ _ _ _ hne hfa hfb
    simp only [SegLay.lo, SegLay.count, hFa, hFb, if_false, hfa, hfb, Option.map_some,
      Option.getD_some]
    exact hap

/-- **`distinctBS` decides the table of the segments' codes.** -/
theorem distinctBS_sound (hanc : checkCode anc = true) (t : List GroundFactor)
    (h : distinctBS S anc ca t = true) :
    codeLogicalB (S.code anc) (S.total + anc.n * ca) (S.place anc) t = true := by
  simp only [distinctBS, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hall, hpair⟩ := h
  -- every code of the table is checked
  have hchk : ∀ F c, S.code anc F = some c → checkCode c = true := by
    intro F c hc
    rcases S.code_of anc hc with ⟨_, rfl⟩ | ⟨_, nb, count, hf⟩
    · exact hanc
    · exact S.checked _ _ _ _ hf
  -- the family and block of an address of the target
  have hadr : ∀ a ∈ addresses t, ∃ f ∈ t, address f = a := fun a ha ↦ Passes.mem_addresses ha
  refine codeLogicalB_of_layoutM ⟨?_, ?_, ?_, ?_⟩ hpair
  · intro f hf
    have hf' := hall f hf
    obtain ⟨hk, _⟩ := hf'
    unfold SegLay.k at hk
    cases hc : S.code anc f.1 with
    | none => simp [hc] at hk
    | some c =>
        simp only [hc, Option.map_some, Option.getD_some] at hk
        exact ⟨c, rfl, hchk _ _ hc, hk⟩
  · intro a ha c hT i hi
    obtain ⟨f, hf, rfl⟩ := hadr a ha
    have hb : (address f).2 < S.count ca (address f).1 := (hall f hf).2
    obtain ⟨hp, h2⟩ := S.place_eq anc ca hT i
    rw [hp]
    have hlt : c.n * (address f).2 + i < c.n * S.count ca (address f).1 := by
      calc c.n * (address f).2 + i < c.n * ((address f).2 + 1) := by rw [Nat.mul_succ]; omega
        _ ≤ c.n * S.count ca (address f).1 := Nat.mul_le_mul_left _ hb
    omega
  · intro a ha c hT i hi j hj heq
    obtain ⟨hp, -⟩ := S.place_eq anc ca hT i
    obtain ⟨hq, -⟩ := S.place_eq anc ca hT j
    rw [hp, hq] at heq
    omega
  · intro a ha b hb hab ca' cb hTa hTb i hi j hj heq
    obtain ⟨f, hf, rfl⟩ := hadr a ha
    obtain ⟨g, hg, rfl⟩ := hadr b hb
    have hba : (address f).2 < S.count ca (address f).1 := (hall f hf).2
    have hbb : (address g).2 < S.count ca (address g).1 := (hall g hg).2
    obtain ⟨hp, -⟩ := S.place_eq anc ca hTa i
    obtain ⟨hq, -⟩ := S.place_eq anc ca hTb j
    rw [hp, hq] at heq
    by_cases hF : (address f).1 = (address g).1
    · -- the same family: the same code, distinct blocks
      have hcc : cb = ca' := by
        have : S.code anc (address g).1 = some ca' := by rw [← hF]; exact hTa
        exact Option.some.inj (hTb.symm.trans this)
      subst hcc
      have hpos : 0 < cb.n := by omega
      have hl : S.lo (address f).1 = S.lo (address g).1 := by rw [hF]
      rw [hl] at heq
      have hq' : cb.n * (address f).2 + i = cb.n * (address g).2 + j := by omega
      have hd := congrArg (· / cb.n) hq'
      simp only [Nat.mul_add_div hpos, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj, Nat.add_zero] at hd
      exact hab (Prod.ext hF hd)
    · rcases S.family_apart anc ca hTa hTb hF with hlt | hlt
      · have h1 : ca'.n * (address f).2 + i < ca'.n * S.count ca (address f).1 := by
          calc ca'.n * (address f).2 + i < ca'.n * ((address f).2 + 1) := by rw [Nat.mul_succ]; omega
            _ ≤ ca'.n * S.count ca (address f).1 := Nat.mul_le_mul_left _ hba
        omega
      · have h1 : cb.n * (address g).2 + j < cb.n * S.count ca (address g).1 := by
          calc cb.n * (address g).2 + j < cb.n * ((address g).2 + 1) := by rw [Nat.mul_succ]; omega
            _ ≤ cb.n * S.count ca (address g).1 := Nat.mul_le_mul_left _ hbb
        omega

end test

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean distinctBS_sound
