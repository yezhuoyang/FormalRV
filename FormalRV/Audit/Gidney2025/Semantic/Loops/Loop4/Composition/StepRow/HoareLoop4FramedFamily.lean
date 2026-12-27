import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.StepRow.HoareLoop4FramedSpec
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.CalleeRows.HoareLoop4StepContract
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3StepRow

/-!
# Framed gLoop4Step entry and exit families

This module reads the framed `gLoop4Step` families: the entry and exit kets as amplitude-weighted sums of the
loop-4 basis label `lab0` over the whole register (`in_vector`, `out_vector`), and the wires they name. The
entry family names every wire (`in_rest`), and the exit family leaves exactly the step's record band unnamed
(`out_rest`). `rowIdx`, `rowEnc` and `rowAmp` index the family.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepCells

open HoareDlogTables (Tables)

open Matrix FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (sum_toVec)
open ResourceProof (gDefs)
open HoareLoop4Admission (stepSize stepAccumulatorExpr)
open HoareLoop4StepCoherent (lab0)
open scoped BigOperators

/-- The framed family's members `(z, res, acc)`, with `z` over the whole register. -/
def rowIdx (v : String → Nat) : Finset HoareLoop4Family.Index :=
  (Finset.range (2 ^ v "dim")).product
    ((Finset.range (2 ^ (v "ell" + 1))).product (Finset.range (v "trunc")))

theorem mem_rowIdx (v : String → Nat) (p : HoareLoop4Family.Index) : p ∈ rowIdx v ↔
    p.1 < 2 ^ v "dim" ∧ p.2.1 < 2 ^ (v "ell" + 1) ∧ p.2.2 < v "trunc" := by
  simp [rowIdx]

def rowEnc (v : String → Nat) (p : HoareLoop4Family.Index) : Nat :=
  p.1 + 2 ^ v "dim" * (p.2.1 + 2 ^ (v "ell" + 1) * p.2.2)

noncomputable def rowAmp (c : Ctx) (v : String → Nat) (p : HoareLoop4Family.Index) : ℂ :=
  c.lookupAmp "α" (rowEnc v p)

theorem familyAll_vector (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (w : Writer) (hw : isBasisWriter w = true) :
    Ket.toVec gDefs F c (v "dim") (familyAll w) =
      ∑ p ∈ rowIdx v, rowAmp c v p •
        f_to_vec (v "dim")
          (basisOf gDefs F (HoareLoop4Family.context c p) w (fun _ ↦ false)) := by
  rw [familyAll, sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (v "dim") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "dim")))]
  simp only [rowIdx, Finset.product_eq_sprod, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro z _
  have hel : (c.withVar "z" (z : ℂ)).lookupVar "ell" = (v "ell" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using! hv "ell"
  rw [sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (v "ell" + 1) (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hel) (evalF_lit_any _ _ _ _)))]
  apply Finset.sum_congr rfl
  intro r _
  have ht : ((c.withVar "z" (z : ℂ)).withVar "res" (r : ℂ)).lookupVar "trunc" =
      (v "trunc" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using! hv "trunc"
  rw [sum_toVec _ _ _ _ _ _ _ _ (valN_var _ _ _ _ _ ht)]
  apply Finset.sum_congr rfl
  intro a _
  rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ hw]
  congr 1
  have hc := HoareLoop4Family.context_values c v (z, r, a) hv
  have hindex : SExpr.evalF gDefs F (HoareLoop4Family.context c (z, r, a)) ampAll =
      (rowEnc v (z, r, a) : ℂ) := by
    apply evalF_add_nat
    · exact valN_var _ _ _ _ _ (hc "z")
    · apply evalF_mul_nat
      · exact valN_pow _ _ _ _ _ 2 (v "dim") (evalF_lit_any _ _ _ _)
          (valN_var _ _ _ _ _ (hc "dim"))
      · apply evalF_add_nat
        · exact valN_var _ _ _ _ _ (hc "res")
        · apply evalF_mul_nat
          · exact valN_pow _ _ _ _ _ 2 (v "ell" + 1) (evalF_lit_any _ _ _ _)
              (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hc "ell")) (evalF_lit_any _ _ _ _))
          · exact valN_var _ _ _ _ _ (hc "acc")
  change SExpr.evalF gDefs F (HoareLoop4Family.context c (z, r, a)) (.amp "α" ampAll) = _
  rw [SExpr.evalF, hindex, toN_natCast]
  rfl

theorem withLead_basis (F : Nat) (c : Ctx) (lead w : Writer) (g : BasisFn) :
    basisOf gDefs F c (withLead lead w) g = basisOf gDefs F c w (basisOf gDefs F c lead g) := by
  induction w with
  | tensor l r ih _ => simp only [withLead, basisOf, ih]
  | ketE _ _ | ketConst _ _ | ketPlus _ | ketMinus _ => rfl

theorem withLead_wires (F : Nat) (c : Ctx) (lead w : Writer) :
    Writer.wires gDefs F c (withLead lead w) =
      Writer.wires gDefs F c lead ++ Writer.wires gDefs F c w := by
  induction w with
  | tensor l r ih _ => simp only [withLead, Writer.wires, ih, List.append_assoc]
  | ketE _ _ | ketConst _ _ | ketPlus _ | ketMinus _ => rfl

theorem spectAll_basis (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (z : Nat)
    (hz : c.lookupVar "z" = (z : ℂ)) (hzb : z < 2 ^ v "dim") :
    basisOf gDefs F c spectAll (fun _ ↦ false) = fun q ↦ z.testBit q := by
  funext q
  unfold spectAll
  rw [basisOf_range_eval _ _ _ _ _ _ _ _
    (valN_var _ _ _ _ _ (hv "dim")) (valN_var _ _ _ _ _ hz)]
  split_ifs with hq
  · rfl
  · exact (Nat.testBit_eq_false_of_lt
      (hzb.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem bandEnd_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    SExpr.evalF gDefs F c bandEnd = ((v "cb" + stepSize v : Nat) : ℂ) :=
  evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "cb")) (HoareLoop4Admission.size_value F c v hv)

theorem spectLH_basis (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hbd : v "cb" + stepSize v ≤ v "dim") (z : Nat)
    (hz : c.lookupVar "z" = (z : ℂ)) (hzb : z < 2 ^ v "dim") :
    basisOf gDefs F c (spectLow.tensor spectHigh) (fun _ ↦ false) =
      fun q ↦ if v "cb" ≤ q ∧ q < v "cb" + stepSize v then false else z.testBit q := by
  have hE := bandEnd_value F c v hv
  have hzv := valN_var gDefs F c "z" z hz
  have hsh := valN_shr gDefs F c (.var "z") bandEnd z (v "cb" + stepSize v) hzv hE
  funext q
  simp only [spectLow, spectHigh, basisOf,
    wires_range_q _ _ _ _ _ 0 (v "cb") (evalF_lit_any _ _ _ 0) (valN_var _ _ _ _ _ (hv "cb")),
    wires_range_q _ _ _ _ _ _ (v "dim") hE (valN_var _ _ _ _ _ (hv "dim")),
    valN_toN hsh, valN_toN hzv, HoareConstAddCoherent.writeBits_ite1]
  have hzq (hq : v "dim" ≤ q) : z.testBit q = false :=
    Nat.testBit_eq_false_of_lt (hzb.trans_le (Nat.pow_le_pow_right (by decide) hq))
  split_ifs <;>
    first
    | (exfalso; omega)
    | rfl
    | (rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]; congr 1; omega)
    | (simp only [Nat.sub_zero])
    | exact (hzq (by omega)).symm

/-- The entry member's basis label is the loop-4 label over the whole spectator word. -/
theorem in_basis (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : Layout v) (z : Nat)
    (hz : c.lookupVar "z" = (z : ℂ)) (hzb : z < 2 ^ v "dim") :
    basisOf gDefs F c (withLead spectAll HoareLoop4Window.input) (fun _ ↦ false) =
      lab0 v (fun q ↦ z.testBit q) (v "acc") (v "res") := by
  rw [withLead_basis, spectAll_basis F c v hv z hz hzb,
    FormalRV.QParamSpec.SeqBasisWriter.basisOf_eq_foldl _ _ _ _ rfl,
    (HoareLoop4Window.source_cells F c v hv).1]
  funext q
  rw [FormalRV.QParamSpec.SeqBasisWriter.foldl_setAt_cells _ _ _
    (HoareLoop4Family.lab0_meets_state v h (fun q ↦ z.testBit q) (v "acc") (v "res"))]
  split_ifs with hq
  · rfl
  · exact (HoareLoop4StepCoherent.lab0_out v _ _ _ q
      (HoareLoop4Family.outside_of_not_state v _ _ q hq)).symm

/-- The exit member's basis label is the loop-4 label with the ensured accumulator: the record
band is unnamed and the spectator word is kept below and above it. -/
theorem out_basis (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : Layout v) (z : Nat)
    (hz : c.lookupVar "z" = (z : ℂ)) (hzb : z < 2 ^ v "dim") :
    basisOf gDefs F c (withLead (spectLow.tensor spectHigh) HoareLoop4Family.outputTemplate)
        (fun _ ↦ false) =
      lab0 v (fun q ↦ z.testBit q)
        (toN (SExpr.evalF gDefs F c stepAccumulatorExpr)) (v "res") := by
  let a := toN (SExpr.evalF gDefs F c stepAccumulatorExpr)
  have hmeet := HoareLoop4Family.lab0_meets_state v h (fun q ↦ z.testBit q) a (v "res")
  have hout : ∀ p ∈ HoareLoop4Family.outputCells v a (v "res"),
      lab0 v (fun q ↦ z.testBit q) a (v "res") p.1 = p.2 := by
    intro p hp
    exact hmeet p ((HoareLoop4Family.state_output_split v a (v "res") p).mpr (Or.inl hp))
  rw [withLead_basis, spectLH_basis F c v hv h.band_dim z hz hzb,
    FormalRV.QParamSpec.SeqBasisWriter.basisOf_eq_foldl _ _ _ _ rfl,
    HoareLoop4Family.output_cells F c v hv h.trunc_pos]
  funext q
  rw [FormalRV.QParamSpec.SeqBasisWriter.foldl_setAt_cells _ _ _ hout]
  beta_reduce
  by_cases hq : q ∈ (HoareLoop4Family.outputCells v a (v "res")).map Prod.fst
  · rw [ite_eq_left hq]
  rw [ite_eq_right hq]
  by_cases hb : v "cb" ≤ q ∧ q < v "cb" + stepSize v
  · rw [ite_eq_left hb]
    exact (HoareLoop4StepCoherent.lab0_rec v _ _ _ h q hb).symm
  rw [ite_eq_right hb]
  by_cases hs : q ∈ (HoareLoop4Window.state v (v "res") a 0).map Prod.fst
  · obtain ⟨p, hp, he⟩ := List.mem_map.mp hs
    have hr := ((HoareLoop4Family.state_output_split v a (v "res") p).mp hp).resolve_left
      (fun hh ↦ hq (List.mem_map.mpr ⟨p, hh, he⟩))
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
    have hk := List.mem_range.mp hk
    dsimp only at he
    exact absurd ⟨by omega, by omega⟩ hb
  · exact (HoareLoop4StepCoherent.lab0_out v _ _ _ q
      (HoareLoop4Family.outside_of_not_state v _ _ q hs)).symm

theorem familyAll_mem (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (w : Writer) (q : Nat) :
    q ∈ Ket.wires gDefs F c (familyAll w) ↔
      ∃ p ∈ rowIdx v, q ∈ Writer.wires gDefs F (HoareLoop4Family.context c p) w := by
  have h0 := valN_pow gDefs F c (.lit 2) (.var "dim") 2 (v "dim")
    (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "dim"))
  have h1 (z : Nat) : SExpr.evalF gDefs F (c.withVar "z" (z : ℂ))
      (.pow (.lit 2) (.add (.var "ell") (.lit 1))) = ((2 ^ (v "ell" + 1) : Nat) : ℂ) := by
    apply valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
    apply evalF_add_nat _ _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _)
    exact valN_var _ _ _ _ _ (by simpa [Ctx.lookupVar, Ctx.withVar] using! hv "ell")
  have h2 (z r : Nat) : SExpr.evalF gDefs F
      ((c.withVar "z" (z : ℂ)).withVar "res" (r : ℂ)) (.var "trunc") = (v "trunc" : ℂ) :=
    valN_var _ _ _ _ _ (by simpa [Ctx.lookupVar, Ctx.withVar] using! hv "trunc")
  have hcast (n : Nat) : (do let j ← List.range n; pure (j : ℂ) : List ℂ) =
      (List.range n).map (fun j : Nat ↦ (j : ℂ)) := List.flatMap_pure_eq_map _ _
  simp only [familyAll, Ket.wires, hcast, List.flatMap_map,
    h0, h1, h2, toN_natCast, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨z, hz, r, hr, a, ha, hq⟩
    exact ⟨(z, r, a), (mem_rowIdx v _).mpr ⟨hz, hr, ha⟩, hq⟩
  · rintro ⟨⟨z, r, a⟩, hp, hq⟩
    obtain ⟨hz, hr, ha⟩ := (mem_rowIdx v _).mp hp
    exact ⟨z, hz, r, hr, a, ha, hq⟩

/-- The exit writer names every wire below the record band and every wire above it. -/
theorem out_wires_mem (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : Layout v) (q : Nat) :
    q ∈ Writer.wires gDefs F c
        (withLead (spectLow.tensor spectHigh) HoareLoop4Family.outputTemplate) ↔
      q < v "cb" ∨ (v "cb" + stepSize v ≤ q ∧ q < v "dim") := by
  have hbd := h.band_dim
  rw [withLead_wires]
  simp only [spectLow, spectHigh, Writer.wires, List.mem_append]
  rw [wires_range_zero _ _ _ _ _ (valN_var _ _ _ _ _ (hv "cb")),
    wires_range_q _ _ _ _ _ _ (v "dim") (bandEnd_value F c v hv) (valN_var _ _ _ _ _ (hv "dim")),
    FormalRV.QParamSpec.BasisRail.mem_stride1, List.mem_range,
    ← FormalRV.QParamSpec.SeqBasisWriter.writerCells_map_fst _ _ _ _ rfl,
    HoareLoop4Family.output_cells F c v hv h.trunc_pos]
  constructor
  · rintro ((hq | hq) | hq)
    · exact Or.inl hq
    · exact Or.inr ⟨hq.1, by omega⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact Or.inl (HoareLoop4Family.output_cells_below v h _ _ p hp)
  · rintro (hq | hq)
    · exact Or.inl (Or.inl hq)
    · exact Or.inl (Or.inr ⟨hq.1, by omega⟩)

/-- The entry family names every wire. -/
theorem in_rest (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (h : Layout v) : restWires (v "dim") (Ket.wires gDefs F c inKet) = [] := by
  unfold restWires
  rw [List.filter_eq_nil_iff]
  intro q hq
  simp only [decide_eq_true_eq, not_not, List.mem_range] at hq ⊢
  rw [inKet, familyAll_mem F c v hv]
  refine ⟨(0, 0, 0), (mem_rowIdx v _).mpr
    ⟨Nat.two_pow_pos _, Nat.two_pow_pos _, h.trunc_pos⟩, ?_⟩
  have hc := HoareLoop4Family.context_values c v (0, 0, 0) hv
  rw [withLead_wires, List.mem_append]
  left
  simp only [spectAll, Writer.wires]
  rw [wires_range_zero _ _ _ _ _ (valN_var _ _ _ _ _ (hc "dim")), List.mem_range]
  exact hq

/-- The exit family leaves exactly the step's record band unnamed. -/
theorem out_rest (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (h : Layout v) : restWires (v "dim") (Ket.wires gDefs F c outKet) =
      HoareAddNoCarryCoherent.recs (v "cb") (stepSize v) := by
  have hbd := h.band_dim
  apply HoareUnloop3StepCells.restWires_eq_recs _ _ _ _ hbd
  intro q hq
  rw [outKet, familyAll_mem F c v hv]
  constructor
  · intro hn
    by_contra hc
    apply hn
    refine ⟨(0, 0, 0), (mem_rowIdx v _).mpr
      ⟨Nat.two_pow_pos _, Nat.two_pow_pos _, h.trunc_pos⟩, ?_⟩
    exact (out_wires_mem F _ (HoareLoop4Family.values v _)
      (HoareLoop4Family.context_values c v _ hv) (HoareLoop4Family.values_layout v _ h) q).mpr
      (by change q < v "cb" ∨ (v "cb" + stepSize v ≤ q ∧ q < v "dim"); omega)
  · rintro ⟨hlo, hhi⟩ ⟨p, _, hmem⟩
    have hm := (out_wires_mem F _ (HoareLoop4Family.values v p)
      (HoareLoop4Family.context_values c v p hv) (HoareLoop4Family.values_layout v p h) q).mp hmem
    change q < v "cb" ∨ (v "cb" + stepSize v ≤ q ∧ q < v "dim") at hm
    omega

/-- The parsed entry family as an amplitude-weighted sum of loop-4 labels. -/
theorem in_vector (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (h : Layout v) :
    Ket.toVec gDefs F c (v "dim") inKet = ∑ p ∈ rowIdx v, rowAmp c v p •
      f_to_vec (v "dim") (lab0 v (fun q ↦ p.1.testBit q) p.2.2 p.2.1) := by
  rw [inKet, familyAll_vector F c v hv _ rfl]
  refine Finset.sum_congr rfl (fun p hp ↦ ?_)
  obtain ⟨hz, _, _⟩ := (mem_rowIdx v p).mp hp
  have hc := HoareLoop4Family.context_values c v p hv
  rw [in_basis F _ (HoareLoop4Family.values v p) hc (HoareLoop4Family.values_layout v p h) p.1
    (hc "z") hz]
  rfl

/-- The parsed exit family as an amplitude-weighted sum of loop-4 labels, each carrying the
ensured accumulator. -/
theorem out_vector (F : Nat) (c : Ctx) (T : Tables) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hT : T.At c) (h : Layout v) :
    Ket.toVec gDefs (fuel F v) c (v "dim") outKet = ∑ p ∈ rowIdx v, rowAmp c v p •
      f_to_vec (v "dim") (lab0 v (fun q ↦ p.1.testBit q)
        ((p.2.2 + HoareLoop4StepContract.contribution T v p.2.1) % v "trunc") p.2.1) := by
  rw [outKet, familyAll_vector (fuel F v) c v hv _ rfl]
  refine Finset.sum_congr rfl (fun p hp ↦ ?_)
  obtain ⟨hz, _, _⟩ := (mem_rowIdx v p).mp hp
  have hc := HoareLoop4Family.context_values c v p hv
  have hl := HoareLoop4Family.values_layout v p h
  rw [out_basis (fuel F v) _ (HoareLoop4Family.values v p) hc hl p.1 (hc "z") hz]
  have ha := HoareLoop4StepContract.accumulator_value F _ (HoareLoop4Family.values v p) hc
    hl.trunc_pos T hT
  have hf : fuel F (HoareLoop4Family.values v p) = fuel F v := rfl
  rw [hf] at ha
  rw [ha]
  rfl

#verify_clean familyAll_vector
#verify_clean withLead_basis
#verify_clean withLead_wires
#verify_clean spectAll_basis
#verify_clean spectLH_basis
#verify_clean in_basis
#verify_clean out_basis
#verify_clean familyAll_mem
#verify_clean out_wires_mem
#verify_clean in_rest
#verify_clean out_rest
#verify_clean in_vector
#verify_clean out_vector

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells
