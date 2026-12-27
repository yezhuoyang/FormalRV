import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Locality.HoareLoop4StepLabels

/-!
# Coherent fourth-step family and its vector meaning

This module gives the coherent fourth-step family's parsed syntax and its maintained vector meaning. `input`
and `output` are the writers, `indices`, `encode` and `amplitude` index the family, and `context` and `values`
bind each member; `family_vector` and `family_density` give its vector and density, `input_basis` and
`output_basis` its member labels, and `source_input_mem` and `source_output_mem` its named wires.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4Family

open scoped BigOperators
open FormalRV.Framework Matrix
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.CallFrame (writerCells_tensor)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (sum_toVec)
open ResourceProof (gDefs gL4StepReq)
open HoareLoop4Window (family withSpectator ampIdx)
open HoareLoop4Admission (lookupBody stepAccumulatorExpr)
open HoareLoop4StepCoherent (lab0 Outside onRail railIdx)
open HoareLoop4StepCells (Layout)

def outputTemplate : Writer :=
  (((((Writer.ketE (.mod (.add (.var "acc") lookupBody) (.var "trunc"))
    (HoareLoop1CopyCells.dataBand "accBase" (.add (.var "f") (.lit 1)))).tensor
    (.ketE (.var "res")
      (HoareLoop1CopyCells.dataBand "resBase" (.mul (.var "W4") (.var "w4"))))).tensor
    (.ketConst false (HoareLoop4Window.workBand false))).tensor
    (.ketConst false HoareLoop4Window.addressBand)).tensor
    (.ketConst false HoareLoop4Window.productBand)).tensor
    (.ketConst false (HoareLoop4Window.workBand true))

def input : Writer := withSpectator HoareLoop4Window.input
def output : Writer := withSpectator outputTemplate

abbrev Index := Nat × Nat × Nat

def indices (v : String → Nat) : Finset Index :=
  (Finset.range (2 ^ v "cb")).product
    ((Finset.range (2 ^ (v "ell" + 1))).product (Finset.range (v "trunc")))

theorem mem_indices (v : String → Nat) (p : Index) : p ∈ indices v ↔
    p.1 < 2 ^ v "cb" ∧ p.2.1 < 2 ^ (v "ell" + 1) ∧ p.2.2 < v "trunc" := by
  simp [indices]

def encode (v : String → Nat) (p : Index) : Nat :=
  p.1 + 2 ^ v "cb" * (p.2.1 + 2 ^ (v "ell" + 1) * p.2.2)

noncomputable def amplitude (c : Ctx) (v : String → Nat) (p : Index) : ℂ :=
  c.lookupAmp "α" (encode v p)

def context (c : Ctx) (p : Index) : Ctx :=
  ((c.withVar "z" (p.1 : ℂ)).withVar "res" (p.2.1 : ℂ)).withVar "acc" (p.2.2 : ℂ)

def values (v : String → Nat) (p : Index) : String → Nat
  | "z" => p.1
  | "res" => p.2.1
  | "acc" => p.2.2
  | s => v s

theorem context_values (c : Ctx) (v : String → Nat) (p : Index)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    ∀ s, (context c p).lookupVar s = (values v p s : ℂ) := by
  intro s
  by_cases h0 : s = "z"
  · subst s; simp [context, values, Ctx.lookupVar, Ctx.withVar]
  by_cases h1 : s = "res"
  · subst s; simp [context, values, Ctx.lookupVar, Ctx.withVar]
  by_cases h2 : s = "acc"
  · subst s; simp [context, values, Ctx.lookupVar, Ctx.withVar]
  simpa [context, values, Ctx.lookupVar, Ctx.withVar, h0, h1, h2,
    Ne.symm h0, Ne.symm h1, Ne.symm h2] using! hv s

theorem values_layout (v : String → Nat) (p : Index) (h : Layout v) : Layout (values v p) :=
  HoareLoop4StepCells.layout _ h.guard

theorem family_vector (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (w : Writer) (hw : isBasisWriter w = true) :
    Ket.toVec gDefs F c (v "dim") (family w) =
      ∑ p ∈ indices v, amplitude c v p •
        f_to_vec (v "dim") (basisOf gDefs F (context c p) w (fun _ ↦ false)) := by
  rw [family, sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (v "cb") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "cb")))]
  simp only [indices, Finset.product_eq_sprod, Finset.sum_product]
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
  have hc := context_values c v (z, r, a) hv
  have hindex : SExpr.evalF gDefs F (context c (z, r, a)) ampIdx =
      (encode v (z, r, a) : ℂ) := by
    apply evalF_add_nat
    · exact valN_var _ _ _ _ _ (hc "z")
    · apply evalF_mul_nat
      · exact valN_pow _ _ _ _ _ 2 (v "cb") (evalF_lit_any _ _ _ _)
          (valN_var _ _ _ _ _ (hc "cb"))
      · apply evalF_add_nat
        · exact valN_var _ _ _ _ _ (hc "res")
        · apply evalF_mul_nat
          · exact valN_pow _ _ _ _ _ 2 (v "ell" + 1) (evalF_lit_any _ _ _ _)
              (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hc "ell")) (evalF_lit_any _ _ _ _))
          · exact valN_var _ _ _ _ _ (hc "acc")
  change SExpr.evalF gDefs F (context c (z, r, a)) (.amp "α" ampIdx) = _
  rw [SExpr.evalF, hindex, toN_natCast]
  rfl

theorem family_density (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (w : Writer) (hw : isBasisWriter w = true) :
    PreparedState gDefs F c (v "dim") { ket := family w } =
      superOf (v "dim") (indices v) (amplitude c v)
        (fun p ↦ basisOf gDefs F (context c p) w (fun _ ↦ false)) := by
  change Ket.toVec _ _ _ _ _ * (Ket.toVec _ _ _ _ _)ᴴ = _
  rw [family_vector F c v hv w hw]
  exact (superOf_eq_ket _ _ _ _).symm

theorem withSpectator_basis (F : Nat) (c : Ctx) (w : Writer) (g : BasisFn) :
    basisOf gDefs F c (withSpectator w) g = basisOf gDefs F c w
      (basisOf gDefs F c (.ketE (.var "z") (.range .q (.lit 0) (.var "cb"))) g) := by
  induction w with
  | tensor l r ih _ => simp only [withSpectator, basisOf, ih]
  | ketE _ _ | ketConst _ _ | ketPlus _ | ketMinus _ => rfl

theorem spectator_basis (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (z : Nat)
    (hz : c.lookupVar "z" = (z : ℂ)) (hzb : z < 2 ^ v "cb") :
    basisOf gDefs F c (.ketE (.var "z") (.range .q (.lit 0) (.var "cb")))
      (fun _ ↦ false) = fun q ↦ z.testBit q := by
  funext q
  rw [basisOf_range_eval _ _ _ _ _ _ _ _
    (valN_var _ _ _ _ _ (hv "cb")) (valN_var _ _ _ _ _ hz)]
  split_ifs with hq
  · rfl
  · exact (Nat.testBit_eq_false_of_lt
      (hzb.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem lab0_meets_state (v : String → Nat) (h : Layout v) (sp : Nat → Bool) (a r : Nat) :
    ∀ p ∈ HoareLoop4Window.state v r a 0, lab0 v sp a r p.1 = p.2 := by
  intro p hp
  simp only [HoareLoop4Window.state, HoareLoop1CopyCells.wordCells, zeroBandCells,
    List.mem_append, List.mem_map, List.mem_range, Nat.one_mul, Nat.zero_testBit] at hp
  rcases hp with (((((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) |
    ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩
  · exact HoareLoop4StepCoherent.lab0_addr v sp a r h k hk
  · exact HoareLoop4StepCoherent.lab0_pp v sp a r h k hk
  · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using!
      HoareLoop4StepCoherent.lab0_rail1 v sp a r k hk
  · exact HoareLoop4StepCoherent.lab0_res v sp a r h k hk
  · exact HoareLoop4StepCoherent.lab0_rail0 v sp a r k hk
  · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using!
      HoareLoop4StepCoherent.lab0_rail2 v sp a r k hk
  · exact HoareLoop4StepCoherent.lab0_rec v sp a r h _ ⟨by omega, by omega⟩

theorem outside_of_not_state (v : String → Nat) (a r q : Nat)
    (hn : q ∉ (HoareLoop4Window.state v r a 0).map Prod.fst) : Outside v q := by
  have hneq : ∀ p ∈ HoareLoop4Window.state v r a 0, p.1 ≠ q := by
    intro p hp he
    exact hn (List.mem_map.mpr ⟨p, hp, he⟩)
  have hm (base stride n x k : Nat) (hk : k < n) :
      (base + stride * k, x.testBit k) ∈ HoareLoop1CopyCells.wordCells base stride n x :=
    List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
  have h0 (k : Nat) (hk : k < v "f" + 1) : v "accBase" + 3 * k ≠ q := by
    apply hneq (_, Nat.testBit 0 k)
    have hh := hm (v "accBase") 3 (v "f" + 1) 0 k hk
    simp only [HoareLoop4Window.state, List.mem_append]; tauto
  have h1 (k : Nat) (hk : k < v "f" + 1) : v "accBase" + 1 + 3 * k ≠ q := by
    apply hneq (_, a.testBit k)
    have hh := hm (v "accBase" + 1) 3 (v "f" + 1) a k hk
    simp only [HoareLoop4Window.state, List.mem_append]; tauto
  have h2 (k : Nat) (hk : k < v "f" + 2) : v "accBase" + 2 + 3 * k ≠ q := by
    apply hneq (_, Nat.testBit 0 k)
    have hh := hm (v "accBase" + 2) 3 (v "f" + 2) 0 k hk
    simp only [HoareLoop4Window.state, List.mem_append]; tauto
  have h3 (k : Nat) (hk : k < v "W4" * v "w4") : v "resBase" + 1 + 3 * k ≠ q := by
    apply hneq (_, r.testBit k)
    have hh := hm (v "resBase" + 1) 3 (v "W4" * v "w4") r k hk
    simp only [HoareLoop4Window.state, List.mem_append]; tauto
  have h4 (k : Nat) (hk : k < v "w4") : v "addrBase" + k ≠ q := by
    apply hneq (_, Nat.testBit 0 k)
    have hh := hm (v "addrBase") 1 (v "w4") 0 k hk
    simp only [Nat.one_mul] at hh
    simp only [HoareLoop4Window.state, List.mem_append]; tauto
  have h5 (k : Nat) (hk : k < 2 ^ v "w4") : v "ppBase" + k ≠ q := by
    apply hneq (_, Nat.testBit 0 k)
    have hh := hm (v "ppBase") 1 (2 ^ v "w4") 0 k hk
    simp only [Nat.one_mul] at hh
    simp only [HoareLoop4Window.state, List.mem_append]; tauto
  have h6 (k : Nat) (hk : k < HoareLoop4Admission.stepSize v) : v "cb" + k ≠ q := by
    apply hneq (_, false)
    have hh : (v "cb" + k, false) ∈
        zeroBandCells (v "cb") (HoareLoop4Admission.stepSize v) := by
      exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
    simp only [HoareLoop4Window.state, List.mem_append]; tauto
  unfold Outside onRail
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hh; exact h0 ((q - v "accBase") / 3) (by omega) (by omega)
  · intro hh; exact h1 ((q - (v "accBase" + 1)) / 3) (by omega) (by omega)
  · intro hh; exact h2 ((q - (v "accBase" + 2)) / 3) (by omega) (by omega)
  · intro hh; exact h3 ((q - (v "resBase" + 1)) / 3) (by omega) (by omega)
  · intro hh; exact h4 (q - v "addrBase") (by omega) (by omega)
  · intro hh; exact h5 (q - v "ppBase") (by omega) (by omega)
  · intro hh; exact h6 (q - v "cb") (by omega) (by omega)

theorem input_basis (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : Layout v) (z : Nat)
    (hz : c.lookupVar "z" = (z : ℂ)) (hzb : z < 2 ^ v "cb") :
    basisOf gDefs F c input (fun _ ↦ false) =
      lab0 v (fun q ↦ z.testBit q) (v "acc") (v "res") := by
  rw [input, withSpectator_basis, spectator_basis F c v hv z hz hzb,
    FormalRV.QParamSpec.SeqBasisWriter.basisOf_eq_foldl _ _ _ _ rfl,
    (HoareLoop4Window.source_cells F c v hv).1]
  funext q
  rw [FormalRV.QParamSpec.SeqBasisWriter.foldl_setAt_cells _ _ _
    (lab0_meets_state v h (fun q ↦ z.testBit q) (v "acc") (v "res"))]
  split_ifs with hq
  · rfl
  · exact (HoareLoop4StepCoherent.lab0_out v _ _ _ q
      (outside_of_not_state v _ _ q hq)).symm

def outputCells (v : String → Nat) (a r : Nat) : List (Nat × Bool) :=
  HoareLoop1CopyCells.wordCells (v "accBase" + 1) 3 (v "f" + 1) a ++
    HoareLoop1CopyCells.wordCells (v "resBase" + 1) 3 (v "W4" * v "w4") r ++
    HoareLoop1CopyCells.wordCells (v "accBase") 3 (v "f" + 1) 0 ++
    zeroBandCells (v "addrBase") (v "w4") ++ zeroBandCells (v "ppBase") (2 ^ v "w4") ++
    HoareLoop1CopyCells.wordCells (v "accBase" + 2) 3 (v "f" + 2) 0

theorem output_cells (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hp : 0 < v "trunc") :
    writerCells gDefs F c outputTemplate =
      outputCells v (toN (SExpr.evalF gDefs F c stepAccumulatorExpr)) (v "res") := by
  have vv (s : String) := valN_var gDefs F c s (v s) (hv s)
  have lit (n : Nat) := evalF_lit_any gDefs F c n
  have hacc : SExpr.evalF gDefs F c (.mod (.add (.var "acc") lookupBody) (.var "trunc")) =
      ((toN (SExpr.evalF gDefs F c stepAccumulatorExpr) : Nat) : ℂ) := by
    rw [HoareLoop4Admission.step_accumulator_value F c v hv hp, toN_natCast]
    exact HoareLoop4Admission.step_accumulator_value F c v hv hp
  have ac := HoareLoop4Window.data_cells F c v hv "accBase" _ _ (v "f" + 1) _
    (evalF_add_nat _ _ _ _ _ _ _ (vv "f") (lit 1)) hacc
  have re := HoareLoop4Window.data_cells F c v hv "resBase" _ _ (v "W4" * v "w4") (v "res")
    (evalF_mul_nat _ _ _ _ _ _ _ (vv "W4") (vv "w4")) (vv "res")
  have va := evalF_add_nat _ _ _ _ _ _ _ (vv "addrBase") (vv "w4")
  have vp := evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase")
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (vv "w4"))
  have vz := HoareLoop1Contract.range_zero F c _ _ _ _ (vv "addrBase") va
  have pp := HoareLoop1Contract.range_zero F c _ _ _ _ (vv "ppBase") vp
  simp only [outputTemplate, writerCells_tensor, HoareLoop4Window.work_cells F c v hv,
    HoareLoop4Window.addressBand, HoareLoop4Window.productBand, vz, pp, ac, re,
    Nat.add_sub_cancel_left, outputCells, Bool.false_eq_true, ite_false, ite_true, Nat.add_zero]

theorem state_output_split (v : String → Nat) (a r : Nat) (p : Nat × Bool) :
    p ∈ HoareLoop4Window.state v r a 0 ↔
      p ∈ outputCells v a r ∨ p ∈ zeroBandCells (v "cb") (HoareLoop4Admission.stepSize v) := by
  have hz (base n : Nat) : HoareLoop1CopyCells.wordCells base 1 n 0 =
      zeroBandCells base n := by simp [HoareLoop1CopyCells.wordCells, zeroBandCells]
  simp only [HoareLoop4Window.state, outputCells, hz, List.mem_append]
  tauto

theorem output_basis (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : Layout v) (z : Nat)
    (hz : c.lookupVar "z" = (z : ℂ)) (hzb : z < 2 ^ v "cb") :
    basisOf gDefs F c output (fun _ ↦ false) =
      lab0 v (fun q ↦ z.testBit q)
        (toN (SExpr.evalF gDefs F c stepAccumulatorExpr)) (v "res") := by
  let a := toN (SExpr.evalF gDefs F c stepAccumulatorExpr)
  have hmeet := lab0_meets_state v h (fun q ↦ z.testBit q) a (v "res")
  have hout : ∀ p ∈ outputCells v a (v "res"),
      lab0 v (fun q ↦ z.testBit q) a (v "res") p.1 = p.2 := by
    intro p hp
    exact hmeet p ((state_output_split v a (v "res") p).mpr (Or.inl hp))
  rw [output, withSpectator_basis, spectator_basis F c v hv z hz hzb,
    FormalRV.QParamSpec.SeqBasisWriter.basisOf_eq_foldl _ _ _ _ rfl,
    output_cells F c v hv h.trunc_pos]
  funext q
  rw [FormalRV.QParamSpec.SeqBasisWriter.foldl_setAt_cells _ _ _ hout]
  split_ifs with hq
  · rfl
  · by_cases hs : q ∈ (HoareLoop4Window.state v (v "res") a 0).map Prod.fst
    · obtain ⟨p, hp, he⟩ := List.mem_map.mp hs
      have hr := ((state_output_split v a (v "res") p).mp hp).resolve_left
        (fun hh ↦ hq (List.mem_map.mpr ⟨p, hh, he⟩))
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
      have hk := List.mem_range.mp hk
      dsimp only at he
      subst q
      rw [HoareLoop4StepCoherent.lab0_rec v _ _ _ h _ ⟨by omega, by omega⟩]
      exact Nat.testBit_eq_false_of_lt
        (hzb.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    · exact (HoareLoop4StepCoherent.lab0_out v _ _ _ q
        (outside_of_not_state v _ _ q hs)).symm

theorem family_mem (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (w : Writer) (q : Nat) :
    q ∈ Ket.wires gDefs F c (family w) ↔
      ∃ p ∈ indices v, q ∈ Writer.wires gDefs F (context c p) w := by
  have h0 := valN_pow gDefs F c (.lit 2) (.var "cb") 2 (v "cb")
    (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "cb"))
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
  simp only [family, Ket.wires, hcast, List.flatMap_map,
    h0, h1, h2, toN_natCast, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨z, hz, r, hr, a, ha, hq⟩
    exact ⟨(z, r, a), (mem_indices v _).mpr ⟨hz, hr, ha⟩, hq⟩
  · rintro ⟨⟨z, r, a⟩, hp, hq⟩
    obtain ⟨hz, hr, ha⟩ := (mem_indices v _).mp hp
    exact ⟨z, hz, r, hr, a, ha, hq⟩

theorem withSpectator_wires (F : Nat) (c : Ctx) (w : Writer) :
    Writer.wires gDefs F c (withSpectator w) =
      Band.wires gDefs F c (.range .q (.lit 0) (.var "cb")) ++ Writer.wires gDefs F c w := by
  induction w with
  | tensor l r ih _ => simp only [withSpectator, Writer.wires, ih, List.append_assoc]
  | ketE _ _ | ketConst _ _ | ketPlus _ | ketMinus _ => rfl

theorem output_cells_below (v : String → Nat) (h : Layout v) (a r : Nat) :
    ∀ p ∈ outputCells v a r, p.1 < v "cb" := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := HoareLoop4StepCoherent.seps v h
  intro p hp
  simp only [outputCells, HoareLoop1CopyCells.wordCells, zeroBandCells, List.mem_append,
    List.mem_map, List.mem_range] at hp
  rcases hp with ((((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) |
    ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩ <;> dsimp only <;> omega

theorem output_wires_mem (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : Layout v) (q : Nat) :
    q ∈ Writer.wires gDefs F c output ↔ q < v "cb" := by
  rw [output, withSpectator_wires, wires_range_zero _ _ _ _ _
    (valN_var _ _ _ _ _ (hv "cb")), List.mem_append, List.mem_range]
  constructor
  · rintro (hq | hq)
    · exact hq
    · rw [← FormalRV.QParamSpec.SeqBasisWriter.writerCells_map_fst _ _ _ _ rfl,
        output_cells F c v hv h.trunc_pos] at hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact output_cells_below v h _ _ p hp
  · exact Or.inl

theorem input_wires_mem (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : Layout v) (q : Nat) :
    q ∈ Writer.wires gDefs F c input ↔ q < v "cb" + HoareLoop4Admission.stepSize v := by
  rw [input, withSpectator_wires, wires_range_zero _ _ _ _ _
    (valN_var _ _ _ _ _ (hv "cb")), List.mem_append, List.mem_range,
    ← FormalRV.QParamSpec.SeqBasisWriter.writerCells_map_fst _ _ _ _ rfl,
    (HoareLoop4Window.source_cells F c v hv).1]
  constructor
  · rintro (hq | hq)
    · omega
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      rcases (state_output_split v _ _ p).mp hp with ho | hr
      · have := output_cells_below v h _ _ p ho; omega
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
        have hk := List.mem_range.mp hk
        dsimp only; omega
  · intro hq
    by_cases hc : q < v "cb"
    · exact Or.inl hc
    · right
      refine List.mem_map.mpr ⟨(q, false), ?_, rfl⟩
      apply (state_output_split v _ _ _).mpr
      right
      exact List.mem_map.mpr ⟨q - v "cb", List.mem_range.mpr (by omega), by
        simp only [Prod.mk.injEq, and_true]; omega⟩

theorem source_input_mem (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : Layout v) (q : Nat) :
    q ∈ Ket.wires gDefs F c (family input) ↔
      q < v "cb" + HoareLoop4Admission.stepSize v := by
  rw [family_mem F c v hv]
  constructor
  · rintro ⟨p, hp, hq⟩
    exact (input_wires_mem F _ (values v p) (context_values c v p hv)
      (values_layout v p h) q).mp hq
  · intro hq
    refine ⟨(0, 0, 0), (mem_indices v _).mpr
      ⟨Nat.two_pow_pos _, Nat.two_pow_pos _, h.trunc_pos⟩, ?_⟩
    exact (input_wires_mem F _ (values v _) (context_values c v _ hv)
      (values_layout v _ h) q).mpr hq

theorem source_output_mem (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : Layout v) (q : Nat) :
    q ∈ Ket.wires gDefs F c (family output) ↔ q < v "cb" := by
  rw [family_mem F c v hv]
  constructor
  · rintro ⟨p, hp, hq⟩
    exact (output_wires_mem F _ (values v p) (context_values c v p hv)
      (values_layout v p h) q).mp hq
  · intro hq
    refine ⟨(0, 0, 0), (mem_indices v _).mpr
      ⟨Nat.two_pow_pos _, Nat.two_pow_pos _, h.trunc_pos⟩, ?_⟩
    exact (output_wires_mem F _ (values v _) (context_values c v _ hv)
      (values_layout v _ h) q).mpr hq

#verify_clean context_values
#verify_clean values_layout
#verify_clean family_vector
#verify_clean family_density
#verify_clean withSpectator_basis
#verify_clean spectator_basis
#verify_clean lab0_meets_state
#verify_clean outside_of_not_state
#verify_clean input_basis
#verify_clean output_cells
#verify_clean state_output_split
#verify_clean output_basis
#verify_clean family_mem
#verify_clean source_input_mem
#verify_clean source_output_mem

end FormalRV.Audit.Gidney2025.HoareLoop4Family
