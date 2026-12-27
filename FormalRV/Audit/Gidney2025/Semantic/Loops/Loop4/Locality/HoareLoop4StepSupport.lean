import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.Calls.HoareLoop4StepLowering
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.Compare.HoareCompareCoherent
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3TopCells
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareContributionValues

/-!
# Fourth-step geometry, assertion cells and arithmetic label facts

This module gives the fourth step's geometry, assertion cells and arithmetic label facts, in the namespace
`HoareLoop4StepCells`. `Layout` and `layout` read the row's geometry from its own `requires`; the cell pieces
(`addrC`, `ppZ`, `rail0`, `rail1`, `carryZ`, `flagC`, `resW` and the record bands `recL1` to `recRelH`) are
placed by their `_fit` lemmas; the callee rows are read as cell triples; and `law_numeric` and `prefix_value`
read the row's table law numerically and show that the prefix leaves the accumulator word the `ensures` names.
It contains no proof that uses callee-body locality, and none of the claims that depended on such proofs; it
does not prove the whole-parent composition.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepCells

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.BasisForget FormalRV.Shor.ProgramAdapters.CircPairRail
open ResourceProof (gDefs gGadgets gL4StepReq)
open HoareLoop4Admission (StepGuard stepSize stepArith stepLaw stepMainLaw step_requires_split
  step_law_shape
  step_guard_iff step_arith_iff lookupBody source_lookup_body stepAccumulatorExpr
  step_accumulator_value)
open HoareLoop4StepLowering
open HoareLoop4AdderReadout (recordBase nextBase next_base_value)
open HoareLoop4LookupPrefix (tailBase tail_base_value kept extra)
open HoareUnloop3StepCells (cellStep_of_coherent_blockAt_phase xorNN_cancel triple_conj
  exists_word mem_zeroBand_add fit_of_zeroBand zeroBand_one fit_of_word)
open HoareUnloop3TopCells (pow3)
open HoareTailRow (triple_lists satCells_append_iff mem_map_range)
open FormalRV.QParamSpec.Hoare (fit_app)
open HoareLoop1CopyCells (wordCells)
open Matrix
open scoped ComplexOrder
open HoareDlogTables (Tables)

/-! ## §1 The row's geometry, from its own `requires` -/

/-- the opening lookup's record count -/
def lk (v : String → Nat) : Nat := 2 ^ v "w4" - v "w4" - 1
/-- the low release's record count -/
def relW (v : String → Nat) : Nat := 2 ^ half v - half v - 1
/-- the high release's record count -/
def relWH (v : String → Nat) : Nat := 2 ^ rest v - rest v - 1

/-- the step guard's conjuncts by name, with the power facts every window argument needs -/
structure Layout (v : String → Nat) : Prop where
  guard : StepGuard v
  w2 : 2 ≤ v "w4"
  f1 : 1 ≤ v "f"
  trunc_pos : 0 < v "trunc"
  trunc_le : v "trunc" ≤ 2 ^ v "f"
  ell_lt : v "ell" + 1 ≤ v "W4" * v "w4"
  j_lt : v "j" < v "W4"
  trunc_ge : v "modN" / 2 ^ v "shT" ≤ v "trunc"
  acc_res : v "accBase" + 3 * (v "f" + 2) ≤ v "resBase"
  res_addr : v "resBase" + 3 * (v "ell" + 2) ≤ v "addrBase"
  addr_pp : v "addrBase" + v "w4" ≤ v "ppBase"
  pp_dim : v "ppBase" + 2 ^ v "w4" ≤ v "dim"
  band_top : v "cb" + stepSize v ≤ v "recTop"
  res_top : v "resBase" + 3 * (v "ell" + 1) + 1 ≤ v "top"
  pp_top : v "ppBase" + 2 ^ v "w4" ≤ v "top"
  top_cb : v "top" ≤ v "cb"
  rec_dim : v "recTop" ≤ v "dim"
  res_pad : v "resBase" + 3 * (v "W4" * v "w4") ≤ v "addrBase"
  pow : v "w4" < 2 ^ v "w4"
  halves : half v + rest v = v "w4"
  half_pos : 1 ≤ half v
  rest_pos : 1 ≤ rest v
  half_pow : half v < 2 ^ half v
  rest_pow : rest v < 2 ^ rest v
  prod : 2 ^ half v * 2 ^ rest v = 2 ^ v "w4"
  sum : 2 ^ half v + 2 ^ rest v ≤ 2 ^ v "w4"
  band_dim : v "cb" + stepSize v ≤ v "dim"
  size : stepSize v = 2 * lk v + 5 * v "f" + relW v + relWH v + 4

theorem layout (v : String → Nat) (h : StepGuard v) : Layout v := by
  obtain ⟨hw, hf, hp, ht, hel, hj, -, h730, har, hra, hap, hpd, hrec, hrt, hpt, htc, hrd,
    hpad⟩ := id h
  have h1 : v "w4" < 2 ^ v "w4" := Nat.lt_two_pow_self
  have hhr : half v + rest v = v "w4" := by unfold half rest; omega
  have hh1 : 1 ≤ half v := by unfold half; omega
  have hr1 : 1 ≤ rest v := by unfold rest; omega
  have h2 : half v < 2 ^ half v := Nat.lt_two_pow_self
  have h3 : rest v < 2 ^ rest v := Nat.lt_two_pow_self
  have hprod : 2 ^ half v * 2 ^ rest v = 2 ^ v "w4" := by rw [← pow_add, hhr]
  have hh2 : 2 ≤ 2 ^ half v := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ half v := Nat.pow_le_pow_right (by norm_num) hh1
  have hr2 : 2 ≤ 2 ^ rest v := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ rest v := Nat.pow_le_pow_right (by norm_num) hr1
  have hsum : 2 ^ half v + 2 ^ rest v ≤ 2 ^ v "w4" := by rw [← hprod]; nlinarith
  have hsize : stepSize v = 2 * lk v + 5 * v "f" + relW v + relWH v + 4 := by
    unfold stepSize lk relW relWH
    change 2 * (2 ^ v "w4" - v "w4") + 5 * v "f" + 2 ^ half v + 2 ^ rest v - v "w4" = _
    omega
  exact ⟨h, hw, hf, hp, ht, hel, hj, h730, har, hra, hap, hpd, hrec, hrt, hpt, htc, hrd, hpad,
    h1, hhr, hh1, hr1, h2, h3, hprod, hsum, by omega, hsize⟩

theorem geo (v : String → Nat) (h : Layout v) :
    v "w4" < 2 ^ v "w4" ∧ half v + rest v = v "w4" ∧ 1 ≤ half v ∧ 1 ≤ rest v ∧
    half v < 2 ^ half v ∧ rest v < 2 ^ rest v ∧ 2 ^ half v * 2 ^ rest v = 2 ^ v "w4" ∧
    2 ^ half v + 2 ^ rest v ≤ 2 ^ v "w4" ∧ v "cb" + stepSize v ≤ v "dim" ∧
    stepSize v = 2 * lk v + 5 * v "f" + relW v + relWH v + 4 :=
  ⟨h.pow, h.halves, h.half_pos, h.rest_pos, h.half_pow, h.rest_pow, h.prod, h.sum, h.band_dim,
    h.size⟩

/-! ## §2 The cell pieces -/

/-- the address word -/
def addrC (v : String → Nat) (a : Nat) : List (Nat × Bool) := wordCells (v "addrBase") 1 (v "w4") a
def addrLo (v : String → Nat) (lo : Nat) : List (Nat × Bool) :=
  wordCells (v "addrBase") 1 (half v) lo
def addrHi (v : String → Nat) (hi : Nat) : List (Nat × Bool) :=
  wordCells (v "addrBase" + half v) 1 (rest v) hi
def ppZ (v : String → Nat) : List (Nat × Bool) := zeroBandCells (v "ppBase") (2 ^ v "w4")
def ppLoZ (v : String → Nat) : List (Nat × Bool) := zeroBandCells (v "ppBase") (2 ^ half v)
def ppHiZ (v : String → Nat) : List (Nat × Bool) :=
  zeroBandCells (v "ppBase" + 2 ^ half v) (2 ^ rest v)
def ppRestZ (v : String → Nat) : List (Nat × Bool) :=
  zeroBandCells (v "ppBase" + 2 ^ half v + 2 ^ rest v) (2 ^ v "w4" - 2 ^ half v - 2 ^ rest v)
def ppLoP (v : String → Nat) (a : Nat) : List (Nat × Bool) :=
  (List.range (2 ^ half v)).map (fun S ↦ (v "ppBase" + S,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppUpto a S (half v)))
def ppHiP (v : String → Nat) (a : Nat) : List (Nat × Bool) :=
  (List.range (2 ^ rest v)).map (fun S ↦ (v "ppBase" + 2 ^ half v + S,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppUpto a S (rest v)))
/-- the accumulator's operand rail -/
def rail0 (v : String → Nat) (x : Nat) : List (Nat × Bool) :=
  wordCells (v "accBase") 3 (v "f" + 1) x
/-- the accumulator's value rail -/
def rail1 (v : String → Nat) (x : Nat) : List (Nat × Bool) :=
  wordCells (v "accBase" + 1) 3 (v "f" + 1) x
def carryZ (v : String → Nat) : List (Nat × Bool) :=
  wordCells (v "accBase" + 2) 3 (v "f" + 1) 0
def flagC (v : String → Nat) : List (Nat × Bool) := [(flag v, false)]
/-- the residue word, every window -/
def resW (v : String → Nat) (r : Nat) : List (Nat × Bool) :=
  wordCells (v "resBase" + 1) 3 (v "W4" * v "w4") r
def recL1 (v : String → Nat) : List (Nat × Bool) := zeroBandCells (v "cb") (lk v)
def recSub (v : String → Nat) : List (Nat × Bool) := zeroBandCells (recordBase v) (v "f")
def recMx1 (v : String → Nat) : List (Nat × Bool) :=
  zeroBandCells (recordBase v + v "f") (v "f" + 1)
def recAB (v : String → Nat) : List (Nat × Bool) := zeroBandCells (nextBase v) (v "f")
def recFix (v : String → Nat) : List (Nat × Bool) := [(fixSlot v, false)]
def recL2 (v : String → Nat) : List (Nat × Bool) := zeroBandCells (tailBase v) (lk v)
def recCmp (v : String → Nat) : List (Nat × Bool) := zeroBandCells (cmpBase v) (v "f" + 1)
def recMx2 (v : String → Nat) : List (Nat × Bool) := zeroBandCells (mx2Base v) (v "f" + 1)
def recRelL (v : String → Nat) : List (Nat × Bool) := zeroBandCells (relBase v) (relW v)
def recRelH (v : String → Nat) : List (Nat × Bool) :=
  zeroBandCells (relBase v + 2 ^ half v - half v - 1) (relWH v)
def band (v : String → Nat) : List (Nat × Bool) := zeroBandCells (v "cb") (stepSize v)
/-- the records the suffix consumes -/
def restRecs (v : String → Nat) : List (Nat × Bool) :=
  recL2 v ++ recCmp v ++ recMx2 v ++ recRelL v ++ recRelH v

section positions
variable (v : String → Nat) (h : Layout v)
include h

theorem pos_record : recordBase v = v "cb" + lk v := by
  have := (geo v h).1; unfold recordBase lk; omega
theorem pos_next : nextBase v = v "cb" + lk v + v "f" + (v "f" + 1) := by
  unfold nextBase; rw [pos_record v h]
theorem pos_fix : fixSlot v = v "cb" + lk v + v "f" + (v "f" + 1) + v "f" := by
  unfold fixSlot; rw [pos_next v h]
theorem pos_tail : tailBase v = v "cb" + lk v + v "f" + (v "f" + 1) + v "f" + 1 := by
  unfold tailBase; rw [pos_next v h]
theorem pos_cmp : cmpBase v = v "cb" + lk v + v "f" + (v "f" + 1) + v "f" + 1 + lk v := by
  have := (geo v h).1; unfold cmpBase twoLk lk; omega
theorem pos_mx2 : mx2Base v = v "cb" + lk v + v "f" + (v "f" + 1) + v "f" + 1 + lk v +
    (v "f" + 1) := by
  have := (geo v h).1; unfold mx2Base twoLk lk; omega
theorem pos_rel : relBase v = v "cb" + lk v + v "f" + (v "f" + 1) + v "f" + 1 + lk v +
    (v "f" + 1) + (v "f" + 1) := by
  have := (geo v h).1; unfold relBase twoLk lk; omega
theorem pos_relH : relBase v + 2 ^ half v - half v - 1 = v "cb" + lk v + v "f" + (v "f" + 1) +
    v "f" + 1 + lk v + (v "f" + 1) + (v "f" + 1) + relW v := by
  have := (geo v h).2.2.2.2.1; rw [pos_rel v h]; unfold relW; omega

/-- the record band, cut into the eleven sub-bands the statements consume -/
theorem band_split (p : Nat × Bool) :
    p ∈ band v ↔ p ∈ recL1 v ∨ p ∈ recSub v ∨ p ∈ recMx1 v ∨ p ∈ recAB v ∨ p ∈ recFix v ∨
      p ∈ recL2 v ∨ p ∈ recCmp v ∨ p ∈ recMx2 v ∨ p ∈ recRelL v ∨ p ∈ recRelH v := by
  have hs := (geo v h).2.2.2.2.2.2.2.2.2
  have hsplit : band v = zeroBandCells (v "cb") (lk v + (v "f" + ((v "f" + 1) + (v "f" + (1 +
      (lk v + ((v "f" + 1) + ((v "f" + 1) + (relW v + relWH v))))))))) := by
    unfold band; rw [hs]; congr 1; omega
  rw [hsplit, mem_zeroBand_add (v "cb") (lk v),
    mem_zeroBand_add (v "cb" + lk v) (v "f"),
    mem_zeroBand_add (v "cb" + lk v + v "f") (v "f" + 1),
    mem_zeroBand_add (v "cb" + lk v + v "f" + (v "f" + 1)) (v "f"),
    mem_zeroBand_add (v "cb" + lk v + v "f" + (v "f" + 1) + v "f") 1,
    mem_zeroBand_add (v "cb" + lk v + v "f" + (v "f" + 1) + v "f" + 1) (lk v),
    mem_zeroBand_add (v "cb" + lk v + v "f" + (v "f" + 1) + v "f" + 1 + lk v) (v "f" + 1),
    mem_zeroBand_add (v "cb" + lk v + v "f" + (v "f" + 1) + v "f" + 1 + lk v + (v "f" + 1))
      (v "f" + 1),
    mem_zeroBand_add (v "cb" + lk v + v "f" + (v "f" + 1) + v "f" + 1 + lk v + (v "f" + 1) +
      (v "f" + 1)) (relW v)]
  simp only [recL1, recSub, recMx1, recAB, recFix, recL2, recCmp, recMx2, recRelL, recRelH]
  rw [pos_relH v h, pos_rel v h, pos_mx2 v h, pos_cmp v h, pos_tail v h, pos_fix v h,
    pos_next v h, pos_record v h]
  simp only [zeroBand_one]

/-- the records left after the prefix: the band from the second lookup's base -/
theorem rest_split (p : Nat × Bool) :
    p ∈ zeroBandCells (tailBase v) (v "cb" + stepSize v - tailBase v) ↔ p ∈ restRecs v := by
  have hs := (geo v h).2.2.2.2.2.2.2.2.2
  have e : v "cb" + stepSize v - tailBase v =
      lk v + ((v "f" + 1) + ((v "f" + 1) + (relW v + relWH v))) := by
    rw [hs, pos_tail v h]; omega
  rw [e, mem_zeroBand_add (tailBase v) (lk v),
    mem_zeroBand_add (tailBase v + lk v) (v "f" + 1),
    mem_zeroBand_add (tailBase v + lk v + (v "f" + 1)) (v "f" + 1),
    mem_zeroBand_add (tailBase v + lk v + (v "f" + 1) + (v "f" + 1)) (relW v)]
  simp only [restRecs, recL2, recCmp, recMx2, recRelL, recRelH, List.mem_append]
  rw [pos_relH v h, pos_rel v h, pos_mx2 v h, pos_cmp v h, pos_tail v h]
  tauto

end positions

/-! fits -/

section fits
variable (v : String → Nat) (h : Layout v)
include h

theorem band_fit : ∀ p ∈ band v, p.1 < v "dim" :=
  fit_of_zeroBand v _ _ (geo v h).2.2.2.2.2.2.2.2.1
theorem piece_fit (L : List (Nat × Bool)) (hL : ∀ p ∈ L, p ∈ band v) :
    ∀ p ∈ L, p.1 < v "dim" := fun p hp ↦ band_fit v h p (hL p hp)
theorem recL1_fit : ∀ p ∈ recL1 v, p.1 < v "dim" :=
  piece_fit v h _ (fun p hp ↦ (band_split v h p).mpr (Or.inl hp))
theorem recSub_fit : ∀ p ∈ recSub v, p.1 < v "dim" :=
  piece_fit v h _ (fun p hp ↦ (band_split v h p).mpr (Or.inr (Or.inl hp)))
theorem recMx1_fit : ∀ p ∈ recMx1 v, p.1 < v "dim" :=
  piece_fit v h _ (fun p hp ↦ (band_split v h p).mpr (Or.inr (Or.inr (Or.inl hp))))
theorem recAB_fit : ∀ p ∈ recAB v, p.1 < v "dim" :=
  piece_fit v h _ (fun p hp ↦ (band_split v h p).mpr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))
theorem recFix_fit : ∀ p ∈ recFix v, p.1 < v "dim" :=
  piece_fit v h _ (fun p hp ↦ (band_split v h p).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))
theorem recL2_fit : ∀ p ∈ recL2 v, p.1 < v "dim" :=
  piece_fit v h _ (fun p hp ↦ (band_split v h p).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))
theorem recCmp_fit : ∀ p ∈ recCmp v, p.1 < v "dim" :=
  piece_fit v h _ (fun p hp ↦ (band_split v h p).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))
theorem recMx2_fit : ∀ p ∈ recMx2 v, p.1 < v "dim" :=
  piece_fit v h _ (fun p hp ↦ (band_split v h p).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))
theorem recRelL_fit : ∀ p ∈ recRelL v, p.1 < v "dim" :=
  piece_fit v h _ (fun p hp ↦ (band_split v h p).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))
theorem recRelH_fit : ∀ p ∈ recRelH v, p.1 < v "dim" :=
  piece_fit v h _ (fun p hp ↦ (band_split v h p).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))))))))
theorem restRecs_fit : ∀ p ∈ restRecs v, p.1 < v "dim" :=
  fit_app (fit_app (fit_app (fit_app (recL2_fit v h) (recCmp_fit v h)) (recMx2_fit v h))
    (recRelL_fit v h)) (recRelH_fit v h)

theorem restRecs_positions (p : Nat × Bool) (hp : p ∈ restRecs v) :
    tailBase v ≤ p.1 ∧ p.1 < v "cb" + stepSize v := by
  rw [← rest_split v h] at hp
  obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
  dsimp only; omega

theorem addrC_fit (a : Nat) : ∀ p ∈ addrC v a, p.1 < v "dim" := by
  have hpw := h.pow
  have hap := h.addr_pp
  have hpd := h.pp_dim
  apply fit_of_word _ _ _ _ _ (by decide); omega
theorem addrLo_fit (a : Nat) : ∀ p ∈ addrLo v a, p.1 < v "dim" := by
  have := (geo v h).2.1
  have hpw := h.pow
  have hap := h.addr_pp
  have hpd := h.pp_dim
  apply fit_of_word _ _ _ _ _ (by decide); omega
theorem addrHi_fit (a : Nat) : ∀ p ∈ addrHi v a, p.1 < v "dim" := by
  have := (geo v h).2.1
  have hpw := h.pow
  have hap := h.addr_pp
  have hpd := h.pp_dim
  apply fit_of_word _ _ _ _ _ (by decide); omega
theorem ppZ_fit : ∀ p ∈ ppZ v, p.1 < v "dim" := by
  have hpw := h.pow
  have hpd := h.pp_dim
  exact fit_of_zeroBand v _ _ hpd
theorem ppLoZ_fit : ∀ p ∈ ppLoZ v, p.1 < v "dim" := by
  have := (geo v h).2.2.2.2.2.2.2.1
  have := h.half_pow
  have := h.rest_pow
  have hpw := h.pow
  have hpd := h.pp_dim
  exact fit_of_zeroBand v _ _ (by omega)
theorem ppHiZ_fit : ∀ p ∈ ppHiZ v, p.1 < v "dim" := by
  have := (geo v h).2.2.2.2.2.2.2.1
  have := h.half_pow
  have := h.rest_pow
  have hpw := h.pow
  have hpd := h.pp_dim
  exact fit_of_zeroBand v _ _ (by omega)
theorem ppRestZ_fit : ∀ p ∈ ppRestZ v, p.1 < v "dim" := by
  have := (geo v h).2.2.2.2.2.2.2.1
  have := h.half_pow
  have := h.rest_pow
  have hpw := h.pow
  have hpd := h.pp_dim
  exact fit_of_zeroBand v _ _ (by omega)
theorem ppLoP_fit (a : Nat) : ∀ p ∈ ppLoP v a, p.1 < v "dim" := by
  have := (geo v h).2.2.2.2.2.2.2.1
  have := h.half_pow
  have := h.rest_pow
  have hpw := h.pow
  have hpd := h.pp_dim
  intro p hp
  obtain ⟨k, hk, rfl⟩ := mem_map_range.mp hp
  dsimp only; omega
theorem ppHiP_fit (a : Nat) : ∀ p ∈ ppHiP v a, p.1 < v "dim" := by
  have := (geo v h).2.2.2.2.2.2.2.1
  have := h.half_pow
  have := h.rest_pow
  have hpw := h.pow
  have hpd := h.pp_dim
  intro p hp
  obtain ⟨k, hk, rfl⟩ := mem_map_range.mp hp
  dsimp only; omega
theorem rail0_fit (x : Nat) : ∀ p ∈ rail0 v x, p.1 < v "dim" := by
  have hpw := h.pow
  have har := h.acc_res
  have hra := h.res_addr
  have hap := h.addr_pp
  have hpd := h.pp_dim
  apply fit_of_word _ _ _ _ _ (by decide); omega
theorem rail1_fit (x : Nat) : ∀ p ∈ rail1 v x, p.1 < v "dim" := by
  have hpw := h.pow
  have har := h.acc_res
  have hra := h.res_addr
  have hap := h.addr_pp
  have hpd := h.pp_dim
  apply fit_of_word _ _ _ _ _ (by decide); omega
theorem carryZ_fit : ∀ p ∈ carryZ v, p.1 < v "dim" := by
  have hpw := h.pow
  have har := h.acc_res
  have hra := h.res_addr
  have hap := h.addr_pp
  have hpd := h.pp_dim
  apply fit_of_word _ _ _ _ _ (by decide); omega
theorem flagC_fit : ∀ p ∈ flagC v, p.1 < v "dim" := by
  have hpw := h.pow
  have har := h.acc_res
  have hra := h.res_addr
  have hap := h.addr_pp
  have hpd := h.pp_dim
  intro p hp
  rw [flagC, List.mem_singleton] at hp
  subst hp
  show v "accBase" + ModAddBackRow.flagW (v "f") < v "dim"
  unfold ModAddBackRow.flagW; omega
theorem resW_fit (r : Nat) : ∀ p ∈ resW v r, p.1 < v "dim" := by
  have hpw := h.pow
  have hap := h.addr_pp
  have hpd := h.pp_dim
  have hpad := h.res_pad
  apply fit_of_word _ _ _ _ _ (by decide); omega

end fits

/-! ## §3 The callee rows, as cells triples -/

/-! ### the second lookup row -/

theorem cl_a (v : String → Nat) : HoareLoop4ComparisonLookup.values v "a" = v "w4" := rfl
theorem cl_W (v : String → Nat) : HoareLoop4ComparisonLookup.values v "W" = v "f" + 1 := rfl
theorem cl_posBase (v : String → Nat) :
    HoareLoop4ComparisonLookup.values v "posBase" = v "accBase" := rfl
theorem cl_posStride (v : String → Nat) :
    HoareLoop4ComparisonLookup.values v "posStride" = 3 := rfl
theorem cl_addrBase (v : String → Nat) :
    HoareLoop4ComparisonLookup.values v "addrBase" = v "addrBase" := rfl
theorem cl_ppBase (v : String → Nat) :
    HoareLoop4ComparisonLookup.values v "ppBase" = v "ppBase" := rfl
theorem cl_tOff (v : String → Nat) :
    HoareLoop4ComparisonLookup.values v "tOff" = v "tOff" + 2 ^ v "w4" := rfl
theorem cl_cb (v : String → Nat) : HoareLoop4ComparisonLookup.values v "cb" = tailBase v := rfl
theorem cl_dim (v : String → Nat) : HoareLoop4ComparisonLookup.values v "dim" = v "dim" := rfl

theorem lookup2_ctx_arrays (c : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ)) :
    ∀ k, (HoareLookupWriters.argumentCtx c (HoareLoop4ComparisonLookup.values v)).lookupArr
      "Tanf" k = (arrAt aenv "Tanf" k : ℂ) := ht


/-- the second lookup's cell list, as the row pieces -/
theorem lookup2_mem (v : String → Nat) (h : Layout v) (fresh : Bool) (addr y : Nat)
    (p : Nat × Bool) :
    p ∈ HoareLookupCells.cells (HoareLoop4ComparisonLookup.values v) fresh addr y ↔
      p ∈ addrC v addr ∨ p ∈ rail0 v y ∨ p ∈ ppZ v ∨ (fresh = true ∧ p ∈ recL2 v) := by
  have hl := HoareLoop4ComparisonLookup.lookup_layout v h.guard
  have hpw := h.pow
  have har := h.acc_res
  have hra := h.res_addr
  have hap := h.addr_pp
  have hpd := h.pp_dim
  have hA (i : Nat) (hi : i < v "w4") :
      HoareLookupWriters.state (HoareLoop4ComparisonLookup.values v) addr y (v "addrBase" + i) =
        addr.testBit i := by
    simpa only [cl_addrBase] using! HoareLookupWriters.state_address _ hl addr y i hi
  have hP (i : Nat) (hi : i < v "f" + 1) :
      HoareLookupWriters.state (HoareLoop4ComparisonLookup.values v) addr y (v "accBase" + 3 * i)
        = y.testBit i := by
    simpa only [cl_posBase, cl_posStride] using!
      HoareLookupWriters.state_position _ hl addr y i hi
  have hZ (q : Nat) (hq : v "ppBase" ≤ q) :
      HoareLookupWriters.state (HoareLoop4ComparisonLookup.values v) addr y q = false :=
    HoareLookupWriters.state_above _ hl addr y q (by simpa only [cl_ppBase] using! hq)
  have hpt : v "ppBase" ≤ tailBase v := by
    have := hl.product_records; simp only [cl_ppBase, cl_cb, cl_a] at this; omega
  cases fresh
  · simp only [HoareLookupCells.cells, List.mem_map, HoareLookupContract.owned,
      Bool.false_eq_true, ite_false, List.append_nil, List.mem_append, strideWires,
      List.mem_range, addrC, rail0, ppZ, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, mem_zeroBandCells, cl_a, cl_W,
      cl_posBase, cl_posStride, cl_addrBase, cl_ppBase, Nat.one_mul, false_and, or_false]
    constructor
    · rintro ⟨q, ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩), rfl⟩
      · exact Or.inl ⟨i, hi, by rw [hA i hi]⟩
      · exact Or.inr (Or.inl ⟨i, hi, by rw [hP i hi]⟩)
      · exact Or.inr (Or.inr ⟨i, hi, by rw [hZ _ (by omega)]⟩)
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨_, Or.inl (Or.inl ⟨i, hi, rfl⟩), by rw [hA i hi]⟩
      · exact ⟨_, Or.inl (Or.inr ⟨i, hi, rfl⟩), by rw [hP i hi]⟩
      · exact ⟨_, Or.inr ⟨i, hi, rfl⟩, by rw [hZ _ (by omega)]⟩
  · simp only [HoareLookupCells.cells, List.mem_map, HoareLookupContract.owned, ite_true,
      List.mem_append, strideWires, List.mem_range, addrC, rail0, ppZ, recL2, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells,
      mem_zeroBandCells, cl_a, cl_W, cl_posBase, cl_posStride, cl_addrBase, cl_ppBase, cl_cb,
      HoareLookupWriters.records, lk, Nat.one_mul, true_and]
    constructor
    · rintro ⟨q, (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩), rfl⟩
      · exact Or.inl ⟨i, hi, by rw [hA i hi]⟩
      · exact Or.inr (Or.inl ⟨i, hi, by rw [hP i hi]⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨i, hi, by rw [hZ _ (by omega)]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨i, hi, by rw [hZ _ (by omega)]⟩))
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨_, Or.inl (Or.inl (Or.inl ⟨i, hi, rfl⟩)), by rw [hA i hi]⟩
      · exact ⟨_, Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩)), by rw [hP i hi]⟩
      · exact ⟨_, Or.inl (Or.inr ⟨i, hi, rfl⟩), by rw [hZ _ (by omega)]⟩
      · exact ⟨_, Or.inr ⟨i, hi, rfl⟩, by rw [hZ _ (by omega)]⟩

/-! ### the comparator row at its placement, read at one basis label (its `ensures` carries a
`±1` sign the projector does not see; the row is `HoareCompareCoherent.placed` at
`base := accBase`) -/

/-- the comparator's context: its three scalars and the placement `base` at the accumulator -/
def cmpCtx (c : Ctx) (v : String → Nat) : Ctx :=
  { vars := [("n", ((v "f" + 1 : Nat) : ℂ)), ("cb", ((cmpBase v : Nat) : ℂ)),
      ("dim", (v "dim" : ℂ)), ("base", (v "accBase" : ℂ))] ++ c.vars,
    arrs := c.arrs, amps := c.amps, regs := c.regs, rbase := c.rbase }

theorem cmp_values (c : Ctx) (v : String → Nat) :
    HoareCompareCoherent.Values (cmpCtx c v) (v "dim") (v "accBase") (v "f" + 1) (cmpBase v) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [cmpCtx, Ctx.lookupVar]

theorem cmp_geometry (v : String → Nat) (h : Layout v) :
    v "accBase" + (3 * (v "f" + 1) + 3) ≤ cmpBase v ∧ cmpBase v + (v "f" + 1) ≤ v "dim" := by
  have hg := geo v h
  have := recCmp_fit v h (cmpBase v + v "f", false)
    ((mem_zeroBandCells _ _ _).mpr ⟨v "f", by omega, rfl⟩)
  have hpw := h.pow
  have har := h.acc_res
  have hra := h.res_addr
  have hap := h.addr_pp
  have hpd := h.pp_dim
  have hpt := h.pp_top
  have htc := h.top_cb
  have hpad := h.res_pad
  dsimp only at this
  rw [pos_cmp v h] at this ⊢
  unfold lk at this ⊢
  constructor <;> omega

/-- the comparator row (`gidneyCompare`'s parsed block at its placement,
`HoareCompareCoherent.placed` at the accumulator) read at one basis label: the two operand
rails, the carry rail and the flag are kept, its record band is consumed -/
theorem cmp_cells (v : String → Nat) (h : Layout v) (c : Ctx) (a b : Nat)
    (ha : a < 2 ^ (v "f" + 1)) (hb : b < 2 ^ (v "f" + 1)) :
    Triple (satCells (v "dim") (rail0 v a ++ rail1 v b ++ carryZ v ++ flagC v ++ recCmp v))
      (cmpCmd v)
      (satCells (v "dim") (rail0 v a ++ rail1 v b ++ carryZ v ++ flagC v)) := by
  obtain ⟨hcb, hd⟩ := cmp_geometry v h
  have hn : 2 ≤ v "f" + 1 := by have := h.f1; omega
  have hL : HoareCompareCoherent.LayoutAt (v "dim") (v "accBase") (v "f" + 1) (cmpBase v) :=
    ⟨hn, hcb, hd⟩
  have hflag : flag v = v "accBase" + (3 * (v "f" + 1) + 2) := by
    simp only [flag, ModAddBackRow.flagW]
  refine HoareCompareCoherent.cells_of_placed 0 (cmpCtx c v) (v "dim") (v "accBase") (v "f" + 1)
    (cmpBase v) (cmp_values c v) hL a b ha hb _ _
    (fit_app (fit_app (fit_app (fit_app (rail0_fit v h a) (rail1_fit v h b)) (carryZ_fit v h))
      (flagC_fit v h)) (recCmp_fit v h)) ?_
    (fit_app (fit_app (fit_app (rail0_fit v h a) (rail1_fit v h b)) (carryZ_fit v h))
      (flagC_fit v h)) ?_ ?_ _
    (HoareCompareCoherent.placed 0 (cmpCtx c v) (v "dim") (v "accBase") (v "f" + 1) (cmpBase v)
      (cmp_values c v))
  · intro f hf
    have hm : ∀ p ∈ rail0 v a ++ rail1 v b ++ carryZ v ++ flagC v, f p.1 = p.2 :=
      fun p hp ↦ hf p (List.mem_append_left _ hp)
    apply HoareCompareCoherent.lab_of_facts _ _ _ _ a b ha f
    · intro i hi
      exact hm (v "accBase" + 3 * i, a.testBit i) (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ ((FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mpr ⟨i, hi, rfl⟩))))
    · intro i hi
      have := hm (v "accBase" + 1 + 3 * i, b.testBit i) (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _
          ((FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mpr ⟨i, hi, rfl⟩))))
      simpa only [show v "accBase" + 1 + 3 * i = v "accBase" + (3 * i + 1) by omega] using! this
    · intro i hi
      have := hm (v "accBase" + 2 + 3 * i, (0 : Nat).testBit i) (List.mem_append_left _
        (List.mem_append_right _ ((FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mpr ⟨i, hi, rfl⟩)))
      simpa only [show v "accBase" + 2 + 3 * i = v "accBase" + (3 * i + 2) by omega,
        Nat.zero_testBit] using! this
    · have := hm (flag v, false) (List.mem_append_right _ List.mem_cons_self)
      simpa only [hflag] using! this
    · intro k hk
      exact hf (cmpBase v + k, false) (List.mem_append_right _
        ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩))
  · intro p hp
    simp only [rail0, rail1, carryZ, flagC, List.mem_append, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells,
      List.mem_singleton] at hp
    rcases hp with ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | rfl <;> dsimp only <;> omega
  · intro z _ p hp
    simp only [rail0, rail1, carryZ, flagC, List.mem_append, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells,
      List.mem_singleton] at hp
    rcases hp with ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | rfl
    · exact HoareCompareCoherent.lab_rail0 _ _ _ z a b ha i hi
    · dsimp only
      rw [show v "accBase" + 1 + 3 * i = v "accBase" + (3 * i + 1) by omega]
      exact HoareCompareCoherent.lab_rail1 _ _ _ z a b ha i hi
    · dsimp only
      rw [show v "accBase" + 2 + 3 * i = v "accBase" + (3 * i + 2) by omega,
        HoareCompareCoherent.lab_carry _ _ _ z _ i hi]
      exact (Nat.zero_testBit i).symm
    · dsimp only
      rw [hflag]
      exact HoareCompareCoherent.lab_flag _ _ _ z _


/-! ### the readout row -/

def mxVal (v : String → Nat) (cb' : Nat) : String → Nat
  | "W" => v "f" + 1
  | "base" => v "accBase"
  | "stride" => 3
  | "cb" => cb'
  | s => v s

def mxCtx (c : Ctx) (v : String → Nat) (cb' : Nat) : Ctx :=
  { vars := HoareReadoutContracts.names.map (fun s ↦ (s, (mxVal v cb' s : ℂ))) ++ c.vars,
    arrs := c.arrs, amps := c.amps, regs := c.regs, rbase := 0 }

theorem mx_rowctx (c : Ctx) (v : String → Nat) (cb' : Nat) :
    HoareReadoutContracts.RowCtx (mxVal v cb') (mxCtx c v cb') := by
  refine ⟨?_, rfl⟩
  intro name hn
  simp only [HoareReadoutContracts.names, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;>
    simp [mxCtx, Ctx.lookupVar, HoareReadoutContracts.names]

theorem mx_geometry (v : String → Nat) (h : Layout v) (cb' : Nat)
    (hcb : v "addrBase" ≤ cb') (hfit : cb' + (v "f" + 1) ≤ v "dim") :
    HoareReadoutContracts.Geometry (mxVal v cb') := by
  have hpw := h.pow
  have har := h.acc_res
  have hra := h.res_addr
  have hap := h.addr_pp
  have hpd := h.pp_dim
  refine ⟨show 0 < 3 by decide, ?_, hfit, ?_⟩
  · intro k hk
    show v "accBase" + 3 * k < v "dim"
    change k < v "f" + 1 at hk
    omega
  · intro i j hi hj
    show v "accBase" + 3 * i ≠ cb' + j
    change i < v "f" + 1 at hi
    omega

/-- the readout row (`mxDescending`, `HoareReadoutContracts.mx_support`) at the accumulator's
rail 0: fresh records clear the rail -/
theorem mx_cells (v : String → Nat) (h : Layout v) (c : Ctx) (cb' : Nat)
    (hcb : v "addrBase" ≤ cb') (hfit : cb' + (v "f" + 1) ≤ v "dim") :
    Triple (satCells (v "dim") (zeroBandCells cb' (v "f" + 1)))
      (HoareReadoutContracts.mxChain (v "dim") (v "accBase") 3 cb' (v "f" + 1))
      (satCells (v "dim") (rail0 v 0)) :=
  HoareReadoutContracts.mx_support 0 (mxVal v cb') (mxCtx c v cb') (mx_rowctx c v cb')
    (mx_geometry v h cb' hcb hfit)


/-! ## §4 Splits -/

theorem pp_split (v : String → Nat) (h : Layout v) (p : Nat × Bool) :
    p ∈ ppZ v ↔ p ∈ ppLoZ v ∨ p ∈ ppHiZ v ∨ p ∈ ppRestZ v := by
  have hsum := (geo v h).2.2.2.2.2.2.2.1
  have := h.half_pow
  have := h.rest_pow
  obtain ⟨q, b⟩ := p
  simp only [ppZ, ppLoZ, ppHiZ, ppRestZ, mem_zeroBandCells, Prod.mk.injEq]
  constructor
  · rintro ⟨k, hk, rfl, rfl⟩
    by_cases h1 : k < 2 ^ half v
    · exact Or.inl ⟨k, h1, rfl, rfl⟩
    by_cases h2 : k < 2 ^ half v + 2 ^ rest v
    · exact Or.inr (Or.inl ⟨k - 2 ^ half v, by omega, by omega, rfl⟩)
    · exact Or.inr (Or.inr ⟨k - 2 ^ half v - 2 ^ rest v, by omega, by omega, rfl⟩)
  · rintro (⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩)
    · exact ⟨k, by omega, rfl, rfl⟩
    · exact ⟨2 ^ half v + k, by omega, by omega, rfl⟩
    · exact ⟨2 ^ half v + 2 ^ rest v + k, by omega, by omega, rfl⟩

/-- the address word split at its low half -/
theorem addr_split (v : String → Nat) (h : Layout v) (a : Nat) :
    addrC v a = addrLo v (a % 2 ^ half v) ++ addrHi v (a / 2 ^ half v) := by
  have hhr := (geo v h).2.1
  unfold addrC addrLo addrHi wordCells
  rw [← hhr, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hi := List.mem_range.mp hi
    simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and]
  · apply List.map_congr_left
    intro i hi
    simp only [Function.comp, Nat.testBit_div_two_pow, Nat.add_comm (half v) i,
      Nat.one_mul, Nat.add_assoc]

theorem carry_split (v : String → Nat) (p : Nat × Bool) :
    p ∈ wordCells (v "accBase" + 2) 3 (v "f" + 2) 0 ↔ p ∈ carryZ v ∨ p ∈ flagC v := by
  simp only [carryZ, flagC, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, List.mem_singleton, Nat.zero_testBit, flag,
    ModAddBackRow.flagW]
  constructor
  · rintro ⟨k, hk, rfl⟩
    by_cases hkf : k < v "f" + 1
    · exact Or.inl ⟨k, hkf, rfl⟩
    · right; have : k = v "f" + 1 := by omega
      subst this; simp only [Prod.mk.injEq, and_true]; omega
  · rintro (⟨k, hk, rfl⟩ | rfl)
    · exact ⟨k, by omega, rfl⟩
    · exact ⟨v "f" + 1, by omega, by simp only [Prod.mk.injEq, and_true]; omega⟩

/-- the inline add-back's output, as the row pieces -/
theorem output_split (v : String → Nat) (b : Nat) (p : Nat × Bool) :
    p ∈ HoareModAddBackPlacement.output (v "accBase") (v "f") b ↔
      p ∈ flagC v ∨ p ∈ rail0 v 0 ∨ p ∈ rail1 v b ∨ p ∈ carryZ v := by
  simp only [HoareModAddBackPlacement.output, HoareModAddBackPlacement.data,
    HoareAddNoCarry.dataCellsAt, HoareAddNoCarry.dataCells, HoareAddNoCarry.rail, flagC, rail0,
    rail1, carryZ, flag, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, List.mem_cons, List.mem_map, List.mem_append,
    List.mem_range, List.not_mem_nil, or_false, Nat.zero_testBit]
  constructor
  · rintro (rfl | ⟨q, ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩), rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨i, hi, by simp only [Prod.mk.injEq, and_true]; omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, by simp only [Prod.mk.injEq, and_true]; omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, by
        simp only [Prod.mk.injEq, eq_self_iff_true, and_true] <;> omega⟩))
  · rintro (rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨_, Or.inl (Or.inl ⟨i, hi, rfl⟩), by simp only [Prod.mk.injEq, and_true]; omega⟩
    · exact Or.inr ⟨_, Or.inl (Or.inr ⟨i, hi, rfl⟩), by simp only [Prod.mk.injEq, and_true]; omega⟩
    · exact Or.inr ⟨_, Or.inr ⟨i, hi, rfl⟩, by
        simp only [Prod.mk.injEq, eq_self_iff_true, and_true] <;> omega⟩

theorem pp_word_mem (v : String → Nat) (p : Nat × Bool) :
    p ∈ wordCells (v "ppBase") 1 (2 ^ v "w4") 0 ↔ p ∈ ppZ v := by
  simp only [ppZ, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, mem_zeroBandCells, Nat.one_mul, Nat.zero_testBit]

/-- the prefix's retained cells, as the row pieces -/
theorem kept_mem (v : String → Nat) (h : Layout v) (r a : Nat) (p : Nat × Bool) :
    p ∈ kept v r a ↔ p ∈ addrC v a ∨ p ∈ ppZ v ∨ p ∈ resW v r ∨ p ∈ restRecs v := by
  simp only [kept, extra, List.mem_append, pp_word_mem, rest_split v h]
  simp only [addrC, resW]
  tauto

/-! ## §5 The value: the row's table law and the ensured word -/

/-- the fuel at which the row's `lookupVal`/`lookup4Val` reads are meaningful -/
def fuel (F : Nat) (v : String → Nat) : Nat :=
  F + AnfFold.anfFuel (v "w4") (v "f" + 1) (2 ^ v "w4") + v "w4" + 8

/-- A window contribution is below a positive `trunc` at least `Mtrunc(modN, shT)`: it is at most
`Mtrunc(modN, shT) - 1` (`0` when `Mtrunc(modN, shT) = 0`). -/
theorem window_lt_trunc (T : Tables) (v : String → Nat) (hp : 0 < v "trunc")
    (hM : v "modN" / 2 ^ v "shT" ≤ v "trunc") (w i j addr : Nat) :
    HoareContributionValues.windowContribution T (v "P") (v "modN") (v "shT") w i j addr <
      v "trunc" := by
  have hle := HoareContributionValues.windowContribution_le T (v "P") (v "modN") (v "shT") w i j
    addr
  generalize v "modN" / 2 ^ v "shT" = M at hle hM
  omega

/-- the encoded two's-complement subtraction operand of a contribution -/
def encoded (v : String → Nat) (x : Nat) : Nat :=
  (2 ^ (v "f" + 1) - ((v "trunc" - x) % v "trunc")) % 2 ^ (v "f" + 1)

theorem encoded_eq_sub (v : String → Nat) (h : Layout v) (x : Nat) (hx : x < v "trunc") :
    encoded v x = if x = 0 then 0 else 2 ^ (v "f" + 1) - v "trunc" + x := by
  have hpw := h.pow
  have hp := h.trunc_pos
  have ht := h.trunc_le
  have hpow : 2 ^ (v "f" + 1) = 2 * 2 ^ v "f" := by rw [pow_succ]; omega
  unfold encoded
  split_ifs with h0
  · subst h0; simp
  · have h1 : (v "trunc" - x) % v "trunc" = v "trunc" - x := Nat.mod_eq_of_lt (by omega)
    rw [h1, show 2 ^ (v "f" + 1) - (v "trunc" - x) = 2 ^ (v "f" + 1) - v "trunc" + x by omega]
    exact Nat.mod_eq_of_lt (by omega)

theorem guard_of_requires (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (fuel F v) c gL4StepReq.requires) : StepGuard v :=
  ((step_guard_iff (fuel F v - 1) c v hv).mp (by
    rwa [show fuel F v - 1 + 1 = fuel F v by unfold fuel; omega])).2

/-- the row's own table law, read numerically: the ANF word at the step's cube is the encoded
subtraction operand of the logical contribution -/
theorem law_numeric (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (fuel F v) c gL4StepReq.requires)
    (tanf : Nat → Nat) (ht : ∀ n, c.lookupArr "Tanf" n = (tanf n : ℂ))
    (T : Tables) (hT : T.At c)
    (addr : Nat) (ha : addr < 2 ^ v "w4") :
    AnfFold.anfFoldN tanf (v "w4") (v "f" + 1) (v "tOff") addr (2 ^ v "w4") =
      encoded v (HoareContributionValues.windowContribution T (v "P") (v "modN") (v "shT") (v "w4")
        (v "i") (v "j") addr) := by
  have hg := guard_of_requires F c v hv hr
  have hlaw : SProp'.holds gDefs (fuel F v) c stepMainLaw := by
    rw [step_requires_split] at hr; exact hr.1.1
  rw [step_law_shape] at hlaw
  let cc := c.withVar "addr" (addr : ℂ)
  have vv (f : Nat) (s : String) (hne : s ≠ "addr") :
      SExpr.evalF gDefs f cc (.var s) = (v s : ℂ) := by
    simpa [cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar, Ne.symm hne] using! hv s
  have va (f : Nat) : SExpr.evalF gDefs f cc (.var "addr") = (addr : ℂ) := by
    simp [cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
  have vw (f : Nat) := evalF_add_nat gDefs f cc _ _ (v "f") 1 (vv f "f" (by decide))
    (evalF_lit_any _ _ _ _)
  have he := hlaw addr (by
    rw [valN_toN (valN_pow gDefs (fuel F v) c _ _ 2 (v "w4") (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ (hv "w4")))]
    exact ha)
  have hl := AnfFold.lookupVal_value_at tanf (v "w4") (v "f" + 1) (v "tOff") addr
    (F + v "w4" + 6) cc ht _ _ _ _ (fun f ↦ vv f "w4" (by decide)) vw
    (fun f ↦ vv f "tOff" (by decide)) va
  have hf : F + v "w4" + 6 + AnfFold.anfFuel (v "w4") (v "f" + 1) (2 ^ v "w4") + 2 =
      fuel F v := by unfold fuel; omega
  rw [hf] at hl
  have hcv (s : String) (hne : s ≠ "addr") : cc.lookupVar s = (v s : ℂ) := by
    simpa [cc, Ctx.withVar, Ctx.lookupVar, Ne.symm hne] using! hv s
  have hi := HoareContributionValues.lookup4_app_value
    (F + AnfFold.anfFuel (v "w4") (v "f" + 1) (2 ^ v "w4") + 3) cc (.var "w4") (.var "i")
    (.var "j") (.var "addr") (v "w4") (v "i") (v "j") addr T hT (v "P") (v "modN") (v "shT")
    (hcv "P" (by decide)) (hcv "modN" (by decide)) (hcv "shT" (by decide))
    (vv _ "w4" (by decide)) (vv _ "i" (by decide)) (vv _ "j" (by decide)) (va _)
  have hf2 : F + AnfFold.anfFuel (v "w4") (v "f" + 1) (2 ^ v "w4") + 3 + v "w4" + 5 =
      fuel F v := by unfold fuel; omega
  rw [hf2] at hi
  obtain ⟨-, -, hp, htr, -, -, -, h730, -⟩ := hg
  have hx := window_lt_trunc T v hp h730 (v "w4") (v "i") (v "j") addr
  set x := HoareContributionValues.windowContribution T (v "P") (v "modN") (v "shT") (v "w4")
    (v "i") (v "j") addr with hx_def
  have hsub1 : x ≤ v "trunc" := by omega
  have hsub2 : (v "trunc" - x) % v "trunc" ≤ 2 ^ (v "f" + 1) := by
    have := Nat.mod_lt (v "trunc" - x) hp
    have : 2 ^ v "f" ≤ 2 ^ (v "f" + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    omega
  have hr' := valN_mod gDefs (fuel F v) cc _ _ _ _
    (valN_sub _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 (v "f" + 1) (evalF_lit_any _ _ _ _) (vw _))
      (valN_mod _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vv _ "trunc" (by decide)) hi hsub1)
        (vv _ "trunc" (by decide)) hp) hsub2)
    (valN_pow _ _ _ _ _ 2 (v "f" + 1) (evalF_lit_any _ _ _ _) (vw _)) (Nat.two_pow_pos _)
  change toI (SExpr.evalF gDefs (fuel F v) cc _) = toI (SExpr.evalF gDefs (fuel F v) cc _) at he
  rw [hl, hr', toI_natCast, toI_natCast] at he
  exact_mod_cast he

/-- the accumulator word the prefix leaves is the accumulator word the `ensures` names -/
theorem prefix_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (fuel F v) c gL4StepReq.requires)
    (hacc : v "acc" < v "trunc")
    (aenv : ArrEnv) (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (T : Tables) (hT : T.At c) :
    HoareModAddBackChain.result (v "f") (v "trunc")
      ((HoareLoop4LookupArithmetic.operand v aenv (HoareLoop4Window.window v (v "res")) +
        v "acc") % 2 ^ (v "f" + 1)) =
      toN (SExpr.evalF gDefs (fuel F v) c stepAccumulatorExpr) := by
  have hg := guard_of_requires F c v hv hr
  obtain ⟨-, -, hp, htr, -, -, -, h730, -⟩ := hg
  have hx := window_lt_trunc T v hp h730 (v "w4") (v "i") (v "j")
    (HoareLoop4Window.window v (v "res"))
  set x := HoareContributionValues.windowContribution T (v "P") (v "modN") (v "shT") (v "w4")
    (v "i") (v "j") (HoareLoop4Window.window v (v "res")) with hx_def
  have hop : HoareLoop4LookupArithmetic.operand v aenv (HoareLoop4Window.window v (v "res")) =
      encoded v x := by
    unfold HoareLoop4LookupArithmetic.operand
    rw [HoareConstAddChain.xor_zero_mod,
      Nat.mod_eq_of_lt (WitnessTables.anfFoldN_lt _ _ _ _ _ _),
      law_numeric F c v hv hr _ ht T hT (HoareLoop4Window.window v (v "res"))
        (Nat.mod_lt _ (Nat.two_pow_pos _))]
  rw [hop, encoded_eq_sub v (layout v (guard_of_requires F c v hv hr)) x (by omega), Nat.add_comm,
    HoareModAddBackChain.result_encoded_subtraction_mod (v "f") (v "trunc") (v "acc") x htr hacc
      (by omega), step_accumulator_value (fuel F v) c v hv hp, toN_natCast]
  congr 2
  have hi := HoareContributionValues.lookup4_app_value
    (F + AnfFold.anfFuel (v "w4") (v "f" + 1) (2 ^ v "w4") + 3) c (.var "w4") (.var "i")
    (.var "j") HoareLoop4Window.windowExpr (v "w4") (v "i") (v "j")
    (HoareLoop4Window.window v (v "res")) T hT (v "P") (v "modN") (v "shT") (hv "P") (hv "modN")
    (hv "shT") (valN_var _ _ _ _ _ (hv "w4"))
    (valN_var _ _ _ _ _ (hv "i")) (valN_var _ _ _ _ _ (hv "j"))
    (HoareLoop4Window.window_value _ c v hv)
  have hf2 : F + AnfFold.anfFuel (v "w4") (v "f" + 1) (2 ^ v "w4") + 3 + v "w4" + 5 =
      fuel F v := by unfold fuel; omega
  rw [hf2] at hi
  change x = toN (SExpr.evalF gDefs (fuel F v) c (.app "lookup4Val" [.var "w4", .var "i",
    .var "j", HoareLoop4Window.windowExpr]))
  rw [hi, toN_natCast]

/-! ## §7 The suffix, statement by statement -/

section suffix
variable (v : String → Nat) (h : Layout v)
include h


end suffix

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells
