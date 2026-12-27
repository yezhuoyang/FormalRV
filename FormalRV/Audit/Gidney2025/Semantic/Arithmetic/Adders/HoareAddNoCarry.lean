import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.CarryClean
import FormalRV.QParamSpec.Hoare.Basis.BasisSupport
import FormalRV.QParamSpec.Triple.SpecTripleMeasFrame

/-!
# Carry-free measured adder: cell contracts and parsed row bindings

This module gives the carry-free measured adder's arithmetic on basis cells, from its mixture ledger and the
measured-adder arithmetic theorem, and binds its parsed row. `arithmetic_cells` shows that the carry-free
action adds modulo its width and cleans every in-band carry; `basis_support` and `basis_support_at` lift
this to the measured channel for every admitted basis input, with arbitrary spectators and fresh physical
records; `cells_contract`, `cells_contract_at` and `frame_contract_at` are the cell contracts that the
placed callers (`@ shift(…)`) use. It also states the row's writers and cells (`input`, `output`,
`rail_cells`, `carry_cells`, `input_cells`, `output_cells`). The row is the coherent spectator-framed `∀α`
row, proved from its callees' rows in `HoareAddNoCarryRow`; the unplaced row does not speak about a shifted
command.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareAddNoCarry

open scoped Classical
open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter FormalRV.QParamSpec.BasisRail
open FormalRV.Examples.MeasAdder FormalRV.Examples.MeasAdder.Spec
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Shor.Program.GateLang
open FormalRV.Arithmetic
open ConstAdders CarryClean

qparmspec_def row from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  for "gidneyAddNoCarry"

def rail (n r x : Nat) : List (Nat × Bool) :=
  (List.range n).map (fun i ↦ (3 * i + r, x.testBit i))

def dataCells (n a b : Nat) : List (Nat × Bool) :=
  (rail n 0 a ++ rail n 1 b) ++ rail n 2 0

def inputCells (n cb a b : Nat) : List (Nat × Bool) :=
  dataCells n a b ++ zeroBandCells cb (n - 1)

theorem dataCells_bound (n a b : Nat) (p : Nat × Bool) (hp : p ∈ dataCells n a b) :
    p.1 < 3 * n := by
  simp only [dataCells, rail, List.mem_append, List.mem_map, List.mem_range] at hp
  rcases hp with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩ <;> dsimp <;> omega

/-- The existing carry-free action adds modulo its width and cleans every in-band carry. -/
theorem arithmetic_cells (J a b : Nat) (f : Nat → Bool)
    (ha : a < 2 ^ (J + 2)) (hb : b < 2 ^ (J + 2))
    (hf : ∀ p ∈ dataCells (J + 2) a b, f p.1 = p.2) :
    ∀ p ∈ dataCells (J + 2) a ((a + b) % 2 ^ (J + 2)),
      vMFirst (vRevSeg J J (vCas (J + 2) (vFwd J f))) p.1 = p.2 := by
  have hread (i : Nat) (hi : i < J + 2) : f (3 * i) = a.testBit i := by
    simpa using! hf (3 * i + 0, a.testBit i)
      (by simp only [dataCells, rail, List.mem_append, List.mem_map, List.mem_range]
          exact Or.inl (Or.inl ⟨i, hi, rfl⟩))
  have htgt (i : Nat) (hi : i < J + 2) : f (3 * i + 1) = b.testBit i :=
    hf _ (by simp only [dataCells, rail, List.mem_append, List.mem_map, List.mem_range]
             exact Or.inl (Or.inr ⟨i, hi, rfl⟩))
  have hcar (i : Nat) (hi : i < J + 2) : f (3 * i + 2) = false := by
    simpa using! hf (3 * i + 2, Nat.testBit 0 i)
      (by simp only [dataCells, rail, List.mem_append, List.mem_map, List.mem_range]
          exact Or.inr ⟨i, hi, rfl⟩)
  obtain ⟨ht, hr, _⟩ := measAdder_classical_S_holds J a b f ha hb hread htgt hcar
  intro p hp
  simp only [dataCells, rail, List.mem_append, List.mem_map, List.mem_range] at hp
  rcases hp with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
  · dsimp
    rw [ncAll_eq_vAll_off_carry J f _ (by intro m; unfold carry_idx; omega)]
    change vAll J f (read_idx i) = _
    rw [← gidney_read_val_testBit (J + 2) (vAll J f) i hi, hr]
  · dsimp
    rw [ncAll_eq_vAll_off_carry J f _ (by intro m; unfold carry_idx; omega)]
    change vAll J f (target_idx i) = _
    rw [← gidney_target_val_testBit (J + 2) (vAll J f) i hi, ht]
  · change vMFirst (vRevSeg J J (vCas (J + 2) (vFwd J f))) (carry_idx i) = _
    rw [Nat.zero_testBit]
    by_cases hi' : i ≤ J
    · exact ncChain_carry_low J f i hi'
    · rw [ncChain_carry_top J f i (by omega)]
      exact hcar i hi

def dataCellsAt (off n a b : Nat) : List (Nat × Bool) :=
  (dataCells n a b).map (fun p ↦ (off + p.1, p.2))

def inputCellsAt (off n cb a b : Nat) : List (Nat × Bool) :=
  dataCellsAt off n a b ++ zeroBandCells cb (n - 1)

theorem dataCellsAt_bound (off n a b : Nat) (p : Nat × Bool)
    (hp : p ∈ dataCellsAt off n a b) : p.1 < off + 3 * n := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have := dataCells_bound n a b q hq
  dsimp
  omega

/-- Shift the maintained arithmetic action on data while retaining absolute record addresses. -/
theorem basis_support_at (dim off J cb a b : Nat)
    (hcb : off + 3 * (J + 2) ≤ cb) (hfit : cb + (J + 1) ≤ dim)
    (ha : a < 2 ^ (J + 2)) (hb : b < 2 ^ (J + 2))
    (f : Nat → Bool) (hf : ∀ p ∈ inputCellsAt off (J + 2) cb a b, f p.1 = p.2) :
    satCells dim (dataCellsAt off (J + 2) a ((a + b) % 2 ^ (J + 2)))
      (c_eval (addNoCarryComAt dim off (J + 2) cb) (outerOf dim f f)) := by
  have hdata : ∀ p ∈ dataCells (J + 2) a b, f (off + p.1) = p.2 := by
    intro p hp
    exact hf (off + p.1, p.2) (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
  have hrec (i : Nat) (hi : i < J + 1) : f (cb + i) = false := by
    apply hf (cb + i, false)
    apply List.mem_append_right
    exact (mem_zeroBandCells _ _ _).mpr ⟨i, by omega, rfl⟩
  change satCells dim _ (c_eval _ (pureOf dim f))
  rw [MxLC_addNoCarryAt dim off J cb (by omega) (by omega) hfit f hrec]
  let g := shiftMap off (fun u ↦ vMFirst (vRevSeg J J (vCas (J + 2) (vFwd J u)))) f
  let M := dataCellsAt off (J + 2) a ((a + b) % 2 ^ (J + 2))
  have hM : ∀ p ∈ M, p.1 < dim := by
    intro p hp
    have := dataCellsAt_bound _ _ _ _ p hp
    omega
  apply (FormalRV.QParamSpec.MeasFrame.satCells_bandMix_iff dim cb (J + 1) M hM
    (by intro p hp i hi; have := dataCellsAt_bound _ _ _ _ p hp; omega) g).mpr
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  change shiftMap off _ f (off + q.1) = q.2
  rw [Nat.add_comm off q.1, shiftMap_at]
  exact arithmetic_cells J a b (fun q ↦ f (q + off)) ha hb
    (by simpa only [Nat.add_comm] using! hdata) q hq

/-- The actual measured channel establishes arithmetic support for every admitted basis
input, with arbitrary spectator values and explicit fresh physical records. -/
theorem basis_support (dim J cb a b : Nat)
    (hcb : 3 * (J + 2) ≤ cb) (hfit : cb + (J + 1) ≤ dim)
    (ha : a < 2 ^ (J + 2)) (hb : b < 2 ^ (J + 2))
    (f : Nat → Bool) (hf : ∀ p ∈ inputCells (J + 2) cb a b, f p.1 = p.2) :
    satCells dim (dataCells (J + 2) a ((a + b) % 2 ^ (J + 2)))
      (c_eval (addNoCarryCom dim (J + 2) cb) (outerOf dim f f)) := by
  simpa [dataCellsAt, inputCellsAt, inputCells, addNoCarryComAt_zero] using!
    basis_support_at dim 0 J cb a b (by simpa using! hcb) hfit ha hb f
      (by simpa [inputCellsAt, dataCellsAt, inputCells] using! hf)

/-- Universal arithmetic support at a placed data band, including arbitrary spectators. -/
theorem cells_contract_at (dim off J cb a b : Nat)
    (hcb : off + 3 * (J + 2) ≤ cb) (hfit : cb + (J + 1) ≤ dim)
    (ha : a < 2 ^ (J + 2)) (hb : b < 2 ^ (J + 2)) :
    Triple (satCells dim (inputCellsAt off (J + 2) cb a b))
      (addNoCarryComAt dim off (J + 2) cb)
      (satCells dim (dataCellsAt off (J + 2) a ((a + b) % 2 ^ (J + 2)))) := by
  apply triple_of_basis_support
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · have := dataCellsAt_bound _ _ _ _ p hp
      omega
    · obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
      omega
  · exact basis_support_at dim off J cb a b hcb hfit ha hb

/-- A canonical Hoare triple for arbitrary supported caller matrices. The shared
Kraus support rule discharges the off-diagonal part of the basis arithmetic proof. -/
theorem cells_contract (dim J cb a b : Nat)
    (hcb : 3 * (J + 2) ≤ cb) (hfit : cb + (J + 1) ≤ dim)
    (ha : a < 2 ^ (J + 2)) (hb : b < 2 ^ (J + 2)) :
    Triple (satCells dim (inputCells (J + 2) cb a b))
      (addNoCarryCom dim (J + 2) cb)
      (satCells dim (dataCells (J + 2) a ((a + b) % 2 ^ (J + 2)))) := by
  simpa [inputCellsAt, dataCellsAt, inputCells, addNoCarryComAt_zero] using!
    cells_contract_at dim 0 J cb a b (by simpa using! hcb) hfit ha hb

/-- Fixed cells outside the data and owned records survive the same measured channel.
This preserves future readout records without assuming that unnamed wires start clean. -/
theorem frame_contract_at (dim off J cb : Nat) (L : List (Nat × Bool))
    (hcb : off + 3 * (J + 2) ≤ cb) (hfit : cb + (J + 1) ≤ dim)
    (hL : ∀ p ∈ L, p.1 < dim)
    (hdata : ∀ p ∈ L, p.1 < off ∨ off + 3 * (J + 2) ≤ p.1)
    (hrec : ∀ p ∈ L, ∀ i < J + 1, p.1 ≠ cb + i) :
    Triple (satCells dim (L ++ zeroBandCells cb (J + 1)))
      (addNoCarryComAt dim off (J + 2) cb) (satCells dim L) := by
  apply triple_of_basis_support
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hL p hp
    · obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
      omega
  · intro f hf
    have hz (i : Nat) (hi : i < J + 1) : f (cb + i) = false :=
      hf _ (List.mem_append_right L ((mem_zeroBandCells _ _ _).mpr ⟨i, hi, rfl⟩))
    change satCells dim L (c_eval _ (pureOf dim f))
    rw [MxLC_addNoCarryAt dim off J cb (by omega) (by omega) hfit f hz]
    apply (FormalRV.QParamSpec.MeasFrame.satCells_bandMix_iff dim cb (J + 1) L hL hrec _).mpr
    intro p hp
    have hv := hf p (List.mem_append_left _ hp)
    rcases hdata p hp with hlo | hhi
    · rw [shiftMap_below off _ f p.1 hlo]
      exact hv
    · rw [Frm_shiftMap off (3 * (J + 2)) _ (Frm_ncChain J) f p.1 hhi]
      exact hv

def band (r : Nat) : Band :=
  .strided .q (.lit r) (.add (.mul (.lit 3) (.var "n")) (.lit r)) (.lit 3)

def readWriter : Writer := .ketE (.var "a") (band 0)
def targetWriter : Writer := .ketE (.var "b") (band 1)
def carryWriter : Writer := .ketConst false (band 2)
def recordWriter : Writer := .ketConst false (.range .q (.var "cb")
  (.add (.var "cb") (.sub (.var "n") (.lit 1))))
def sumWriter : Writer := .ketE (.mod (.add (.var "a") (.var "b"))
  (.pow (.lit 2) (.var "n"))) (band 1)
def input : Writer := ((readWriter.tensor targetWriter).tensor carryWriter).tensor recordWriter
def output : Writer := (readWriter.tensor sumWriter).tensor carryWriter

theorem band_wires (F n r : Nat) (c : Ctx) (hn : c.lookupVar "n" = (n : ℂ)) :
    Band.wires ResourceProof.gDefs F c (band r) = strideWires r 3 n := by
  rw [band, wires_strided_q _ _ _ _ _ _ r (3 * n + r) 3
    (evalF_lit_any _ _ _ _)
    (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _
      (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn)) (evalF_lit_any _ _ _ _))
    (evalF_lit_any _ _ _ _) (by decide)]
  simp only [Nat.add_sub_cancel_right]
  congr 1
  omega

theorem rail_cells (F n r x : Nat) (c : Ctx) (e : SExpr)
    (hn : c.lookupVar "n" = (n : ℂ))
    (he : SExpr.evalF ResourceProof.gDefs F c e = (x : ℂ)) :
    writerCells ResourceProof.gDefs F c (.ketE e (band r)) = rail n r x := by
  rw [cellsEq_ketE_stride _ _ _ _ _ _ _ _ _ (band_wires F n r c hn) (valN_toN he)]
  simp only [rail, Nat.add_comm]

theorem carry_cells (F n : Nat) (c : Ctx) (hn : c.lookupVar "n" = (n : ℂ)) :
    writerCells ResourceProof.gDefs F c carryWriter = rail n 2 0 := by
  rw [carryWriter, cellsEq_ketConst_stride _ _ _ _ _ _ _ _ (band_wires F n 2 c hn)]
  simp only [rail, Nat.zero_testBit, Nat.add_comm]

theorem input_cells (F n cb a b : Nat) (c : Ctx) (hn : c.lookupVar "n" = (n : ℂ))
    (hcb : c.lookupVar "cb" = (cb : ℂ)) (ha : c.lookupVar "a" = (a : ℂ))
    (hb : c.lookupVar "b" = (b : ℂ)) (hn1 : 1 ≤ n) :
    writerCells ResourceProof.gDefs F c input = inputCells n cb a b := by
  have hw : Band.wires ResourceProof.gDefs F c
      (.range .q (.var "cb") (.add (.var "cb") (.sub (.var "n") (.lit 1)))) =
      strideWires cb 1 (n - 1) := by
    simpa only [Nat.add_sub_cancel_left] using! wires_range_q _ _ _ _ _ cb (cb + (n - 1))
      (valN_var _ _ _ _ _ hcb)
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hcb)
        (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hn) (evalF_lit_any _ _ _ _) hn1))
  rw [input, writerCells_tensor, writerCells_tensor, writerCells_tensor, readWriter,
    targetWriter, rail_cells F n 0 a c _ hn (valN_var _ _ _ _ _ ha),
    rail_cells F n 1 b c _ hn (valN_var _ _ _ _ _ hb), carry_cells F n c hn,
    recordWriter, cellsEq_ketConst_stride _ _ _ _ _ _ _ _ hw]
  simp only [inputCells, dataCells, zeroBandCells, Nat.one_mul]

theorem output_cells (F n a b : Nat) (c : Ctx) (hn : c.lookupVar "n" = (n : ℂ))
    (ha : c.lookupVar "a" = (a : ℂ)) (hb : c.lookupVar "b" = (b : ℂ)) :
    writerCells ResourceProof.gDefs F c output = dataCells n a ((a + b) % 2 ^ n) := by
  rw [output, writerCells_tensor, writerCells_tensor, readWriter, sumWriter,
    rail_cells F n 0 a c _ hn (valN_var _ _ _ _ _ ha),
    rail_cells F n 1 ((a + b) % 2 ^ n) c _ hn
      (valN_mod _ _ _ _ _ _ _
        (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ ha) (valN_var _ _ _ _ _ hb))
        (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn))
        (Nat.two_pow_pos n)), carry_cells F n c hn]
  rfl

#verify_clean arithmetic_cells
#verify_clean basis_support
#verify_clean cells_contract
#verify_clean cells_contract_at
#verify_clean frame_contract_at

end FormalRV.Audit.Gidney2025.HoareAddNoCarry
