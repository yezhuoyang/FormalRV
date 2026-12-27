import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeContract
import FormalRV.QParamSpec.Hoare.Basis.BasisSupport
import FormalRV.QParamSpec.Hoare.PairSupport
import FormalRV.QParamSpec.Hoare.Measure.MeasuringRow

/-!
# Cascade row: fixed-register cells, one basis input at a time

This module reads fixed-register consequences off the coherent `cxCascade` source row. The row names every
wire (spectator scope), so a per-basis consumer reads its cells one basis input at a time: each basis state
is the family member at a Dirac amplitude (`dirac`, `dirac_sum`) whose spectator word is the input's own
bits (`label_of_cells`, `cells_of_label`). `source_cells` consumes the source contract at that amplitude,
retaining both operand registers. No circuit action is reproved.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

namespace FormalRV.Audit.Gidney2025.HoareCascadeCells

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open SemanticProof HoareCascadeContract

/-- the Dirac context of the old two-band shape, kept for the shared swap rail
(`Audit/HoareSwapCells`), whose rows still have that shape. -/
def basisCtx (c : Ctx) (v : String → Nat) (x y : Nat) : Ctx :=
  { c with amps := ("α", fun z ↦ if z = x + 2 ^ v "n" * y then 1 else 0) :: c.amps }

noncomputable def state (v : String → Nat) (x y : Nat) : Nat → Bool :=
  writeBits (strideWires (v "tBase") (v "tStride") (v "n")) y
    (writeBits (strideWires (v "cBase") (v "cStride") (v "n")) x (fun _ ↦ false))

def cells (v : String → Nat) (x y : Nat) : List (Nat × Bool) :=
  (List.range (v "n")).map (fun i ↦ (v "cBase" + v "cStride" * i, x.testBit i)) ++
    (List.range (v "n")).map (fun i ↦ (v "tBase" + v "tStride" * i, y.testBit i))

theorem state_control (v : String → Nat) (h : Geometry v) (x y i : Nat)
    (hi : i < v "n") : state v x y (v "cBase" + v "cStride" * i) = x.testBit i := by
  rw [state, writeBits_stride_off _ _ _ _ _ _ (fun k hk he ↦ h.separated i k hi hk he)]
  exact writeBits_stride_at _ _ _ h.control_stride _ _ _ hi

theorem state_target (v : String → Nat) (h : Geometry v) (x y i : Nat)
    (hi : i < v "n") : state v x y (v "tBase" + v "tStride" * i) = y.testBit i :=
  writeBits_stride_at _ _ _ h.target_stride _ _ _ hi

theorem cells_fit (v : String → Nat) (h : Geometry v) (x y : Nat) :
    ∀ p ∈ cells v x y, p.1 < v "dim" := by
  intro p hp
  simp only [cells, List.mem_append, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact h.control_fit i hi
  · exact h.target_fit i hi

/-! ### reading a family member on the three regions -/

theorem label_control (v : String → Nat) (h : Geometry v) (t : Nat → Nat) (p : Index)
    (i : Nat) (hi : i < v "n") :
    label v t p (v "cBase" + v "cStride" * i) = (p.2 % 2 ^ v "n").testBit i := by
  rw [label, writeBits_stride_off _ _ _ _ _ _ (fun k hk he ↦ h.separated i k hi hk he)]
  exact writeBits_stride_at _ _ _ h.control_stride _ _ _ hi

theorem label_target (v : String → Nat) (h : Geometry v) (t : Nat → Nat) (p : Index)
    (i : Nat) (hi : i < v "n") :
    label v t p (v "tBase" + v "tStride" * i) = (t p.2).testBit i :=
  writeBits_stride_at _ _ _ h.target_stride _ _ _ hi

theorem label_spect (v : String → Nat) (t : Nat → Nat) (p : Index) (q : Nat)
    (hq : q < v "dim")
    (hc : ∀ i < v "n", q ≠ v "cBase" + v "cStride" * i)
    (ht : ∀ i < v "n", q ≠ v "tBase" + v "tStride" * i) :
    label v t p q = p.1.testBit q := by
  rw [label, writeBits_stride_off _ _ _ _ _ _ ht, writeBits_stride_off _ _ _ _ _ _ hc,
    writeBits_range, ite_eq_left hq]

theorem packed_lt (n x y : Nat) (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    x + 2 ^ n * y < 2 ^ (2 * n) := by
  rw [show 2 * n = n + n by omega, pow_add]
  nlinarith [Nat.two_pow_pos n]

theorem shr_lt (n x : Nat) (hx : x < 2 ^ (2 * n)) : x >>> n < 2 ^ n := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  simpa only [show 2 * n = n + n by omega, pow_add] using! hx

theorem packed_values (n x y : Nat) (hx : x < 2 ^ n) :
    (x + 2 ^ n * y) % 2 ^ n = x ∧ (x + 2 ^ n * y) >>> n = y := by
  constructor
  · simp [Nat.add_mod, Nat.mod_eq_of_lt hx]
  · simp [Nat.shiftRight_eq_div_pow, Nat.add_div, Nat.div_eq_of_lt hx,
      Nat.mod_lt _ (Nat.two_pow_pos n)]

/-- a basis input carrying `x`/`y` on the bands is the family member at its own spectator
word. -/
theorem label_of_cells (v : String → Nat) (h : Geometry v) (f : Nat → Bool) (x y : Nat)
    (hx : x < 2 ^ v "n") (hf : ∀ p ∈ cells v x y, f p.1 = p.2) :
    f_to_vec (v "dim")
        (label v (fun w ↦ w >>> v "n") (bitWord f (v "dim"), x + 2 ^ v "n" * y))
      = f_to_vec (v "dim") f := by
  apply f_to_vec_congr
  intro q hq
  by_cases hc : ∃ i < v "n", q = v "cBase" + v "cStride" * i
  · obtain ⟨i, hi, rfl⟩ := hc
    rw [label_control v h _ _ i hi, (packed_values _ _ _ hx).1]
    exact (hf _ (List.mem_append_left _
      (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))).symm
  · by_cases ht : ∃ i < v "n", q = v "tBase" + v "tStride" * i
    · obtain ⟨i, hi, rfl⟩ := ht
      rw [label_target v h _ _ i hi, (packed_values _ _ _ hx).2]
      exact (hf _ (List.mem_append_right _
        (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))).symm
    · rw [label_spect v _ _ q hq (fun i hi he ↦ hc ⟨i, hi, he⟩)
        (fun i hi he ↦ ht ⟨i, hi, he⟩)]
      exact testBit_bitWord f (v "dim") q hq

/-- the family member at the output target carries the output cells. -/
theorem cells_of_label (v : String → Nat) (h : Geometry v) (z x y : Nat) (hx : x < 2 ^ v "n") :
    ∀ p ∈ cells v x (xorNN (v "n") y x),
      label v (fun w ↦ xorNN (v "n") (w >>> v "n") (w % 2 ^ v "n")) (z, x + 2 ^ v "n" * y) p.1
        = p.2 := by
  intro p hp
  simp only [cells, List.mem_append, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · rw [label_control v h _ _ i hi, (packed_values _ _ _ hx).1]
  · rw [label_target v h _ _ i hi, (packed_values _ _ _ hx).1, (packed_values _ _ _ hx).2]

/-- the Dirac amplitude at one member of the spectator family. -/
def dirac (v : String → Nat) (p : Index) : Nat → ℂ := fun k ↦ if k = encode v p then 1 else 0

theorem dirac_sum (v : String → Nat) (p0 : Index) (hp0 : p0 ∈ indices v)
    (G : Index → Matrix (Fin (2 ^ v "dim")) (Fin 1) ℂ) :
    (∑ p ∈ indices v, dirac v p0 (encode v p) • G p) = G p0 := by
  rw [Finset.sum_eq_single p0]
  · simp [dirac]
  · intro p hp hne
    have : encode v p ≠ encode v p0 := fun he ↦ hne (encode_injective v p p0 hp hp0 he)
    simp [dirac, this]
  · intro h; exact absurd hp0 h

/-- Consume the source contract at the input's own Dirac amplitude, retaining both operand
registers. -/
theorem source_cells (F : Nat) (c : Ctx) (v : String → Nat) (h : Geometry v)
    (x y : Nat) (hx : x < 2 ^ v "n") (hy : y < 2 ^ v "n")
    (C : BaseCom (v "dim"))
    (rows : ∀ α : Nat → ℂ, BlockAt gCxCascReq gDefs (F + (v "n" + 1))
      { context c v with amps := ("α", α) :: c.amps } (v "dim") C) :
    Triple (satCells (v "dim") (cells v x y)) C
      (satCells (v "dim") (cells v x (xorNN (v "n") y x))) := by
  apply triple_of_basis_support C _ _ (cells_fit v h x y)
  intro f hf
  set z := bitWord f (v "dim") with hz
  have hzlt : z < 2 ^ v "dim" := bitWord_lt f (v "dim")
  set p0 : Index := (z, x + 2 ^ v "n" * y) with hp0def
  have hp0 : p0 ∈ indices v := (mem_indices v p0).mpr ⟨hzlt, packed_lt _ _ _ hx hy⟩
  let ca : Ctx := { c with amps := ("α", dirac v p0) :: c.amps }
  have hB : BlockAt gCxCascReq gDefs (F + (v "n" + 1)) (context ca v) (v "dim") C :=
    rows (dirac v p0)
  have hamp : ∀ k, ca.lookupAmp "α" k = dirac v p0 k := by
    intro k; simp [ca, Ctx.lookupAmp]
  have hin : Ket.toVec gDefs (F + (v "n" + 1)) (context ca v) (v "dim") (family ccPreT) =
      f_to_vec (v "dim") f := by
    rw [family_vector F ca v h ccPreT (fun w ↦ w >>> v "n")
      (fun z x ↦ (operand_values F ca v z x).2.1)]
    simp only [hamp]
    rw [dirac_sum v p0 hp0]
    exact label_of_cells v h f x y hx hf
  have hout : Ket.toVec gDefs (F + (v "n" + 1)) (context ca v) (v "dim") (family ccPostT) =
      f_to_vec (v "dim")
        (label v (fun w ↦ xorNN (v "n") (w >>> v "n") (w % 2 ^ v "n")) p0) := by
    rw [family_vector F ca v h ccPostT (fun w ↦ xorNN (v "n") (w >>> v "n") (w % 2 ^ v "n"))
      (fun z x ↦ (operand_values F ca v z x).2.2.1)]
    simp only [hamp]
    exact dirac_sum v p0 hp0 _
  have hA : AssertionHolds gDefs (F + (v "n" + 1)) (context ca v) (v "dim")
      gCxCascReq.assumes (outerOf (v "dim") f f) := by
    change satisfiesKetStab gDefs _ (context ca v) _ (family ccPreT) (outerOf (v "dim") f f)
    unfold satisfiesKetStab
    rw [names_all _ ca v h, hin]
    rfl
  have hE := hB _ hA
  change satisfiesKetStab gDefs _ (context ca v) _ (family ccPostT) _ at hE
  unfold satisfiesKetStab at hE
  rw [names_all _ ca v h, hout] at hE
  change c_eval C (outerOf (v "dim") f f) = outerOf (v "dim") _ _ at hE
  rw [hE]
  exact satCells_outerOf _ (cells_fit v h x _) _ _ (cells_of_label v h z x y hx)
    (cells_of_label v h z x y hx)

#verify_clean label_of_cells
#verify_clean source_cells

end FormalRV.Audit.Gidney2025.HoareCascadeCells
