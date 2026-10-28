import FormalRV.Audit.Gidney2025.Semantic.Lookup.HoareLookupContract
import FormalRV.QParamSpec.Hoare.Basis.BasisSupport
import FormalRV.QParamSpec.Hoare.PairSupport
import FormalRV.QParamSpec.Hoare.Frame.ResetFrameCells
import FormalRV.QParamSpec.Hoare.Measure.MeasuringRow

/-!
# Lookup source row at fixed operand values

This module reads the coherent lookup source row at fixed operand values. The row names every wire on
entry (spectator scope), so a per-basis consumer reads its cells `cells` off the row one basis input at a
time: each basis input is the family member at the Dirac amplitude `dirac` whose spectator word is the
input's own bits (`bitWord`, `labelIn_of_state`), and the measured record band is what the row's
`ensures` forgets. `source_cells` consumes the source contract at the input's own Dirac amplitude,
retaining the operand registers; no circuit action is reproved.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

namespace FormalRV.Audit.Gidney2025.HoareLookupCells

open scoped BigOperators Classical ComplexOrder
open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisForget (restWires_lt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open ResourceProof (gDefs)
open HoareLookupWriters HoareLookupContract LookupPP

noncomputable def cells (v : String → Nat) (fresh : Bool) (addr y : Nat) : List (Nat × Bool) :=
  (owned v fresh).map (fun q ↦ (q, state v addr y q))

theorem owned_fit (v : String → Nat) (h : Layout v) (fresh : Bool) :
    ∀ q ∈ owned v fresh, q < v "dim" := fun q hq ↦ owned_lt v h fresh q hq

theorem cells_fit (v : String → Nat) (h : Layout v) (fresh : Bool) (addr y : Nat) :
    ∀ p ∈ cells v fresh addr y, p.1 < v "dim" := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact owned_fit v h fresh q hq

/-! ### a family member read on the owned wires and on the spectators -/

theorem label_owned (v : String → Nat) (h : Layout v) (z addr y q : Nat)
    (hq : q ∈ owned v false) : label v z addr y q = state v addr y q := by
  rw [mem_owned] at hq
  rcases hq with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨hf, _⟩
  · rw [label_address v h z addr y j hj, state_address v h addr y j hj]
  · rw [label_position v h z addr y j hj, state_position v h addr y j hj]
  · rw [label_pp v z addr y j hj, state_above v h addr y _ (by omega)]
  · exact absurd hf Bool.false_ne_true

theorem labelIn_owned (v : String → Nat) (h : Layout v) (z addr y q : Nat)
    (hq : q ∈ owned v true) : labelIn v z addr y q = state v addr y q := by
  rw [mem_owned] at hq
  have hpow := Nat.two_pow_pos (v "a")
  have hpc := h.product_records
  rcases hq with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨_, j, hj, rfl⟩
  · rw [labelIn_address v h z addr y j hj, state_address v h addr y j hj]
  · rw [labelIn_position v h z addr y j hj, state_position v h addr y j hj]
  · rw [labelIn_pp v h z addr y j hj, state_above v h addr y _ (by omega)]
  · rw [labelIn_rec v z addr y j hj, state_above v h addr y _ (by omega)]

theorem labelIn_spect (v : String → Nat) (h : Layout v) (z addr y q : Nat)
    (hq : q < v "dim") (hn : q ∉ owned v true) : labelIn v z addr y q = z.testBit q := by
  rw [mem_owned] at hn
  push_neg at hn
  have hpow := Nat.two_pow_pos (v "a")
  have hre : recEnd v = v "cb" + records v := rfl
  have hpc := h.product_records
  have hrec : ¬ (v "cb" ≤ q ∧ q < recEnd v) := by
    rintro ⟨hlo, hhi⟩
    exact hn.2.2.2 rfl (q - v "cb") (by omega) (by omega)
  have hpp : ¬ (v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ v "a") := by
    rintro ⟨hlo, hhi⟩
    exact hn.2.2.1 (q - v "ppBase") (by omega) (by omega)
  have hp : ∀ j < v "W", q ≠ v "posBase" + v "posStride" * j :=
    fun j hj he ↦ hn.2.1 j hj he.symm
  have ha : ∀ j < v "a", q ≠ v "addrBase" + j := fun j hj he ↦ hn.1 j hj he.symm
  rw [labelIn_off _ _ _ _ _ hrec, label_off v z addr y q hpp hp ha]
  exact spect_at v z q hq (by omega)

/-- a basis input carrying the source's fresh state on the owned wires IS the entry member at
its own spectator word -/
theorem labelIn_of_state (v : String → Nat) (h : Layout v) (f : Nat → Bool) (addr y : Nat)
    (hf : ∀ q, q < v "dim" → q ∈ owned v true → f q = state v addr y q) :
    f_to_vec (v "dim") (labelIn v (bitWord f (v "dim")) addr y) = f_to_vec (v "dim") f := by
  apply f_to_vec_congr
  intro q hq
  by_cases hown : q ∈ owned v true
  · rw [labelIn_owned v h _ addr y q hown, hf q hq hown]
  · rw [labelIn_spect v h _ addr y q hq hown]
    exact testBit_bitWord f (v "dim") q hq

theorem label_cells (v : String → Nat) (h : Layout v) (z addr y : Nat) :
    ∀ p ∈ cells v false addr y, label v z addr y p.1 = p.2 := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact label_owned v h z addr y q hq

/-! ### the Dirac amplitude at one member -/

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

/-- Consume the source contract at the input's own Dirac amplitude, retaining the operand
registers; the measured record band is what the row forgets. -/
theorem source_cells (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (h : Layout v) (tanf : Nat → Nat) (ht : ∀ k, c.lookupArr "Tanf" k = (tanf k : ℂ))
    (addr y : Nat) (ha : addr < 2 ^ v "a") (hy : y < 2 ^ v "W")
    (C : BaseCom (v "dim"))
    (rows : ∀ α : Nat → ℂ, BlockAt gLookupPPReq gDefs (fuel F v)
      { c with amps := ("α", α) :: c.amps } (v "dim") C) :
    Triple (satCells (v "dim") (cells v true addr y)) C
      (satCells (v "dim") (cells v false addr (xorNN (v "W") y
        (AnfFold.anfFoldN tanf (v "a") (v "W") (v "tOff") addr (2 ^ v "a"))))) := by
  apply triple_of_basis_support C _ _ (cells_fit v h true addr y)
  intro f hf
  set z := bitWord f (v "dim") with hz
  set p0 : Index := (z, addr, y) with hp0def
  have hp0 : p0 ∈ indices v := (mem_indices v p0).mpr ⟨bitWord_lt _ _, ha, hy⟩
  let ca : Ctx := { c with amps := ("α", dirac v p0) :: c.amps }
  have hv' : Values ca v := hv
  have hB : BlockAt gLookupPPReq gDefs (fuel F v) ca (v "dim") C := rows (dirac v p0)
  have hamp : ∀ k, amplitude ca v k = dirac v p0 (encode v k) := by
    intro k; simp [amplitude, ca, Ctx.lookupAmp]
  have hin : Ket.toVec gDefs (fuel F v) ca (v "dim") (lpFamily lpInput) =
      f_to_vec (v "dim") f := by
    rw [family_vector _ ca v hv' lpInput rfl]
    simp_rw [hamp, (members_value F ca v hv' h tanf ht _).1]
    rw [dirac_sum v p0 hp0]
    apply labelIn_of_state v h f addr y
    intro q hq hown
    exact hf (q, state v addr y q) (List.mem_map.mpr ⟨q, hown, rfl⟩)
  have hout : Ket.toVec gDefs (fuel F v) ca (v "dim") (lpFamily lpPost) =
      f_to_vec (v "dim") (label v z addr (xorNN (v "W") y
        (AnfFold.anfFoldN tanf (v "a") (v "W") (v "tOff") addr (2 ^ v "a")))) := by
    rw [family_vector _ ca v hv' lpPost rfl]
    simp_rw [hamp, (members_value F ca v hv' h tanf ht _).2]
    exact dirac_sum v p0 hp0 _
  have hA : AssertionHolds gDefs (fuel F v) ca (v "dim") gLookupPPReq.assumes
      (outerOf (v "dim") f f) := by
    change satisfiesKetStab gDefs _ ca _ (lpFamily lpInput) (outerOf (v "dim") f f)
    unfold satisfiesKetStab
    rw [input_names_all _ ca v hv' h, hin]
    rfl
  have hE := hB _ hA
  change satisfiesKetStab gDefs _ ca _ (lpFamily lpPost) _ at hE
  unfold satisfiesKetStab at hE
  rw [hout] at hE
  have hdis : ∀ p ∈ cells v false addr (xorNN (v "W") y
      (AnfFold.anfFoldN tanf (v "a") (v "W") (v "tOff") addr (2 ^ v "a"))),
      ∀ w ∈ restWires (v "dim") (Ket.wires gDefs (fuel F v) ca (lpFamily lpPost)), p.1 ≠ w := by
    intro p hp w hw
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have h1 := owned_below v h q hq
    have h2 := (post_rest_mem _ ca v hv' h w).mp hw
    show q ≠ w
    omega
  have hpsd : (c_eval C (outerOf (v "dim") f f)).PosSemidef :=
    c_eval_psd_preserving C _ (Matrix.posSemidef_self_mul_conjTranspose _)
  refine satCells_of_forgetRest _ _ (cells_fit v h false addr _) (restWires_lt _ _) hdis _
    hpsd ?_
  rw [hE]
  refine satCells_forgetRest _ _ hdis _ ?_
  exact satCells_outerOf _ (cells_fit v h false addr _) _ _ (label_cells v h z addr _)
    (label_cells v h z addr _)

#verify_clean labelIn_of_state
#verify_clean source_cells

end FormalRV.Audit.Gidney2025.HoareLookupCells
