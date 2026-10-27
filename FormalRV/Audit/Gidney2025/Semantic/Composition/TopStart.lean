import FormalRV.Audit.Gidney2025.Semantic.Composition.TopReq
import FormalRV.Audit.Gidney2025.Semantic.Composition.TopPrep

/-!
# First two statements of the top from the clean register

This module proves `start_inv`, the top's first two statements from the clean register: the exponent
band of Hadamards (the top's own body, evaluated; `hloop`) and the call `gApproxModexp(top)`, consumed
through its framed row at the uniform table `α1`. After them the state, with the approximate modexp's
records `RAw` forgotten, is the uniform family `S2` over the exponent `y` and the mask `s` of the labels
`L2 y (s + residue(y))`, with amplitude `c0` and accumulator word `eA`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.TopFramed

open HoareDlogTables (Tables)
open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.QParam.Ex1W (bandMatW bandOverW bandOverW_at bandOverW_off hBandComW
  c_eval_hBandComW bandMatW_on_band_zero)
open HoareLoop3Coherent (BrInv)
open ResourceProof (gDefs)
open OnePrimeFramed (pW)
open HoareTailRow (tailWidth)
open ApproxFramed (arow famIn famOut A0 ainAmp aoutAmp labA aFuel)
open PrimesFramed (PT mem_PT pre)

/-- a label after the approximate modexp: the exponent `y`, the accumulator word `e` -/
def L2 (u : String → Nat) (y e : Nat) (q : Nat) : Bool :=
  if u "expBase" ≤ q ∧ q < u "expBase" + u "m" then y.testBit (q - u "expBase")
  else if u "accBase" ≤ q ∧ q < u "accBase" + 3 * (u "f" + 2) ∧ (q - u "accBase") % 3 = 1 ∧
      (q - u "accBase") / 3 < u "f" + 1 then e.testBit ((q - u "accBase") / 3)
  else false

theorem labA_L2 (u : String → Nat) (hed : u "expBase" + u "m" ≤ u "dlogBase")
    (hda : u "dlogBase" + 3 * (u "D" + 2) ≤ u "accBase") (y e q : Nat) :
    labA (uA u) 0 y 0 e q = L2 u y e q := by
  unfold labA L2
  simp only [uA_ne u "expBase" (by decide), uA_ne u "m" (by decide),
    uA_ne u "dlogBase" (by decide), uA_ne u "D" (by decide), uA_ne u "accBase" (by decide),
    uA_ne u "f" (by decide), Nat.zero_testBit]
  split_ifs <;> first | rfl | omega | simp_all

theorem labA_L2' (u : String → Nat) (hed : u "expBase" + u "m" ≤ u "dlogBase")
    (hda : u "dlogBase" + 3 * (u "D" + 2) ≤ u "accBase") (y e : Nat) :
    labA (uA u) 0 y 0 e = L2 u y e := funext (labA_L2 u hed hda y e)

/-- the uniform table over the exponent -/
noncomputable def α1 (u : String → Nat) : Nat → ℂ := fun n ↦
  if n % 2 ^ u "dim" = 0 then ((Real.sqrt 2 / 2 : ℂ)) ^ u "m" else 0

/-- the state after the exponent band of Hadamards -/
noncomputable def ψ1 (u : String → Nat) : Matrix (Fin (2 ^ u "dim")) (Fin 1) ℂ :=
  ((Real.sqrt 2 / 2 : ℂ)) ^ u "m" •
    ∑ y ∈ Finset.range (2 ^ u "m"), f_to_vec (u "dim") (L2 u y 0)

/-- the exponent band of Hadamards on the clean register -/
theorem hloop (u : String → Nat) (hE : u "expBase" + u "m" ≤ u "dim") :
    c_eval (hBandComW (u "dim") (fun i ↦ u "expBase" + i) (u "m"))
      (outerOf (u "dim") (fun _ ↦ false) (fun _ ↦ false)) = ψ1 u * (ψ1 u)ᴴ := by
  rw [c_eval_hBandComW]
  have hv : bandMatW (u "dim") (fun i ↦ u "expBase" + i) (u "m") *
      f_to_vec (u "dim") (fun _ ↦ false) = ψ1 u := by
    rw [bandMatW_on_band_zero _ _ _ (u "m") (fun i hi ↦ by omega)
      (fun a b _ _ h ↦ Nat.add_left_cancel h) (fun _ _ ↦ rfl)]
    unfold ψ1
    congr 1
    refine Finset.sum_congr rfl (fun y _ ↦ ?_)
    apply FormalRV.Audit.GidneyEkera2021.HoareIQFTFamily.f_to_vec_congr_below
    intro q _
    by_cases hq : u "expBase" ≤ q ∧ q < u "expBase" + u "m"
    · have e : bandOverW (fun _ ↦ false) (fun i ↦ u "expBase" + i) (u "m") y
          (u "expBase" + (q - u "expBase")) = y.testBit (q - u "expBase") :=
        bandOverW_at (fun _ ↦ false) (fun i ↦ u "expBase" + i) y (u "m")
          (q - u "expBase") (by omega) (fun a b _ _ h ↦ Nat.add_left_cancel h)
      rw [show u "expBase" + (q - u "expBase") = q by omega] at e
      rw [e, L2, if_pos hq]
    · rw [bandOverW_off _ _ _ (u "m") q (fun i hi he ↦ hq ⟨by omega, by omega⟩), L2, if_neg hq]
      split_ifs <;> simp
  rw [outerOf, show bandMatW (u "dim") (fun i ↦ u "expBase" + i) (u "m") *
      (f_to_vec (u "dim") (fun _ ↦ false) * (f_to_vec (u "dim") (fun _ ↦ false))ᴴ) *
      (bandMatW (u "dim") (fun i ↦ u "expBase" + i) (u "m"))ᴴ =
      (bandMatW (u "dim") (fun i ↦ u "expBase" + i) (u "m") * f_to_vec (u "dim") (fun _ ↦ false)) *
      (bandMatW (u "dim") (fun i ↦ u "expBase" + i) (u "m") *
        f_to_vec (u "dim") (fun _ ↦ false))ᴴ by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc], hv]

/-- the records the approximate modexp forgets -/
def RAw (u : String → Nat) : List Nat :=
  (List.range (u "dim")).filter (fun q ↦ decide ((u "top" ≤ q ∧
    q < u "top" + (u "P" * pW u + tailWidth u)) ∨ (u "recBase" ≤ q ∧ q < u "recTop")))

theorem mem_RAw (u : String → Nat) (q : Nat) :
    q ∈ RAw u ↔ q < u "dim" ∧ ((u "top" ≤ q ∧ q < u "top" + (u "P" * pW u + tailWidth u)) ∨
      (u "recBase" ≤ q ∧ q < u "recTop")) := by
  simp [RAw]

/-- the output family, the uniform exponent and mask -/
noncomputable def S2 (u : String → Nat) : Finset (Nat × Nat) :=
  Finset.range (2 ^ u "m") ×ˢ Finset.range (2 ^ u "maskBits")

/-- the uniform amplitude after the approximate modexp -/
noncomputable def c0 (u : String → Nat) : ℂ :=
  ((Real.sqrt 2 / 2 : ℂ)) ^ u "m" / (Real.sqrt ((2 : ℝ) ^ u "maskBits") : ℂ)

/-- the accumulator word of a member: the mask value plus the accumulated residue, modulo
`trunc` -/
noncomputable def eA (T : Tables) (u : String → Nat) (x : Nat × Nat) : Nat :=
  (x.2 + pre T (uA u) (u "P") x.1) % u "trunc"

section start
variable (F : Nat) (c : Ctx) (T : Tables) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
  (hTab : T.At c)
  (N : TopNum u) (C : BaseCom (u "dim"))
  (hra : SProp'.holds gDefs (aFuel F (uA u)) (cA c u) arow.requires)
  (hrow : SourceRow arow gDefs (aFuel F (uA u)) (cA c u) (u "dim") C)
include hu hTab N hra hrow

/-- after the Hadamards and the approximate modexp, with its records forgotten -/
theorem start_inv :
    BrInv [] (RAw u) (S2 u) (fun _ _ ↦ c0 u) (fun _ x ↦ L2 u x.1 (eA T u x))
      (c_eval C (ψ1 u * (ψ1 u)ᴴ)) := by
  have hw := cA_values c u hu
  let cα : Ctx := OnePrimeFramed.ampC (cA c u) (α1 u)
  have hwα : ∀ s, cα.lookupVar s = (uA u s : ℂ) := fun s ↦ by
    simpa [cα, OnePrimeFramed.ampC, Ctx.lookupVar] using hw s
  have hamp : ∀ n, cα.lookupAmp "α" n = α1 u n := OnePrimeFramed.ampC_lookup _ _
  have hokA : OnePrimeFramed.Subst.okP gDefs [] [] [] arow.requires = true := by decide
  have hrα : SProp'.holds gDefs (aFuel F (uA u)) cα arow.requires :=
    (OnePrimeFramed.holds_ampC _ _ _ _ hokA).mpr hra
  have hdim : uA u "dim" = u "dim" := uA_ne u "dim" (by decide)
  have hed := N.expDlog; have hda := N.dlogAcc
  -- the row at the uniform table
  have hb := hrow
  rw [sourceRow_none _ _ _ _ _ _ ApproxFramed.arow_given] at hb
  have hBA : BlockAt arow gDefs (aFuel F (uA u)) cα (u "dim") C := by
    have h' := hb
    unfold Block at h'
    rw [ApproxFramed.arow_binders] at h'
    exact h' (α1 u) hrα
  -- the input is the clean exponent superposition
  have hin : Ket.toVec gDefs (aFuel F (uA u)) cα (u "dim") famIn *
      (Ket.toVec gDefs (aFuel F (uA u)) cα (u "dim") famIn)ᴴ = ψ1 u * (ψ1 u)ᴴ := by
    have e := ApproxFramed.a_in_density F cα (uA u) hwα hrα
    rw [hdim] at e
    rw [e, superOf_eq_ket]
    have hv : ∑ x ∈ A0 (uA u), ainAmp cα (uA u) x • f_to_vec (u "dim") (labA (uA u) x.1 x.2 0 0) =
        ψ1 u := by
      unfold A0 ainAmp ψ1
      rw [hdim, uA_ne u "m" (by decide), Finset.sum_product,
        Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.two_pow_pos _))
          (fun z hz hne ↦ Finset.sum_eq_zero (fun y _ ↦ by
            rw [hamp, α1, if_neg (by rw [Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt (Finset.mem_range.mp hz)]; exact hne), zero_smul])),
        Finset.smul_sum]
      refine Finset.sum_congr rfl (fun y _ ↦ ?_)
      dsimp only
      rw [hamp, α1, if_pos (by simp), labA_L2' u hed hda]
    rw [hv]
  have hin_names := ApproxFramed.a_in_names F cα (uA u) hwα hrα
  rw [hdim] at hin_names
  have hpre : AssertionHolds gDefs (aFuel F (uA u)) cα (u "dim") arow.assumes
      (ψ1 u * (ψ1 u)ᴴ) := by
    unfold AssertionHolds
    rw [ApproxFramed.arow_assumes]
    change satisfiesKetStab gDefs (aFuel F (uA u)) cα (u "dim") famIn _
    rw [satisfiesKetStab_eq_full _ _ _ _ _ _ hin_names, hin]
  have hpost := hBA _ hpre
  unfold AssertionHolds at hpost
  rw [ApproxFramed.arow_ensures] at hpost
  change satisfiesKetStab gDefs (aFuel F (uA u)) cα (u "dim") famOut _ at hpost
  unfold satisfiesKetStab at hpost
  simp only at hpost
  -- the forgotten records
  have L := ApproxFramed.a_lay F cα (uA u) hwα hrα
  obtain ⟨p4, p10, p13, -⟩ := ApproxFramed.a_facts _ (ApproxFramed.aFuel_two F (uA u)) cα
    (uA u) hwα hrα
  have hrest : restWires (u "dim") (Ket.wires gDefs (aFuel F (uA u)) cα famOut) = RAw u := by
    unfold restWires RAw
    apply List.filter_congr
    intro q hq
    have hqd := List.mem_range.mp hq
    have hmem := fun x ↦ ApproxFramed.aout_mem _ (ApproxFramed.aFuel_two F (uA u)) cα (uA u)
      hwα L p4 p10 p13 x q
    simp only [uA_cb, pW_uA, tailWidth_uA, uA_ne u "recBase" (by decide),
      uA_ne u "recTop" (by decide), hdim] at hmem
    rw [decide_eq_decide]
    constructor
    · intro hn
      by_contra hc
      exact hn (ApproxFramed.famOut_wires_of _ cα (uA u) hwα q ((hmem (0, 0, 0)).mpr
        ⟨hqd, fun h ↦ hc (Or.inl h), fun h ↦ hc (Or.inr h)⟩))
    · intro hc hw'
      obtain ⟨x, hx⟩ := ApproxFramed.famOut_wires_sub _ cα q hw'
      have := ((hmem x).mp hx).2
      rcases hc with h | h
      · exact this.1 h
      · exact this.2 h
  rw [hrest] at hpost
  have hout : Ket.toVec gDefs (aFuel F (uA u)) cα (u "dim") famOut *
      (Ket.toVec gDefs (aFuel F (uA u)) cα (u "dim") famOut)ᴴ =
      superOf (u "dim") (S2 u) (fun _ ↦ c0 u) (fun x ↦ L2 u x.1 (eA T u x)) := by
    have e := ApproxFramed.a_out_density F cα T (uA u) hwα hTab hrα
    rw [hdim] at e
    rw [e, superOf_eq_ket, superOf_eq_ket]
    have hv : ∑ t ∈ PT (uA u), aoutAmp cα (uA u) t • f_to_vec (u "dim")
        (labA (uA u) t.1 t.2.1 0 ((t.2.2 + pre T (uA u) (uA u "P") t.2.1) % uA u "trunc")) =
        ∑ x ∈ S2 u, c0 u • f_to_vec (u "dim") (L2 u x.1 (eA T u x)) := by
      unfold PT S2 aoutAmp
      rw [hdim, uA_ne u "m" (by decide), uA_ne u "maskBits" (by decide), Finset.sum_product,
        Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.two_pow_pos _))
          (fun z hz hne ↦ Finset.sum_eq_zero (fun y _ ↦ by
            rw [hamp, α1, if_neg (by rw [Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt (Finset.mem_range.mp hz)]; exact hne), zero_div, zero_smul]))]
      refine Finset.sum_congr rfl (fun y _ ↦ ?_)
      dsimp only
      rw [hamp, α1, if_pos (by simp), labA_L2' u hed hda, uA_ne u "P" (by decide),
        uA_ne u "trunc" (by decide)]
      rfl
    rw [hv]
  rw [hout] at hpost
  exact HoareLoop1Coherent.brInv_start (RAw u) (S2 u) (fun _ ↦ c0 u)
    (fun x ↦ L2 u x.1 (eA T u x)) _
    (c_eval_psd_preserving C _ (Matrix.posSemidef_self_mul_conjTranspose _)) hpost

end start

#verify_clean start_inv

end FormalRV.Audit.Gidney2025.TopFramed
