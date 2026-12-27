import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneApproxRow
import FormalRV.Audit.Gidney2025.Semantic.Composition.Top.TopStart

/-!
# The lane top's first two statements

Gidney2025's `start_inv` with the lane approximate modexp: the Hadamards and the call
`gApproxModexpL(top)` consumed through its parsed row at the uniform table. Every lane register is
clean on the clean register, so the state after them is Gidney2025's (`start_invL`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

namespace FormalRV.Audit.Gidney2025Fixed.Lanes

open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.TopFramed
open HoareDlogTables (Tables)
open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open HoareLoop3Coherent (BrInv)
open ResourceProof (gDefs)
open OnePrimeFramed (pW)
open HoareTailRow (tailWidth)
open ApproxFramed (A0 aoutAmp labA aFuel)
open PrimesFramed (PT mem_PT pre)

theorem zc_zero (u : String → Nat) : zc u 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [Nat.zero_testBit]
  by_cases hq : q < u "dim"
  · rw [zc_testBit u 0 q hq, Nat.zero_testBit, Bool.false_and]
  · exact zc_testBit_high u 0 q (by omega)

section startL
variable (F : Nat) (c : Ctx) (T : Tables) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
  (hTab : T.At c)
  (N : TopNum u) (C : BaseCom (u "dim"))
  (hra : SProp'.holds gDefs (aFuel F (uA u)) (cA c u) arowL.requires)
  (hrow : SourceRow arowL gDefs (aFuel F (uA u)) (cA c u) (u "dim") C)
include hu hTab N hra hrow

/-- after the Hadamards and the approximate modexp, with its records forgotten -/
theorem start_invL :
    BrInv [] (RAw u) (Gidney2025.PrimesFramed.SxQ u) (fun _ _ ↦ c0 u) (fun _ x ↦ L2 u x.1 (eA T u x))
      (c_eval C (ψ1 u * (ψ1 u)ᴴ)) := by
  have hw := cA_values c u hu
  let cα : Ctx := OnePrimeFramed.ampC (cA c u) (α1 u)
  have hwα : ∀ s, cα.lookupVar s = (uA u s : ℂ) := fun s ↦ by
    simpa [cα, OnePrimeFramed.ampC, Ctx.lookupVar] using! hw s
  have hamp : ∀ n, cα.lookupAmp "α" n = α1 u n := OnePrimeFramed.ampC_lookup _ _
  have hokA : OnePrimeFramed.Subst.okP gDefs [] [] [] arowL.requires = true := by decide
  have hrα : SProp'.holds gDefs (aFuel F (uA u)) cα arowL.requires :=
    (OnePrimeFramed.holds_ampC _ _ _ _ hokA).mpr hra
  have hdim : uA u "dim" = u "dim" := uA_ne u "dim" (by decide)
  have hed := N.expDlog; have hda := N.dlogAcc
  have hz0 : ∀ y d e, labAL (uA u) 0 y d e = labA (uA u) 0 y d e := fun y d e ↦ by
    have L0 := a_layL F cα (uA u) hwα hrα
    have G := L0.G
    have := G.exp_dlog; have := G.dlog_acc; have := G.acc_res; have := G.res_help
    have := G.help_top; have := G.top_cb; have := G.recs; have := G.top_dim
    rw [labAL_eq (uA u) (by omega) G.exp_dlog G.dlog_acc G.acc_res (by omega) (by omega)
      (by omega) 0 y d e (Nat.two_pow_pos _), zc_zero]
  -- the row at the uniform table
  have hb := hrow
  rw [sourceRow_none _ _ _ _ _ _ arowL_given] at hb
  have hBA : BlockAt arowL gDefs (aFuel F (uA u)) cα (u "dim") C := by
    have h' := hb
    unfold Block at h'
    rw [arowL_binders] at h'
    exact h' (α1 u) hrα
  -- the input is the clean exponent superposition
  have hin : Ket.toVec gDefs (aFuel F (uA u)) cα (u "dim") famInL *
      (Ket.toVec gDefs (aFuel F (uA u)) cα (u "dim") famInL)ᴴ = ψ1 u * (ψ1 u)ᴴ := by
    have e := a_in_densityL F cα (uA u) hwα hrα
    rw [hdim] at e
    rw [e, superOf_eq_ket]
    have hv : ∑ x ∈ A0 (uA u), TailFramed.tamp cα (uA u) x • f_to_vec (u "dim") (labAL (uA u) x.1 x.2 0 0) =
        ψ1 u := by
      unfold A0 TailFramed.tamp ψ1
      rw [hdim, uA_ne u "m" (by decide), Finset.sum_product,
        Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.two_pow_pos _))
          (fun z hz hne ↦ Finset.sum_eq_zero (fun y _ ↦ by
            rw [hamp, α1, ite_eq_right (by rw [Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt (Finset.mem_range.mp hz)]; exact hne), zero_smul])),
        Finset.smul_sum]
      refine Finset.sum_congr rfl (fun y _ ↦ ?_)
      dsimp only
      rw [hamp, α1, ite_eq_left (by simp), hz0, labA_L2' u hed hda]
    rw [hv]
  have hin_names := a_in_namesL F cα (uA u) hwα hrα
  rw [hdim] at hin_names
  have hpre : AssertionHolds gDefs (aFuel F (uA u)) cα (u "dim") arowL.assumes
      (ψ1 u * (ψ1 u)ᴴ) := by
    unfold AssertionHolds
    rw [arowL_assumes]
    change satisfiesKetStab gDefs (aFuel F (uA u)) cα (u "dim") famInL _
    rw [satisfiesKetStab_eq_full _ _ _ _ _ _ hin_names, hin]
  have hpost := hBA _ hpre
  unfold AssertionHolds at hpost
  rw [arowL_ensures] at hpost
  change satisfiesKetStab gDefs (aFuel F (uA u)) cα (u "dim") famOutL _ at hpost
  unfold satisfiesKetStab at hpost
  simp only at hpost
  -- the forgotten records
  have L := a_layL F cα (uA u) hwα hrα
  obtain ⟨p4, p10, p13, -⟩ := a_factsL _ (ApproxFramed.aFuel_two F (uA u)) cα
    (uA u) hwα hrα
  have hrest : restWires (u "dim") (Ket.wires gDefs (aFuel F (uA u)) cα famOutL) = RAw u := by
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
      exact hn (famOutL_wires_of _ cα (uA u) hwα q ((hmem (0, 0, 0)).mpr
        ⟨hqd, fun h ↦ hc (Or.inl h), fun h ↦ hc (Or.inr h)⟩))
    · intro hc hw'
      obtain ⟨x, hx⟩ := famOutL_wires_sub _ cα q hw'
      have := ((hmem x).mp hx).2
      rcases hc with h | h
      · exact this.1 h
      · exact this.2 h
  rw [hrest] at hpost
  have hout : Ket.toVec gDefs (aFuel F (uA u)) cα (u "dim") famOutL *
      (Ket.toVec gDefs (aFuel F (uA u)) cα (u "dim") famOutL)ᴴ =
      superOf (u "dim") (Gidney2025.PrimesFramed.SxQ u) (fun _ ↦ c0 u) (fun x ↦ L2 u x.1 (eA T u x)) := by
    have e := a_out_densityL F cα T (uA u) hwα hTab hrα
    rw [hdim] at e
    rw [e, superOf_eq_ket, superOf_eq_ket]
    have hv : ∑ t ∈ PT (uA u), aoutAmp cα (uA u) t • f_to_vec (u "dim")
        (labAL (uA u) t.1 t.2.1 0 ((t.2.2 + pre T (uA u) (uA u "P") t.2.1) % uA u "trunc")) =
        ∑ x ∈ Gidney2025.PrimesFramed.SxQ u, c0 u • f_to_vec (u "dim") (L2 u x.1 (eA T u x)) := by
      unfold PT Gidney2025.PrimesFramed.SxQ aoutAmp
      rw [hdim, uA_ne u "m" (by decide), uA_ne u "maskBits" (by decide), Finset.sum_product,
        Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.two_pow_pos _))
          (fun z hz hne ↦ Finset.sum_eq_zero (fun y _ ↦ by
            rw [hamp, α1, ite_eq_right (by rw [Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt (Finset.mem_range.mp hz)]; exact hne), zero_div, zero_smul]))]
      refine Finset.sum_congr rfl (fun y _ ↦ ?_)
      dsimp only
      rw [hamp, α1, ite_eq_left (by simp), hz0, labA_L2' u hed hda, uA_ne u "P" (by decide),
        uA_ne u "trunc" (by decide)]
      rfl
    rw [hv]
  rw [hout] at hpost
  exact HoareLoop1Coherent.brInv_start (RAw u) (Gidney2025.PrimesFramed.SxQ u) (fun _ ↦ c0 u)
    (fun x ↦ L2 u x.1 (eA T u x)) _
    (c_eval_psd_preserving C _ (Matrix.posSemidef_self_mul_conjTranspose _)) hpost

end startL

#verify_clean start_invL

end FormalRV.Audit.Gidney2025Fixed.Lanes
