import FormalRV.Audit.AliceBob.Semantic.Top.TopReq
import FormalRV.Audit.Gidney2025.Semantic.Composition.Top.TopChain3

/-!
# First two statements of the top from the clean register

This module proves `ab_start_inv`: after the exponent band of Hadamards and the call
`abApproxModexp(top)`, consumed through its parsed row `Approx.abarow` at the uniform table `α1`, the
state with the approximate modexp's records forgotten is Gidney2025's start invariant `StartInv`
(`Composition/Top/TopChain3`). It follows Gidney2025's `start_inv` (`Composition/Top/TopStart`).

The row's `assumes` and `ensures` are Gidney2025's families `famIn` and `famOut`. Their vectors and
the wires they name are read from the layout `ALay` of the master label and three bounds
(`famIn_names_of_lay`, `famIn_density_of_lay`, `famOut_density_of_lay`), and the layout at the call
(`ab_lay`) follows from the numeric facts `TopNum` and `TopTrunc` of the top row's `requires`. The
row's own `requires` is used once, to instantiate the row at the uniform table.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

namespace FormalRV.Audit.AliceBob.Semantic.Top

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
open FormalRV.QParamSpec.BasisForget (mem_restWires)
open HoareLoop3Coherent (BrInv)
open ResourceProof (gDefs)
open OnePrimeFramed (pW)
open HoareTailRow (tailWidth)
open ApproxFramed (famIn famOut A0 aoutAmp labA aFuel ALay)
open PrimesFramed (PT mem_PT pre)
open TailFramed (tamp)
open FormalRV.Audit.AliceBob.Semantic.Approx (abarow abarow_given_none abarow_binders_amp
  abarow_assumes_fam abarow_ensures_fam)

/-! ### The layout at the call -/

/-- the layout of the approximate modexp's master label at the top's call, where the callee's
record base is `top` -/
theorem ab_lay (u : String → Nat) (N : TopNum u) (X : TopTrunc u) : ALay (uA u) := by
  have h1 := N.expDlog; have h2 := N.dlogAcc; have h3 := N.accRes; have h4 := N.resHelp
  have h5 := N.helpAddr; have h6 := N.addrPP; have h7 := N.ppTop; have h8 := N.recs
  have h9 := N.recTop; have h10 := N.recDim; have h11 := N.topDim; have hcb := N.cbv
  have a1 := N.P0; have a2 := N.mb0; have a3 := N.mbf
  have x1 := X.mbTrunc; have x2 := X.truncF; have x3 := X.mPos; have x4 := X.truncM
  have hp : 0 < 2 ^ u "w1" := Nat.two_pow_pos _
  have hrs : OnePrimeFramed.rs (uA u) = (u "W3a" - 2) * u "W3b" + 2 := by
    unfold OnePrimeFramed.rs
    rw [uA_ne u "W3a" (by decide), uA_ne u "W3b" (by decide)]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_⟩ <;>
    simp (disch := decide) only [uA_ne, uA_cb, pW_uA, tailWidth_uA, hrs] <;> omega

/-! ### The family columns from the layout -/

section cols
variable (FL : Nat) (hFL : 2 ≤ FL) (c : Ctx) (u : String → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (L : ALay u) (hD : 2 ≤ u "D") (hcl : u "cl" ≤ u "D")
  (ha : 2 ≤ u "W3a")
include hFL hu L hD hcl ha

/-- the input family names every wire -/
theorem famIn_names_of_lay :
    restWires (u "dim") (Ket.wires gDefs FL c famIn) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  obtain ⟨hlt, hno⟩ := mem_restWires _ _ q hq
  exact hno (ApproxFramed.famIn_wires_of _ c u hu q
    (ApproxFramed.ain_covers _ hFL c u hu L hD hcl ha (0, 0) q hlt))

/-- the input family is the family of clean master labels -/
theorem famIn_density_of_lay :
    Ket.toVec gDefs FL c (u "dim") famIn * (Ket.toVec gDefs FL c (u "dim") famIn)ᴴ =
      superOf (u "dim") (A0 u) (tamp c u) (fun x ↦ labA u x.1 x.2 0 0) := by
  rw [ApproxFramed.famIn_vector _ c u hu, ← superOf_eq_ket]
  refine FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr _ _ _ _ _ (fun x hx ↦ ?_)
  exact ApproxFramed.ain_basis _ hFL c u hu L hD hcl ha x ((ApproxFramed.mem_A0 u x).mp hx).1

/-- the output family is the family of master labels with the accumulated residue -/
theorem famOut_density_of_lay (TB : Tables) (hT : TB.At c)
    (hF : 2 * u "P" + u "W1" + u "w1" + u "w4" + 21 ≤ FL) :
    Ket.toVec gDefs FL c (u "dim") famOut * (Ket.toVec gDefs FL c (u "dim") famOut)ᴴ =
      superOf (u "dim") (PT u) (aoutAmp c u)
        (fun t ↦ labA u t.1 t.2.1 0 ((t.2.2 + pre TB u (u "P") t.2.1) % u "trunc")) := by
  rw [ApproxFramed.famOut_vector _ c u hu, ← superOf_eq_ket]
  refine FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr _ _ _ _ _ (fun x hx ↦ ?_)
  exact ApproxFramed.aout_basis _ hFL c TB u hu hT L hD hcl ha x hF ((mem_PT u x).mp hx).1

end cols

/-! ### The start invariant -/

section start
variable (F : Nat) (c : Ctx) (T : Tables) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
  (hTab : T.At c)
  (N : TopNum u) (X : TopTrunc u) (C : BaseCom (u "dim"))
  (hra : SProp'.holds gDefs (aFuel F (uA u)) (cA c u) abarow.requires)
  (hrow : SourceRow abarow gDefs (aFuel F (uA u)) (cA c u) (u "dim") C)
include hu hTab N X hra hrow

/-- after the Hadamards and a command with the `abApproxModexp` row, with its records
forgotten -/
theorem ab_start_inv : StartInv T u C := by
  show BrInv [] (RAw u) (PrimesFramed.SxQ u) (fun _ _ ↦ c0 u) (fun _ x ↦ L2 u x.1 (eA T u x))
    (c_eval C (ψ1 u * (ψ1 u)ᴴ))
  have hw := cA_values c u hu
  let cα : Ctx := OnePrimeFramed.ampC (cA c u) (α1 u)
  have hwα : ∀ s, cα.lookupVar s = (uA u s : ℂ) := fun s ↦ by
    simpa [cα, OnePrimeFramed.ampC, Ctx.lookupVar] using! hw s
  have hamp : ∀ n, cα.lookupAmp "α" n = α1 u n := OnePrimeFramed.ampC_lookup _ _
  have hokA : OnePrimeFramed.Subst.okP gDefs [] [] [] abarow.requires = true := by decide
  have hrα : SProp'.holds gDefs (aFuel F (uA u)) cα abarow.requires :=
    (OnePrimeFramed.holds_ampC _ _ _ _ hokA).mpr hra
  have hdim : uA u "dim" = u "dim" := uA_ne u "dim" (by decide)
  have hed := N.expDlog; have hda := N.dlogAcc
  -- the layout and the bounds the family columns read
  have L := ab_lay u N X
  have p4 : 2 ≤ uA u "D" := by
    rw [uA_ne u "D" (by decide)]; have := N.cl2; have := N.clD; omega
  have p10 : uA u "cl" ≤ uA u "D" := by
    rw [uA_ne u "D" (by decide), uA_ne u "cl" (by decide)]; exact N.clD
  have p13 : 2 ≤ uA u "W3a" := by rw [uA_ne u "W3a" (by decide)]; exact N.W3a2
  have hF2 := ApproxFramed.aFuel_two F (uA u)
  -- the row at the uniform table
  have hb := hrow
  rw [sourceRow_none _ _ _ _ _ _ abarow_given_none] at hb
  have hBA : BlockAt abarow gDefs (aFuel F (uA u)) cα (u "dim") C := by
    have h' := hb
    unfold Block at h'
    rw [abarow_binders_amp] at h'
    exact h' (α1 u) hrα
  -- the input is the clean exponent superposition
  have hin : Ket.toVec gDefs (aFuel F (uA u)) cα (u "dim") famIn *
      (Ket.toVec gDefs (aFuel F (uA u)) cα (u "dim") famIn)ᴴ = ψ1 u * (ψ1 u)ᴴ := by
    have e := famIn_density_of_lay _ hF2 cα (uA u) hwα L p4 p10 p13
    rw [hdim] at e
    rw [e, superOf_eq_ket]
    have hv : ∑ x ∈ A0 (uA u), TailFramed.tamp cα (uA u) x •
        f_to_vec (u "dim") (labA (uA u) x.1 x.2 0 0) = ψ1 u := by
      unfold A0 TailFramed.tamp ψ1
      rw [hdim, uA_ne u "m" (by decide), Finset.sum_product,
        Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.two_pow_pos _))
          (fun z hz hne ↦ Finset.sum_eq_zero (fun y _ ↦ by
            rw [hamp, α1, ite_eq_right (by rw [Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt (Finset.mem_range.mp hz)]; exact hne), zero_smul])),
        Finset.smul_sum]
      refine Finset.sum_congr rfl (fun y _ ↦ ?_)
      dsimp only
      rw [hamp, α1, ite_eq_left (by simp), labA_L2' u hed hda]
    rw [hv]
  have hin_names := famIn_names_of_lay _ hF2 cα (uA u) hwα L p4 p10 p13
  rw [hdim] at hin_names
  have hpre : AssertionHolds gDefs (aFuel F (uA u)) cα (u "dim") abarow.assumes
      (ψ1 u * (ψ1 u)ᴴ) := by
    unfold AssertionHolds
    rw [abarow_assumes_fam]
    change satisfiesKetStab gDefs (aFuel F (uA u)) cα (u "dim") famIn _
    rw [satisfiesKetStab_eq_full _ _ _ _ _ _ hin_names, hin]
  have hpost := hBA _ hpre
  unfold AssertionHolds at hpost
  rw [abarow_ensures_fam] at hpost
  change satisfiesKetStab gDefs (aFuel F (uA u)) cα (u "dim") famOut _ at hpost
  unfold satisfiesKetStab at hpost
  simp only at hpost
  -- the forgotten records
  have hrest : restWires (u "dim") (Ket.wires gDefs (aFuel F (uA u)) cα famOut) = RAw u := by
    unfold restWires RAw
    apply List.filter_congr
    intro q hq
    have hqd := List.mem_range.mp hq
    have hmem := fun x ↦ ApproxFramed.aout_mem _ hF2 cα (uA u) hwα L p4 p10 p13 x q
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
      superOf (u "dim") (PrimesFramed.SxQ u) (fun _ ↦ c0 u) (fun x ↦ L2 u x.1 (eA T u x)) := by
    have e := famOut_density_of_lay _ hF2 cα (uA u) hwα L p4 p10 p13 T hTab
      (by unfold aFuel PrimesFramed.pFuel OnePrimeFramed.ovh; omega)
    rw [hdim] at e
    rw [e, superOf_eq_ket, superOf_eq_ket]
    have hv : ∑ t ∈ PT (uA u), aoutAmp cα (uA u) t • f_to_vec (u "dim")
        (labA (uA u) t.1 t.2.1 0 ((t.2.2 + pre T (uA u) (uA u "P") t.2.1) % uA u "trunc")) =
        ∑ x ∈ PrimesFramed.SxQ u, c0 u • f_to_vec (u "dim") (L2 u x.1 (eA T u x)) := by
      unfold PT PrimesFramed.SxQ aoutAmp
      rw [hdim, uA_ne u "m" (by decide), uA_ne u "maskBits" (by decide), Finset.sum_product,
        Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.two_pow_pos _))
          (fun z hz hne ↦ Finset.sum_eq_zero (fun y _ ↦ by
            rw [hamp, α1, ite_eq_right (by rw [Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt (Finset.mem_range.mp hz)]; exact hne), zero_div, zero_smul]))]
      refine Finset.sum_congr rfl (fun y _ ↦ ?_)
      dsimp only
      rw [hamp, α1, ite_eq_left (by simp), labA_L2' u hed hda, uA_ne u "P" (by decide),
        uA_ne u "trunc" (by decide)]
      rfl
    rw [hv]
  rw [hout] at hpost
  exact HoareLoop1Coherent.brInv_start (RAw u) (PrimesFramed.SxQ u) (fun _ ↦ c0 u)
    (fun x ↦ L2 u x.1 (eA T u x)) _
    (c_eval_psd_preserving C _ (Matrix.posSemidef_self_mul_conjTranspose _)) hpost

end start

#verify_clean ab_lay
#verify_clean ab_start_inv

end FormalRV.Audit.AliceBob.Semantic.Top
