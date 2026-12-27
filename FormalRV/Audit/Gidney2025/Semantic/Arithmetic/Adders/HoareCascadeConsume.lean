import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeContract
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareConstAddConsume

/-!
# Cascade row on a caller's finite coherent family

This module consumes the parsed `cxCascade` row on a caller's finite coherent family. The amplitude at each
source index is the sum over its caller fiber (`fiberAmp`, `fiberAmp_encode`); the caller's state is
reindexed into the parsed row and read from its `ensures` (`row_on_family`), and with the packing
`canonical` the row determines the cascade on every finite caller superposition (`row_on_superposition`).
The row supplies the channel equation; the cascade's implementation channel is not invoked.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareCascadeConsume

open scoped BigOperators
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCascade FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open HoareCascadeContract
open HoareConstAddConsume (superOf_reindex)
open SemanticProof (gDefs gCxCascReq cc_binders cc_assumes cc_ensures ccPreT ccPostT)

def ampCtx (c : Ctx) (g : Nat → ℂ) : Ctx := { c with amps := ("α", g) :: c.amps }

noncomputable def fiberAmp (v : String → Nat) {ι : Type} (S : Finset ι) (α : ι → ℂ)
    (canon : ι → Index) : Nat → ℂ :=
  fun m ↦ ∑ i ∈ S.filter (fun i ↦ encode v (canon i) = m), α i

theorem fiberAmp_encode (v : String → Nat) {ι : Type} (S : Finset ι) (α : ι → ℂ)
    (canon : ι → Index) (hcan : ∀ i ∈ S, canon i ∈ indices v) (p : Index)
    (hp : p ∈ indices v) :
    fiberAmp v S α canon (encode v p) = ∑ i ∈ S.filter (fun i ↦ canon i = p), α i := by
  unfold fiberAmp
  congr 1
  ext i
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hi, he⟩
    exact ⟨hi, encode_injective v _ _ (hcan i hi) hp he⟩
  · rintro ⟨hi, he⟩
    exact ⟨hi, by rw [he]⟩

theorem prepared_family (F : Nat) (c : Ctx) (v : String → Nat) (h : Geometry v)
    (target : SExpr) (t : Nat → Nat)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (canon : ι → Index)
    (ht : ∀ z x : Nat, SExpr.evalF gDefs (F + (v "n" + 1))
      (ctxZX (ampCtx c (fiberAmp v S α canon)) v z x) target = (t x : ℂ))
    (hcan : ∀ i ∈ S, canon i ∈ indices v) :
    PreparedState gDefs (F + (v "n" + 1))
        (context (ampCtx c (fiberAmp v S α canon)) v) (v "dim") { ket := family target } =
      superOf (v "dim") S α (fun i ↦ label v t (canon i)) := by
  rw [family_density F _ v h target t ht]
  rw [superOf_reindex (v "dim") S (indices v) α _ (label v t) canon hcan
    (fun _ _ ↦ rfl)]
  apply FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr_amp
  intro p hp
  change (ampCtx c (fiberAmp v S α canon)).lookupAmp "α" (encode v p) = _
  simp only [ampCtx, Ctx.lookupAmp, List.find?_cons, beq_self_eq_true]
  exact fiberAmp_encode v S α canon hcan p hp

/-- The caller's state is reindexed into the actual parsed row, then read from its ensures. -/
theorem row_on_family (F : Nat) (c : Ctx) (v : String → Nat) (h : Geometry v)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (canon : ι → Index)
    (hcan : ∀ i ∈ S, canon i ∈ indices v) (C : BaseCom (v "dim"))
    (hB : Block gCxCascReq gDefs (F + (v "n" + 1)) (context c v) (v "dim") C) :
    c_eval C (superOf (v "dim") S α (fun i ↦ label v (fun x ↦ x >>> v "n") (canon i))) =
      superOf (v "dim") S α
        (fun i ↦ label v (fun x ↦ xorNN (v "n") (x >>> v "n") (x % 2 ^ v "n")) (canon i)) := by
  let ca := ampCtx c (fiberAmp v S α canon)
  have hBA : BlockAt gCxCascReq gDefs (F + (v "n" + 1)) (context ca v) (v "dim") C := by
    unfold Block at hB
    rw [cc_binders] at hB
    exact hB (fiberAmp v S α canon) ((geometry_iff _ ca v).mpr h)
  have hin := prepared_family F c v h ccPreT (fun x ↦ x >>> v "n")
    S α canon (fun z x ↦ (operand_values F ca v z x).2.1) hcan
  have hout := prepared_family F c v h ccPostT
    (fun x ↦ xorNN (v "n") (x >>> v "n") (x % 2 ^ v "n"))
    S α canon (fun z x ↦ (operand_values F ca v z x).2.2.1) hcan
  have hA : AssertionHolds gDefs (F + (v "n" + 1)) (context ca v) (v "dim")
      gCxCascReq.assumes
      (superOf (v "dim") S α (fun i ↦ label v (fun x ↦ x >>> v "n") (canon i))) := by
    rw [cc_assumes]
    change satisfiesKetStab _ _ _ _ _ _
    apply satisfiesKetStab_of_eq
    exact hin.symm
  have hE := hBA _ hA
  rw [cc_ensures] at hE
  change satisfiesKetStab _ _ _ _ _ _ at hE
  rw [satisfiesKetStab_eq_full _ _ _ _ _ _ (names_all _ ca v h ccPostT)] at hE
  exact hE.trans hout

/-- Pack a caller label into the row's spectator and operand indices. -/
def canonical (v : String → Nat) (f : Nat → Bool) : Index :=
  (bitWord f (v "dim"),
    bitWord (fun j ↦ f (v "cBase" + v "cStride" * j)) (v "n") +
      2 ^ v "n" * bitWord (fun j ↦ f (v "tBase" + v "tStride" * j)) (v "n"))

theorem canonical_mem (v : String → Nat) (f : Nat → Bool) : canonical v f ∈ indices v := by
  rw [mem_indices]
  refine ⟨bitWord_lt _ _, ?_⟩
  have hc := bitWord_lt (fun j ↦ f (v "cBase" + v "cStride" * j)) (v "n")
  have ht := bitWord_lt (fun j ↦ f (v "tBase" + v "tStride" * j)) (v "n")
  change _ + 2 ^ v "n" * _ < 2 ^ (2 * v "n")
  rw [two_mul, pow_add]
  nlinarith

theorem canonical_low (v : String → Nat) (f : Nat → Bool) :
    (canonical v f).2 % 2 ^ v "n" =
      bitWord (fun j ↦ f (v "cBase" + v "cStride" * j)) (v "n") := by
  simp only [canonical, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bitWord_lt _ _)]

theorem canonical_high (v : String → Nat) (f : Nat → Bool) :
    (canonical v f).2 >>> v "n" =
      bitWord (fun j ↦ f (v "tBase" + v "tStride" * j)) (v "n") := by
  simp only [canonical, Nat.shiftRight_eq_div_pow,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (bitWord_lt _ _),
    Nat.zero_add]

theorem canonical_label (v : String → Nat) (h : Geometry v) (f : Nat → Bool)
    (q : Nat) (hq : q < v "dim") :
    label v (fun x ↦ x >>> v "n") (canonical v f) q = f q := by
  classical
  simp only [label, canonical_low, canonical_high]
  by_cases ht : ∃ j, j < v "n" ∧ q = v "tBase" + v "tStride" * j
  · obtain ⟨j, hj, rfl⟩ := ht
    rw [writeBits_stride_at _ _ _ h.target_stride _ _ j hj, testBit_bitWord _ _ _ hj]
  · rw [writeBits_stride_off _ _ _ _ _ q (fun j hj he ↦ ht ⟨j, hj, he⟩)]
    by_cases hc : ∃ j, j < v "n" ∧ q = v "cBase" + v "cStride" * j
    · obtain ⟨j, hj, rfl⟩ := hc
      rw [writeBits_stride_at _ _ _ h.control_stride _ _ j hj, testBit_bitWord _ _ _ hj]
    · rw [writeBits_stride_off _ _ _ _ _ q (fun j hj he ↦ hc ⟨j, hj, he⟩),
        writeBits_range, ite_eq_left hq]
      exact testBit_bitWord _ _ _ hq

theorem superOf_congr_on {ι : Type} (dim : Nat) (S : Finset ι) (α : ι → ℂ)
    (F G : ι → Nat → Bool) (he : ∀ i ∈ S, ∀ q, q < dim → F i q = G i q) :
    superOf dim S α F = superOf dim S α G := by
  unfold superOf outerOf
  refine Finset.sum_congr rfl (fun i hi ↦ Finset.sum_congr rfl (fun j hj ↦ ?_))
  rw [f_to_vec_congr _ _ _ (he i hi), f_to_vec_congr _ _ _ (he j hj)]

/-- The parsed coherent row determines the cascade on every finite caller superposition. -/
theorem row_on_superposition (F : Nat) (c : Ctx) (v : String → Nat) (h : Geometry v)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (Fl : ι → Nat → Bool) (C : BaseCom (v "dim"))
    (hB : Block gCxCascReq gDefs (F + (v "n" + 1)) (context c v) (v "dim") C) :
    c_eval C (superOf (v "dim") S α Fl) =
      superOf (v "dim") S α (fun i ↦
        cascActS (v "cBase") (v "cStride") (v "tBase") (v "tStride") (v "n") (Fl i)) := by
  let canon := fun i ↦ canonical v (Fl i)
  rw [superOf_congr_on (v "dim") S α Fl
    (fun i ↦ label v (fun x ↦ x >>> v "n") (canon i))
    (fun i _ q hq ↦ (canonical_label v h (Fl i) q hq).symm),
    row_on_family F c v h S α canon (fun i _ ↦ canonical_mem v (Fl i)) C hB]
  apply superOf_congr_on
  intro i hi q hq
  have hwt := cascGateS_ascGate_wellTyped (v "dim") (v "cBase") (v "cStride")
    (v "tBase") (v "tStride") (v "n") (by omega) h.control_fit h.target_fit
    (fun j hj ↦ h.separated j j hj hj)
  rw [← action v h (canon i)]
  exact FormalRV.Arithmetic.applyNat_congr_lt (v "dim") _ hwt _ _
    (canonical_label v h (Fl i)) q hq

#verify_clean fiberAmp_encode
#verify_clean prepared_family
#verify_clean row_on_family
#verify_clean canonical_label
#verify_clean row_on_superposition

end FormalRV.Audit.Gidney2025.HoareCascadeConsume
