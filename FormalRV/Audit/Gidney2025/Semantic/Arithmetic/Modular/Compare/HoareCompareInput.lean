import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeCells
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.Compare.HoareCompareCoherentUse
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.Compare.HoareCompareCoherent
import FormalRV.QParamSpec.Hoare.Coherent.CoherentReindex

/-!
# Comparator row on every admitted coherent input family

This module proves `source_family`: every admitted coherent input family passes through the
comparator's parsed row. The row (`spec gidneyCompare`, `∀ base < dim . ∀α .` at spectator scope,
`HoareCompareCoherent`) names every wire on entry, so any basis input carrying the operands on the
rails, a clean flag and a clean record band is a family member at its own register word, and a
finite family of them is the parsed family at the collected amplitude. The row applies directly
(colliding labels sum coherently, every spectator correlation is retained) and the marginal discards
only the fresh comparator records.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareCompareInput

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.BasisForget
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (collectAmplitude sum_collectAmplitude)
open FormalRV.Shor.ProgramAdapters.CircPairRail
open HoareCompareCoherentUse (released released_mem)
open HoareCompareSweep (comparisonPhase)
open HoareCompareSource (sourceCommand)
open HoareCompareCoherent
open ResourceProof (gDefs gCmpReq)

/-- The source-contract route covers every admitted coherent input family, with arbitrary
spectators and collisions between labels: the parsed row at the collected amplitude. -/
theorem source_family {ι : Type} (F : Nat) (c : Ctx) (off n cb dim : Nat)
    (hv : HoareCompareWriters.Values c n cb dim) (hn : 2 ≤ n) (hcb : off + (3 * n + 3) ≤ cb)
    (hd : cb + n ≤ dim) (S : Finset ι) (α : ι → ℂ) (a b : ι → Nat) (f : ι → BasisFn)
    (hin : ∀ x ∈ S, a x < 2 ^ n ∧ b x < 2 ^ n ∧
      (∀ i < n, f x (off + 3 * i) = (a x).testBit i ∧
        f x (off + (3 * i + 1)) = (b x).testBit i ∧ f x (off + (3 * i + 2)) = false) ∧
      (∀ k < n, f x (cb + k) = false) ∧ f x (off + (3 * n + 2)) = false) :
    forgetRest dim (released off n cb dim)
        (c_eval (sourceCommand dim off n cb) (superOf dim S α f)) =
      forgetRest dim (released off n cb dim)
        (superOf dim S (fun x ↦ α x * comparisonPhase n (a x) (b x)) f) := by
  have h : LayoutAt dim off n cb := ⟨hn, hcb, hd⟩
  let c0 : Ctx := c.withVar "base" (off : ℂ)
  have hv0 : Values c0 dim off n cb := values_of_three c off n cb dim hv
  let key : ι → Index := fun x ↦ (bitWord (f x) dim, a x + 2 ^ n * b x)
  have hkey : ∀ x ∈ S, key x ∈ indices dim n := fun x hx ↦
    (mem_indices dim n _).mpr
      ⟨bitWord_lt _ _, FormalRV.Audit.Gidney2025.HoareCascadeCells.packed_lt n _ _ (hin x hx).1
      (hin x hx).2.1⟩
  let ca : Ctx := ampCtx c0 (collectAmplitude S α key (encode dim))
  have hv' : Values ca dim off n cb := values_amps c0 dim off n cb hv0 _
  have hB : BlockAt gCmpReq gDefs (F + 1) ca dim (sourceCommand dim off n cb) :=
    block_clause F c0 dim off n cb hv0 _ (requires_of_layout (F + 1) ca dim off n cb hv' h)
  have hamp : ∀ p, amplitude ca dim p =
      collectAmplitude S α key (encode dim) (encode dim p) := by
    intro p; simp [amplitude, ca, ampCtx, Ctx.lookupAmp]
  have hinj : Set.InjOn (encode dim) (↑(indices dim n) : Set Index) :=
    fun p hp q hq he ↦ encode_injective dim n p q hp hq he
  have hlab : ∀ x ∈ S, f_to_vec dim (lab off n cb (bitWord (f x) dim) (a x + 2 ^ n * b x)) =
      f_to_vec dim (f x) := fun x hx ↦
    (f_to_vec_congr dim _ _ (lab_of_facts dim off n cb (a x) (b x) (hin x hx).1 (f x)
      (fun i hi ↦ ((hin x hx).2.2.1 i hi).1) (fun i hi ↦ ((hin x hx).2.2.1 i hi).2.1)
      (fun i hi ↦ ((hin x hx).2.2.1 i hi).2.2) (hin x hx).2.2.2.2 (hin x hx).2.2.2.1)).symm
  have hbasis : ∀ (phased : Bool), ∀ p ∈ indices dim n,
      basisOf gDefs (F + 1) (contextI ca p) (if phased then output else input) (fun _ ↦ false) =
        lab off n cb p.1 p.2 := by
    intro phased p hp
    rw [mem_indices] at hp
    cases phased
    · simp only [Bool.false_eq_true, ite_false]
      exact input_basis (F + 1) _ dim off n cb (contextI_values ca dim off n cb hv' p) h p.1 p.2
        (contextI_z _ _) (contextI_x _ _) hp.1
    · simp only [ite_true]
      exact output_basis (F + 1) _ dim off n cb (contextI_values ca dim off n cb hv' p) h p.1 p.2
        (contextI_z _ _) (contextI_x _ _) hp.1
  have hvin : Ket.toVec gDefs (F + 1) ca dim (family false) =
      ∑ x ∈ S, α x • f_to_vec dim (f x) := by
    rw [family_vector F ca dim off n cb hv' false]
    have hstep : ∀ p ∈ indices dim n,
        coeff ca dim n false p • f_to_vec dim (basisOf gDefs (F + 1) (contextI ca p)
          (if false then output else input) (fun _ ↦ false)) =
        collectAmplitude S α key (encode dim) (encode dim p) •
          f_to_vec dim (lab off n cb p.1 p.2) := by
      intro p hp
      rw [hbasis false p hp, coeff, hamp]
      simp only [Bool.false_eq_true, ite_false, mul_one]
    rw [Finset.sum_congr rfl hstep, sum_collectAmplitude S (indices dim n) α key (encode dim)
      hkey hinj]
    exact Finset.sum_congr rfl (fun x hx ↦ by rw [hlab x hx])
  have hvout : Ket.toVec gDefs (F + 1) ca dim (family true) =
      ∑ x ∈ S, (α x * comparisonPhase n (a x) (b x)) • f_to_vec dim (f x) := by
    rw [family_vector F ca dim off n cb hv' true]
    have hstep : ∀ p ∈ indices dim n,
        coeff ca dim n true p • f_to_vec dim (basisOf gDefs (F + 1) (contextI ca p)
          (if true then output else input) (fun _ ↦ false)) =
        collectAmplitude S α key (encode dim) (encode dim p) •
          (comparisonPhase n (p.2 % 2 ^ n) (p.2 >>> n) •
            f_to_vec dim (lab off n cb p.1 p.2)) := by
      intro p hp
      rw [hbasis true p hp, coeff, hamp]
      simp only [ite_true, SemigroupAction.mul_smul]
    rw [Finset.sum_congr rfl hstep, sum_collectAmplitude S (indices dim n) α key (encode dim)
      hkey hinj]
    refine Finset.sum_congr rfl (fun x hx ↦ ?_)
    rw [smul_smul]
    congr 1
    · show α x * comparisonPhase n ((a x + 2 ^ n * b x) % 2 ^ n) ((a x + 2 ^ n * b x) >>> n) = _
      rw [pack_mod n _ _ (hin x hx).1, pack_shr n _ _ (hin x hx).1]
    · exact hlab x hx
  have hA : AssertionHolds gDefs (F + 1) ca dim gCmpReq.assumes (superOf dim S α f) := by
    rw [source_fields.1]
    change satisfiesKetStab gDefs _ ca _ (family false) _
    unfold satisfiesKetStab
    rw [input_names_all _ ca dim off n cb hv' h, hvin, superOf_eq_ket]
  have hE := hB _ hA
  rw [source_fields.2] at hE
  change satisfiesKetStab gDefs _ ca _ (family true) _ at hE
  unfold satisfiesKetStab at hE
  rw [hvout, ← superOf_eq_ket] at hE
  set rs := restWires dim (Ket.wires gDefs (F + 1) ca (family true)) with hrs
  have hsub : ∀ w ∈ rs, w ∈ released off n cb dim := fun w hw ↦
    (released_mem off n cb dim w hcb hd).mpr (rest_is_record (F + 1) ca dim off n cb hv' h w hw)
  have hfit : ∀ w ∈ rs, w < dim := restWires_lt _ _
  calc forgetRest dim (released off n cb dim)
        (c_eval (sourceCommand dim off n cb) (superOf dim S α f))
      = forgetRest dim (released off n cb dim)
          (forgetRest dim rs (c_eval (sourceCommand dim off n cb) (superOf dim S α f))) :=
        (forgetRest_absorb_subset _ _ _ hsub hfit _).symm
    _ = forgetRest dim (released off n cb dim) (forgetRest dim rs
          (superOf dim S (fun x ↦ α x * comparisonPhase n (a x) (b x)) f)) := by rw [hE]
    _ = _ := forgetRest_absorb_subset _ _ _ hsub hfit _

#verify_clean source_family

end FormalRV.Audit.Gidney2025.HoareCompareInput
