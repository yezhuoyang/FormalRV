import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.Composition.HoareLoop2Source
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop2.Composition.HoareUnloop2Source
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Callees.HoareOnePrimeTools

/-!
# Second-loop rows on pairs of members

This module reads the second loop's and its reversal's parsed rows on pairs of their members, polarized over
their amplitude tables (`family_pair`): with the loop's records forgotten, every pair of input labels moves
to the pair of output labels. `l2_pair` gives the `gLoop2` row and `u2_pair` the `gUnloop2` row on a pair of
members; `ampC` is the amplitude table they share.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open ResourceProof (gDefs)

/-- the amplitude-bound context of a `∀α` row -/
def ampC (c : Ctx) (α : ℕ → ℂ) : Ctx := { c with amps := ("α", α) :: c.amps }

theorem ampC_lookup (c : Ctx) (α : ℕ → ℂ) (n : Nat) : (ampC c α).lookupAmp "α" n = α n := by
  simp [ampC, Ctx.lookupAmp]

/-- a spectator word below `2^dim` and a register word are one amplitude index -/
theorem enc2_inj (dim : Nat) (p q : Nat × Nat) (hp : p.1 < 2 ^ dim) (hq : q.1 < 2 ^ dim)
    (h : p.1 + 2 ^ dim * p.2 = q.1 + 2 ^ dim * q.2) : p = q := by
  have h1 : p.1 = q.1 := by
    have e := congrArg (· % 2 ^ dim) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq] using! e
  have h2 : p.2 = q.2 := by
    rw [h1] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos dim) (by omega)
  exact Prod.ext h1 h2

section loop2
open HoareLoop2Coherent

/-- the `gLoop2` row on a pair of its members -/
theorem l2_pair (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb)
    (hr : ∀ α, SProp'.holds gDefs (fuel F D cl) (ampC c α) loopRow.requires)
    (p q : Index) (hp : p ∈ indices dim D cl modulus) (hq : q ∈ indices dim D cl modulus) :
    forgetRest dim (restWires dim (Ket.wires gDefs (fuel F D cl) c (family output)))
        (c_eval (command dim D cl modulus dlogBase cb)
          (outerOf dim (labL D cl dlogBase cb p.1 p.2) (labL D cl dlogBase cb q.1 q.2))) =
      forgetRest dim (restWires dim (Ket.wires gDefs (fuel F D cl) c (family output)))
        (outerOf dim (labL D cl dlogBase cb p.1 (valT D cl modulus p.2 (D - cl)))
          (labL D cl dlogBase cb q.1 (valT D cl modulus q.2 (D - cl)))) := by
  have hva (α : ℕ → ℂ) : Values (ampC c α) dim D cl modulus dlogBase cb :=
    values_amps c dim D cl modulus dlogBase cb hv α
  have h := layout_of_requires _ (ampC c 0) dim D cl modulus dlogBase cb (hva 0) (hr 0)
  have h2 : 2 ≤ D + cl := by have := h.cl2; omega
  refine HoareOnePrimeCoherent.family_pair loopRow gDefs (fuel F D cl) dim (ampC c)
    (command dim D cl modulus dlogBase cb) _ _ _ source_fields.1 source_fields.2 rfl rfl
    (indices dim D cl modulus) (encode dim)
    (fun p hp q hq e ↦ enc2_inj dim p q ((mem_indices _ _ _ _ p).mp hp).1
      ((mem_indices _ _ _ _ q).mp hq).1 e)
    (fun p ↦ labL D cl dlogBase cb p.1 p.2)
    (fun p ↦ labL D cl dlogBase cb p.1 (valT D cl modulus p.2 (D - cl)))
    (fun α ↦ ?_) (fun α ↦ ?_) (fun α ↦ ?_) (fun α ↦ (block F c dim D cl modulus dlogBase cb hv) α
      (hr α)) p q hp hq
  · rw [family_vector (fuel F D cl) (ampC c α) dim D cl modulus dlogBase cb (hva α) h input rfl]
    refine Finset.sum_congr rfl (fun p hp ↦ ?_)
    rw [input_basis (fuel F D cl) (contextI (ampC c α) p) dim D cl modulus dlogBase cb
      (contextI_values _ dim D cl modulus dlogBase cb (hva α) p) h p.1 p.2 (contextI_z _ _)
      (contextI_x0 _ _) ((mem_indices _ _ _ _ p).mp hp).1]
    simp only [amplitude, ampC_lookup]
  · rw [family_vector (fuel F D cl) (ampC c α) dim D cl modulus dlogBase cb (hva α) h output rfl]
    refine Finset.sum_congr rfl (fun p hp ↦ ?_)
    rw [output_basis F (contextI (ampC c α) p) dim D cl modulus dlogBase cb
      (contextI_values _ dim D cl modulus dlogBase cb (hva α) p) h p.1 p.2 (contextI_z _ _)
      (contextI_x0 _ _) ((mem_indices _ _ _ _ p).mp hp).1]
    simp only [amplitude, ampC_lookup]
  · unfold restWires
    apply List.filter_congr
    intro w _
    rw [decide_eq_decide]
    rw [family_mem (fuel F D cl) (ampC c α) dim D cl modulus dlogBase cb (hva α) h output _
        (fun a e ↦ output_wires _ _ dim D cl modulus dlogBase cb
          (ctxC_values _ dim D cl modulus dlogBase cb (hva α) a e) h.clD h2),
      family_mem (fuel F D cl) c dim D cl modulus dlogBase cb hv h output _
        (fun a e ↦ output_wires _ _ dim D cl modulus dlogBase cb
          (ctxC_values _ dim D cl modulus dlogBase cb hv a e) h.clD h2)]

end loop2

section unloop2
open HoareUnloop2Coherent
open HoareLoop2Coherent (labL)

/-- the `gUnloop2` row on a pair of its members -/
theorem u2_pair (F : Nat) (c : Ctx) (dim D cl modulus dlogBase cb : Nat)
    (hv : Values c dim D cl modulus dlogBase cb)
    (hr : ∀ α, SProp'.holds gDefs (fuel F D cl) (ampC c α) loopRow.requires)
    (p q : Index) (hp : p ∈ indices dim D) (hq : q ∈ indices dim D) :
    forgetRest dim (restWires dim (Ket.wires gDefs (fuel F D cl) c (family output)))
        (c_eval (command dim D cl modulus dlogBase cb)
          (outerOf dim (labL D cl dlogBase cb p.1 (valF D cl modulus p.2))
            (labL D cl dlogBase cb q.1 (valF D cl modulus q.2)))) =
      forgetRest dim (restWires dim (Ket.wires gDefs (fuel F D cl) c (family output)))
        (outerOf dim (labL D cl dlogBase cb p.1 p.2) (labL D cl dlogBase cb q.1 q.2)) := by
  have hva (α : ℕ → ℂ) : Values (ampC c α) dim D cl modulus dlogBase cb :=
    values_amps c dim D cl modulus dlogBase cb hv α
  have h := layout_of_requires _ (ampC c 0) dim D cl modulus dlogBase cb (hva 0) (hr 0)
  have h2 : 2 ≤ D + cl := by have := h.cl2; omega
  refine HoareOnePrimeCoherent.family_pair loopRow gDefs (fuel F D cl) dim (ampC c)
    (command dim D cl modulus dlogBase cb) _ _ _ source_fields.1 source_fields.2 rfl rfl
    (indices dim D) (encode dim)
    (fun p hp q hq e ↦ enc2_inj dim p q ((mem_indices _ _ p).mp hp).1
      ((mem_indices _ _ q).mp hq).1 e)
    (fun p ↦ labL D cl dlogBase cb p.1 (valF D cl modulus p.2))
    (fun p ↦ labL D cl dlogBase cb p.1 p.2)
    (fun α ↦ ?_) (fun α ↦ ?_) (fun α ↦ ?_) (fun α ↦ (block F c dim D cl modulus dlogBase cb hv) α
      (hr α)) p q hp hq
  · rw [family_vector (fuel F D cl) (ampC c α) dim D cl modulus dlogBase cb (hva α) input rfl]
    refine Finset.sum_congr rfl (fun p hp ↦ ?_)
    rw [input_basis F (contextI (ampC c α) p) dim D cl modulus dlogBase cb
      (contextI_values _ dim D cl modulus dlogBase cb (hva α) p) h p.1 p.2 (contextI_z _ _)
      (contextI_x0 _ _) ((mem_indices _ _ p).mp hp).1]
    simp only [amplitude, ampC_lookup]
  · rw [family_vector (fuel F D cl) (ampC c α) dim D cl modulus dlogBase cb (hva α) output rfl]
    refine Finset.sum_congr rfl (fun p hp ↦ ?_)
    rw [output_basis (fuel F D cl) (contextI (ampC c α) p) dim D cl modulus dlogBase cb
      (contextI_values _ dim D cl modulus dlogBase cb (hva α) p) h p.1 p.2 (contextI_z _ _)
      (contextI_x0 _ _) ((mem_indices _ _ p).mp hp).1]
    simp only [amplitude, ampC_lookup]
  · unfold restWires
    apply List.filter_congr
    intro w _
    rw [decide_eq_decide]
    rw [family_mem (fuel F D cl) (ampC c α) dim D cl modulus dlogBase cb (hva α) output _
        (fun a e ↦ output_wires _ _ dim D cl modulus dlogBase cb
          (ctxC_values _ dim D cl modulus dlogBase cb (hva α) a e) h.clD h2),
      family_mem (fuel F D cl) c dim D cl modulus dlogBase cb hv output _
        (fun a e ↦ output_wires _ _ dim D cl modulus dlogBase cb
          (ctxC_values _ dim D cl modulus dlogBase cb hv a e) h.clD h2)]

end unloop2

#verify_clean l2_pair
#verify_clean u2_pair

end FormalRV.Audit.Gidney2025.OnePrimeFramed
