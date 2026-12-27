import FormalRV.QParamSpec.Hoare.FiniteFamilyWriter
import FormalRV.QParamSpec.Basis.BasisAct

/-!
# Reindexing source amplitude binders for finite coherent families

This module instantiates a source amplitude binder for an arbitrary finite coherent input family.
`pack4` packs four indices injectively (`pack4_injective_on`), and `collectAmplitude` adds the
coefficients that share a source index (`sum_collectAmplitude`, `superOf_collectAmplitude`), so no
injectivity assumption is imposed on the input family or on a gadget's arithmetic map.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare.FiniteFamilyWriter

open scoped BigOperators

def pack4 (n0 n1 n2 : Nat) (p : Index4) : Nat :=
  p.1 + n0 * (p.2.1 + n1 * (p.2.2.1 + n2 * p.2.2.2))

private theorem digit_unique (n a b x y : Nat) (ha : a < n) (hb : b < n)
    (h : a + n * x = b + n * y) : a = b ∧ x = y := by
  have hd := congrArg (fun v ↦ v % n) h
  simp only [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hd
  subst b
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)⟩

/-- The packed source index identifies every admitted four-binder assignment uniquely. -/
theorem pack4_injective_on (n0 n1 n2 n3 : Nat) :
    Set.InjOn (pack4 n0 n1 n2) (↑(indices4 n0 n1 n2 n3) : Set Index4) := by
  rintro ⟨a, b, c, d⟩ hp ⟨e, f, g, h⟩ hq heq
  change (a, b, c, d) ∈ indices4 n0 n1 n2 n3 at hp
  change (e, f, g, h) ∈ indices4 n0 n1 n2 n3 at hq
  simp only [indices4, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range] at hp hq
  obtain ⟨rfl, h1⟩ := digit_unique n0 a e _ _ hp.1 hq.1 heq
  obtain ⟨rfl, h2⟩ := digit_unique n1 b f _ _ hp.2.1 hq.2.1 h1
  obtain ⟨rfl, rfl⟩ := digit_unique n2 c g _ _ hp.2.2.1 hq.2.2.1 h2
  rfl

/-- The source amplitude table for a possibly colliding finite input family. -/
noncomputable def collectAmplitude {ι κ : Type*} (S : Finset ι) (α : ι → ℂ)
    (key : ι → κ) (encode : κ → Nat) (j : Nat) : ℂ :=
  ∑ i ∈ S, if encode (key i) = j then α i else 0

/-- A single amplitude binder represents every finite coherent family. Collisions
are summed coherently, including cancellation; no probability mixture is substituted. -/
theorem sum_collectAmplitude {ι κ V : Type*} [AddCommMonoid V] [Module ℂ V]
    (S : Finset ι) (K : Finset κ) (α : ι → ℂ) (key : ι → κ) (encode : κ → Nat)
    (hkey : ∀ i ∈ S, key i ∈ K) (hencode : Set.InjOn encode (↑K : Set κ)) (ψ : κ → V) :
    (∑ k ∈ K, collectAmplitude S α key encode (encode k) • ψ k) =
      ∑ i ∈ S, α i • ψ (key i) := by
  classical
  simp only [collectAmplitude, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single (key i)]
  · simp
  · intro k hk hne
    have hcode : encode (key i) ≠ encode k := by
      intro he
      exact hne (hencode (hkey i hi) hk he).symm
    simp only [ite_eq_right hcode, zero_smul]
  · exact fun hnot ↦ (hnot (hkey i hi)).elim

/-- Reindex the complete density, including every off-diagonal coherence. -/
theorem superOf_collectAmplitude {ι κ : Type} (dim : Nat)
    (S : Finset ι) (K : Finset κ) (α : ι → ℂ) (key : ι → κ) (encode : κ → Nat)
    (hkey : ∀ i ∈ S, key i ∈ K) (hencode : Set.InjOn encode (↑K : Set κ))
    (f : κ → Nat → Bool) :
    FormalRV.Shor.ProgramAdapters.CircPairRail.superOf dim K
        (fun k ↦ collectAmplitude S α key encode (encode k)) f =
      FormalRV.Shor.ProgramAdapters.CircPairRail.superOf dim S α (fun i ↦ f (key i)) := by
  rw [FormalRV.QParamSpec.BasisTransport.superOf_eq_ket,
    FormalRV.QParamSpec.BasisTransport.superOf_eq_ket,
    sum_collectAmplitude S K α key encode hkey hencode]

#verify_clean pack4_injective_on
#verify_clean sum_collectAmplitude
#verify_clean superOf_collectAmplitude

end FormalRV.QParamSpec.Hoare.FiniteFamilyWriter
