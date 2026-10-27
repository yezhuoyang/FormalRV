import FormalRV.QParamSpec.Hoare.Measure.MeasuredUncompute
import FormalRV.QParamSpec.Hoare
import FormalRV.QParamSpec.Basis.Arithmetic.MxLCFold
import FormalRV.Examples.Lookup.SegCohSpecSide

/-!
A derived canonical range rule for coherent arithmetic with fresh fair records.
It uses the maintained channel semantics and old-record transport theorem.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Examples.Lookup.SegCohGeneric
open FormalRV.Examples.Lookup.SegCohSpecSide (bandOf bandOf_append)

/-- A proved coherent family channel composes through a range of fresh record
intervals. Input ownership and old-record commutation remain explicit obligations. -/
theorem family_channel_range {ι : Type} (dim cb R count : Nat)
    (cell : Nat → BaseCom dim) (P : Nat → ι → (Nat → Bool) → Prop)
    (act : Nat → (Nat → Bool) → Nat → Bool) (S : Finset ι) (α : ι → ℂ)
    (hcell : ∀ k, k < count → ∀ G : ι → Nat → Bool, (∀ x ∈ S, P k x (G x)) →
      c_eval (cell k) (superOf dim S α G) = (1 / 2 : ℂ) ^ R •
        mix dim (bandOf (cb + k * R) R) (superOf dim S α (fun x => act k (G x))))
    (hflip : ∀ k, k < count → ∀ q ∈ bandOf cb (k * R), q < dim ∧
      (∀ x ∈ S, ∀ f, P k x f → P k x (update f q (!(f q)))) ∧
      (∀ f, act k (update f q (!(f q))) = update (act k f) q (!(act k f q))))
    (F : ι → Nat → Bool)
    (hready : ∀ k, k < count → ∀ x ∈ S,
      P k x ((List.range k).foldl (fun f j => act j f) (F x))) :
    c_eval (FormalRV.QParam.ExE.comAsc cell count) (superOf dim S α F) =
      (1 / 2 : ℂ) ^ (count * R) • mix dim (bandOf cb (count * R))
        (superOf dim S α (fun x => (List.range count).foldl (fun f j => act j f) (F x))) := by
  let G := fun k x => (List.range k).foldl (fun f j => act j f) (F x)
  let I := fun k ρ => ρ = (1 / 2 : ℂ) ^ (k * R) •
    mix dim (bandOf cb (k * R)) (superOf dim S α (G k))
  have hstep (k : Nat) (hk : k < count) : Triple (I k) (cell k) (I (k + 1)) := by
    apply Triple.exactState
    dsimp only [I]
    rw [c_eval_smul]
    have hm := family_channel_mix dim (cell k) (P k) (act k) ((1 / 2 : ℂ) ^ R)
      (bandOf (cb + k * R) R) (bandOf cb (k * R)) S α (hcell k hk) (hflip k hk)
      (G k) (hready k hk)
    rw [hm, bandOf_append, smul_smul]
    have hg : (fun x => act k (G k x)) = G (k + 1) := by
      funext x
      simp only [G, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hg, ← pow_add]
    simp only [Nat.add_mul, Nat.one_mul]
  have hloop := Triple.range cell I count hstep
  have hinit : I 0 (superOf dim S α F) := by simp [I, G, bandOf, mix_nil]
  have h := hloop _ hinit
  rw [← FormalRV.QParamSpec.BasisMxLCFold.comAsc_eq_foldl] at h
  exact h

#verify_clean family_channel_range

end FormalRV.QParamSpec.Hoare
