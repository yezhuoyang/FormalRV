import FormalRV.QParamPPM.CczTeleport.HQuarter

/-!
# Commands that do not touch a wire

A recorded Pauli measurement (`fresh_measurementCom`), a frame (`fresh_frameCom`) and a quarter
gadget (`fresh_quarterCommand`) do not touch a wire outside their factors and resources.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.CczTeleport

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.GenericQuarterProduction
open FormalRV.QParamPPM.PauliBasisPin FormalRV.QParamPPM.PauliLadderChannel
open FormalRV.PPM.Prog (PauliProduct PFactor PKind)

variable {dim : Nat}

theorem fresh_foldl {α : Type} (t : Nat) (g : α → BaseCom dim) :
    ∀ (L : List α) (C : BaseCom dim), ComFresh t C → (∀ x ∈ L, ComFresh t (g x)) →
      ComFresh t (L.foldl (fun C x ↦ Com.useq C (g x)) C)
  | [], _, hC, _ => hC
  | x :: L, C, hC, hL => fresh_foldl t g L _ ⟨hC, hL x (by simp)⟩
      (fun y hy ↦ hL y (List.mem_cons_of_mem _ hy))

theorem fresh_measurementCom (t M r : Nat) (P : PauliProduct) (hP : ∀ f ∈ P, f.qubit ≠ t)
    (hM : t ≠ M) (hr : t ≠ r) : ComFresh t (measurementCom dim M r P) := by
  have hpre : ComFresh t (basisPreCom dim P) :=
    fresh_foldl t _ P _ trivial (fun f hf ↦ fresh_pre t f.qubit f.kind (Ne.symm (hP f hf)))
  have hpost : ComFresh t (basisPostCom dim P) :=
    fresh_foldl t _ P _ trivial (fun f hf ↦ fresh_post t f.qubit f.kind (Ne.symm (hP f hf)))
  have hl : ∀ qs : List Nat, (∀ q ∈ qs, q ≠ t) → ComFresh t (ladderCom dim M qs) := by
    intro qs hqs
    refine fresh_foldl t _ qs _ trivial (fun q hq ↦ ?_)
    simp [ComFresh, BaseUCom.is_fresh, BaseUCom.CNOT, Ne.symm (hqs q hq), hM]
  have hq : ∀ q ∈ P.map PFactor.qubit, q ≠ t := by
    intro q hq
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
    exact hP f hf
  refine ⟨hpre, ⟨hl _ hq, ⟨hM, ?_, trivial⟩, hl _ (fun q h ↦ hq q (List.mem_reverse.mp h))⟩,
    hpost⟩
  simp [ComFresh, BaseUCom.is_fresh, BaseUCom.X, hr]

theorem fresh_quarterCommand (t A M rr r0 r1 : Nat) (P : PauliProduct) (F : BaseCom dim)
    (hP : ∀ f ∈ P, f.qubit ≠ t) (hA : t ≠ A) (hM : t ≠ M) (hrr : t ≠ rr) (h0 : t ≠ r0)
    (h1 : t ≠ r1) (hF : ComFresh t F) : ComFresh t (quarterCommand dim A M rr r0 r1 P F) := by
  refine ⟨⟨mzInto_fresh hA hrr, prepY_fresh hA⟩,
    fresh_measurementCom t M r0 _ ?_ hM h0,
    fresh_measurementCom t M r1 _ (by simp [Ne.symm hA]) hM h1,
    ⟨h0, hF, trivial⟩, ⟨h1, hF, trivial⟩⟩
  intro f hf
  rcases List.mem_append.mp hf with h | h
  · exact hP f h
  · simp only [List.mem_singleton] at h; subst h; exact Ne.symm hA

end FormalRV.QParamPPM.CczTeleport
