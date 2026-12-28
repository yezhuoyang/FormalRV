import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.MulInPlace

/-!
# Record-index binders and the states a full-state `assumes` admits

This module handles a row that opens with a bounded binder read only by its `outcomes` (the record
index of a fair-coin claim): its `Block` is the α-row at each value of the binder (`block_idx`). It
also shows that a state meeting a full-state `assumes` column is that column's superposition
(`fullKet_state`, `fullKet_holds`), with the reindexing lemmas `wordKet_reindex` and
`fibres_of_maps`.
-/

set_option autoImplicit false

/-! ## A leading record-index binder, and the state a full-state `assumes` admits

A row may open with a bounded binder that only its `outcomes` reads (the record index of a
fair-coin claim). Its `Block` is the α-row at each value of the binder (`block_idx`). A state
meeting a full-state `assumes` column is that column's superposition (`fullKet_state`). -/

namespace FormalRV.Audit.GidneyEkera2021.WordContract

open FormalRV.Audit.Shared.WordContract
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open Matrix

theorem block_idx {b : SpecBlock} {de : DefEnv} {fuel dim : Nat} {c : Ctx} {C : BaseCom dim}
    {i : String} {B : SExpr} (hb : b.binders = [(i, some B), ("α", none)]) :
    Block b de fuel c dim C ↔ ∀ j : Nat, j < toN (SExpr.evalF de fuel c B) →
      Block { b with binders := [("α", none)] } de fuel (c.withVar i (j : ℂ)) dim C := by
  unfold Block
  rw [hb]
  exact Iff.rfl

theorem fullKet_state (de : DefEnv) (fuel dim : Nat) (c : Ctx) (a : Nat → ℂ) (P : SExpr)
    (p : Nat → Nat) (hd : c.lookupVar "dim" = (dim : ℂ))
    (hP : ∀ z : Nat, SExpr.evalF de fuel ((ampCtx c a).withVar "z" (z : ℂ)) P = (p z : ℂ))
    (ρ : DensityMat dim)
    (h : AssertionHolds de fuel (ampCtx c a) dim (some { ket := fullKet P }) ρ) :
    ρ = wordKet dim p a * (wordKet dim p a)ᴴ := by
  have hd' : (ampCtx c a).lookupVar "dim" = (dim : ℂ) := hd
  have hin := fullKet_toVec de fuel dim (ampCtx c a) P p hd' hP
  simp only [ampCtx_amp] at hin
  have hs : satisfiesKetStab de fuel (ampCtx c a) dim (fullKet P) ρ := h
  rw [(satisfiesKetStab_eq_full de fuel _ dim _ ρ (fullKet_wires de fuel dim _ P hd')).mp hs, hin]
  rfl

theorem fullKet_holds (de : DefEnv) (fuel dim : Nat) (c : Ctx) (a : Nat → ℂ) (P : SExpr)
    (p : Nat → Nat) (hd : c.lookupVar "dim" = (dim : ℂ))
    (hP : ∀ z : Nat, SExpr.evalF de fuel ((ampCtx c a).withVar "z" (z : ℂ)) P = (p z : ℂ)) :
    AssertionHolds de fuel (ampCtx c a) dim (some { ket := fullKet P })
      (wordKet dim p a * (wordKet dim p a)ᴴ) := by
  have hd' : (ampCtx c a).lookupVar "dim" = (dim : ℂ) := hd
  have hin := fullKet_toVec de fuel dim (ampCtx c a) P p hd' hP
  simp only [ampCtx_amp] at hin
  show satisfiesKetStab de fuel (ampCtx c a) dim (fullKet P) _
  apply (satisfiesKetStab_eq_full de fuel _ dim _ _ (fullKet_wires de fuel dim _ P hd')).mpr
  rw [hin]
  rfl

/-- a superposition over one word map, read as a superposition over a map that fixes its
words: the amplitudes of each word summed -/
theorem wordKet_reindex (dim : Nat) (P U : Nat → Nat) (β : Nat → ℂ)
    (hU : ∀ z, z < 2 ^ dim → U z < 2 ^ dim) (hfix : ∀ z, z < 2 ^ dim → P (U z) = U z) :
    wordKet dim P (fun y ↦ ∑ z ∈ Finset.range (2 ^ dim), if U z = y then β z else 0) =
      wordKet dim U β := by
  show ∑ y ∈ Finset.range (2 ^ dim),
      (∑ z ∈ Finset.range (2 ^ dim), if U z = y then β z else 0) • word dim (P y) =
    ∑ z ∈ Finset.range (2 ^ dim), β z • word dim (U z)
  simp only [Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z hz ↦ ?_)
  rw [Finset.sum_ite_eq (Finset.range (2 ^ dim)) (U z) (fun y ↦ β z • word dim (P y)),
    ite_eq_left (Finset.mem_range.mpr (hU z (Finset.mem_range.mp hz))),
    hfix z (Finset.mem_range.mp hz)]

/-- two word maps, each a function of the other, have the same fibres -/
theorem fibres_of_maps {p q : Nat → Nat} (F G : Nat → Nat) (hp : ∀ z, p z = F (q z))
    (hq : ∀ z, q z = G (p z)) (z z' : Nat) : p z = p z' ↔ q z = q z' :=
  ⟨fun h ↦ by rw [hq z, hq z', h], fun h ↦ by rw [hp z, hp z', h]⟩

#verify_clean block_idx
#verify_clean fullKet_state
#verify_clean fullKet_holds
#verify_clean wordKet_reindex

end FormalRV.Audit.GidneyEkera2021.WordContract
