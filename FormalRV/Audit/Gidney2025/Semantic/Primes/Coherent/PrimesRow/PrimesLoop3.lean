import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.PrimesRow.PrimesLoop2

/-!
# The prime loop on the master family

This module runs the prime loop on the master family: `loop_inv` states that after the first `n` primes
(`loopC`, their lowered bodies in sequence), with their records forgotten, the state is the family of the
loop labels after `n` primes. Each prime is consumed through its framed pair rows only.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.PrimesFramed

open scoped BigOperators ComplexOrder
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs)
open HoareDlogTables (Tables)
open HoareLoop3Coherent (BrInv)
open OnePrimeFramed (oprow bodyR)

/-- the loop's members -/
def PT (u : String → Nat) : Finset (Nat × Nat × Nat) :=
  Finset.range (2 ^ u "dim") ×ˢ (Finset.range (2 ^ u "m") ×ˢ Finset.range (2 ^ u "maskBits"))

theorem mem_PT (u : String → Nat) (x : Nat × Nat × Nat) :
    x ∈ PT u ↔ x.1 < 2 ^ u "dim" ∧ x.2.1 < 2 ^ u "m" ∧ x.2.2 < 2 ^ u "maskBits" := by
  simp [PT]

/-- the first `n` primes' lowered bodies in sequence -/
noncomputable def loopC (TB : Tables) (u : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) (n : Nat) :
    BaseCom (u "dim") :=
  (List.range n).foldl (fun C k ↦ Com.useq C (bodyR TB (vk u k) aenv tb : BaseCom (u "dim")))
    Com.cskip

theorem loopC_succ (TB : Tables) (u : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) (n : Nat)
    (ρ : DensityMat (u "dim")) :
    c_eval (loopC TB u aenv tb (n + 1)) ρ =
      c_eval (bodyR TB (vk u n) aenv tb : BaseCom (u "dim")) (c_eval (loopC TB u aenv tb n) ρ) := by
  simp only [loopC, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
    c_eval_useq]
  rfl

theorem pFuel_pos (F : Nat) (u : String → Nat) : 1 ≤ pFuel F u := by unfold pFuel; omega

section loop
variable (F : Nat) (c : Ctx) (TB : Tables) (u : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ))
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c)
  (hr : SProp'.holds gDefs (pFuel F u) c prow.requires)
include hu ht hb hT hr

/-- after the first `n` primes the state is the family of the loop labels -/
theorem loop_inv (a : Nat × Nat × Nat → ℂ) : ∀ n, n ≤ u "P" →
    BrInv [] (Bk u n) (PT u) (fun _ ↦ a) (fun _ ↦ glab TB u n)
      (c_eval (loopC TB u aenv tb n) (superOf (u "dim") (PT u) a (glab TB u 0))) := by
  have h1 := pFuel_pos F u
  have G := p_geo (pFuel F u) h1 c u hu hr
  intro n
  induction n with
  | zero =>
      intro _
      exact HoareLoop3Coherent.brInv_input _ _ _
  | succ n ih =>
      intro hn
      have hk : n < u "P" := by omega
      have I := ih (by omega)
      have hvn := ck_values c u hu n
      have hrn : SProp'.holds gDefs (OnePrimeFramed.unitFuel (F + 2 * (u "P" - n)) (vk u n))
          (ck c u n) oprow.requires := by
        rw [unit_fuel_k F u n hk.le]
        exact prime_req (pFuel F u) h1 c u hu hr n hk
      have N := OnePrimeFramed.unit_num _ (ck c u n) (vk u n) hvn hrn
      have hp := (OnePrimeFramed.op_p _ (OnePrimeFramed.unitFuel_two _ _) (ck c u n) TB (vk u n)
        hvn hT hrn).1
      have hp1 : 1 < TB.pr n := by have := hp; rw [vk_i] at this; omega
      have S := OnePrimeFramed.op_stage (F + 2 * (u "P" - n)) (ck c u n) TB (vk u n) aenv tb hvn
        ht hb hT hrn [] (Bk u n) (fun _ h ↦ absurd h List.not_mem_nil)
        (fun q hq ↦ (Bk_off u G n hk q hq).1) (fun _ _ _ h ↦ absurd h List.not_mem_nil)
        (fun q hq h ↦ (Bk_off u G n hk q hq).2 ((regP_vk u n hk.le q).mp h))
        (fun _ h ↦ absurd h List.not_mem_nil) (PT u) (fun _ ↦ a) (fun _ ↦ glab TB u n) _ I
        (fun _ _ x hx ↦ by
          obtain ⟨-, hy, -⟩ := (mem_PT u x).mp hx
          exact ⟨(words_mem TB u G n x hy).2,
            fun q hq ↦ stage_in TB u G n hk N hp x hy q hq⟩)
      rw [loopC_succ]
      exact FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr S (fun _ h ↦ absurd h List.not_mem_nil)
        (fun _ _ _ _ ↦ rfl) (fun _ _ x hx q hq ↦ by
          obtain ⟨-, hy, -⟩ := (mem_PT u x).mp hx
          exact stage_out TB u G n hk hp1 x hy q hq)

end loop

end FormalRV.Audit.Gidney2025.PrimesFramed
