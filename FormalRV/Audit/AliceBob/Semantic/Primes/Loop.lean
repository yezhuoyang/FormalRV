import FormalRV.Audit.AliceBob.Semantic.Primes.Req
import FormalRV.Audit.AliceBob.Semantic.Primes.LoopCom
import FormalRV.Audit.AliceBob.Semantic.OnePrime.RowFinal

/-!
# The prime loop of `abPrimes` on the master family

This module runs the prime loop `abLoopC` on the master family: `ab_loop_inv` states that after the first
`n` primes, with their records forgotten, the state is the family of Gidney2025's loop labels `glab`
after `n` primes. It follows Gidney2025's `PrimesRow/PrimesLoop3` (`loop_inv`) and the input half of
`PrimesRow/PrimesLoop2` (`stage_in`).

Each prime is consumed through one statement only, the unit `abOnePrime` as a stage of the branch
invariant (`OnePrime.ab_op_stage`), at the prime's context `ck c u n` and under the unit's `requires`
that the loop's `requires` gives there (`ab_prime_req_unit`).

`ab_stage_in` reads the unit's input label `L0` at a loop label; the label is the master label with no
given record (`OnePrime.L0_eq`). The loop's members `PT`, its labels, the records `Bk` the primes forget,
and the output half `stage_out` are Gidney2025's.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.Primes

open scoped BigOperators ComplexOrder
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.PrimesFramed
open ResourceProof (gDefs)
open HoareDlogTables (Tables)
open HoareLoop3Coherent (BrInv)
open OnePrimeFramed (pW rs dAf wordsP L0)
open FormalRV.Audit.AliceBob.Semantic.OnePrime (ABNum)

/-- the prime's input label, read at a loop label, is the loop label -/
theorem ab_stage_in (TB : Tables) (u : String → Nat) (G : PGeo u) (k : Nat) (hk : k < u "P")
    (N : ABNum (vk u k)) (hp : 2 ≤ TB.pr (vk u k "i"))
    (x : Nat × Nat × Nat) (hy : x.2.1 < 2 ^ u "m") (q : Nat) (hq : q < u "dim") :
    L0 TB (vk u k) (dAf TB (vk u k))
        (bitWord (glab TB u k x) (u "dim"), wordsP (vk u k) (glab TB u k x)) q =
      glab TB u k x q := by
  rw [(words_mem TB u G k x hy).1, OnePrime.L0_eq TB (vk u k) N hp, oneLab_vk u k hk.le]
  by_cases hR : RegU u (u "cb" + k * pW u) (u "recBase" + k * rs u) q
  · exact labU_reg u _ _ _ _ _ _ _ _ _ _ (Nat.le_add_right _ _) (Nat.le_add_right _ _) hR
  · rw [labU_spect u _ _ _ _ _ _ q hR, testBit_bitWord _ _ _ hq]

section loop
variable (F : Nat) (c : Ctx) (TB : Tables) (u : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ))
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c)
  (hr : SProp'.holds gDefs (pFuel F u) c abprow.requires)
include hu ht hb hT hr

/-- after the first `n` primes the state is the family of the loop labels -/
theorem ab_loop_inv (a : Nat × Nat × Nat → ℂ) : ∀ n, n ≤ u "P" →
    BrInv [] (Bk u n) (PT u) (fun _ ↦ a) (fun _ ↦ glab TB u n)
      (c_eval (abLoopC TB u aenv tb n) (superOf (u "dim") (PT u) a (glab TB u 0))) := by
  have h1 := pFuel_pos F u
  have G := ab_p_geo (pFuel F u) h1 c u hu hr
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
      have hrn := ab_prime_req_unit F c u hu hr n hk
      have N := ab_prime_num (pFuel F u) h1 c u hu hr n hk
      have hp : 2 ≤ TB.pr (vk u n "i") :=
        (OnePrime.op_p _ (OnePrimeFramed.unitFuel_two _ _) (ck c u n) TB (vk u n) hvn hT hrn).1
      have hp1 : 1 < TB.pr n := by have := hp; rw [vk_i] at this; omega
      have S := OnePrime.ab_op_stage (F + 2 * (u "P" - n)) (ck c u n) TB (vk u n) aenv tb hvn
        ht hb hT hrn [] (Bk u n) (fun _ h ↦ absurd h List.not_mem_nil)
        (fun q hq ↦ (Bk_off u G n hk q hq).1) (fun _ _ _ h ↦ absurd h List.not_mem_nil)
        (fun q hq h ↦ (Bk_off u G n hk q hq).2 ((regP_vk u n hk.le q).mp h))
        (fun _ h ↦ absurd h List.not_mem_nil) (PT u) (fun _ ↦ a) (fun _ ↦ glab TB u n) _ I
        (fun _ _ x hx ↦ by
          obtain ⟨-, hy, -⟩ := (mem_PT u x).mp hx
          exact ⟨(words_mem TB u G n x hy).2,
            fun q hq ↦ ab_stage_in TB u G n hk N hp x hy q hq⟩)
      rw [abLoopC_succ]
      exact HoareLoop3Coherent.brInv_congr S (fun _ h ↦ absurd h List.not_mem_nil)
        (fun _ _ _ _ ↦ rfl) (fun _ _ x hx q hq ↦ by
          obtain ⟨-, hy, -⟩ := (mem_PT u x).mp hx
          exact stage_out TB u G n hk hp1 x hy q hq)

end loop

#verify_clean ab_stage_in
#verify_clean ab_loop_inv

end FormalRV.Audit.AliceBob.Semantic.Primes
