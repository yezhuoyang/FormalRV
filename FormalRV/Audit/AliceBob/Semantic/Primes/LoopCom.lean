import FormalRV.Audit.AliceBob.Semantic.OnePrime.BodyCom
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.PrimesRow.PrimesLoop3

/-!
# The lowered loop of `abPrimes`

`abPrimes` calls `abOnePrime(i, cb + i·width)` for every prime `i < P`. This module names the
command the loop lowers to: `abLoopC TB u aenv tb n`, the lowered bodies `abBodyR` of the first `n`
primes in sequence, each at the valuation `vk u k` of Gidney2025's prime loop (the loop's values
with `i = k` and the prime's record base). `abLoopC_succ` unfolds one more prime.

It is Gidney2025's `loopC` with `abBodyR` in place of `bodyR`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.AliceBob.Semantic.Primes

open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.PrimesFramed
open FormalRV.Audit.AliceBob.Semantic.OnePrime (abBodyR)
open HoareDlogTables (Tables)
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang (ArrEnv)

/-- the first `n` primes' lowered bodies in sequence -/
noncomputable def abLoopC (TB : Tables) (u : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (n : Nat) : BaseCom (u "dim") :=
  (List.range n).foldl (fun C k ↦ Com.useq C (abBodyR TB (vk u k) aenv tb : BaseCom (u "dim")))
    Com.cskip

theorem abLoopC_succ (TB : Tables) (u : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) (n : Nat)
    (ρ : DensityMat (u "dim")) :
    c_eval (abLoopC TB u aenv tb (n + 1)) ρ =
      c_eval (abBodyR TB (vk u n) aenv tb : BaseCom (u "dim"))
        (c_eval (abLoopC TB u aenv tb n) ρ) := by
  simp only [abLoopC, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
    c_eval_useq]
  rfl

#verify_clean abLoopC_succ

end FormalRV.Audit.AliceBob.Semantic.Primes
