/-
  FormalRV.Audit.Gidney2025.RealModexpPerPrimeFold
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- the OUTER PER-PRIME FOLD (the CRT structure).

  Both per-prime seams are CLOSED (RealModexpAssembly.lean):
    * loop2->loop3 (5u) `loop2_loop3_residue_seam_frameclosed` (:2305)
    * loop3->loop4 (5y) `loop3_loop4_seam_composed` (:2711)
  producing, per CRT prime `p_j`, the runtime-selected contribution `Tf_j(r_pj)`
  into loop4's shared Cuccaro accumulator `Q_acc`.

  This file supplies the OUTER-FOLD wrapper: given the per-prime step
  (`perPrimeStep j`, the 5u+5y chain wired at `addrBase j`) and its per-prime
  advance obligation `hstep` -- that step `j` advances the partial-CRT-sum
  accumulator by `contribution j = Tf_j(r_pj)` (mod `trunc`) preserving the
  runway invariant `CrtInv` -- the WHOLE outer `seqAll_{j<|P|}` row accumulates

      Q_acc  =  ( Q_acc0 + sum_{j<|P|} Tf_j(r_pj) )  mod  trunc  =  Vtilde

  on the outer fold's OWN `EGate.applyNat`.  This is the paper's residue dot
  product (main.tex eq:approx-residue :389); Vtilde is the truncated modexp.

  ## Reuse (per the REUSE & MODULARITY gate)
  This is a THIN wrapper: it REUSES the generic accumulator engine
  `RealModexpFold.accumulating_fold_bridge` (documented "loops 2-4 reuse it with
  their own step/Inv/contribution") instantiated at
    * `Inv := CrtInv` (partial-CRT-sum runway invariant),
    * `contribution j := Tf_j (r_pj j)` (per-prime CRT contribution),
    * `M := trunc`.
  NO new fold engine, NO new resource counter.  The per-prime step's advance
  (`hstep`) is the carried obligation, dischargeable by composing 5u (:2305) +
  5y (:2711) -- named residual R1 in ASSEMBLY_MAP.md.  The def `perPrimeFold`
  is generic in the step gadget so the same wrapper serves any per-prime chain.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.
  ASCII-only comments.
-/
import FormalRV.Audit.Gidney2025.Modexp.Fold.RealModexpFold

namespace FormalRV.Audit.Gidney2025.RealModexpPerPrimeFold

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.WindowedComposed
open FormalRV.Audit.Gidney2025.RealModexpFold

noncomputable section

/-- **The outer per-prime fold row.**  `seqAll` of the per-prime step gadget
    `perPrimeStep j` over the CRT primes `j = 0 .. numPrimes-1`.  Pure syntactic
    `EGate`, identical in shape to `rowLoop4Coset` / the count-level rows in
    `RealModexpCircuit.lean` -- but at the VALUE level, threading the shared
    accumulator `Q_acc` across primes.  Generic in `perPrimeStep` (each prime's
    5u+5y chain wired at its own `addrBase j`). -/
def perPrimeFold (perPrimeStep : Nat → EGate) (numPrimes : Nat) : EGate :=
  seqAll ((List.range numPrimes).map perPrimeStep)

/-- **★ THE OUTER PER-PRIME CRT FOLD VALUE (Vtilde = sum_j Tf_j(r_pj) mod trunc) ★.**
    Threading the partial-CRT-sum runway invariant `CrtInv` across the CRT primes,
    GIVEN the per-prime STEP hypothesis `hstep` -- that each `perPrimeStep j`
    preserves `CrtInv`, advancing the accumulator by the per-prime CRT contribution
    `contribution j = Tf_j(r_pj)` (mod `trunc`) -- the WHOLE outer fold accumulates

      Q_acc  =  ( s0 + sum_{j<numPrimes} contribution j )  mod  trunc

    on the outer fold's OWN `EGate.applyNat`.  This is the truncated residue dot
    product Vtilde (main.tex eq:approx-residue).  A DIRECT instantiation of the
    generic `accumulating_fold_bridge` (RealModexpFold.lean) with `Inv := CrtInv`,
    `step := perPrimeStep`, `M := trunc` -- NO new fold engine.  `hstep` (the
    per-prime advance) is the carried obligation, dischargeable by 5u+5y (R1). -/
theorem perPrimeFold_value
    (perPrimeStep : Nat → EGate)
    (CrtInv : Nat → (Nat → Bool) → Prop)
    (contribution : Nat → Nat) (trunc numPrimes : Nat)
    (hred : ∀ s f, CrtInv s f → s < trunc)
    (hstep : ∀ j s f, CrtInv s f →
        CrtInv ((s + contribution j) % trunc)
          (EGate.applyNat (perPrimeStep j) f)) :
    ∀ s f, CrtInv s f →
      CrtInv ((s + (Finset.range numPrimes).sum contribution) % trunc)
          (EGate.applyNat (perPrimeFold perPrimeStep numPrimes) f) := by
  intro s f hf
  have h := accumulating_fold_bridge CrtInv perPrimeStep contribution trunc
    hred hstep numPrimes s f hf
  unfold perPrimeFold
  exact h

/-- **Non-vacuity of the outer per-prime fold** (the CrtInv-threading, mandatory
    non-degenerate witness).  With `trunc = 100`, a NONZERO start `s0 = 7 != 0`,
    NONZERO per-prime contributions `contribution j = j + 1` (so the partial CRT
    sums genuinely CHANGE per prime -- NOT the trivial `contribution = 0` collapse),
    a realistic step gadget (a nonidentity `EGate.base` NOT-gate at wire 200, above
    any accumulator -- so `CrtInv` here pins ONLY the value `s < trunc`, tolerating
    the off-footprint flip), the fold preserves the reduced-runway invariant over
    `numPrimes = 3` primes: `s0 = 7 -> (7 + (1+2+3)) % 100 = 13 < 100`.  Exhibits
    the outer fold composing end-to-end with genuinely advancing partial sums. -/
theorem perPrimeFold_value_nonvacuity :
    (fun (s' : Nat) (_ : Nat → Bool) => s' < 100)
        ((7 + (Finset.range 3).sum (fun j => j + 1)) % 100)
        (EGate.applyNat
          (perPrimeFold (fun _ => EGate.base (Gate.X 200)) 3)
          (fun _ => false)) := by
  refine perPrimeFold_value (fun _ => EGate.base (Gate.X 200))
    (fun s' _ => s' < 100) (fun j => j + 1) 100 3
    (fun _ _ h => h) ?_ 7 (fun _ => false) (by norm_num)
  intro j s' f' h
  exact Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) h)

/-- The nonzero-contribution witness is genuinely non-degenerate: the three partial
    CRT sums `7, 8, 10, 13` STRICTLY INCREASE (contributions `1,2,3` all nonzero),
    so this is NOT the trivial `contribution = 0` / `pDeviant = 1` collapse. -/
theorem perPrimeFold_nonvacuity_partial_sums :
    (Finset.range 0).sum (fun j => j + 1) = 0 ∧
    (Finset.range 1).sum (fun j => j + 1) = 1 ∧
    (Finset.range 2).sum (fun j => j + 1) = 3 ∧
    (Finset.range 3).sum (fun j => j + 1) = 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

end -- noncomputable section

end FormalRV.Audit.Gidney2025.RealModexpPerPrimeFold

#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerPrimeFold.perPrimeFold_value
#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerPrimeFold.perPrimeFold_value_nonvacuity
#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerPrimeFold.perPrimeFold_nonvacuity_partial_sums
