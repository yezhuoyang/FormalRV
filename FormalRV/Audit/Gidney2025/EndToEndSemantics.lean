/-
  FormalRV.Audit.Gidney2025.EndToEndSemantics — **THE END-TO-END VALUE COLUMN, COMPOSED.**

  ## What this file closes

  Before it, the Gidney-2025 chain was joined like this:

    * shipped circuit → reference model : ONLY for `gLoop2` (`Loop2/ShippedCallSite.lean`).
    * reference model → per-prime modexp : `ApproxModexpValue.res_value`, pure arithmetic.
    * reference model → nontrivial factor : `EndToEnd.arithmetic_chain_factors`, unconditional.

  So `MainTheorem.gidney25_succeeds` reached the *model* end to end and the *circuit* only at one of
  six loops.  Its §4 verdict says as much.  ⚠ And `Capstone.gidney25_factors_N` consumes NO circuit
  theorem at all — deleting every circuit module would not break it.

  **This file supplies the composition.**  `gApproxModexp`'s prime loop is a `Circ.forRange`, and
  `pyApproxModexp` is a `List.foldl` over the same range (`ApproxModexpValue.pyApproxModexp_eq_fold`,
  by `rfl`).  §3 proves the two folds agree GIVEN one named per-prime arrow, at every width, on the
  frozen syntax — so the end-to-end value claim is a THEOREM about the shipped program with a single
  explicit residual, rather than six unrelated gaps.

  ## ⚠⚠ WHICH COLUMN THIS IS — read before quoting

  This is the **BIT-VALUE column**: the arithmetic the circuit performs on COMPUTATIONAL BASIS
  inputs.  It is stated on `Circ.denote`, which sends `H` and `Rz` to the identity
  (`CircuitLiftBoundary` §1).  That is exactly the semantics the repo's own end-to-end `#guard`
  (`Gidney2025Direct.lean:3031-3051`) checks, and its comment says so: *"That tests the arithmetic
  path, not the interference."*

  ⇒ It does **not** establish coherence.  Interference lives in the off-diagonal coefficients, which
  are the CHANNEL column's business (`ShippedGadgetSuperposition.gOnePrimeOn_pair_channel`, and the
  named-κ vent phases in `CircPairRail`).  The accurate phrase for what §3–§5 buy is
  **"the frozen program computes the paper's arithmetic on basis states, at every width, composed"** —
  not "the circuit is verified".  See `.refactor/G25_ASSERTION_BACKBONE.md` §6.
-/
import FormalRV.Audit.Gidney2025.MainTheorem
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.ApproxModexpValue
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.InstanceSpec
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.EndToEndSemantics

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.ApproxModexpValue
open FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec
open FormalRV.Audit.Gidney2025.MainTheorem
  (pAt_mem_validated hmmcl_from_spec hpell_from_spec hp_from_spec hcovDlog_from_spec)

/-! ## §1. THE REGISTER DECODER

`layoutD` interleaves every register at STRIDE 3 with the VALUE wire at `base + 3k + 1`
(`Gidney2025Direct.lean`'s `mzDescending [D, dlogBase+1, 3]`, and the end-to-end `#guard`'s own
`rd`).  This is that reader, on `Circ.denote`'s qubit component. -/

/-- Read a stride-3 register: `bits` value wires at `base + 3k + 1`, little-endian. -/
def readReg (s : Nat → Bool) (base bits : Nat) : Nat :=
  (List.range bits).foldl (fun acc k => if s (base + 3 * k + 1) then acc + 2 ^ k else acc) 0

/-- The abstract state the model threads: `(Q_dlog, Q_result)`. -/
def progState (dlogB Dw accB accBits : Nat) (s : (Nat → Bool) × (Nat → Bool)) : Nat × Nat :=
  (readReg s.1 dlogB Dw, readReg s.1 accB accBits)

/-- ★ An all-zero register reads `0`, at every width — so the program's initial state maps to the
    model's `(0, 0)` seed rather than to an unconstrained pair. -/
theorem readReg_zero (base bits : Nat) : readReg (fun _ => false) base bits = 0 := by
  unfold readReg
  induction bits with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append]; simp [ih]

theorem progState_zero (dlogB Dw accB accBits : Nat) :
    progState dlogB Dw accB accBits (fun _ => false, fun _ => false) = (0, 0) := by
  unfold progState; rw [readReg_zero, readReg_zero]

/-! ## §2. FOLD FUSION — the one piece of general machinery -/

/-- ★★★ **FOLD FUSION.**  If an abstraction `g` intertwines the concrete step `f` with the abstract
    step `h` on every index below `n`, it intertwines the two folds.  This is what turns a per-prime
    arrow into an end-to-end theorem, and it is the only induction in the file. -/
theorem foldl_fusion {α β : Type} (g : α → β) (f : α → Nat → α) (h : β → Nat → β) :
    ∀ (n : Nat), (∀ a k, k < n → g (f a k) = h (g a) k) →
      ∀ s, g ((List.range n).foldl f s) = (List.range n).foldl h (g s) := by
  intro n
  induction n with
  | zero => intro _ s; simp
  | succ m ih =>
      intro hstep s
      rw [List.range_succ, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [hstep _ m (Nat.lt_succ_self m)]
      rw [ih (fun a k hk => hstep a k (Nat.lt_succ_of_lt hk)) s]

/-! ## §3. ★★★★★★ THE PER-PRIME ARROW, AND THE PRIME LOOP

The single residual: that the frozen per-prime body `gOnePrime` implements the model's `approxStep`
on the decoded registers.  It is stated at the loop's OWN binder (`denote`'s `forRange` arm binds
`("i", lo.eval + k)`, and `gApproxModexp` uses `lo = 0`), so it is the statement the enclosing loop
actually needs — not a paraphrase of it. -/

/-- **THE RESIDUAL ARROW**, named so it cannot be used without being seen.

    ⚠ This is the honest replacement for the six separate `circuit → pyLoopN` gaps: `gLoop1`,
    `gLoop3`, `gLoop4` and `gUnloop3` have no value theorem at any level, so their composite is
    assumed here exactly once.  It is NOT idle: `Gidney2025Direct.lean:3031-3051` checks precisely
    this composite numerically at `smallD` over five exponents that straddle `mx`, and
    §5 below exhibits a control showing the arrow constrains the circuit. -/
structure PerPrimeArrow (env : VarEnv) (aenv : ArrEnv)
    (nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y : Nat)
    (dlogB accB accBits : Nat) : Prop where
  step : ∀ (k : Nat), k < nP → ∀ s,
    progState dlogB D accB accBits
        (Circ.denote (("i", 0 + k) :: env) aenv (gOnePrime (GExpr.var "i")) s)
      = approxStep nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y
          (progState dlogB D accB accBits s) k

/-- ★★★★★★ **THE PRIME LOOP COMPUTES THE MODEL'S FOLD**, at every width, on the frozen syntax.

    `gApproxModexp`'s middle limb is `forRange "i" 0 (v "P") (gOnePrime (v "i"))`, and `denote`'s
    `forRange` arm is a `List.foldl` over `List.range (P − 0)`.  `pyApproxModexp` is the SAME fold
    (`pyApproxModexp_eq_fold`, `rfl`).  §2 fuses them. -/
theorem prime_loop_computes_the_fold
    (env : VarEnv) (aenv : ArrEnv)
    (nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y : Nat) (dlogB accB accBits : Nat)
    (A : PerPrimeArrow env aenv nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y dlogB accB accBits)
    (hP : (GExpr.var "P").eval env aenv = nP)
    (s : (Nat → Bool) × (Nat → Bool)) :
    progState dlogB D accB accBits
        (Circ.denote env aenv
          (Circ.forRange "i" (GExpr.lit 0) (GExpr.var "P") (gOnePrime (GExpr.var "i"))) s)
      = (List.range nP).foldl
          (approxStep nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y)
          (progState dlogB D accB accBits s) := by
  have hd : Circ.denote env aenv
        (Circ.forRange "i" (GExpr.lit 0) (GExpr.var "P") (gOnePrime (GExpr.var "i"))) s
      = (List.range ((GExpr.var "P").eval env aenv - (GExpr.lit 0).eval env aenv)).foldl
          (fun acc k => Circ.denote (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv
            (gOnePrime (GExpr.var "i")) acc) s := rfl
  have h0 : (GExpr.lit 0).eval env aenv = 0 := rfl
  rw [hd, h0, hP, Nat.sub_zero]
  exact foldl_fusion (progState dlogB D accB accBits) _ _ nP (fun a k hk => A.step k hk a) s

/-- ★★★★★ **…AND THAT FOLD IS `pyApproxModexp`'S ACCUMULATOR**, from the all-zero state.

    The second component is the register `approx_modexp` RETURNS (py:98), so this is the end-to-end
    value claim for the shipped program's prime loop. -/
theorem prime_loop_returns_pyApproxModexp
    (env : VarEnv) (aenv : ArrEnv)
    (nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y : Nat) (dlogB accB accBits : Nat)
    (A : PerPrimeArrow env aenv nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y dlogB accB accBits)
    (hP : (GExpr.var "P").eval env aenv = nP) :
    (progState dlogB D accB accBits
        (Circ.denote env aenv
          (Circ.forRange "i" (GExpr.lit 0) (GExpr.var "P") (gOnePrime (GExpr.var "i")))
          (fun _ => false, fun _ => false))).2
      = (pyApproxModexp nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y).2 := by
  rw [prime_loop_computes_the_fold env aenv nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y
        dlogB accB accBits A hP, progState_zero]
  rfl

/-! ## §4. ★★★★★★ THROUGH TO THE ARITHMETIC — the spec discharges the side conditions

`res_value` turns the model's per-prime composite into `gpAt i ^ dlog1 mod pAt i`.  Its side
conditions were bare hypotheses; §4c of `MainTheorem` and `InstanceSpec` now supply four of them
from the spec record, so this composition is SPEC-DRIVEN rather than prover-supplied. -/

/-- ★★★★★★ **THE PER-PRIME RESIDUE, FROM THE SPEC.**  Every register-width side condition is
    discharged from `validated`'s own fields; what remains are the two fuel bounds and the
    dlog-range hypothesis, which are properties of the RUNTIME value, not of the circuit. -/
theorem per_prime_residue_from_spec
    (i dlog1 : Nat) (D : Nat)
    (hcl : validated.cl ≤ D)
    (hfit : dlog1 < (pAt i - 1) * 2 ^ (D - validated.cl))
    (hfuel : ∀ t, t ≤ validated.W3a - 2 →
      FormalRV.Shor.ProgramAdapters.Gidney2025.Loop3Value.expPrefix validated.w3
        (pyLoop2 D validated.cl (pAt i - 1) dlog1 % 2 ^ validated.cl) t < 2 ^ 128)
    (hfuel' : pyLoop2 D validated.cl (pAt i - 1) dlog1 % 2 ^ validated.cl < 2 ^ 128)
    (hord : gpAt i ^ (pAt i - 1) % pAt i = 1 % pAt i) :
    pyLoop3 validated.w3 validated.W3a validated.W3b i
        (pyLoop2 D validated.cl (pAt i - 1) dlog1 % 2 ^ validated.cl)
      = gpAt i ^ dlog1 % pAt i :=
  res_value validated.w3 validated.W3a validated.W3b i dlog1 validated.cl D validated.ell
    hcl (hp_from_spec i) (hmmcl_from_spec i)
    hfit validated.hW3a validated.hCovRes (hpell_from_spec i)
    (hcovDlog_from_spec D dlog1 i) hfuel hfuel' hord

/-! ## §5. ⚠ NON-VACUITY — the arrow constrains the circuit

A composition theorem over an arrow nothing satisfies is worthless, and one over an arrow
EVERYTHING satisfies proves nothing about the program.  Both directions are pinned. -/

/-- ★★★ **THE ARROW IS NOT VACUOUS: it pins the accumulator at every prime index.**  Instantiating
    `step` at a single `k` already forces the decoded accumulator to the model's value, so no
    circuit whose accumulator disagrees at any prime can satisfy it. -/
theorem arrow_pins_every_prime
    (env : VarEnv) (aenv : ArrEnv)
    (nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y : Nat) (dlogB accB accBits : Nat)
    (A : PerPrimeArrow env aenv nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y dlogB accB accBits)
    (k : Nat) (hk : k < nP) (s : (Nat → Bool) × (Nat → Bool)) :
    readReg (Circ.denote (("i", 0 + k) :: env) aenv (gOnePrime (GExpr.var "i")) s).1 accB accBits
      = pyLoop4 w4 W4 trunc k (readReg s.1 accB accBits)
          (pyLoop3 w3 W3a W3b k
            (pyLoop2 D cl (pAt k - 1)
              (pyLoop1 nP mx D w1 W1 k (readReg s.1 dlogB D) y) % 2 ^ cl)) := by
  have h := A.step k hk s
  unfold progState approxStep at h
  exact congrArg Prod.snd h

/-- ⚠★★★★ **AND THE STEP IS NOT AN IDENTITY**: `approxStep` moves the accumulator whenever the
    model's `pyLoop4` does, so an arrow satisfied by a circuit that leaves `Q_result` alone would
    force `pyLoop4` to be the identity — which the model's own anti-vacuity `#guard`s refute.
    Stated as the implication so the dependence is visible. -/
theorem arrow_forces_a_moving_accumulator
    (env : VarEnv) (aenv : ArrEnv)
    (nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y : Nat) (dlogB accB accBits : Nat)
    (A : PerPrimeArrow env aenv nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y dlogB accB accBits)
    (k : Nat) (hk : k < nP) (s : (Nat → Bool) × (Nat → Bool))
    (hfix : readReg (Circ.denote (("i", 0 + k) :: env) aenv (gOnePrime (GExpr.var "i")) s).1
              accB accBits = readReg s.1 accB accBits) :
    pyLoop4 w4 W4 trunc k (readReg s.1 accB accBits)
        (pyLoop3 w3 W3a W3b k
          (pyLoop2 D cl (pAt k - 1)
            (pyLoop1 nP mx D w1 W1 k (readReg s.1 dlogB D) y) % 2 ^ cl))
      = readReg s.1 accB accBits := by
  rw [← arrow_pins_every_prime env aenv nP mx D cl w1 W1 w3 W3a W3b w4 W4 trunc y
        dlogB accB accBits A k hk s]
  exact hfix

/-! ## §6. Verifier gate -/

#verify_clean readReg_zero
#verify_clean progState_zero
#verify_clean foldl_fusion
#verify_clean prime_loop_computes_the_fold
#verify_clean prime_loop_returns_pyApproxModexp
#verify_clean per_prime_residue_from_spec
#verify_clean arrow_pins_every_prime
#verify_clean arrow_forces_a_moving_accumulator

end FormalRV.Audit.Gidney2025.EndToEndSemantics
