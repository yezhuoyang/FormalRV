/-
  FormalRV.Shor.ProgramAdapters.GE2021.Readout.Functional
  ───────────────────────────────────────────────────────
  CERTIFICATE tier.  THE CROSS-IR COLUMN for the GE2021 readout — and the first ∀-parameter
  cross-IR statement about any gadget in the exponent arm.

  ## What is proved

  1. `readoutAt_mzFragment` — the readout is inside `CircEGateBridge`'s measured fragment, at ALL
     parameters (not at one instantiation).
  2. `toEGate_readoutAt` — its `EGate` image is exactly the `mzSweep` accumulator: `width`
     measure-and-resets from `base` upward.  This is the first consumer of
     `CircEGateBridge.toEGate_forRange_fixed`, which did not exist before this session and is what
     makes the statement parametric rather than per-tuple.
  3. `readoutAt_denote_eq_toEGate` / `readoutAt_bridged` — the payoff: the program language's
     `denote` acts on the qubit register exactly as the repo's measured `EGate` IR does, at every
     environment, array environment and state.
  4. `mzSweep_clears` — what the `EGate` side actually does: every wire in `[base, base+width)`
     ends at `false`.  This is the content the bridge exists to transport, and it is proved by
     induction on the width, so it holds at RSA scale and not only at the toy configuration.

  ## The one hypothesis, and why it is not bookkeeping

  `hbase : ∀ k, baseE.eval (("i", 0 + k) :: env) aenv = base` says the base expression does not
  read the loop binder.  It is needed because `baseE` is an arbitrary `GExpr` here, and a caller
  could pass `.var "i"` — at which the theorem's conclusion would be false.  At the shipped
  spelling it closes by `rfl`, which §3 exhibits.

  ## Scope — stated on the QUBIT component only

  `Circ.mz` DIRTIES the classical register (it writes the pre-measurement value into a classical
  bit), and `EGate` has nothing to compare that against, so the bridge is stated on `.1`.  That is
  `CircEGateBridge`'s scope, inherited unchanged; it is not weakened or hidden here.  In particular
  **nothing below says what the readout MEASURES** — the decoded value is the accumulator's
  contents, and that is Arm A's semantics column, which does not exist.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Readout.Bodies
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircEGateBridge

namespace FormalRV.Shor.ProgramAdapters.GE2021ReadoutFunctional

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework (Gate)
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.ProgramAdapters.GE2021ReadoutBodies
open FormalRV.Shor.ProgramAdapters.CircEGateBridge

set_option autoImplicit false

/-! ## §1. The fragment membership -/

/-- **★ The readout is inside the measured fragment, at ALL parameters.**  `mzFragment` is
structural — it never evaluates a `GExpr` — so this is `∀ widthE baseE`, unlike the existing
`segProg_mzFragment`, which is one `by decide` at one configuration. -/
theorem readoutAt_mzFragment (widthE baseE : GExpr) :
    mzFragment (readoutAt widthE baseE) = true := by
  show (Circ.basisDefined (readoutAt widthE baseE) && mzOnly (readoutAt widthE baseE)
        && Circ.ctrlFree (readoutAt widthE baseE)) = true
  rw [readoutAt_basisDefined, readoutAt_ctrlFree]
  show (true && mzOnly (Circ.mz (.add baseE (.var "i"))) && true) = true
  rw [mzOnly_mz]
  rfl

/-! ## §2. ★ The `EGate` image, parametrically -/

/-- The accumulator the readout lowers to: `n` measure-and-resets, from `base` upward. -/
def mzSweep (base : Nat) : Nat → EGate
  | 0     => EGate.base Gate.I
  | (n+1) => EGate.seq (mzSweep base n) (EGate.mz (base + n))

/-- **★★ The readout's `EGate` image IS the sweep**, at every parameter tuple.

First consumer of `CircEGateBridge.toEGate_forRange_fixed`.  Before that rule existed, the only
way to say this was a `#guard` at one numeral tuple. -/
theorem toEGate_readoutAt (env : VarEnv) (aenv : ArrEnv) (widthE baseE : GExpr) (base : Nat)
    (hbase : ∀ k, baseE.eval (("i", (0 : Nat) + k) :: env) aenv = base) :
    toEGate env aenv (readoutAt widthE baseE) = mzSweep base (widthE.eval env aenv) := by
  have h : toEGate env aenv (Circ.forRange "i" (.lit 0) widthE (Circ.mz (.add baseE (.var "i"))))
      = mzSweep base (widthE.eval env aenv - (GExpr.lit 0).eval env aenv) := by
    refine toEGate_forRange_fixed env aenv "i" (.lit 0) widthE
      (Circ.mz (.add baseE (.var "i"))) (mzSweep base) (fun k => EGate.mz (base + k))
      rfl (fun _ => rfl) (fun k => ?_)
    rw [toEGate_mz]
    -- ⚠ the binder is bound to `lo.eval + k = 0 + k`, which is NOT defeq to `k`.
    show EGate.mz (baseE.eval (("i", (0 : Nat) + k) :: env) aenv + ((0 : Nat) + k)) = _
    rw [hbase k, Nat.zero_add]
  simpa using h

/-! ## §3. ★ THE PAYOFF — the shipped readout's qubit action is an `EGate` action -/

/-- **★★★ The bridge, at all parameters.** -/
theorem readoutAt_denote_eq_toEGate (env : VarEnv) (aenv : ArrEnv) (widthE baseE : GExpr)
    (s : (Nat → Bool) × (Nat → Bool)) :
    (Circ.denote env aenv (readoutAt widthE baseE) s).1
      = EGate.applyNat (toEGate env aenv (readoutAt widthE baseE)) s.1 :=
  denote_eq_toEGate_of_mzFragment _ (readoutAt_mzFragment widthE baseE) env aenv s

/-- **★★★ …and the `EGate` is the named sweep.**  Combining §2 and §3: the shipped readout's action
on the qubit register is `mzSweep base width`, at every environment and state. -/
theorem readoutAt_bridged (env : VarEnv) (aenv : ArrEnv) (widthE baseE : GExpr) (base : Nat)
    (hbase : ∀ k, baseE.eval (("i", (0 : Nat) + k) :: env) aenv = base)
    (s : (Nat → Bool) × (Nat → Bool)) :
    (Circ.denote env aenv (readoutAt widthE baseE) s).1
      = EGate.applyNat (mzSweep base (widthE.eval env aenv)) s.1 := by
  rw [readoutAt_denote_eq_toEGate, toEGate_readoutAt env aenv widthE baseE base hbase]

/-- The `hbase` hypothesis, discharged at the SHIPPED spelling — so §2 and §3 are not stated about
a base expression nothing supplies. -/
theorem shipped_hbase (env : VarEnv) (aenv : ArrEnv) :
    ∀ k, (readoutBase (.var "pBase") (.var "wBase") (.var "numMults")).eval
            (("i", (0 : Nat) + k) :: env) aenv
        = (readoutBase (.var "pBase") (.var "wBase") (.var "numMults")).eval env aenv :=
  fun _ => rfl

/-- **★ The shipped readout, bridged.**  The program's own last factor (`Readout/Bodies.lean`
`readout_is_shipped_last_factor` pins it) has the sweep's qubit action, at every parameter. -/
theorem shipped_readout_bridged (env : VarEnv) (aenv : ArrEnv)
    (s : (Nat → Bool) × (Nat → Bool)) :
    (Circ.denote env aenv
        (readoutAt (readoutWidth (.var "bits") (.var "gSep") (.var "pieceLen"))
          (readoutBase (.var "pBase") (.var "wBase") (.var "numMults"))) s).1
      = EGate.applyNat
          (mzSweep ((readoutBase (.var "pBase") (.var "wBase") (.var "numMults")).eval env aenv)
            ((readoutWidth (.var "bits") (.var "gSep") (.var "pieceLen")).eval env aenv)) s.1 :=
  readoutAt_bridged env aenv _ _ _ (shipped_hbase env aenv) s

/-! ## §4. What the sweep DOES — and the anti-vacuity witnesses

A bridge to an `EGate` that happened to be the identity would be true and useless.  It is not. -/

/-- **★ The sweep clears its band.**  Every wire in `[base, base + n)` reads `false` afterwards, at
every entry state — proved by induction on `n`, so it holds at RSA scale.  This is the readout's
actual content on the qubit register. -/
theorem mzSweep_clears (base : Nat) :
    ∀ (n : Nat) (f : Nat → Bool) (j : Nat), j < n →
      EGate.applyNat (mzSweep base n) f (base + j) = false := by
  intro n
  induction n with
  | zero => intro _ j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ m ih =>
      intro f j hj
      show EGate.applyNat (EGate.mz (base + m)) (EGate.applyNat (mzSweep base m) f) (base + j) = false
      show Function.update (EGate.applyNat (mzSweep base m) f) (base + m) false (base + j) = false
      rw [Function.update_apply]
      by_cases hjm : base + j = base + m
      · rw [if_pos hjm]
      · rw [if_neg hjm]
        exact ih f j (by omega)

/-- **★ …and it leaves everything else alone.**  Without this the "readout" could be a global
reset, which would clear the answer along with the register. -/
theorem mzSweep_frame (base : Nat) :
    ∀ (n : Nat) (f : Nat → Bool) (j : Nat), j < base ∨ base + n ≤ j →
      EGate.applyNat (mzSweep base n) f j = f j := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ m ih =>
      intro f j hj
      show Function.update (EGate.applyNat (mzSweep base m) f) (base + m) false j = _
      rw [Function.update_apply, if_neg (by omega)]
      exact ih f j (by omega)

/-- **The sweep is NOT the identity** — a concrete state it changes.  `#verify_clean` cannot see
vacuity; this is the refutation. -/
theorem mzSweep_nonidentity :
    EGate.applyNat (mzSweep 20 3) (fun _ => true) 21 = false
      ∧ (fun (_ : Nat) => true) 21 = true := by decide

/-- …and the fragment membership is not vacuous either: the readout at a real width is a genuine
multi-wire sweep, not an empty loop. -/
theorem readoutAt_nonempty_witness :
    toEGate [] [] (readoutAt (.lit 3) (.lit 20)) = mzSweep 20 3 :=
  toEGate_readoutAt [] [] (.lit 3) (.lit 20) 20 (fun _ => rfl)

end FormalRV.Shor.ProgramAdapters.GE2021ReadoutFunctional

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ReadoutFunctional.readoutAt_mzFragment
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ReadoutFunctional.toEGate_readoutAt
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ReadoutFunctional.readoutAt_denote_eq_toEGate
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ReadoutFunctional.readoutAt_bridged
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ReadoutFunctional.shipped_hbase
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ReadoutFunctional.shipped_readout_bridged
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ReadoutFunctional.mzSweep_clears
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ReadoutFunctional.mzSweep_frame
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ReadoutFunctional.mzSweep_nonidentity
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021ReadoutFunctional.readoutAt_nonempty_witness
