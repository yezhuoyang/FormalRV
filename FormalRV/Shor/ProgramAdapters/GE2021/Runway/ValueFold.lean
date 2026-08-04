/-
  FormalRV.Shor.ProgramAdapters.GE2021.Runway.ValueFold
  ─────────────────────────────────────────────────────
  CERTIFICATE tier.  THE SEMANTIC COLUMN for the shipped carry-runway adder, on the WHOLE
  multi-piece register — and the first `Contract.FunctionalCorrect` for a COMPOSITE GE2021 program
  object rather than a leaf.

  ## What was missing, and why this is not a restatement

  `Runway/Value.lean`'s `gRunwayAdd_piece_value` is a **per-piece** statement: for each `m`, piece
  `m`'s register holds `a_m + b_m`.  That is not the adder's arithmetic meaning.  A carry-runway
  adder's whole point is that the `k` pieces together represent ONE integer in a redundant
  place-value encoding, and the theorem that matters is about the CONTIGUOUS decode across all of
  them:

      contiguousDecode gSep k (output)  =  contiguousAugend gSep k f + contiguousAddend gSep k f

  i.e. **the shipped program adds the two multi-piece numbers**.  Per-piece exactness does not give
  this — the pieces' runway bits are what absorb the carries, and assembling `Σ a_m·2^(m·gSep)`
  from `k` separate statements is the induction `runwayAddK_contiguous` performs.

  ## Why it is reachable NOW and was not before

  Three things had to be true at once:

  1. `gRunwayAdd_represents` (`Runway/Functional.lean:98`) — the shipped `rwAdder` ACTS as
     `runwayAddKAt (pieceLen-1) q (pieceCount bits gSep)`, ∀-parameter. Already there.
  2. `runwayAddKAt_contiguous_at_base` (`RunwayWindowed/RunwayMulCorrect.lean:46`) — the based
     contiguous-decode theorem. **This module was ORPHANED until this session** (plan item 14): it
     was outside the build's import closure, so it was not even compiled, let alone usable.
  3. A `kClean`-at-base predicate on the program side — `kCleanAt` (`Runway/ValueGate.lean:65`),
     which is `kClean` re-based and is definitionally `kClean gSep k (fun q => f (q + base))`.

  ⚠ Note the hypothesis is `kCleanAt`, **not** `IterReadyAt`.  Those are different obligations and
  the sibling `Runway/Workspace.lean` explains why: `kClean` is the INPUT condition (it additionally
  clears the runways, which is what makes the contiguous decode read the plain augend), while
  `IterReady` is the re-establishable INVARIANT.  A single add needs the former; the fold needs the
  latter, and §2 gives that version too.

  No `sorry`, no `native_decide`.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Value
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Workspace
import FormalRV.Shor.RunwayWindowed.RunwayMulCorrect
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework (Gate)
open FormalRV.BQAlgo
open FormalRV.Contract
open FormalRV.Shor.RunwayWindowed.RunwayLayout (runwayAddKAt)
open FormalRV.Shor.RunwayWindowed.RunwayMulCorrect
  (runwayAddKAt_contiguous_at_base runwayAddKAt_iter_at_base)
open FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderContiguous
  (contiguousDecode contiguousAugend contiguousAddend)
open FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional
  (segBase segStride segReg kClean)
open FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderMultiAdd (IterReady)

set_option autoImplicit false
set_option maxRecDepth 40000

/-! ## §0. `kCleanAt` IS the down-shifted `kClean` — up to index commutativity

⚠ Not definitionally.  `kCleanAt` reads `augendIdx (base + segBase j) gSep = base + segBase j +
2·gSep + 1`, while the down-shifted `kClean` reads `augendIdx (segBase j) gSep + base = segBase j +
2·gSep + 1 + base`.  Those are equal by `omega` and NOT by `rfl`, so the bridge is a real (if
three-line) lemma.  `IterReadyAt` avoided this by being DEFINED as the down-shifted predicate;
`kCleanAt` predates that choice and is spelled the other way. -/

/-- **The two spellings agree.**  Lets `Runway/Value.lean`'s `kCleanAt` hypothesis feed the
base-0 contiguous theory. -/
theorem kClean_shift_of_kCleanAt (gSep base k : Nat) (f : Nat → Bool)
    (h : kCleanAt gSep base k f) : kClean gSep k (fun j => f (j + base)) := by
  intro j hj
  obtain ⟨h1, h2, h3⟩ := h j hj
  refine ⟨?_, ?_, ?_⟩
  · show f (segBase gSep j + base) = false
    rw [Nat.add_comm]; exact h1
  · show f (segBase gSep j + 2 * gSep + 1 + base) = false
    have he : segBase gSep j + 2 * gSep + 1 + base = base + segBase gSep j + 2 * gSep + 1 := by
      omega
    rw [he]; exact h2
  · show f (segBase gSep j + 2 * gSep + 2 + base) = false
    have he : segBase gSep j + 2 * gSep + 2 + base = base + segBase gSep j + 2 * gSep + 2 := by
      omega
    rw [he]; exact h3

/-! ## §1. ★★★ THE ADDER'S ARITHMETIC MEANING, ON THE SHIPPED PROGRAM, AT EVERY PARAMETER -/

/-- **★★★ THE SHIPPED CARRY-RUNWAY ADDER ADDS.**

Run the frozen GE2021 `gRunwayAdd` on any state whose pieces are clean; the contiguous decode of
the accumulator afterwards is exactly `augend + addend`, as integers, across all `pieceCount`
pieces.

This is `Circ.applyNat` of the program the paper ships — no `flatC`, no `#guard`, no
single-configuration `decide`, and no per-piece hedge.  It is the whole-register statement that
`gRunwayAdd_piece_value` is a corollary of rather than a substitute for. -/
theorem gRunwayAdd_value (bits gSep pieceLen q : Nat) (hL : 0 < pieceLen) (f : Nat → Bool)
    (hclean : kCleanAt (pieceLen - 1) q (pieceCount bits gSep) f) :
    contiguousDecode (pieceLen - 1) (pieceCount bits gSep)
        (fun j => Circ.applyNat (rwEnvOf bits gSep pieceLen q) rwAdder f (j + q))
      = contiguousAugend (pieceLen - 1) (pieceCount bits gSep) (fun j => f (j + q))
        + contiguousAddend (pieceLen - 1) (pieceCount bits gSep) (fun j => f (j + q)) := by
  have hact : ∀ p, Circ.applyNat (rwEnvOf bits gSep pieceLen q) rwAdder f p
      = Gate.applyNat (runwayAddKAt (pieceLen - 1) q (pieceCount bits gSep)) f p := by
    intro p
    rw [gRunwayAdd_represents bits gSep pieceLen q hL f]
  have hfun : (fun j => Circ.applyNat (rwEnvOf bits gSep pieceLen q) rwAdder f (j + q))
      = (fun j => Gate.applyNat (runwayAddKAt (pieceLen - 1) q (pieceCount bits gSep)) f (j + q)) := by
    funext j; exact hact (j + q)
  rw [hfun]
  exact runwayAddKAt_contiguous_at_base (pieceLen - 1) q (pieceCount bits gSep) f
    (kClean_shift_of_kCleanAt _ _ _ f hclean)

/-! ## §2. ★ The FOLD's version — from an `IterReady` state, not a clean one

Between windows the runways CARRY the deferred carries, so the fold's adds do not start from
`kClean`.  `runwayAddKAt_iter_at_base` is the version stated at `IterReady` plus a per-segment
no-overflow side condition; this is its transport onto the shipped program, and it is the shape
Arm A's window fold needs. -/

/-- **★ The shipped adder ACCUMULATES**, from any `IterReadyAt` state: the contiguous decode goes
up by the addend.  This is the statement a fold consumes; `gRunwayAdd_value` is the `t = 0` entry
point that establishes it. -/
theorem gRunwayAdd_accumulates (bits gSep pieceLen q : Nat) (hL : 0 < pieceLen) (f : Nat → Bool)
    (hready : IterReadyAt (pieceLen - 1) q (pieceCount bits gSep) f)
    (hno : ∀ m, m < pieceCount bits gSep →
      segReg (pieceLen - 1) m (fun j => f (j + q))
        + 1 * decodeReg (cuccaroAdder.addendIdx (segBase (pieceLen - 1) m)) (pieceLen - 1)
            (fun j => f (j + q))
        < 2 ^ ((pieceLen - 1) + 1)) :
    contiguousDecode (pieceLen - 1) (pieceCount bits gSep)
        (fun j => Circ.applyNat (rwEnvOf bits gSep pieceLen q) rwAdder f (j + q))
      = contiguousDecode (pieceLen - 1) (pieceCount bits gSep) (fun j => f (j + q))
        + contiguousAddend (pieceLen - 1) (pieceCount bits gSep) (fun j => f (j + q)) := by
  have hfun : (fun j => Circ.applyNat (rwEnvOf bits gSep pieceLen q) rwAdder f (j + q))
      = (fun j => Gate.applyNat (runwayAddKAt (pieceLen - 1) q (pieceCount bits gSep)) f (j + q)) := by
    funext j; rw [gRunwayAdd_represents bits gSep pieceLen q hL f]
  rw [hfun]
  exact runwayAddKAt_iter_at_base (pieceLen - 1) q (pieceCount bits gSep) f hready hno

/-! ## §3. ★★ THE CONTRACT OBLIGATION

`FunctionalCorrect φ Pre decode eval impl` is `∀ c, Pre c → decode c (φ.out impl c) = eval c`.  At
`decode := the contiguous decode` and `eval := augend + addend` this IS §1 — so the shipped
carry-runway adder becomes a certified gadget in the repo's own vocabulary, with the same
obligation name every other gadget uses.

Before this, `ProgramAdapters` had `FunctionalCorrect` instances for exactly two things: the
Cuccaro adder LEAF, and the QROM read at ONE configuration.  This is the first for a ∀-parameter
COMPOSITE. -/

/-- The configuration this certificate is stated over: the four GE2021 parameters plus the entry
state.  `Cfg` carries the state because `Interp`'s `inState` is a function of it. -/
structure RwCfg where
  bits : Nat
  gSep : Nat
  pieceLen : Nat
  q : Nat
  f : Nat → Bool

/-- **★★ `FunctionalCorrect` for the shipped carry-runway adder, at every parameter tuple.** -/
theorem gRunwayAdd_functionalCorrect (bits gSep pieceLen q : Nat) (hL : 0 < pieceLen) :
    FunctionalCorrect
      (CircIR.interp (rwEnvOf bits gSep pieceLen q) (fun c : RwCfg => c.f))
      (fun c => kCleanAt (pieceLen - 1) q (pieceCount bits gSep) c.f)
      (fun _ g => contiguousDecode (pieceLen - 1) (pieceCount bits gSep) (fun j => g (j + q)))
      (fun c => contiguousAugend (pieceLen - 1) (pieceCount bits gSep) (fun j => c.f (j + q))
              + contiguousAddend (pieceLen - 1) (pieceCount bits gSep) (fun j => c.f (j + q)))
      (fun _ => rwAdder) :=
  fun c hc => gRunwayAdd_value bits gSep pieceLen q hL c.f hc

/-! ## §4. ANTI-VACUITY

The certificate is guarded by `kCleanAt`.  A guard nobody satisfies makes it empty, and the
conclusion is an equation between two decodes — which would also be empty if both sides were
always `0`.  Both are ruled out. -/

/-- **`kCleanAt` is SATISFIABLE** — the all-zero state satisfies it at every parameter. -/
theorem kCleanAt_zero (gSep base k : Nat) : kCleanAt gSep base k (fun _ => false) :=
  fun _ _ => ⟨rfl, rfl, rfl⟩

/-- **…and it is NOT trivial**: a state with a piece's runway bit set refutes it.  (This is exactly
the state that IS `IterReady` — see `Runway/Workspace.lean`'s `kClean_strictly_stronger` — so the
two hypotheses in §1 and §2 are genuinely different.) -/
theorem kCleanAt_not_trivial :
    ¬ kCleanAt 3 0 1 (fun p => decide (p = cuccaroAdder.augendIdx (segBase 3 0) 3)) := by
  intro h
  have := (h 0 (by omega)).2.1
  simp at this

/-- **★ The conclusion is not `0 = 0`, and the configuration is not DEGENERATE.**

⚠ Found by measuring: at `pieceLen = 1` the repo-side width is `pieceLen - 1 = 0`, so every
payload register is ZERO BITS WIDE and both sides of §1 are `0` at every state.  A witness there
would have been exactly the kind of vacuity `#verify_clean` cannot see.

This one uses `pieceLen = 2` (payload width 1), `bits = gSep = 1` (one piece), `q = 0`, and the
entry state with the augend bit (wire 1) and the addend bit (wire 2) both set: augend `1`,
addend `1`, and the accumulator afterwards decodes to `2`.  The adder really added. -/
theorem gRunwayAdd_value_witness :
    contiguousDecode 1 (pieceCount 1 1)
        (fun j => Circ.applyNat (rwEnvOf 1 1 2 0) rwAdder
          (fun p => decide (p = 1 ∨ p = 2)) (j + 0)) = 2
      ∧ contiguousAugend 1 (pieceCount 1 1) (fun j => (decide (j + 0 = 1 ∨ j + 0 = 2) : Bool)) = 1
      ∧ contiguousAddend 1 (pieceCount 1 1) (fun j => (decide (j + 0 = 1 ∨ j + 0 = 2) : Bool)) = 1
      ∧ (1 : Nat) + 1 = 2 := by
  refine ⟨?_, by decide, by decide, rfl⟩
  have hfun : (fun j => Circ.applyNat (rwEnvOf 1 1 2 0) rwAdder
        (fun p => decide (p = 1 ∨ p = 2)) (j + 0))
      = (fun j => Gate.applyNat (runwayAddKAt 1 0 (pieceCount 1 1))
            (fun p => decide (p = 1 ∨ p = 2)) (j + 0)) := by
    funext j; rw [gRunwayAdd_represents 1 1 2 0 (by omega)]
  rw [hfun]
  decide

/-- …and the entry state really satisfies the guard, so the witness is an INSTANCE of §1 rather
than a separate computation that happens to agree. -/
theorem gRunwayAdd_value_witness_pre :
    kCleanAt 1 0 (pieceCount 1 1) (fun p => decide (p = 1 ∨ p = 2)) := by
  intro j hj
  have hj1 : j < 1 := hj
  have : j = 0 := Nat.lt_one_iff.mp hj1
  subst this
  exact ⟨by decide, by decide, by decide⟩

/-- **⚠ The `pieceLen = 1` corner IS degenerate** — stated so nobody witnesses there again.  With
`pieceLen - 1 = 0` the payload decode is identically `0`, so §1 holds trivially and says nothing. -/
theorem pieceLen_one_is_degenerate (f : Nat → Bool) :
    contiguousAugend 0 (pieceCount 1 1) f = 0 ∧ contiguousAddend 0 (pieceCount 1 1) f = 0 :=
  ⟨rfl, rfl⟩

end FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.kClean_shift_of_kCleanAt
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_value
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_accumulates
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_functionalCorrect
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.kCleanAt_zero
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.kCleanAt_not_trivial
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_value_witness
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.gRunwayAdd_value_witness_pre
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.pieceLen_one_is_degenerate
