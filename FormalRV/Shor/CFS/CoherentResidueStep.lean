/-
  FormalRV.Shor.CFS.CoherentResidueStep — Milestone 2 of the coherent `|e⟩`-controlled residue
  bridge: the single exponent-bit-controlled modular-multiply step, in FOLD-READY form.

  ## Scope (semantic bridge = GAP 1; NOT the resource-faithful loop1 = GAP 2)

  One step of the k-fold that (Milestone 3) will iterate to compute `residueFold`'s PSEUDO-residue
  `modexpProd g N M E % p_j` (= `residueFold_correct`'s value; NEVER the naïve `g^E mod p_j`).  The
  step controls one verified `windowedModNMulInPlace` multiply (by a constant `a`, to be instantiated
  as `Mconst g N k % p_j`) on one `|e⟩` flag wire.  SEMANTIC bridge only; no resource claim.

  ## The shape adjustment (why the invariant is `blockReady`, not `ModNMulReady`)

  `ModNMulReady` (`WindowedModNInPlace.lean:174`) is GLOBALLY clean: its conjunct 1 forces EVERY wire
  outside the multiply block — in particular every wire at/above the footprint — to equal `mulInputOf`
  (= `false`).  So a `ModNMulReady` state can NOT hold a set `|e⟩` flag bit, and it is not usable as
  the fold invariant (the `|e⟩` register persists, set, through every step).  We therefore carry a
  BLOCK-LOCAL invariant `blockReady y f := ModNMulReady y (zeroAbove f)` — `ModNMulReady` of the state
  with everything at/above the footprint zeroed out.  This constrains ONLY the multiply block, leaving
  the `|e⟩` register (above the footprint) completely free.  The verified multiply lifts to it
  (`windowedModNMulInPlace_blockLift`) purely by reuse — `applyNat_congr_lt` (block output depends only
  on block input) + `applyNat_avoids` (the frame above footprint, from Milestone 1) +
  `windowedModNMulInPlace_correct` — with no re-proof of the arithmetic.

  ## Reuse

    * `controlGate_applyNat` (`CoherentControl.lean:102`), satisfied by Milestone 1's
      `windowedModNMulInPlace_wellTyped`/`_avoids` — gives the flag case split for free.
    * `windowedModNMulInPlace_correct` (`WindowedModNInPlace.lean:224`) — the multiply content.
    * `applyNat_congr_lt` (`GateShift.lean:144`) + `windowedModNMulInPlace_frame` (Milestone 1) — the
      block-local lift.

  No `sorry`/`admit`/`native_decide`/new axioms.  New file; no existing decl modified.
-/
import FormalRV.Shor.CFS.CoherentResidueWellTyped
import FormalRV.Arithmetic.GateShift

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit

/-! ## §1. The block-local ready invariant. -/

/-- The state with every wire at/above the multiplier footprint zeroed out. -/
def zeroAbove (w bits numWin : Nat) (f : Nat → Bool) : Nat → Bool :=
  fun p => if p < modNMulFootprint w bits numWin then f p else false

/-- **Block-local ready invariant**: the multiply block is `ModNMulReady` for value `y`, with NO
    constraint on wires at/above the footprint (so the `|e⟩` register may be arbitrary).  This is the
    fold invariant — `ModNMulReady` itself cannot be, since it forces the `|e⟩` region to be clean. -/
def blockReady (w bits numWin y : Nat) (f : Nat → Bool) : Prop :=
  ModNMulReady w bits numWin y (zeroAbove w bits numWin f)

/-- **The multiply lifts to the block-local invariant — pure reuse.**  `applyNat_congr_lt` transports
    the block output (which depends only on the block input), `applyNat_avoids` fixes the
    above-footprint region, and `windowedModNMulInPlace_correct` supplies the arithmetic. -/
theorem windowedModNMulInPlace_blockLift (w bits a ainv pj numWin y : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hpj_pos : 0 < pj) (hpj2 : 2 * pj ≤ 2 ^ bits)
    (hy : y < pj) (hainv : ainv < pj) (hinv : a * ainv % pj = 1)
    (f : Nat → Bool) (hf : blockReady w bits numWin y f) :
    blockReady w bits numWin (a * y % pj)
      (Gate.applyNat (windowedModNMulInPlace w bits a ainv pj numWin) f) := by
  have hwt : Gate.WellTyped (modNMulFootprint w bits numWin)
      (windowedModNMulInPlace w bits a ainv pj numWin) :=
    windowedModNMulInPlace_wellTyped w bits a ainv pj numWin _ hw hbits (le_refl _)
  have hstep := windowedModNMulInPlace_correct w bits a ainv pj numWin y hw hbits hpj_pos hpj2 hy
    hainv hinv (zeroAbove w bits numWin f) hf
  have heq : zeroAbove w bits numWin
        (Gate.applyNat (windowedModNMulInPlace w bits a ainv pj numWin) f)
      = Gate.applyNat (windowedModNMulInPlace w bits a ainv pj numWin)
          (zeroAbove w bits numWin f) := by
    funext p
    by_cases hp : p < modNMulFootprint w bits numWin
    · simp only [zeroAbove, if_pos hp]
      exact FormalRV.Arithmetic.applyNat_congr_lt (modNMulFootprint w bits numWin) _ hwt f
        (zeroAbove w bits numWin f) (fun q hq => by simp only [zeroAbove, if_pos hq]) p hp
    · simp only [zeroAbove, if_neg hp]
      rw [applyNat_avoids p _ (zeroAbove w bits numWin f)
            (windowedModNMulInPlace_avoids w bits a ainv pj numWin p hw hbits (by omega))]
      simp only [zeroAbove, if_neg hp]
  show ModNMulReady w bits numWin (a * y % pj) (zeroAbove w bits numWin _)
  rw [heq]; exact hstep

/-! ## §2. The single controlled-multiply step. -/

/-- **One exponent-bit-controlled modular multiply**: control the verified `windowedModNMulInPlace`
    (by constant `a` mod `pj`) on the `|e⟩` flag wire, with shared control-ancilla `anc`. -/
def coherentMulStep (w bits a ainv pj numWin flag anc : Nat) : Gate :=
  controlGate flag anc (windowedModNMulInPlace w bits a ainv pj numWin)

/-- **Control split (reuse of `controlGate_applyNat`).**  The step runs the multiply exactly when the
    flag is set, and is the identity otherwise. -/
theorem coherentMulStep_apply (w bits a ainv pj numWin flag anc : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits)
    (hflag : modNMulFootprint w bits numWin ≤ flag) (hanc : modNMulFootprint w bits numWin ≤ anc)
    (hne : anc ≠ flag) (f : Nat → Bool) (hanc_clean : f anc = false) :
    Gate.applyNat (coherentMulStep w bits a ainv pj numWin flag anc) f
      = if f flag then Gate.applyNat (windowedModNMulInPlace w bits a ainv pj numWin) f else f :=
  controlGate_applyNat (modNMulFootprint w bits numWin) flag anc
    (windowedModNMulInPlace w bits a ainv pj numWin)
    (windowedModNMulInPlace_wellTyped w bits a ainv pj numWin _ hw hbits (le_refl _))
    (windowedModNMulInPlace_avoids w bits a ainv pj numWin flag hw hbits hflag)
    (windowedModNMulInPlace_avoids w bits a ainv pj numWin anc hw hbits hanc)
    hne f hanc_clean

/-- **★ THE FOLD-READY SINGLE-STEP LAW ★.**  On a block-ready state with `|e⟩` flag arbitrary and
    ancilla clean: the step (a) updates the residue accumulator CONDITIONALLY — multiply by `a` mod
    `pj` when `f flag`, identity otherwise — keeping the block-local invariant, and (b) FIXES every
    wire at/above the footprint, so the `|e⟩` register and control-ancilla pass through unchanged.
    Exactly the invariant + frame the k-fold (Milestone 3) threads. -/
theorem coherentMulStep_correct (w bits a ainv pj numWin flag anc y : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hpj_pos : 0 < pj) (hpj2 : 2 * pj ≤ 2 ^ bits)
    (hy : y < pj) (hainv : ainv < pj) (hinv : a * ainv % pj = 1)
    (hflag : modNMulFootprint w bits numWin ≤ flag) (hanc : modNMulFootprint w bits numWin ≤ anc)
    (hne : anc ≠ flag) (f : Nat → Bool) (hf : blockReady w bits numWin y f)
    (hanc_clean : f anc = false) :
    blockReady w bits numWin (if f flag then a * y % pj else y)
        (Gate.applyNat (coherentMulStep w bits a ainv pj numWin flag anc) f)
      ∧ (∀ q, modNMulFootprint w bits numWin ≤ q →
          Gate.applyNat (coherentMulStep w bits a ainv pj numWin flag anc) f q = f q) := by
  have hsplit := coherentMulStep_apply w bits a ainv pj numWin flag anc hw hbits hflag hanc hne f
    hanc_clean
  refine ⟨?_, ?_⟩
  · rw [hsplit]
    split_ifs with hfl
    · exact windowedModNMulInPlace_blockLift w bits a ainv pj numWin y hw hbits hpj_pos hpj2 hy
        hainv hinv f hf
    · exact hf
  · intro q hq
    rw [hsplit]
    split_ifs with hfl
    · exact windowedModNMulInPlace_frame w bits a ainv pj numWin q hw hbits hq f
    · rfl

/-! ## §3. Non-degenerate witnesses — BOTH flag values + the frame, real params.

`pj = 5` (prime), `a = 2` invertible mod 5 (`ainv = 3`, `2·3 ≡ 1`), `w = 2`, `numWin = 2`, `bits = 4`,
`y = 3 < 5`, footprint `= 19`, flag `= 20`, ancilla `= 21` (both genuinely above the block).  On any
block-ready state, we exhibit BOTH flag values and the frame.  `blockReady` is a real (non-vacuous)
predicate — the fold's canonical seed state satisfies it; here we take it as a hypothesis so the
witness stays independent of the (separate) `mulInputOf`-above-footprint arithmetic. -/

/-- Block-readiness is preserved when two states agree below the footprint — the `|e⟩` register (above
    the footprint) is irrelevant to `blockReady` (used by the fold when threading `|e⟩`). -/
theorem blockReady_of_zeroAbove_eq (w bits numWin y : Nat) (f g : Nat → Bool)
    (hfg : ∀ p, p < modNMulFootprint w bits numWin → f p = g p)
    (hg : blockReady w bits numWin y g) : blockReady w bits numWin y f := by
  have : zeroAbove w bits numWin f = zeroAbove w bits numWin g := by
    funext p; by_cases hp : p < modNMulFootprint w bits numWin
    · simp only [zeroAbove, if_pos hp, hfg p hp]
    · simp only [zeroAbove, if_neg hp]
  simp only [blockReady, this]; exact hg

-- flag = FALSE: the step is the identity — the block stays ready for `y = 3`.
example (f : Nat → Bool) (hf : blockReady 2 4 2 3 f) (hac : f 21 = false) (hfl : f 20 = false) :
    blockReady 2 4 2 3 (Gate.applyNat (coherentMulStep 2 4 2 3 5 2 20 21) f) := by
  have h := (coherentMulStep_correct 2 4 2 3 5 2 20 21 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) f hf hac).1
  rw [hfl] at h; simpa using h

-- flag = TRUE: the multiply happens — the block becomes ready for `2·3 mod 5 = 1`.
example (f : Nat → Bool) (hf : blockReady 2 4 2 3 f) (hac : f 21 = false) (hfl : f 20 = true) :
    blockReady 2 4 2 (2 * 3 % 5) (Gate.applyNat (coherentMulStep 2 4 2 3 5 2 20 21) f) := by
  have h := (coherentMulStep_correct 2 4 2 3 5 2 20 21 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) f hf hac).1
  rw [hfl] at h; simpa using h

-- the FRAME: the `|e⟩` flag wire (20 ≥ footprint) passes through unchanged.
example (f : Nat → Bool) (hf : blockReady 2 4 2 3 f) (hac : f 21 = false) :
    Gate.applyNat (coherentMulStep 2 4 2 3 5 2 20 21) f 20 = f 20 :=
  (coherentMulStep_correct 2 4 2 3 5 2 20 21 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) f hf hac).2 20 (by decide)

#verify_clean zeroAbove
#verify_clean blockReady_of_zeroAbove_eq
#verify_clean blockReady
#verify_clean windowedModNMulInPlace_blockLift
#verify_clean coherentMulStep
#verify_clean coherentMulStep_apply
#verify_clean coherentMulStep_correct

end FormalRV.CFS
