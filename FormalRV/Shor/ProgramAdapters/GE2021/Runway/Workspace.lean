/-
  FormalRV.Shor.ProgramAdapters.GE2021.Runway.Workspace
  ─────────────────────────────────────────────────────
  CERTIFICATE tier.  THE ANCILLA / WORKSPACE COLUMN for GE2021's carry-runway adder — plan item 9,
  "the highest value-per-line in Arm A".

  ## ⚠ A PLAN ROW CORRECTED: the invariant is `IterReady`, NOT `kCleanAt`

  `HANDOFF_GE2021_PLAN.md` §6 item 9 prescribes "`kCleanAt` (`ValueGate.lean:65`) as the
  invariant".  **`kClean` is not an invariant of this adder and cannot be made one.**  The repo
  says so itself, at `Arithmetic/ObliviousRunwayAdder/RunwayAdderMultiAdd/Preserve.lean:40-45`:

      `IterReady gSep k f` is what every iteration needs and re-establishes … It does NOT require
      the runways clean — **the runways accumulate the deferred carries across the run**, and the
      next add only needs its carry-in ancilla clean and the addend top clear.

  That is the whole point of an oblivious carry runway: the runway bit is *supposed* to end dirty.
  `kClean` is an INPUT condition (it additionally clears the runways, which is what makes the
  `contiguousDecode` read the plain augend — `contiguousDecode_eq_augend_of_kClean`); the
  re-establishable invariant is the strictly weaker two-condition `IterReady`, and
  `IterReady_of_kClean` (`Headline.lean:89`) is the one-way implication between them.  A
  `PreservesInvariant` stated at `kCleanAt` would be FALSE, not merely unprovable.

  ## What is proved, and how the pieces meet

  Three facts had to line up, and the last one only became available this session:

  1. `gRunwayAdd_represents` (`Runway/Functional.lean:98`) — the program's `rwAdder` ACTS as the
     repo's `runwayAddKAt (pieceLen-1) q (pieceCount bits gSep)`, at all four parameters. So the
     workspace argument can be made entirely on the `Gate` side and transported.
  2. `runwayAddK_preserves_IterReady` (`Preserve.lean:178`) — base-0, and **∀-state**, which is
     exactly what plan §5 warns is the scarce property: "frame-shaped lemmas satisfy it,
     register-shaped ones do not; triaging each gadget's frame lemma for ∀-state-ness IS the work."
     This one passes the triage.
  3. `runwayAddKAt_downshift` (`RunwayWindowed/RunwayShift.lean:121`) — the base-shift bridge.
     **This module was ORPHANED until this session** (plan item 14); importing it is what lets (2)
     reach (1) without re-deriving a based version of the induction.

  ## Two lying docstrings become theorems

  * `Runway/Layout.lean:64` claims the footprint interval "is exactly the disjoint union of the
    piece blocks — which is what lets each piece's `AdderContract.restoresBorrowed` leave the other
    pieces' results alone". The consequence was never stated. `rwAdder_frame` states it.
  * `Runway/Config6.lean` claims the adder is re-callable. `rwAdder_preservesInvariant` states it.

  No `sorry`, no `native_decide`.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Functional
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.ValueGate
import FormalRV.Contract.Instances.CircIR
import FormalRV.Shor.RunwayWindowed.RunwayShift
import FormalRV.Shor.RunwayWindowed.RunwayMulCorrect
import FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderMultiAdd.Preserve
import FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderMultiAdd.Headline
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework (Gate)
open FormalRV.BQAlgo
open FormalRV.Contract
open FormalRV.Shor.RunwayWindowed.RunwayLayout (runwayAddKAt)
open FormalRV.Shor.RunwayWindowed.RunwayShift (runwayAddKAt_eq_shiftBy runwayAddKAt_downshift)
open FormalRV.Shor.RunwayWindowed.GateShift (shiftBy applyNat_shiftBy)
open FormalRV.Shor.RunwayWindowed.RunwayMulCorrect (runwayAddK_fixes_addend_bit)
open FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderMultiAdd
  (IterReady runwayAddK_preserves_IterReady IterReady_of_kClean)

open FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional (segBase segStride kClean)

set_option autoImplicit false
set_option maxRecDepth 40000

/-! ## §1. The invariant, re-based -/

/-- **`IterReady`, re-based to `base`.**  Every piece `m < k` has its carry-in ancilla and its
addend TOP bit clear, read at `base + …`.  Defined as the base-0 predicate on the DOWN-SHIFTED
state, so the base-0 theory applies with no re-statement — the same move
`runwayAddKAt_downshift` makes for values. -/
def IterReadyAt (gSep base k : Nat) (f : Nat → Bool) : Prop :=
  IterReady gSep k (fun q => f (q + base))

/-- Unfolded, for a reader who wants the wire indices. -/
theorem iterReadyAt_iff (gSep base k : Nat) (f : Nat → Bool) :
    IterReadyAt gSep base k f ↔
      ∀ m, m < k →
        f (segBase gSep m + base) = false
        ∧ f (cuccaroAdder.addendIdx (segBase gSep m) gSep + base) = false :=
  Iff.rfl

/-! ## §2. ★ The Gate-side step — ∀-STATE, which is what a loop rule needs -/

/-- **★ The re-based runway adder re-establishes `IterReadyAt`, from ANY state satisfying it.**

The ∀-state quantification is the load-bearing part. `Contract`'s composition rules and the loop
rule `CircIR.applyNat_forRange_invariant` both demand preservation from an arbitrary state, not
merely from the gadget's own declared entry state; plan §5 records that this, and not the
composition lemma, is where such certificates usually die. -/
theorem runwayAddKAt_preserves_IterReadyAt (gSep base k : Nat) (f : Nat → Bool)
    (h : IterReadyAt gSep base k f) :
    IterReadyAt gSep base k (Gate.applyNat (runwayAddKAt gSep base k) f) := by
  show IterReady gSep k (fun q => Gate.applyNat (runwayAddKAt gSep base k) f (q + base))
  rw [runwayAddKAt_downshift]
  exact runwayAddK_preserves_IterReady gSep k (fun q => f (q + base)) h

/-! ## §3. ★ The frame — outside the block, nothing moves

Both directions, both ∀-state. `runwayAddKAt_fixes_above` (`ValueGate.lean:91`) was already here;
the BELOW half falls straight out of `applyNat_shiftBy`, whose statement literally begins
`if p < s then f p`. -/

/-- **Everything strictly below the block's base is untouched.** -/
theorem runwayAddKAt_fixes_below (gSep base k : Nat) (f : Nat → Bool) (p : Nat) (hp : p < base) :
    Gate.applyNat (runwayAddKAt gSep base k) f p = f p := by
  rw [runwayAddKAt_eq_shiftBy, applyNat_shiftBy]
  exact if_pos hp

/-- **★ The FRAME, both sides.**  Every wire outside `[base, base + k·segStride)` reads exactly
what it read on entry.  This is the Prop `Runway/Layout.lean:64`'s docstring asserts and never
stated. -/
theorem runwayAddKAt_frame (gSep base k : Nat) (f : Nat → Bool) (p : Nat)
    (hp : p < base ∨ base + k * segStride gSep ≤ p) :
    Gate.applyNat (runwayAddKAt gSep base k) f p = f p := by
  rcases hp with hlo | hhi
  · exact runwayAddKAt_fixes_below gSep base k f p hlo
  · exact runwayAddKAt_fixes_above gSep base k f p (by
      show base + segBase gSep k ≤ p
      unfold segBase
      omega)

/-! ## §4. ★★ Transport to the PROGRAM — the certificates are about `rwAdder`

Everything above is about the repo's `Gate`. `gRunwayAdd_represents` moves it onto the shipped
program term, at all four parameters. -/

/-- The width the program's `pieceLen` corresponds to on the repo side. -/
private abbrev gS (pieceLen : Nat) : Nat := pieceLen - 1

/-- **★★ The SHIPPED carry-runway adder re-establishes its workspace invariant**, from any state
satisfying it — so calling it once per window is in contract. -/
theorem rwAdder_preserves_IterReadyAt (bits gSep pieceLen q : Nat) (hL : 0 < pieceLen)
    (f : Nat → Bool) (h : IterReadyAt (gS pieceLen) q (pieceCount bits gSep) f) :
    IterReadyAt (gS pieceLen) q (pieceCount bits gSep)
      (Circ.applyNat (rwEnvOf bits gSep pieceLen q) rwAdder f) := by
  rw [gRunwayAdd_represents bits gSep pieceLen q hL f]
  exact runwayAddKAt_preserves_IterReadyAt _ _ _ f h

/-! ### ★★★ The ADDEND-RESTORE, transported — `WindowInv.high_clean`'s missing leg

`rwAdder_frame` below CANNOT supply this, and the reason is worth stating because it looks like it
should.  Its hypothesis is `p < q ∨ q + pieceCount·segStride ≤ p`, i.e. *outside* the accumulator —
and every addend wire `runwayAddendIdx gSep q x` is provably INSIDE it (`runwayAddendIdx_lt`,
`RunwayWindowed/RunwayLayout.lean:92-94`).  So the adder does not frame its own addend; it *restores*
it, which is a value theorem, not a footprint one.

That value theorem exists, at base 0 on the `Gate` rail (`runwayAddK_fixes_addend_bit`,
`RunwayWindowed/RunwayMulCorrect.lean:494-498`), and an audit on 2026-07-29 found it had **never been
transported to the program rail** — so `high_clean` was reported as "a frame obligation" when its
middle leg had no supplier at all.  The two lemmas below are that transport, on the exact template
`runwayAddKAt_preserves_IterReadyAt` / `rwAdder_preserves_IterReadyAt` set two sections above. -/

/-- **★★ The re-based adder leaves every addend bit alone**, from any `IterReadyAt` state.

`IterReadyAt gSep base k f` unfolds to `IterReady gSep k (fun q => f (q + base))` by `rfl`
(`iterReadyAt_iff` is `Iff.rfl`), which is exactly the down-shifted state
`runwayAddKAt_downshift` produces — so no predicate conversion is needed, only a `congrFun`. -/
theorem runwayAddKAt_fixes_addend_bit (gSep base k : Nat) (f : Nat → Bool)
    (h : IterReadyAt gSep base k f) (m : Nat) (hm : m < k) (i' : Nat) (hi' : i' < gSep) :
    Gate.applyNat (runwayAddKAt gSep base k) f
        (cuccaroAdder.addendIdx (segBase gSep m) i' + base)
      = f (cuccaroAdder.addendIdx (segBase gSep m) i' + base) := by
  have hd := congrFun (runwayAddKAt_downshift gSep base k f)
    (cuccaroAdder.addendIdx (segBase gSep m) i')
  rw [hd]
  exact runwayAddK_fixes_addend_bit gSep k (fun q => f (q + base)) h m hm i' hi'

/-- **★★ …and so does the SHIPPED adder.**  One `rw`, exactly like `rwAdder_preserves_IterReadyAt`.

⚠ The width is the repo's `gS pieceLen = pieceLen - 1`.  At a caller that instantiates
`pieceLen := gSep + 1` this needs `simp only [Nat.add_sub_cancel]` before it will match
syntactically — `Nat.sub` recurses on its second argument, so `(gSep + 1) - 1` is not `rfl`-equal to
`gSep` for a variable `gSep`. -/
theorem rwAdder_fixes_addend_bit (bits gSep pieceLen q : Nat) (hL : 0 < pieceLen)
    (f : Nat → Bool) (h : IterReadyAt (gS pieceLen) q (pieceCount bits gSep) f)
    (m : Nat) (hm : m < pieceCount bits gSep) (i' : Nat) (hi' : i' < gS pieceLen) :
    Circ.applyNat (rwEnvOf bits gSep pieceLen q) rwAdder f
        (cuccaroAdder.addendIdx (segBase (gS pieceLen) m) i' + q)
      = f (cuccaroAdder.addendIdx (segBase (gS pieceLen) m) i' + q) := by
  rw [gRunwayAdd_represents bits gSep pieceLen q hL f]
  exact runwayAddKAt_fixes_addend_bit _ _ _ f h m hm i' hi'

/-- ★ **ANTI-VACUITY: the restore is not a statement about an inert gadget.**  The same adder, at the
same parameters, DOES move a wire — `rwAdder_nonidentity` (§6) exhibits one.  So
`rwAdder_fixes_addend_bit` distinguishes the addend register from the rest of the block rather than
reporting that nothing happens. -/
theorem addend_restore_is_not_inertness :
    Circ.applyNat (rwEnvOf 1 1 1 0) rwAdder (fun p => decide (p = 2)) 1 = true := by decide

/-- **★★ …and it frames.**  Every wire outside `[q, q + pieceCount·(2·pieceLen+1))` is untouched by
the shipped adder.

⚠ The bound is stated with the repo's `segStride (pieceLen-1) = 2·pieceLen+1`, which needs
`0 < pieceLen`; at `pieceLen = 0` truncated subtraction turns width 0 / stride 1 into width 1 /
stride 3, and `gRunwayAdd_toGate_fold` is the side-condition-free statement for that corner. -/
theorem rwAdder_frame (bits gSep pieceLen q : Nat) (hL : 0 < pieceLen)
    (f : Nat → Bool) (p : Nat)
    (hp : p < q ∨ q + pieceCount bits gSep * (2 * pieceLen + 1) ≤ p) :
    Circ.applyNat (rwEnvOf bits gSep pieceLen q) rwAdder f p = f p := by
  rw [gRunwayAdd_represents bits gSep pieceLen q hL f]
  refine runwayAddKAt_frame (gS pieceLen) q (pieceCount bits gSep) f p ?_
  have hstride : segStride (gS pieceLen) = 2 * pieceLen + 1 := by
    unfold segStride gS; omega
  rw [hstride]
  exact hp

/-! ## §5. ★ The CONTRACT obligations -/

/-- **★ `PreservesInvariant` for the shipped adder**, in the `Circ.applyNat` interpretation.
Converts `Config6.lean`'s re-callability docstring into a Prop.

The interpretation's entry state is arbitrary (`inState`), and the precondition is exactly the
invariant holding on entry — which is what makes this usable inside a fold. -/
theorem rwAdder_preservesInvariant (bits gSep pieceLen q : Nat) (hL : 0 < pieceLen)
    (inState : Unit → (Nat → Bool)) :
    PreservesInvariant (CircIR.interp (rwEnvOf bits gSep pieceLen q) inState)
      (fun c => IterReadyAt (gS pieceLen) q (pieceCount bits gSep) (inState c))
      (fun _ f => IterReadyAt (gS pieceLen) q (pieceCount bits gSep) f)
      (fun _ => rwAdder) :=
  fun c hc => rwAdder_preserves_IterReadyAt bits gSep pieceLen q hL (inState c) hc

/-- The adder's declared workspace, as a NAMED role assignment.  Naming it is what lets §6 exhibit
the `borrowed` role as INHABITED — an inline record cannot be referred to, and an "inhabitance"
witness about a differently-spelled predicate would prove nothing about the certificate. -/
def rwRoles (bits gSep pieceLen q : Nat) :
    WorkspaceRoles Unit (Nat → Bool) where
  clean _ _ := False
  borrowed _ o := ∃ p, (p < q ∨ q + pieceCount bits gSep * (2 * pieceLen + 1) ≤ p)
                       ∧ o = fun f => if f p then 1 else 0
  reset _ _ _ := False

/-- **★ `RestoresBorrowed` at the FRAME role** — every reading outside the adder's declared block
comes back to its entry value.  Plan §5 notes `Transfer.restoresBorrowed_of_frame` has zero call
sites repo-wide and that its `∀ o` quantification over ARBITRARY readings is stronger than any
wire-indexed `_oob` lemma; that is why this is proved directly by `rintro` on a positively-stated
role instead, in four lines. -/
theorem rwAdder_restoresBorrowed (bits gSep pieceLen q : Nat) (hL : 0 < pieceLen)
    (inState : Unit → (Nat → Bool)) :
    RestoresBorrowed (CircIR.interp (rwEnvOf bits gSep pieceLen q) inState)
      (fun _ => True) (rwRoles bits gSep pieceLen q) (fun _ => rwAdder) := by
  rintro c _ o ⟨p, hp, rfl⟩
  show (if Circ.applyNat (rwEnvOf bits gSep pieceLen q) rwAdder (inState c) p then 1 else 0)
      = (if inState c p then 1 else 0)
  rw [rwAdder_frame bits gSep pieceLen q hL (inState c) p hp]

/-- The reversible adder declares no `reset` workspace, and that is stated rather than left
implicit — `ResetSafe` here is vacuous BY DESIGN, not by accident. -/
theorem rwAdder_resetSafe_vacuous (bits gSep pieceLen q : Nat)
    (inState : Unit → (Nat → Bool)) :
    ResetSafe (CircIR.interp (rwEnvOf bits gSep pieceLen q) inState)
      (fun _ => True) (rwRoles bits gSep pieceLen q) (fun _ => rwAdder) :=
  resetSafe_of_no_reset (fun _ _ _ h => h)

/-! ## §6. ANTI-VACUITY

Every theorem above is guarded by `IterReadyAt` or by a role predicate.  A guard nobody satisfies,
or a role nobody inhabits, makes the certificate empty — and `#verify_clean` cannot see either. -/

/-- **`IterReadyAt` is SATISFIABLE**: the all-zero state satisfies it at every parameter. -/
theorem iterReadyAt_zero (gSep base k : Nat) : IterReadyAt gSep base k (fun _ => false) := by
  intro m _
  exact ⟨rfl, rfl⟩

/-- **…and it is not TRIVIAL**: a state with a piece's carry-in ancilla set refutes it.  So the
hypothesis of §2 and §4 has content. -/
theorem iterReadyAt_not_trivial :
    ¬ IterReadyAt 3 10 1 (fun p => decide (p = segBase 3 0 + 10)) := by
  intro h
  have := (h 0 (by omega)).1
  simp at this

/-- **★ The borrowed role is INHABITED — at the SAME role predicate the certificate uses.**

⚠ An earlier draft asserted `∃ p, (p < 5 ∨ …)` at a hard-coded base, which is a fact about an
arithmetic disjunction and says nothing about `rwRoles`.  This is the role itself: when the block
starts above wire 0, the reading of wire 0 is a borrowed reading, so
`rwAdder_restoresBorrowed`'s conclusion is about a non-empty set of readings. -/
theorem rwAdder_borrowed_inhabited (bits gSep pieceLen q : Nat) (hq : 0 < q) :
    (rwRoles bits gSep pieceLen q).borrowed () (fun f => if f 0 then 1 else 0) :=
  ⟨0, Or.inl hq, rfl⟩

/-- …and the role is not EVERYTHING either: a reading INSIDE the block is not borrowed, so the
frame certificate is a real restriction rather than a claim about every wire.  (At
`pieceCount 1 1 = 1`, `pieceLen = 1`, `q = 0` the block is `[0, 3)`, and wire 1 is inside it.) -/
theorem rwAdder_borrowed_not_everything :
    ¬ (rwRoles 1 1 1 0).borrowed () (fun f => if f 1 then 1 else 0) := by
  rintro ⟨p, hp, hEq⟩
  have hp1 : p = 1 := by
    by_contra hne
    exact absurd (congrFun hEq (fun j => decide (j = 1))) (by simp [hne])
  subst hp1
  revert hp
  decide

/-- **★ The adder is NOT the identity**, so the frame and invariant certificates are about a
circuit that acts.  Measured, then stated: at `bits = gSep = pieceLen = 1, q = 0` the single piece
is a width-1 Cuccaro at base 0 (`augendIdx 0 0 = 1`, `addendIdx 0 0 = 2`), so setting the ADDEND
bit — wire 2 — makes the adder write the sum into the augend bit, wire 1. -/
theorem rwAdder_nonidentity :
    Circ.applyNat (rwEnvOf 1 1 1 0) rwAdder (fun p => decide (p = 2)) 1 = true
      ∧ (fun p => decide (p = 2)) 1 = false := by
  refine ⟨?_, rfl⟩
  rw [gRunwayAdd_represents 1 1 1 0 (by omega)]
  decide

/-- **⚠ `kClean` is NOT the invariant** — the correction in the module header, as a Prop.  The
implication runs one way only: `kClean` (which additionally clears the runways) implies
`IterReady`, and the converse fails because the runways accumulate the deferred carries. -/
theorem iterReady_of_kClean_at (gSep base k : Nat) (f : Nat → Bool)
    (h : kClean gSep k (fun q => f (q + base))) :
    IterReadyAt gSep base k f :=
  IterReady_of_kClean gSep k (fun q => f (q + base)) h

/-- …and the converse is FALSE: a state whose runway bit is set is `IterReady` but not `kClean`. -/
theorem kClean_strictly_stronger :
    IterReady 3 1 (fun p => decide (p = cuccaroAdder.augendIdx (segBase 3 0) 3))
      ∧ ¬ kClean 3 1 (fun p => decide (p = cuccaroAdder.augendIdx (segBase 3 0) 3)) := by
  constructor
  · intro m hm
    interval_cases m
    exact ⟨by decide, by decide⟩
  · intro h
    have := (h 0 (by omega)).2.1
    simp at this

end FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.iterReadyAt_iff
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.runwayAddKAt_preserves_IterReadyAt
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.runwayAddKAt_fixes_below
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.runwayAddKAt_frame
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwAdder_preserves_IterReadyAt
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.runwayAddKAt_fixes_addend_bit
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwAdder_fixes_addend_bit
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.addend_restore_is_not_inertness
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwAdder_frame
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwAdder_preservesInvariant
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwAdder_restoresBorrowed
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwAdder_resetSafe_vacuous
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.iterReadyAt_zero
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.iterReadyAt_not_trivial
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwAdder_borrowed_inhabited
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwAdder_borrowed_not_everything
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwAdder_nonidentity
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.iterReady_of_kClean_at
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.kClean_strictly_stronger
