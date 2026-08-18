/-
  FormalRV.Shor.ProgramAdapters.GE2021.Runway.Workspace
  ─────────────────────────────────────────────────────
  CERTIFICATE tier.  THE ANCILLA / WORKSPACE COLUMN for GE2021's carry-runway adder, in the
  paper's CONTIGUOUS register layout.

  ## ⚠ A PLAN ROW CORRECTED (unchanged by the repair): the invariant is `IterReady`, NOT `kClean`

  `relocKCleanAt` is not an invariant of this adder and cannot be made one: the runways are
  SUPPOSED to end dirty — they accumulate the deferred carries across the run, which is the whole
  point of an oblivious carry runway.  `relocKCleanAt` is an INPUT condition (it additionally
  clears the runways, which is what makes the contiguous decode read the plain augend); the
  re-establishable invariant is the strictly weaker two-clause `relocIterReadyAt`, and
  `relocIterReadyAt_of_kCleanAt` (`Runway/ValueGate.lean`) is the ONE-WAY implication.  A
  `PreservesInvariant` stated at `relocKCleanAt` would be FALSE, not merely unprovable.

  ## ⚠ WHAT THE CONTIGUOUS REPAIR CHANGED HERE

  The three facts the pre-repair version lined up were:

  1. `gRunwayAdd_represents` — still here, still ∀-parameter, now landing on `relocRunwayAddAt`
     and with its `0 < pieceLen` hypothesis DROPPED.
  2. `runwayAddK_preserves_IterReady` (`RunwayAdderMultiAdd/Preserve.lean:178`) — **no longer
     applicable.**  It is stated at `segBase gSep m` / `cuccaroAdder.addendIdx`, i.e. the
     INTERLEAVED layout.  Its replacement `relocRunwayAddAt_preserves_IterReadyAt` is proved
     directly in `Runway/ValueGate.lean`, ∀-state, from `relocated_ancRestored` +
     `relocated_addendRestored`.
  3. `runwayAddKAt_downshift` (`RunwayWindowed/RunwayShift.lean:121`) — **no longer needed**, and
     the repair therefore RE-ORPHANS `RunwayShift.lean` from this column.  There is no base-0
     contiguous theory to shift into: `relocatedAdderCircuit` is base-parametric from birth, so
     the whole relocated theory is stated at `(L, q, A)` directly.

  So this module now imports NONE of `RunwayShift` / `RunwayMulCorrect` / `RunwayAdderMultiAdd`,
  and `grep` can check that.

  ## What survives verbatim, and why

  The FOOTPRINT is INVARIANT under the repair: the `k` accumulator bands tile `[q, q+k·L)` and the
  `k` addend+carry bands tile `[q+k·L, q+k·L+k·(L+1))`, so the union is `[q, q+k·(2L+1))` — the
  SAME interval the interleaved `k · segStride (pieceLen-1)` gave.  That is why `rwAdder_frame`,
  `rwRoles`, `rwAdder_restoresBorrowed`, `rwAdder_resetSafe_vacuous` and both borrowed-role
  anti-vacuity theorems keep their statements.

  No `sorry`, no `native_decide`.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Functional
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.ValueGate
import FormalRV.Contract.Instances.CircIR
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework (Gate)
open FormalRV.BQAlgo
open FormalRV.Contract

set_option autoImplicit false
set_option maxRecDepth 40000

/-! ## §1. The invariant, in the CONTIGUOUS coordinates

`relocIterReadyAt L q A k` (`Runway/ValueGate.lean`) is the invariant; `Workspace`'s own
`IterReadyAt` — which was DEFINED as the base-0 interleaved `IterReady` on the down-shifted state —
is DELETED.  Defining it by down-shift is no longer possible and would not be desirable:
`RunwayAdderMultiAdd.IterReady` is stated at `segBase gSep m` / `cuccaroAdder.addendIdx`, the
interleaved wires, and is simply about a different circuit now. -/

/-- Unfolded to raw wire arithmetic, for a reader who wants the indices — this is the lemma that
lets the geometry be checked against `anc/estimate_costs.py:164-166` without chasing a definition.
Still `Iff.rfl`. -/
theorem iterReadyAt_iff (pieceLen q A k : Nat) (f : Nat → Bool) :
    relocIterReadyAt pieceLen q A k f ↔
      ∀ m, m < k →
        f (A + m * (pieceLen + 1) + pieceLen) = false
        ∧ f (A + m * (pieceLen + 1) + (pieceLen - 1)) = false :=
  Iff.rfl

/-! ## §2. ★★ Transport to the PROGRAM — the certificates are about `rwAdder`

Everything on the `Gate` side is in `Runway/ValueGate.lean`, ∀-state.  `gRunwayAdd_represents`
moves it onto the shipped program term, at all four parameters, in one `rw` each.  The
`gS pieceLen = pieceLen - 1` re-parameterisation is GONE, and with it the
`simp only [Nat.add_sub_cancel]` tax its docstring warned callers about: the relocated adder's
width IS `pieceLen`. -/

/-- **★★ The SHIPPED carry-runway adder re-establishes its workspace invariant**, from any state
satisfying it — so calling it once per window is in contract. -/
theorem rwAdder_preserves_IterReadyAt (bits gSep pieceLen q : Nat) (hL : 0 < pieceLen)
    (f : Nat → Bool)
    (h : relocIterReadyAt pieceLen q (q + pieceCount bits gSep * pieceLen)
           (pieceCount bits gSep) f) :
    relocIterReadyAt pieceLen q (q + pieceCount bits gSep * pieceLen) (pieceCount bits gSep)
      (Circ.applyNat (rwEnvOf bits gSep pieceLen q) rwAdder f) := by
  rw [gRunwayAdd_represents bits gSep pieceLen q f]
  exact relocRunwayAddAt_preserves_IterReadyAt pieceLen q
    (q + pieceCount bits gSep * pieceLen) (pieceCount bits gSep) hL (le_refl _) f h

/-! ### ★★★ The ADDEND-RESTORE — `WindowInv.high_clean`'s missing leg

`rwAdder_frame` below CANNOT supply this, and the reason is worth restating because it looks like
it should.  Its hypothesis is *outside the block*, and every addend wire is provably INSIDE it —
the addend band is `[q + pieceCount·pieceLen, …)`, which sits in the second half of the footprint.
So the adder does not frame its own addend; it RESTORES it, which is a value theorem.

⚠ DELIBERATE STRENGTHENING, twice over, and both are free:
  * the bound is `i < pieceLen` (payload AND pad), not `i < pieceLen - 1` (payload only) —
    `relocated_addendRestored` is stated for every `i < n`, and `WindowInv.high_clean`'s addend leg
    wants the pad wire too, which the old bound did not cover;
  * there is NO `IterReadyAt` hypothesis at all — the restore is unconditional. -/

/-- **★★ The SHIPPED adder leaves every ADDEND-BLOCK wire alone.**  One `rw`. -/
theorem rwAdder_fixes_addend_bit (bits gSep pieceLen q : Nat)
    (f : Nat → Bool) (m : Nat) (hm : m < pieceCount bits gSep) (i : Nat) (hi : i < pieceLen) :
    Circ.applyNat (rwEnvOf bits gSep pieceLen q) rwAdder f
        (rwAddBase pieceLen (q + pieceCount bits gSep * pieceLen) m + i)
      = f (rwAddBase pieceLen (q + pieceCount bits gSep * pieceLen) m + i) := by
  rw [gRunwayAdd_represents bits gSep pieceLen q f]
  exact relocRunwayAddAt_fixes_addend_bit pieceLen q (q + pieceCount bits gSep * pieceLen)
    (pieceCount bits gSep) (le_refl _) f m hm i hi

/-- ★ **ANTI-VACUITY: the restore is not a statement about an inert gadget.**

⚠ THE PRE-REPAIR WITNESS IS FALSE HERE, and that is the point: it set wire `2` and observed wire
`1`, which were the interleaved augend/addend slots.  Under the contiguous map at `pieceLen = 1`
the single piece has accumulator slot 0 at wire `0`, addend slot 0 at wire `1`, and its CARRY-IN
at wire `2` — so the old input sets a dirty carry and wire 1 comes back `false`.  Setting the
ADDEND (wire 1) makes the adder write the sum into the ACCUMULATOR (wire 0). -/
theorem addend_restore_is_not_inertness :
    Circ.applyNat (rwEnvOf 1 1 1 0) rwAdder (fun p => decide (p = 1)) 0 = true := by
  rw [gRunwayAdd_represents 1 1 1 0]
  decide

/-- **★★ …and it frames.**  Every wire outside `[q, q + pieceCount·(2·pieceLen+1))` is untouched
by the shipped adder.

The bound is NUMERICALLY the pre-repair one: the accumulator bands contribute `pieceCount·pieceLen`
and the addend+carry bands `pieceCount·(pieceLen+1)`, and
`pieceCount·pieceLen + pieceCount·(pieceLen+1) = pieceCount·(2·pieceLen+1)`.  It is now written
literally rather than through `segStride (pieceLen-1)`, which is what lets `0 < pieceLen` be
DROPPED (the interleaved spelling needed it: at `pieceLen = 0` truncated subtraction turned
width 0 / stride 1 into width 1 / stride 3). -/
theorem rwAdder_frame (bits gSep pieceLen q : Nat)
    (f : Nat → Bool) (p : Nat)
    (hp : p < q ∨ q + pieceCount bits gSep * (2 * pieceLen + 1) ≤ p) :
    Circ.applyNat (rwEnvOf bits gSep pieceLen q) rwAdder f p = f p := by
  rw [gRunwayAdd_represents bits gSep pieceLen q f]
  exact relocRunwayAddAt_frame_flush pieceLen q (pieceCount bits gSep) f p hp

/-! ## §3. ★ The CONTRACT obligations -/

/-- **★ `PreservesInvariant` for the shipped adder**, in the `Circ.applyNat` interpretation.

The obligation itself, its interpretation and its shape are untouched by the repair — which is
the correct outcome: a workspace obligation stated at the right level of abstraction should
survive a LAYOUT change with its structure intact.  Only the invariant's spelling moves. -/
theorem rwAdder_preservesInvariant (bits gSep pieceLen q : Nat) (hL : 0 < pieceLen)
    (inState : Unit → (Nat → Bool)) :
    PreservesInvariant (CircIR.interp (rwEnvOf bits gSep pieceLen q) inState)
      (fun c => relocIterReadyAt pieceLen q (q + pieceCount bits gSep * pieceLen)
                  (pieceCount bits gSep) (inState c))
      (fun _ f => relocIterReadyAt pieceLen q (q + pieceCount bits gSep * pieceLen)
                    (pieceCount bits gSep) f)
      (fun _ => rwAdder) :=
  fun c hc => rwAdder_preserves_IterReadyAt bits gSep pieceLen q hL (inState c) hc

/-- The adder's declared workspace, as a NAMED role assignment.  Naming it is what lets §4 exhibit
the `borrowed` role as INHABITED — an inline record cannot be referred to, and an "inhabitance"
witness about a differently-spelled predicate would prove nothing about the certificate. -/
def rwRoles (bits gSep pieceLen q : Nat) :
    WorkspaceRoles Unit (Nat → Bool) where
  clean _ _ := False
  borrowed _ o := ∃ p, (p < q ∨ q + pieceCount bits gSep * (2 * pieceLen + 1) ≤ p)
                       ∧ o = fun f => if f p then 1 else 0
  reset _ _ _ := False

/-- **★ `RestoresBorrowed` at the FRAME role** — every reading outside the adder's declared block
comes back to its entry value. -/
theorem rwAdder_restoresBorrowed (bits gSep pieceLen q : Nat)
    (inState : Unit → (Nat → Bool)) :
    RestoresBorrowed (CircIR.interp (rwEnvOf bits gSep pieceLen q) inState)
      (fun _ => True) (rwRoles bits gSep pieceLen q) (fun _ => rwAdder) := by
  rintro c _ o ⟨p, hp, rfl⟩
  show (if Circ.applyNat (rwEnvOf bits gSep pieceLen q) rwAdder (inState c) p then 1 else 0)
      = (if inState c p then 1 else 0)
  rw [rwAdder_frame bits gSep pieceLen q (inState c) p hp]

/-- The reversible adder declares no `reset` workspace, and that is stated rather than left
implicit — `ResetSafe` here is vacuous BY DESIGN, not by accident. -/
theorem rwAdder_resetSafe_vacuous (bits gSep pieceLen q : Nat)
    (inState : Unit → (Nat → Bool)) :
    ResetSafe (CircIR.interp (rwEnvOf bits gSep pieceLen q) inState)
      (fun _ => True) (rwRoles bits gSep pieceLen q) (fun _ => rwAdder) :=
  resetSafe_of_no_reset (fun _ _ _ h => h)

/-! ## §4. ANTI-VACUITY

Every theorem above is guarded by `relocIterReadyAt` or by a role predicate.  A guard nobody
satisfies, or a role nobody inhabits, makes the certificate empty — and `#verify_clean` cannot see
either. -/

/-- **`relocIterReadyAt` is SATISFIABLE**: the all-zero state satisfies it at every parameter. -/
theorem iterReadyAt_zero (pieceLen q A k : Nat) :
    relocIterReadyAt pieceLen q A k (fun _ => false) := by
  intro m _
  exact ⟨rfl, rfl⟩

/-- **…and it is not TRIVIAL**: a state with a piece's CARRY-IN ancilla set refutes it.  At
`(pieceLen, q, A, k) = (3, 0, 10, 1)` the single addend block starts at `10`, so its carry-in is
wire `13`.  The witness names the wire through `rwAddBase`, so it is correct by CONSTRUCTION at
any parameters rather than by a coincidence of arithmetic — the pre-repair version named
`segBase 3 0 + 10`, an interleaved wire that is not a carry-in at all under the repair. -/
theorem iterReadyAt_not_trivial :
    ¬ relocIterReadyAt 3 0 10 1 (fun p => decide (p = rwAddBase 3 10 0 + 3)) := by
  intro h
  have := (h 0 (by omega)).1
  simp at this

/-- **★ The borrowed role is INHABITED — at the SAME role predicate the certificate uses.** -/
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
is a width-1 RELOCATED Cuccaro with accumulator slot 0 at wire `0`, addend slot 0 at wire `1` and
carry-in at wire `2` (`A = q + pieceCount·pieceLen = 1`), so setting the ADDEND — wire 1 — makes
the adder write the sum into the accumulator bit, wire 0. -/
theorem rwAdder_nonidentity :
    Circ.applyNat (rwEnvOf 1 1 1 0) rwAdder (fun p => decide (p = 1)) 0 = true
      ∧ (fun p => decide (p = 1)) 0 = false := by
  refine ⟨addend_restore_is_not_inertness, rfl⟩

/-- **⚠ `relocKCleanAt` is NOT the invariant** — the correction in the module header, on the
PROGRAM's own predicates.  The implication runs one way only, and stating it as a PROJECTION makes
that manifest in the proof term instead of hiding it inside an imported lemma. -/
theorem iterReady_of_kClean_at (pieceLen q A k : Nat) (f : Nat → Bool)
    (h : relocKCleanAt pieceLen q A k f) : relocIterReadyAt pieceLen q A k f :=
  relocIterReadyAt_of_kCleanAt pieceLen q A k f h

/-- …and the converse is FALSE: a state whose accumulator RUNWAY bit is set is `relocIterReadyAt`
but not `relocKCleanAt`.  At `(pieceLen, q, A, k) = (3, 0, 9, 1)` the accumulator band is `[0,3)`
with runway wire `2`; the addend block is `[9,12)` with top wire `11` and carry-in wire `12`.  The
separating state is wire `2` — exactly the wire the runway carry lands on, so the separation is
the DESIGN and not an accident. -/
theorem kClean_strictly_stronger :
    relocIterReadyAt 3 0 9 1 (fun p => decide (p = 2))
      ∧ ¬ relocKCleanAt 3 0 9 1 (fun p => decide (p = 2)) := by
  constructor
  · intro m hm
    interval_cases m
    exact ⟨by decide, by decide⟩
  · intro h
    have := (h 0 (by omega)).2.1
    simp [rwAccBase] at this

end FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.iterReadyAt_iff
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwAdder_preserves_IterReadyAt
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
