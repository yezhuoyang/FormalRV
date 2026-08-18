/-
  FormalRV.Shor.ProgramAdapters.GE2021.LookupAdd.Lowering
  ══════════════════════════════════════════════════════
  CERTIFICATE tier.  ★ **Which part of GE2021's lookup-add the measured-fragment bridge can see** —
  and, just as load-bearing, which part it CANNOT.

  ## The obligation, and why it comes before any value theorem

  `denote_eq_toEGate` (`CircEGateBridge`) is the only route from `Circ.denote` — the honest rail for
  a gadget containing `measure`/`cif` — to the `EGate` image where the repo's measured-reader proofs
  live.  It is guarded by `mzFragment`, and that guard is a property of the emitted TERM: it never
  evaluates a `GExpr`, so it either holds at every parameter tuple or at none.  Establishing it is
  therefore pure well-typedness, provable before and independently of any semantics — which is the
  order `QROM/Forall/` already follows (`Lowering.lean` proves `qromX_mzFragment`, and
  `Functional.lean` is then a one-line application).

  This module does the same job one level up, for `gLaRunwayAt`'s three stages.

  ## The result, in one line

      unaryQROMSeg ⨾ gRunwayAdd            IS   in the measured fragment  (§3, ∀-parameter)
      unaryQROMSeg ⨾ gRunwayAdd ⨾ unlookup is NOT                        (§5, ∀-parameter)

  ## Why the NEGATIVE half is not a caveat but a deliverable

  It fixes the boundary of every downstream proof. `ge2021Unlookup` fails **all three** fragment
  conditions independently (§5): it opens with a Hadamard (`basisDefined`), its phase fixup is a
  `Circ.ctrl` block (`ctrlFree`), and its `measure` and matching `cif` are five stages apart so the
  `mzPeep?` peephole cannot bind them (`mzOnly`).  Any one of those would be fatal alone.

  So `gLaRwAt`'s value CANNOT be obtained by lowering the whole window to `EGate` and reusing the
  reader proofs.  The window splits: the prefix's VALUE through `toEGate` (Step 5), the unlookup's
  FRAME and RESET on `Circ.denote` directly (Step 6).  Attempting the former on the whole window is
  the mistake this module exists to make impossible.

  ## ⚠ The prefix is a REASSOCIATION, and that is discharged, not assumed

  The frozen body is right-nested — `qrom ⨾ (add ⨾ unlookup)` (`RunwayChain/Bodies.laRunwayBody`) —
  so `qrom ⨾ add` is **not a subterm of it**.  §4 proves the two nestings have the same flattened
  `EGate` image, via `CircEGateBridge.eflat_toEGate_seq_assoc`, with all four `mzPeep?` side
  conditions discharged.  Without §4, §3 would be a true theorem about a circuit the program does
  not contain.

  ## Anti-vacuity — §6, and it caught two live traps

  Both halves must actually EMIT at the shipped parameters, and at this gadget that is a real
  question rather than a formality:

  * with an **unbound table** the QROM's `ite (testBit (idx "T" …) …)` predicate reads `0` through
    `GExpr.eval`'s `getD 0`, every word CNOT takes the `skip` branch, and the read silently
    degenerates to its AND-tree skeleton — 43 atoms drop to 28, all of them payload;
  * with an **empty environment** `rwHiE` evaluates `(0+0-1)/0 = 0`, the piece loop is empty, and the
    adder emits NOTHING at all.

  Both are pinned as theorems below, not as comments, because both would have made §3 vacuous while
  leaving it green.

  ## Tier

  CERTIFICATE.  `mzOnly`/`mzFragment` are `CircEGateBridge` vocabulary (TRANSLATION), so §2's
  `rwAdder_mzFragment` cannot live beside the other `rwAdder` structural flags in `Runway/Base.lean`
  — that module is SYNTAX and R11 forbids it the import.  The flag belongs where its vocabulary is
  legal, which is here.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Forall.Lowering
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Base
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Bodies
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021LookupAddLowering

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework (Gate)
open FormalRV.Shor.ProgramAdapters.EGateFlatten
open FormalRV.Shor.ProgramAdapters.CircEGateBridge
open FormalRV.Shor.ProgramAdapters.GE2021QROMForallLowering (qromX qromX_mzFragment mzPeep_qromX_seq)
open FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate (rwAdder rwEnvOf)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies (unlkAt)

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## §1. The two terms

`laPrefix` is stages (1)+(2) of `gLaRunwayAt`; `laWindow` is all three, at the shipped right-nested
association.  The QROM half carries `Nat` layout parameters (that is what `Circ.instantiate`
produces for a gadget argument) and the unlookup half carries `GExpr`s (it is reached through
`Circ.expand`, which substitutes expressions and evaluates nothing) — so §5's refutation holds for
EVERY argument tuple the call site could supply, the shipped one included. -/

/-- **The lookup-add PREFIX**: the segmented unary read, then the carry-runway addition. -/
def laPrefix (W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base : Nat) : Circ :=
  Circ.seq (qromX W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base) rwAdder

/-- **The whole window**, at the frozen program's own right-nested association. -/
def laWindow (W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base : Nat)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE : GExpr) : Circ :=
  Circ.seq (qromX W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base)
    (Circ.seq rwAdder (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE))

/-! ## §2. The ADDER half is in the fragment

`Runway/Base.lean` already proves `rwAdder`'s four structural flags ∀-parameter by `rfl`, for the
reason recorded there: `Circ.expand` produces ONE fixed AST regardless of `(bits, gSep, pieceLen, q)`
— only `toGate`/`wires`/`cost` consume the `VarEnv`.  The same argument gives `mzOnly`, which is the
one flag that module cannot state. -/

/-- `rwAdder` contains no `measure` and no `cif` at all, so `mzOnly` holds trivially — the peephole
arm is never even reached. -/
theorem rwAdder_mzOnly : mzOnly rwAdder = true := rfl

/-- **The carry-runway adder is in the measured fragment**, at every parameter tuple. -/
theorem rwAdder_mzFragment : mzFragment rwAdder = true := rfl

/-! ## §3. ★★★ THE PREFIX IS IN THE MEASURED FRAGMENT

∀-parameter, and ∀ address depth.  Composed from `qromX_mzFragment` (`QROM/Forall/Lowering.lean`,
the ∀-`d` form that replaced a `by decide` at `d = 3`) and §2, by the generic `seq` rule. -/

/-- **★★★ `unaryQROMSeg ⨾ gRunwayAdd` is in the measured fragment** — at every width, every address
depth, every layout and every table offset.

This is what makes `denote_eq_toEGate` available for the lookup-add's value theorem: the prefix's
`Circ.denote` qubit action IS its `toEGate` image's, so the QROM half can be replaced by the repo's
`unaryQROMAt` reader proofs and the adder half by `rwAdder`'s `applyNat` theorems. -/
theorem laPrefix_mzFragment (W addrBase ancBase posBase posStride segLen segStride tOff : Nat)
    (d ctrl base : Nat) :
    mzFragment (laPrefix W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base)
      = true :=
  mzFragment_seq_of
    (qromX_mzFragment W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base)
    rwAdder_mzFragment

/-- The prefix carries no un-expanded `Circ.call`, so §3 is not the `.call` trap in disguise.
(It is in fact implied by §3 — `basisDefined` refuses `.call` — but stating it directly means the
reader does not have to make that inference to trust the footprint claims below.) -/
theorem laPrefix_hasCall (W addrBase ancBase posBase posStride segLen segStride tOff : Nat) :
    ∀ (d ctrl base : Nat),
      (laPrefix W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base).hasCall
        = false := by
  have hq : ∀ (d ctrl base : Nat),
      (qromX W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base).hasCall
        = false := by
    intro d
    induction d with
    | zero => intro ctrl base; rfl
    | succ m ih =>
        intro ctrl base
        show (_ || (_ || (_ || (_ || (_ || _))))) = false
        rw [ih (ancBase + m) (base + 2 ^ m), ih (ancBase + m) base]
        rfl
  intro d ctrl base
  show ((qromX W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base).hasCall
          || rwAdder.hasCall) = false
  rw [hq d ctrl base]
  rfl

/-! ## §4. ★ THE PREFIX IS A LEGITIMATE OBJECT — the reassociation, discharged

The frozen body is `qrom ⨾ (add ⨾ unlookup)`, so `laPrefix` is a REASSOCIATION of a subterm and not
a subterm.  `eflat` erases `seq` association, and every consumer of a lowering reads only the atom
list — so the two nestings are interchangeable exactly where it matters.  All four `mzPeep?` side
conditions close by `rfl`: `qromX`'s head is a `CCX` or a `forRange` (`mzPeep_qromX_seq`),
`rwAdder`'s is a `forRange`, and a `.seq` head is refused outright. -/

/-- **★ The shipped nesting and the prefix nesting have the SAME flattened image.**  ∀ tail — so it
covers `ge2021Unlookup` without needing anything to be true of it. -/
theorem laPrefix_eflat_reassoc (env : VarEnv) (aenv : ArrEnv)
    (W addrBase ancBase posBase posStride segLen segStride tOff : Nat) (d ctrl base : Nat)
    (tail : Circ) :
    eflat (toEGate env aenv
        (Circ.seq (qromX W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base)
          (Circ.seq rwAdder tail)))
      = eflat (toEGate env aenv
          (Circ.seq (laPrefix W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base)
            tail)) :=
  eflat_toEGate_seq_assoc env aenv _ _ _
    (mzPeep_qromX_seq W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base _)
    rfl
    (mzPeep_qromX_seq W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base _)
    rfl

/-- **★ Instantiated at the shipped tail.**  The window's flattened image IS the prefix's followed by
the unlookup's — which is the precise sense in which a prefix theorem is a theorem about the frozen
`gLaRunwayAt`. -/
theorem laWindow_eflat_split (env : VarEnv) (aenv : ArrEnv)
    (W addrBase ancBase posBase posStride segLen segStride tOff : Nat) (d ctrl base : Nat)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE : GExpr) :
    eflat (toEGate env aenv
        (laWindow W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base
          WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE))
      = eflat (toEGate env aenv
          (laPrefix W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base))
        ++ eflat (toEGate env aenv
          (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE)) := by
  rw [show laWindow W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base
          WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE
        = Circ.seq (qromX W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base)
            (Circ.seq rwAdder
              (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE))
      from rfl,
    laPrefix_eflat_reassoc env aenv W addrBase ancBase posBase posStride segLen segStride tOff
      d ctrl base _,
    toEGate_seq env aenv _ _ rfl]
  rfl

/-! ## §5. ★★★ THE REFUTATION — the unlookup is outside the fragment, three times over

F2 of the plan, proved rather than asserted, and proved on the EXPANDED gadget: `unlkAt_is_expansion`
binds `unlkAt` to the frozen `ge2021Unlookup` by `rfl` and `unlkAt_hasCall_false` says nothing is
still hiding behind a `.call`.  Stated on the un-expanded `Circ.call` all three refutations would be
true and worthless — `.call` fails `basisDefined` on its own, so they would be facts about the
identity circuit rather than about the gadget.

All three hold ∀ `GExpr` argument tuple, because none of the three flags evaluates a `GExpr`. -/

/-- **★ Reason 1 — the Hadamard.**  Stage (1) is an X-BASIS measurement, so it opens with `Circ.H`,
which has no basis-state meaning at all.  This is the deepest of the three: it is not a translation
limitation but the statement that the unlookup's content is a PHASE, and no basis rail carries it. -/
theorem unlkAt_not_basisDefined (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE
    ppLowE ppHighE tOffE : GExpr) :
    (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE).basisDefined
      = false := rfl

/-- **★ Reason 2 — the quantum control.**  Stage (3)'s phase fixup is `maskedPhaseFlips`, whose leaf
is `Circ.ctrl (ppLow+mL) (Z (ppHigh+mH))`.  `EGate` has no controlled-block constructor, so
`toEGate` would DROP that control and the gadget would fire unconditionally —
`CircEGateBridge.ctrl_is_load_bearing` exhibits a state where that changes the answer. -/
theorem unlkAt_not_ctrlFree (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE
    ppLowE ppHighE tOffE : GExpr) :
    (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE).ctrlFree
      = false := rfl

/-- **★ Reason 3 — the split peephole.**  `mzOnly` admits `measure`/`cif` only as the two adjacent
halves of `measure q c ⨾ cif c (X q)`.  Here the `measure` is stage (1) and its matching `cif` is
stage (5), with the two power products, the phase fixup and both releases in between — five stages
apart, so `mzPeep?` cannot bind them and neither classical operation is licensed. -/
theorem unlkAt_not_mzOnly (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE
    ppLowE ppHighE tOffE : GExpr) :
    mzOnly (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE)
      = false := rfl

/-- The unlookup is outside the fragment. -/
theorem unlkAt_not_mzFragment (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE
    ppLowE ppHighE tOffE : GExpr) :
    mzFragment (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE)
      = false := rfl

/-- **★★★ …and therefore the WHOLE WINDOW is outside it**, whatever the QROM's parameters.

Routed through `basisDefined`, deliberately: it is the only one of the three flags with no
recogniser that could rescue it (`mzOnly` has the peephole — `mzFragment_seq_of`'s docstring records
that a `seq` can be in the fragment while both halves are out).  So this refutation cannot be
defeated by a cleverer `toEGate`. -/
theorem laWindow_not_mzFragment
    (W addrBase ancBase posBase posStride segLen segStride tOff : Nat) (d ctrl base : Nat)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE : GExpr) :
    mzFragment (laWindow W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base
        WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE)
      = false :=
  mzFragment_seq_false_of_right (by
    show (rwAdder.basisDefined
            && (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE
                  ppHighE tOffE).basisDefined) = false
    rw [unlkAt_not_basisDefined]
    exact Bool.and_false _)

/-! ## §6. ANTI-VACUITY, at the SHIPPED parameters

`fullEnvG` (`GE2021Paper.lean:1128`) ships `w = 3, W = 5, bits = 6, gSep = 3, pieceLen = 4,
qStart = 0`, and `gLaRunwayAt` instantiates the read at `posBase = q+2 = 2`, `posStride = 2`,
`segLen = gSep = 3`, `segStride = 2·pieceLen+1 = 9`.  Window 0's address zone sits just above the
`pieceCount·(2·pieceLen+1) = 18`-wire accumulator, at `addrBase = 19`, `ancBase = 22`.

`pieceLen = 4 ≠ 1`, so this is not the degenerate point where every payload register is zero bits
wide and both sides of a value theorem collapse to `0`. -/

/-- The shipped window-0 read. -/
def qromShipped : Circ := qromX 5 19 22 2 2 3 9 0 3 900 0

/-- The shipped adder environment: `bits = 6, gSep = 3, pieceLen = 4, q = 0`. -/
def envShipped : VarEnv := rwEnvOf 6 3 4 0

/-- **The QROM half really emits** — 43 atoms at the shipped tuple, against the frozen program's own
table. -/
theorem qromShipped_emits :
    (eflat (toEGate envShipped FormalRV.Shor.Program.GidneyPrograms.arrs qromShipped)).length
      = 43 := by decide

/-- **The adder half really emits** — 48 atoms, i.e. both carry-runway pieces. -/
theorem rwAdderShipped_emits :
    (eflat (toEGate envShipped FormalRV.Shor.Program.GidneyPrograms.arrs rwAdder)).length
      = 48 := by decide

/-- **★ So §3 is a fragment claim about a 91-atom circuit**, not about `skip`. -/
theorem laPrefixShipped_emits :
    (eflat (toEGate envShipped FormalRV.Shor.Program.GidneyPrograms.arrs
      (laPrefix 5 19 22 2 2 3 9 0 3 900 0))).length = 91 := by decide

/-- **★ Both halves are represented in the flattened prefix**: a measured wire (only the QROM emits
one) and a Toffoli (the adder's Cuccaro `CCX` — the QROM's node `CCX`s are there too, so this is the
weaker of the two witnesses; the measured wire is the discriminating one). -/
theorem laPrefixShipped_has_both :
    ((eflat (toEGate envShipped FormalRV.Shor.Program.GidneyPrograms.arrs
        (laPrefix 5 19 22 2 2 3 9 0 3 900 0))).any
      (fun a => match a with | Sum.inr _ => true | Sum.inl _ => false))
    ∧ ((eflat (toEGate envShipped FormalRV.Shor.Program.GidneyPrograms.arrs
        (laPrefix 5 19 22 2 2 3 9 0 3 900 0))).any
      (fun a => match a with | Sum.inl (Gate.CCX _ _ _) => true | _ => false)) := by
  constructor <;> decide

/-! ### ⚠ The two traps §6 is defending against

Both are live: each turns a green §3 into a statement about a circuit that does almost nothing, and
neither is visible to `mzFragment`, which never evaluates a `GExpr`. -/

/-- **⚠ TRAP 1 — the unbound table silently empties the read.**  `GExpr.eval`'s array lookup ends in
`.getD 0`, so with no `"T"` in the `ArrEnv` the gadget's `ite (testBit (idx "T" …) …)` predicate is
`testBit 0 _ = false` at every bit, every word CNOT takes the `skip` branch, and the read degenerates
to its bare AND-tree skeleton: 43 atoms become 28, and the 15 that vanish are exactly the payload.

This is why §6's witnesses run against `GidneyPrograms.arrs` and not against `[]`. -/
theorem unbound_table_empties_the_read :
    (eflat (toEGate envShipped [] qromShipped)).length = 28
    ∧ (eflat (toEGate envShipped [] qromShipped)).length
        < (eflat (toEGate envShipped FormalRV.Shor.Program.GidneyPrograms.arrs
            qromShipped)).length := by
  constructor <;> decide

/-- **⚠ TRAP 2 — the empty environment empties the ADDER entirely.**  `rwAdder`'s piece loop runs to
`rwHiE = (bits + gSep - 1)/gSep`, which at the empty environment is `(0 + 0 - 1)/0 = 0` by `Nat`'s
truncated subtraction and division-by-zero conventions.  The loop is then empty and the adder emits
NOTHING — so a §3 witness taken at `env = []` would be a fragment claim about the QROM alone. -/
theorem empty_env_empties_the_adder :
    (eflat (toEGate [] FormalRV.Shor.Program.GidneyPrograms.arrs rwAdder)).length = 0 := by decide

/-- **★ The negative control for §3.**  Fragment membership is not automatic for a two-stage `seq`
at these parameters: replace the adder by the unlookup and the SAME shape is refuted.  So §3 is a
fact about `gRunwayAdd`, not about `Circ.seq`. -/
theorem prefix_membership_is_not_automatic
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE : GExpr) :
    mzFragment (Circ.seq qromShipped
        (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE)) = false
    ∧ mzFragment (laPrefix 5 19 22 2 2 3 9 0 3 900 0) = true :=
  ⟨mzFragment_seq_false_of_right (unlkAt_not_basisDefined ..),
   laPrefix_mzFragment 5 19 22 2 2 3 9 0 3 900 0⟩

end FormalRV.Shor.ProgramAdapters.GE2021LookupAddLowering

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddLowering.rwAdder_mzOnly
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddLowering.rwAdder_mzFragment
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddLowering.laPrefix_mzFragment
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddLowering.laPrefix_hasCall
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddLowering.laPrefix_eflat_reassoc
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddLowering.laWindow_eflat_split
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddLowering.unlkAt_not_basisDefined
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddLowering.unlkAt_not_ctrlFree
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddLowering.unlkAt_not_mzOnly
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddLowering.unlkAt_not_mzFragment
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddLowering.laWindow_not_mzFragment
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddLowering.qromShipped_emits
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddLowering.rwAdderShipped_emits
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddLowering.laPrefixShipped_emits
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddLowering.laPrefixShipped_has_both
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddLowering.unbound_table_empties_the_read
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddLowering.empty_env_empties_the_adder
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddLowering.prefix_membership_is_not_automatic
