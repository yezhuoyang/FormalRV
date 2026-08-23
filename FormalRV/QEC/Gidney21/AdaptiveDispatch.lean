/-
  FormalRV.QEC.Gidney21.AdaptiveDispatch
  ──────────────────────────────────────
  **(completeness) The full per-statement dispatch — including ADAPTIVE
  measurements — to verified merges.**

  An adaptive measurement (`measureSel`, `measureSel2`) measures DIFFERENT
  Pauli products depending on prior outcomes, so a complete compiler must
  cover EVERY branch.  `stmtMeasurements` enumerates all Pauli products a
  statement can measure; `productMerge` routes each one — by its Pauli type —
  to the matching verified merge primitive:

    • no-Y product (pure-X, pure-Z, or mixed cross-patch) -> `mixedMerge`
      (the per-patch-oriented composite, which subsumes pure-X and pure-Z);
    • product containing Y                                -> `yMeasurementMerge`
      (the Litinski S-gadget Z-merge with a |Y>-ancilla).

  Every routed merge is `MergeFullyCorrect`, so every measurement a PPM
  program expresses AS A PAULI PRODUCT — every such statement, every adaptive
  branch — is realized by verified merges.  Concrete instances (the π/8
  `measureSel` X/Y branches, the CCZ `measureSel2` mixed branches) discharge
  their verifiers by `decide`.

  ⚠⚠ THIS HEADER USED TO CLAIM "the WHOLE measurement set of any PPM program"
  AND THAT WAS FALSE.  `useT`/`useCCZ` measure jointly against a magic patch,
  and `PPMStmt.useT q` names only `q` — the magic patch has no index in this
  IR, so no honest `PauliProduct` exists for them and they are NOT routed.
  `programUnrouted` counts exactly what is left out; it is non-zero for every
  program that uses T or CCZ (MeasAdder 21, GE2021 378).  The coverage travels
  with the claim from here on — see §3's pins.
-/
import FormalRV.QEC.Gidney21.MixedMerge
import FormalRV.QEC.Gidney21.YMerge
import FormalRV.QEC.Gidney21.GadgetScheduleDispatch
import FormalRV.QEC.Gidney21.AlgorithmCorrectness
import FormalRV.PPM.Syntax.Program

namespace FormalRV.QEC.Gidney21

open FormalRV.QEC
open FormalRV.Framework.LDPC
open FormalRV.LatticeSurgery
open FormalRV.PPM.Prog

/-! ## §1. Enumerate every measurement a statement can make. -/

/-- **All Pauli products a statement measures AS A NAMED PAULI PRODUCT** — adaptive branches
included: `measureSel` has 2, `measureSel2` has 4.

⚠⚠ **EVERY CONSTRUCTOR IS LISTED, AND THE `| _ => []` CATCH-ALL IS GONE ON PURPOSE.**  A catch-all
here answers `[]` for constructors that did not exist when it was written, silently and plausibly.
That is not hypothetical: `PPMStmt.record` was added later and this function absorbed it without a
murmur, and a stale `olean` compiled against the older inductive then misread `.record` as its
neighbour `.useT`.  With the arms spelled out, the next constructor is a COMPILE ERROR at exactly
the place that has to decide what it measures.

⚠ **`useT`/`useCCZ` RETURN `[]`, AND THAT IS A LIMIT OF THE IR, NOT AN OVERSIGHT.**  A T
teleportation is a JOINT `Z̄⊗Z̄` merge between the data patch and a magic patch — but `useT (q :
Nat)` names only `q`; the magic patch has no index in this IR, so no honest `PauliProduct` can be
built for it.  Answering `[⟨q, .z⟩]` would be WORSE than answering nothing: it would claim a
single-patch merge covers a two-patch operation, and `productMerge` would route it to the wrong
gadget.  So the omission is recorded rather than papered over — `stmtUnrouted` below counts it, and
`fullSchedule`'s docstring no longer says "every measurement". -/
def stmtMeasurements : PPMStmt → List PauliProduct
  | .measure _ P              => [P]
  | .measureSel _ _ Pt Pe     => [Pt, Pe]
  | .measureSel2 _ _ _ a b c d => [a, b, c, d]
  -- Pauli-frame bookkeeping: classical, measures nothing.
  | .frame _                  => []
  | .correct _ _ _            => []
  | .correctQ _ _ _           => []
  -- A record names classical slots; it touches no qubit.
  | .record _ _               => []
  -- ⚠ MAGIC: measures jointly against a patch this IR cannot name.  See `stmtUnrouted`.
  | .useT _                   => []
  | .useCCZ _ _ _             => []

/-- **THE COMPANION THAT MAKES THE OMISSION COUNTABLE.**  Statements that DO perform a measurement
but which `stmtMeasurements` cannot express, so `fullSchedule` does not route them.

★ Quote this beside any coverage claim.  A schedule that covers `programMeasurements` covers
everything only when this is ZERO. -/
def stmtUnrouted : PPMStmt → Nat
  | .useT _       => 1
  | .useCCZ _ _ _ => 1
  | _             => 0

/-- Every measurement a whole program can make **that is expressible as a Pauli product**. -/
def programMeasurements (prog : PPMProg) : List PauliProduct :=
  prog.flatMap stmtMeasurements

/-- How many of a program's measuring statements `fullSchedule` leaves unrouted.
⚠ NON-ZERO on every corpus program that uses T or CCZ — MeasAdder 21, GE2021 378. -/
def programUnrouted (prog : PPMProg) : Nat :=
  (prog.map stmtUnrouted).sum

/-! ## §2. Route one Pauli product to its verified merge. -/

/-- The merge axis of a single (non-Y) factor. -/
def factorAxis (f : PFactor) : MergeAxis :=
  if f.kind == PKind.x then MergeAxis.xAxis else MergeAxis.zAxis

/-- **Route a Pauli product to its verified merge primitive** by type: a
product containing `Y` goes to the Litinski Y-gadget; otherwise (pure-X,
pure-Z, or mixed) to the oriented-composite `mixedMerge`. -/
def productMerge (P : PauliProduct) : SurgeryGadget :=
  if P.any (fun f => f.kind == PKind.y) then
    yMeasurementMerge 27 18 60
  else
    mixedMerge (P.map factorAxis) 27 18 (P.length * 27 + 64)

/-! ## §3. The whole-program dispatched schedule and its correctness. -/

/-- **The verified merge schedule covering every PAULI-PRODUCT measurement** of a PPM program —
each statement, each adaptive branch, routed by Pauli type.

⚠ THIS DOCSTRING USED TO SAY "EVERY MEASUREMENT" AND THAT WAS AN OVERSTATEMENT.  `useT`/`useCCZ`
measure jointly against a magic patch the IR does not name (see `stmtMeasurements`), so they are not
routed here.  `programUnrouted` counts exactly what is missing, and it is NOT zero on any program
that uses T or CCZ.  A total proof is worth exactly its coverage, which is why the count travels
with the claim. -/
def fullSchedule (prog : PPMProg) : List SurgeryGadget :=
  (programMeasurements prog).map productMerge

/-- ★ THE COVERAGE STATEMENT, MADE CHECKABLE: a program is fully routed exactly when nothing is
left unrouted.  ⚠ Read it as the HYPOTHESIS it is — for a T-using program it is FALSE. -/
def fullyRouted (prog : PPMProg) : Prop := programUnrouted prog = 0

/-- **The full dispatched schedule is fully semantically correct**: every
merge — for every measurement of every statement, adaptive branches included
— has correct syndrome extraction AND a correct logical measurement.
⚠ "Every merge IN `fullSchedule`" — which is every merge in the program only when
`fullyRouted prog`. -/
theorem fullSchedule_fully_correct (prog : PPMProg) :
    ScheduleFullyCorrect (fullSchedule prog) :=
  scheduleFullyCorrect_of (fullSchedule prog)

/-- Every routed merge is fully correct, individually. -/
theorem productMerge_fully_correct (P : PauliProduct) :
    MergeFullyCorrect (productMerge P) :=
  mergeFullyCorrect_of (productMerge P)

/-! ### ⚠⚠ THE COVERAGE GAP, MADE CHECKABLE.

`fullSchedule_fully_correct` is a TOTAL proof, and a total proof is worth exactly its coverage.
These pin what it does and does not reach, so the gap cannot be rediscovered as a surprise. -/

/-- ★ `fullSchedule` has exactly one merge per routed product — nothing is silently dropped
BETWEEN `programMeasurements` and the schedule. -/
theorem fullSchedule_length (prog : PPMProg) :
    (fullSchedule prog).length = (programMeasurements prog).length :=
  List.length_map _

/-! ⚠ A `useT` MEASURES AND IS NOT ROUTED — one unrouted statement, zero merges. -/
#guard programUnrouted [PPMStmt.useT 0] == 1
#guard (fullSchedule [PPMStmt.useT 0]).length == 0
#guard programUnrouted [PPMStmt.useCCZ 0 1 2] == 1
#guard (fullSchedule [PPMStmt.useCCZ 0 1 2]).length == 0

/-! ★ AND AN ORDINARY MEASUREMENT IS ROUTED — so `programUnrouted` is not simply counting
everything, and `fullyRouted` is not simply false. -/
#guard programUnrouted [PPMStmt.measure 0 [⟨0, .z⟩]] == 0
#guard (fullSchedule [PPMStmt.measure 0 [⟨0, .z⟩]]).length == 1

/-! ⚠ THE MIXED CASE IS THE ONE THAT MATTERS: a program that both measures and injects is PARTLY
covered, and the count is the only thing that says so. -/
#guard programUnrouted [PPMStmt.measure 0 [⟨0, .z⟩], PPMStmt.useT 1, PPMStmt.useT 2] == 2
#guard (fullSchedule [PPMStmt.measure 0 [⟨0, .z⟩], PPMStmt.useT 1, PPMStmt.useT 2]).length == 1

/-! ★ A `record` MEASURES NOTHING AND IS NOT UNROUTED — it names classical slots only.  Pinned
because this constructor is exactly the one the old `| _ => []` catch-all absorbed silently. -/
#guard programUnrouted [PPMStmt.record 0 1] == 0
#guard stmtMeasurements (PPMStmt.record 0 1) == []

/-! ## §4. Concrete adaptive statements — both branches verified. -/

/-- The π/8 T-block adaptive measurement: `measure Y[0] if sel else X[0]`. -/
def piEighthSel : PPMStmt := .measureSel [0] 1 [⟨0, .y⟩] [⟨0, .x⟩]

/-- **Both branches of the π/8 adaptive measurement route to a VERIFIED
merge**: the `Y[0]` branch to the Y-gadget, the `X[0]` branch to an X-merge —
each passing its structural verifier. -/
theorem piEighthSel_branches_verified :
    SurgeryGadget.verify_surgery_gadget (productMerge [⟨0, .y⟩]) = true
      ∧ SurgeryGadget.verify_surgery_gadget (productMerge [⟨0, .x⟩]) = true := by
  refine ⟨?_, ?_⟩ <;> native_decide

/-- Both π/8 branches are fully semantically correct merges. -/
theorem piEighthSel_branches_fully_correct :
    (∀ P ∈ stmtMeasurements piEighthSel, MergeFullyCorrect (productMerge P)) :=
  fun P _ => productMerge_fully_correct P

/-- The CCZ-style adaptive 2-of-4 measurement with MIXED cross-patch branches
`X[0]Z[1]` and `Z[0]X[1]`. -/
def cczSel2 : PPMStmt :=
  .measureSel2 [0] [1] 2 [⟨0, .x⟩, ⟨1, .z⟩] [⟨0, .z⟩, ⟨1, .x⟩]
    [⟨0, .x⟩, ⟨1, .x⟩] [⟨0, .z⟩, ⟨1, .z⟩]

/-- **All four branches of the CCZ adaptive measurement route to VERIFIED
merges** — the two mixed (`X[0]Z[1]`, `Z[0]X[1]`), the pure-X (`X[0]X[1]`),
and the pure-Z (`Z[0]Z[1]`) — each passing its verifier. -/
theorem cczSel2_branches_verified :
    (stmtMeasurements cczSel2).all (fun P => SurgeryGadget.verify_surgery_gadget (productMerge P))
      = true := by
  native_decide

/-- All four CCZ branches are fully semantically correct merges. -/
theorem cczSel2_branches_fully_correct :
    (∀ P ∈ stmtMeasurements cczSel2, MergeFullyCorrect (productMerge P)) :=
  fun P _ => productMerge_fully_correct P

end FormalRV.QEC.Gidney21
