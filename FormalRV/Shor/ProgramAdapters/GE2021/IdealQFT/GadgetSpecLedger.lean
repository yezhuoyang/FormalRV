/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetSpecLedger
  ══════════════════════════════════════════════════════════════════════════════
  ★★★★★★ **TIER 0 — ONE UNIFORM ENTRY PER GADGET, FOR ALL 33.  ZERO THEOREMS.**

  **DEFINES AND CITES.  DISCHARGES NOTHING.  CONTAINS NO THEOREM.**

  ## The problem this module exists to fix

  `GadgetLedger` counts the gadgets the ideal-QFT program reaches (33, split 20 UNITARY /
  13 CHANNEL) and says of them: *"3 of 33 have a spec; 1 of 33 has a discharged one."*  That census
  is now badly out of date — but nothing said so, because the specifications are scattered across
  at least six modules under at least five naming conventions:

  | convention | example | home |
  |---|---|---|
  | `*Rel` | `CopyWindowRel` | `GadgetSpecs.lean` |
  | `*Spec` | `AdderStageSpec`, `HadamardsChannelSpec` | `Chain.lean` |
  | `Is*` / `*Chain` / `*Palindrome` | `IsRecordFold`, `ThreeLegChain`, `LoadActUnloadPalindrome` | `Chain.lean` |
  | `*Confined` / `*Disjoint` | `CuccaroChainConfined`, `PrepMaskedDisjoint` | `GadgetSpecs.lean` |
  | `*RulesOut*` / `*IsNotFree` | `CxCascadeRulesOutIdentity` | `GadgetSpecs.lean`, `Chain.lean` |
  | `*_meets_*` (a THEOREM, not a spec) | `gLaRwAtLoaded_meets_palindrome` | `CertInstances.lean` |

  Several are named for the OPERATION (`AdderStageSpec`, `LadderFoldStageSpec`) rather than for the
  gadget, so `grep <gadget>` finds nothing.  There has been no single place that says, per gadget,
  what it is supposed to DO, on which rail, with which frame, and whether the anti-vacuity clause is
  discharged.  That is what this module is.

  ## What an entry carries, and why each field is separate

  A `GadgetSpecEntry` has FIELDS, not a conjunction.  A conjunction of six clauses is discharged by
  one theorem and reviewed as one object; six fields force each clause to name its own evidence, and
  make "which of the six is open?" a lookup rather than a proof-reading exercise.

  * `cls` — UNITARY, CHANNEL-DIRECTLY, or CHANNEL-ONLY-THROUGH-CALLEES.  ⚠ The three-way split is
    not decoration: the first census of this program used a SHALLOW test with no `.call` arm and
    reported **27/6** instead of the true **20/13** (`GadgetLedger.lean:25-34`).  Seven gadgets are
    channels *only* through their callees, and those seven are exactly the ones a shallow reader
    mis-files.  Naming the reason inside the entry is what stops that recurring.
  * `rail` — which semantics can SEE the gadget's action.  A value-rail spec for a channel gadget is
    a spec about the wrong object: `Circ.applyNat` sends `.H` to the identity, and
    `Fold/Channel.lean:127-129` proves `applyNatDefined = false` for all three runway fold levels.
  * `action`, `frame`, `antiVacuity` — three clauses, three statuses.
  * `defects` — known scope limits, refutations and interface faults, in the entry itself rather
    than in a module header nobody reads when quoting the gadget.

  ## ⚠ WHAT A CITATION IS WORTH HERE — stated, because it varies

  Every citation carries a `bound` flag.

  * `bound := true` — the declaration is in this module's IMPORT CLOSURE and its name appears in
    `§5 boundSpecNames`, a `List Lean.Name` built from `` `` ``-quotations.  Those quotations are
    resolved by the ELABORATOR: a name that does not exist is a compile error.  `#guard`s in §5 then
    check that every `bound := true` citation string is one of them.  So a `bound := true` citation
    is machine-checked to name a real declaration.
  * `bound := false` — the declaration lives in a module this one does NOT import (`Chain`,
    `CertInstances`, `GadgetAntiVacuity*`, `ArithSemanticDischarge`, `PinnedSeam`, `Fold/TwoPass`,
    `QROM/CoherentReader`, …).  Those are CERTIFICATE-tier modules of 50–350 kB; importing them
    would make this ledger heavier than everything it indexes, and a spec ledger that cannot be read
    without loading every proof has defeated its own purpose.  Such a citation is checked only
    TEXTUALLY, by `.recycle_design/validate_gadget_spec_ledger.py`.

  ⇒ **A `bound := false` citation is evidence, not proof.**  Said here so nobody quotes this ledger
  as if every line were kernel-checked.

  ## ⚠ THE REFUTATIONS ARE IN THE LEDGER, NOT HIDDEN BEHIND IT

  `§6` lists, as data, the specs in this column that are FALSE, UNSATISFIABLE, PROVER-CHOSEN or
  CONTENT-FREE.  A ledger that showed only its green rows would be worse than no ledger.

  ⚠ **AN EARLIER REVISION CLAIMED, IN PROSE, THAT `§6` LISTED *EVERY* SUCH SPEC.  THAT WAS FALSE.**
  `badSpecs` had 11 entries while `SpecContentTest` already proved ELEVEN MORE obligations
  content-free under one uniform test — including FOUR of this ledger's own REPAIRS of earlier
  content-free obligations, which is the worst kind to omit: a repair that is itself content-free
  repairs nothing.  The eleven are now in `§6`, cited to the theorems that already prove them.

  ⇒ The prose claim is replaced by a MECHANICAL one.  `§6a` carries `paramOnlyCensus`, an
  elaborator-checked enumeration of every PARAMETER-ONLY obligation of this column, and `§7c`
  `#guard`s that each census name is adjudicated by EXACTLY ONE of `badSpecs` (content-free) and
  `liveSpecs` (excludes something), that the two lists are disjoint, and that every content-free
  row of `§6` is in the census.  The split is 14 content-free / 5 live.  ⚠ `§6a` states the scope
  the census does NOT cover — the eight `.refuted` rows are semantic obligations over circuits and
  states, and no mechanical completeness claim is made for that class.  Read `§6a` before quoting
  `§6` as complete.

  Two of the entries in `§6` are found by THIS module and were not previously recorded anywhere:

  * `GadgetSpecs.MaskedPhaseFlipsNeedsPhaseClause` unfolds to `∀ f : Nat → Bool, f = f`;
  * `GadgetSpecs.MulAccUsesShiftedConstant` unfolds to `∀ i, X = X`.

  Both are closed by `fun _ => rfl` with no reference to any circuit — the same shape
  `CertInstances.relocUsesHighScratch_is_content_free` already records for `RelocUsesHighScratch`
  and calls "the third instance in the module".  These are the fourth and fifth.
  ⚠ ATTRIBUTABLE CONTROL, run in the kernel before this was written: the same `rfl` proof does NOT
  close `MulInPlaceInverseIsNotFree` or `CopyWindowRulesOutIdentity`, two obligations in the same
  file — both give `type mismatch: rfl has type ?a = ?a`.  So the finding is about those two
  obligations, not about `rfl` being a universal solvent.  Re-checked textually by
  `.recycle_design/validate_gadget_spec_ledger.py` (checks C2a–C2f, controls NC-C2a/NC-C2b/NC-C2c).

  ## ⚠ WHAT THIS MODULE DOES NOT CLAIM

  It does not discharge anything.  It does not assert that any cited theorem is CORRECT, only that
  it exists and is aimed at the clause the entry names.  It does not claim the 33 specs are
  jointly sufficient for the program's correctness — the composition is `Chain`'s and
  `ProgramStageLedger`'s obligation, and the ledger's own §5 shows five gadgets whose ACTION is
  still unspecified.

  ## Tier

  `scripts/check_layering.py` assigns this module CERTIFICATE by the `*` catch-all (only `*.Spec`
  is pinned to OBLIGATION), and CERTIFICATE is outward-unconstrained — so the import list below is
  legal.  The **ZERO THEOREMS** discipline is the one that matters, and it is kept: this file
  declares only `inductive`, `structure` and `def`, plus `#guard` regression tests, which create no
  declaration and are invisible to `#verify_clean`.  Precedent: `GadgetSpecs.lean` (65 defs, 0
  theorems); `GadgetLedger.lean` for the ledger-as-data shape.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetSpecs
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.IQFTStageSpec
import FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageReferences
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetLedger
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies
import FormalRV.Shor.ProgramAdapters.GE2021.Coset.Bodies
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Bodies
import FormalRV.Shor.ProgramAdapters.GE2021.RunwayChain.Bodies
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Base

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetSpecLedger

set_option autoImplicit false

/-! ## §1. THE VOCABULARY -/

/-- **Which class a gadget is in, AND WHY.**

⚠ `channelViaCallees` exists as its own constructor because the distinction is the one the first
census got wrong: a body containing no `H`, no `measure` and no `cif` is still a channel if any
gadget it CALLS is one.  `GadgetLedger.isChannelDeep` is the predicate that decides this;
`GadgetLedger.isChannelBody` is the shallow one that must not be used and is kept only because the
deep test is defined in terms of it. -/
inductive GadgetClass
  /-- No `H`, no `measure`, no `cif` anywhere in the transitive call closure. -/
  | unitary
  /-- The gadget's OWN body contains `H`, `measure` or `cif`. -/
  | channelDirect
  /-- The gadget's own body is `H`/`measure`/`cif`-free; a CALLEE is not. -/
  | channelViaCallees
deriving Repr, DecidableEq

/-- **Which semantics can SEE the gadget's action.**

⚠ Choosing this wrong is how a true theorem ends up being about the wrong object.  `Circ.applyNat`
and `Circ.denote` erase `.H`; `Circ.toGate` erases `.H`, `.Rz`, `.measure`, `.cif`, `.prim`, `.call`
and `.inv`, and DROPS a `.ctrl`'s control.  `Circ.toBaseCom` is the only H-faithful route. -/
inductive ActionRail
  /-- `Circ.applyNat` / `Equiv.Represents` / `Gate.applyNat` — reversible, basis-state. -/
  | value
  /-- `Circ.toBaseCom` / `BaseCom.c_eval` — the density channel. -/
  | channel
  /-- Diagonal: the gadget MOVES nothing, so its entire content is an ANGLE and no basis-state rail
      can see it. -/
  | phase
  /-- Only the SHAPE of the emitted term is specified (a fold, a palindrome, a three-leg chain).
      No action is claimed on any rail. -/
  | schedule
deriving Repr, DecidableEq

/-- **What is known about a clause today.** -/
inductive ClauseStatus
  /-- A theorem in this repo proves it; `ref` names that theorem. -/
  | discharged
  /-- The clause is written down as a `Prop`; nothing proves it. -/
  | statedOnly
  /-- No spec of this kind exists for this gadget anywhere. -/
  | absent
  /-- The clause AS WRITTEN is false, unsatisfiable, or prover-chosen; `ref` names the refutation. -/
  | refuted
  /-- The clause is TRUE of everything — it constrains no circuit.  ⚠ Distinct from `discharged`:
      a content-free clause has a proof and no content. -/
  | contentFree
deriving Repr, DecidableEq

/-- A pointer to an existing declaration.

`bound = true` ⇒ the name is in `§5 boundSpecNames` and therefore elaborator-checked to exist.
`bound = false` ⇒ text only; checked by `.recycle_design/validate_gadget_spec_ledger.py`. -/
structure Citation where
  /-- Fully-qualified Lean name, or `""` when no such declaration exists. -/
  decl : String
  /-- `File.lean:line`, first-hand. -/
  site : String
  /-- Is `decl` in this module's import closure and listed in `boundSpecNames`? -/
  bound : Bool
deriving Repr, DecidableEq

/-- The empty citation — for a clause that has no evidence at all. -/
def noCitation : Citation := { decl := "", site := "", bound := false }

/-- One clause of one gadget's specification. -/
structure Clause where
  /-- One line: what the clause says.  Prose is the INDEX, `ref` is the object. -/
  statement : String
  /-- The spec `Prop` this clause is (or `noCitation` if none exists). -/
  spec : Citation
  /-- The theorem that discharges/refutes it (or `noCitation`). -/
  evidence : Citation
  status : ClauseStatus
  /-- `true` when THIS module writes the spec because none existed. -/
  isNew : Bool
deriving Repr, DecidableEq

/-- ★ **ONE ENTRY PER GADGET.** -/
structure GadgetSpecEntry where
  /-- The gadget's name in `GE2021IdealQFT.idealEnv`. -/
  name : String
  /-- Call-graph depth from `ge2021IdealQFTFullShor` (0 = leaf). -/
  level : Nat
  cls : GadgetClass
  /-- ⚠ For `channelViaCallees`, WHICH callee makes it one.  Empty otherwise. -/
  channelReason : String
  /-- The `*_is_library` / `.find` theorem that pins this gadget's body to the shipped library. -/
  anchor : Citation
  rail : ActionRail
  /-- WHAT IT COMPUTES. -/
  action : Clause
  /-- WHICH WIRES IT MUST NOT TOUCH / what it must restore. -/
  frame : Clause
  /-- WHAT THE SPEC RULES OUT. -/
  antiVacuity : Clause
  /-- Known defects and scope limits, one per string. -/
  defects : List String
deriving Repr, DecidableEq

/-! ## §2. THE THREE SPECS THIS MODULE WRITES

Reuse is the standing order, so these three exist only because the census found nothing to point
at.  Each is marked `isNew := true` in its gadget's entry. -/

/-! ### §2a. NEW — `maskedPhaseFlips`' PHASE CLAUSE

`GadgetSpecs` §12 says of this gadget: *"its entire content is in the PHASE clause"*, and then
never writes one.  `GadgetSpecs.MaskedPhaseFlipsIsDiagonal` says only that it moves nothing —
which `Circ.skip` also satisfies — and the obligation that was supposed to record that gap,
`MaskedPhaseFlipsNeedsPhaseClause`, is `∀ f, f = f` (§6).  So the gadget with the most dangerous
failure mode in the program (its phases were once ALL SILENTLY SKIPPED because `Tbar` was unbound —
`GadgetAntiVacuityArith.maskedPhaseFlips_is_the_identity_when_Tbar_is_unbound`) had no clause
capable of detecting that failure.

The body (`Unlookup/Bodies.lean:81-83`) is

    forRange mL < 2^kL ( forRange mH < 2^kH
      ( ite (testBit Tbar[tOff+mL] mH) (ctrl (ppLow+mL) (Z (ppHigh+mH))) skip ) )

so one cell contributes `π` exactly when the table bit is set AND both power-product wires are set.
Written as a fold over the two loop counts, matching `Spec.ladderAngleSum`'s idiom, so the shape
lines up with the loop's own recursion rather than with a `Finset` sum. -/

/-- The angle ONE masked flip contributes on machine state `f`.

⚠ `tbit mL mH` abstracts `Nat.testBit (Tbar[tOff + mL]) mH` — the table is a PARAMETER because
`Tbar` is an `ArrEnv` lookup that a pure spec must not perform, and because the historic defect was
exactly that lookup silently returning `0`.  A spec that inlined the lookup could not express the
defect it exists to catch. -/
noncomputable def mpfStepAngle (ppLow ppHigh : Nat) (tbit : Nat → Nat → Bool) (f : Nat → Bool)
    (mL mH : Nat) : Real :=
  if tbit mL mH && f (ppLow + mL) && f (ppHigh + mH) then Real.pi else 0

/-- The angle row `mL` contributes, accumulated over the first `n` high indices. -/
noncomputable def mpfRowAngle (ppLow ppHigh : Nat) (tbit : Nat → Nat → Bool) (f : Nat → Bool)
    (mL : Nat) : Nat → Real
  | 0 => 0
  | n + 1 => mpfRowAngle ppLow ppHigh tbit f mL n + mpfStepAngle ppLow ppHigh tbit f mL n

/-- **NEW — THE PHASE `maskedPhaseFlips` CONTRIBUTES**, accumulated over the first `nL` rows of the
`2^kL × 2^kH` grid. -/
noncomputable def MaskedPhaseFlipsAngle (kH ppLow ppHigh : Nat) (tbit : Nat → Nat → Bool)
    (f : Nat → Bool) : Nat → Real
  | 0 => 0
  | nL + 1 =>
      MaskedPhaseFlipsAngle kH ppLow ppHigh tbit f nL
        + mpfRowAngle ppLow ppHigh tbit f nL (2 ^ kH)

/-- **NEW — ANTI-VACUITY WITH TEETH.**  There is a table and a machine state on which the
accumulated angle is NOT `0`.

⚠ This is what `MaskedPhaseFlipsNeedsPhaseClause` was meant to say.  Unlike that obligation it is an
EXISTENCE claim, so it cannot be closed by `rfl`, and it is FALSE of a gadget whose table lookup
returns `0` everywhere — which is the defect this repo shipped. -/
def MaskedPhaseFlipsPhaseFires (kL kH ppLow ppHigh : Nat) : Prop :=
  ∃ (tbit : Nat → Nat → Bool) (f : Nat → Bool),
    MaskedPhaseFlipsAngle kH ppLow ppHigh tbit f (2 ^ kL) ≠ 0

/-- **NEW — AND IT IS SILENT ON A CLEAR TABLE.**  The other half of the truth table: with every
table bit clear the gadget contributes nothing, at every state and every row count.

⚠ Both clauses are needed.  `MaskedPhaseFlipsPhaseFires` alone is satisfied by an UNCONDITIONAL
phase ladder that ignores `Tbar`; this one rules that out. -/
def MaskedPhaseFlipsSilentOnClearTable (kH ppLow ppHigh : Nat) : Prop :=
  ∀ (f : Nat → Bool) (nL : Nat),
    MaskedPhaseFlipsAngle kH ppLow ppHigh (fun _ _ => false) f nL = 0

/-! ### §2b. NEW — THE REPAIR OF `MaskedPhaseFlipsNeedsPhaseClause`

The broken obligation is `∀ f, MaskedPhaseFlipsIsDiagonal f f`, i.e. `∀ f, f = f`.  Its docstring
claims it records that "the two are distinguishable only [in the phase]"; the statement mentions
neither the gadget nor `Circ.skip` nor any phase.

The content it was after is: **diagonality is not a specification, because two diagonal actions can
differ.**  That is an existence claim about a PAIR, and it is stated here on an abstract
phase-carrying action so it stays at spec tier. -/

/-- A phase-carrying action, as `PMap` presents one: a permutation of machine states and an angle
per state.  ⚠ Deliberately abstract — nothing about `Circ` — so the obligation below is a statement
about DIAGONAL GADGETS in general and not about one lowering. -/
structure DiagonalAction where
  /-- Where the action sends a machine state. -/
  moves : (Nat → Bool) → (Nat → Bool)
  /-- The angle it contributes there. -/
  phase : (Nat → Bool) → Real

/-- The action moves nothing. -/
def IsDiagonalAction (a : DiagonalAction) : Prop := ∀ f, a.moves f = f

/-- **NEW — THE REPAIRED ANTI-VACUITY.**  Two DIAGONAL actions can carry different phases, so a
specification whose only clause is diagonality does not determine the gadget.

⇒ `maskedPhaseFlips` needs `MaskedPhaseFlipsAngle` (§2a) as well as
`GadgetSpecs.MaskedPhaseFlipsIsDiagonal`, and this is the statement that says so. -/
def DiagonalityAloneDoesNotDetermineTheGadget : Prop :=
  ∃ a b : DiagonalAction, IsDiagonalAction a ∧ IsDiagonalAction b ∧ a.phase ≠ b.phase

/-! ### §2c. NEW — INTERFACE FAITHFULNESS

`gModExpIdealLoaded` declares seventeen parameters and its body reads fifteen.
`ArithSemanticDischarge` §6 proves that two call sites differing ONLY at positions 10 (`recBase`)
and 16 (`nA`) compile to the SAME circuit, at every fuel and environment.

⇒ Any spec for that gadget mentioning either parameter can neither be discharged nor refuted BY THE
CIRCUIT.  That is not a proof problem, it is an interface problem, and it has no name in this repo.
Here is one, stated generically so every gadget can be held to it. -/

/-- **NEW — EVERY DECLARED PARAMETER IS LIVE.**  For each declared position, changing that argument
ALONE changes the compiled circuit.

⚠ `compile` takes the whole argument vector, so both sides are determined by the gadget: there is no
free parameter for a prover to choose.  ⚠ `gModExpIdealLoaded` FAILS this at `arity = 17` — see
`§6`.  The obligation is stated anyway, because an interface fault that has no obligation is
invisible. -/
def EveryDeclaredParameterIsLive {C : Type} (arity : Nat) (compile : (Nat → Nat) → C) : Prop :=
  ∀ i, i < arity → ∃ a b : Nat → Nat, (∀ j, j ≠ i → a j = b j) ∧ compile a ≠ compile b

/-- **NEW — the witness form of a violation**: position `i` is DEAD.  The gadget compiles the same
circuit however that argument varies. -/
def ParameterIsDead {C : Type} (compile : (Nat → Nat) → C) (i : Nat) : Prop :=
  ∀ a b : Nat → Nat, (∀ j, j ≠ i → a j = b j) → compile a = compile b

/-! ## §3. THE 33 ENTRIES

Order is the call-graph level given by `GadgetLedger`'s transitive closure: leaves first.
Every `site` was read first-hand. -/

/-! ### §3a. L0 — the twelve leaves -/

private def cit (d s : String) : Citation := { decl := d, site := s, bound := false }
private def bcit (d s : String) : Citation := { decl := d, site := s, bound := true }

private def GS : String := "FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetSpecs."
private def CI : String := "FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.CertInstances."
private def CH : String := "FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Chain."
private def AVA : String := "FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityArith."
private def AVC : String := "FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel."
private def ASD : String := "FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ArithSemanticDischarge."
private def PS : String := "FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PinnedSeam."
private def SP : String := "FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Spec."
private def IQS : String := "FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.IQFTStageSpec."

/-- ⚠ The stage-5 SPECS moved to the single backbone file on 2026-08-12
(`Audit/GidneyEkera2021/GE2021SpecBackbone`); only the reference UNITARY `idealReadRef` stayed in
`IQFTStageSpec`.  Citations for the moved specs must use this prefix, or the `claimedBound` guard
(which checks citations against elaborator-checked NAMES) fails — as it did. -/
private def BKB : String := "FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone."
private def SR : String := "FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageReferences."
/-- `SpecContentTest` — the uniform `Live` / `ContentFree` adjudication of the parameter-only
obligations.  ⚠ It IMPORTS this module, so its citations can never be `bound := true` here. -/
private def BCM : String := "FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.BlockComposition."
private def SC : String := "FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition."
private def SCT : String := "FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.SpecContentTest."
/-- This module's own namespace, for the three specs it writes. -/
private def SL : String := "FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetSpecLedger."
private def CB : String := "FormalRV.Shor.ProgramAdapters.GE2021CosetBodies."
private def UB : String := "FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies."
private def IB : String := "FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies."
private def RCB : String := "FormalRV.Shor.ProgramAdapters.GE2021RunwayChainBodies."
private def RWB : String := "FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate."
private def FTP : String := "FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass."
private def LAC : String := "FormalRV.Shor.ProgramAdapters.GE2021LookupAddChain."
private def UPS : String := "FormalRV.Shor.ProgramAdapters.GE2021UnlookupPhaseStage."
private def QCR : String := "FormalRV.Shor.ProgramAdapters.GE2021QROMCoherentReader."
private def UV : String := "FormalRV.Shor.ProgramAdapters.GE2021UnlookupValue."

/-- `cuccaroMAJ a b c = CX c b ⨾ CX c a ⨾ CCX a b c`. -/
def e_cuccaroMAJ : GadgetSpecEntry where
  name := "cuccaroMAJ"
  level := 0
  cls := .unitary
  channelReason := ""
  anchor := bcit (CB ++ "majBody_is_library") "Coset/Bodies.lean:203"
  rail := .value
  action :=
    { statement := "b ↦ b⊕c, a ↦ a⊕c, c ↦ c ⊕ ((a⊕c) ∧ (b⊕c)) — the majority, on the ALREADY-UPDATED a,b"
    , spec := bcit (GS ++ "MajRel") "GadgetSpecs.lean:148"
    , evidence := cit (CI ++ "majRel_discharged") "CertInstances.lean:3998"
    , status := .discharged, isNew := false }
  frame :=
    { statement := "every wire other than a, b, c is unchanged (4th conjunct of MajRel); a,b,c pairwise distinct"
    , spec := bcit (GS ++ "CuccaroDistinct") "GadgetSpecs.lean:163"
    , evidence := cit (CI ++ "cuccaroDistinct_at_the_chain_triples") "CertInstances.lean:4045"
    , status := .discharged, isNew := false }
  antiVacuity :=
    { statement := "MAJ is not the identity: on a=b=false, c=true it sets both a and b"
    , spec := bcit (GS ++ "MajRulesOutIdentity") "GadgetSpecs.lean:166"
    , evidence := cit (CI ++ "maj_rulesOutIdentity") "CertInstances.lean:1130"
    , status := .discharged, isNew := false }
  defects :=
    [ "the AST is ALSO identified with the repo's verified gate (CertInstances.cuccaroMAJ_is_repo_gate, :1517) — that identification, not MajRel, is what transfers the repo's adder theorems" ]

/-- `cuccaroUMA a b c = CCX a b c ⨾ CX c a ⨾ CX a b`. -/
def e_cuccaroUMA : GadgetSpecEntry where
  name := "cuccaroUMA"
  level := 0
  cls := .unitary
  channelReason := ""
  anchor := bcit (CB ++ "umaBody_is_library") "Coset/Bodies.lean:206"
  rail := .value
  action :=
    { statement := "c ↦ c ⊕ (a∧b), then a ↦ a ⊕ c', then b ↦ b ⊕ a' — un-majority and deposit the sum"
    , spec := bcit (GS ++ "UmaRel") "GadgetSpecs.lean:155"
    , evidence := cit (CI ++ "umaRel_discharged") "CertInstances.lean:3921"
    , status := .discharged, isNew := false }
  frame :=
    { statement := "every wire other than a, b, c is unchanged; a,b,c pairwise distinct"
    , spec := bcit (GS ++ "CuccaroDistinct") "GadgetSpecs.lean:163"
    , evidence := cit (CI ++ "cuccaroDistinct_at_the_chain_triples") "CertInstances.lean:4045"
    , status := .discharged, isNew := false }
  antiVacuity :=
    { statement := "UMA is not the identity"
    , spec := bcit (GS ++ "UmaRulesOutIdentity") "GadgetSpecs.lean:170"
    , evidence := cit (CI ++ "uma_rulesOutIdentity") "CertInstances.lean:1138"
    , status := .discharged, isNew := false }
  defects := []

/-- `cxCascade n cStride cBase tStride tBase` — a strided CNOT cascade. -/
def e_cxCascade : GadgetSpecEntry where
  name := "cxCascade"
  level := 0
  cls := .unitary
  channelReason := ""
  anchor := bcit (CB ++ "cxCascade_is_library") "Coset/Bodies.lean:199"
  rail := .value
  action :=
    { statement := "each target tBase+tStride·i is XORed by its source cBase+cStride·i"
    , spec := bcit (GS ++ "CxCascadeRel") "GadgetSpecs.lean:117"
    , evidence := cit (CI ++ "cxCascade_Rel_discharged") "CertInstances.lean:1115"
    , status := .discharged, isNew := false }
  frame :=
    { statement := "targets pairwise distinct and no source is a target (tStride=0 and cBase=tBase both excluded); everything off the target band unchanged"
    , spec := bcit (GS ++ "CxCascadeDisjoint") "GadgetSpecs.lean:127"
    , evidence := cit (CI ++ "cxCascadeDisjoint_at_stride_one") "CertInstances.lean:4103"
    , status := .discharged, isNew := false }
  antiVacuity :=
    { statement := "the identity fails whenever a source bit is set"
    , spec := bcit (GS ++ "CxCascadeRulesOutIdentity") "GadgetSpecs.lean:132"
    , evidence := cit (CI ++ "cxCascade_rulesOutIdentity") "CertInstances.lean:1122"
    , status := .discharged, isNew := false }
  defects :=
    [ "SCOPE: CxCascadeDisjoint is discharged only AT STRIDE ONE (cxCascadeDisjoint_at_stride_one); the general-stride case is open, and accYSwapG calls it at two different strides" ]

/-- `cPrepConst addBase c n` — unconditional constant load, a sweep of `X`. -/
def e_cPrepConst : GadgetSpecEntry where
  name := "cPrepConst"
  level := 0
  cls := .unitary
  channelReason := ""
  anchor := bcit (CB ++ "prepConstBody_is_library") "Coset/Bodies.lean:223"
  rail := .value
  action :=
    { statement := "bit i of the block is flipped exactly when bit i of the constant is set — NO control"
    , spec := bcit (GS ++ "PrepConstRel") "GadgetSpecs.lean:181"
    , evidence := cit (CI ++ "prepConst_Rel_discharged") "CertInstances.lean:1404"
    , status := .discharged, isNew := false }
  frame :=
    { statement := "everything outside [addBase, addBase+n) unchanged (2nd conjunct of PrepConstRel)"
    , spec := bcit (GS ++ "PrepConstRel") "GadgetSpecs.lean:181"
    , evidence := cit (CI ++ "prepConst_Rel_discharged") "CertInstances.lean:1404"
    , status := .discharged, isNew := false }
  antiVacuity :=
    { statement := "with a nonzero constant in range the identity fails"
    , spec := bcit (GS ++ "PrepConstRulesOutIdentity") "GadgetSpecs.lean:186"
    , evidence := cit (CI ++ "prepConst_rulesOutIdentity") "CertInstances.lean:1146"
    , status := .discharged, isNew := false }
  defects := []

/-- `cPrepMasked ctrlIdx addBase c n` — the same load, gated by a control wire. -/
def e_cPrepMasked : GadgetSpecEntry where
  name := "cPrepMasked"
  level := 0
  cls := .unitary
  channelReason := ""
  anchor := bcit (CB ++ "prepMaskedBody_is_library") "Coset/Bodies.lean:226"
  rail := .value
  action :=
    { statement := "bit i flips iff constant bit i is set AND the control wire is set; the control itself is preserved"
    , spec := bcit (GS ++ "PrepMaskedRel") "GadgetSpecs.lean:220"
    , evidence := cit (CI ++ "prepMaskedRel_discharged") "CertInstances.lean:4012"
    , status := .discharged, isNew := false }
  frame :=
    { statement := "the control is not inside the target block"
    , spec := bcit (GS ++ "PrepMaskedDisjoint") "GadgetSpecs.lean:227"
    , evidence := cit (CI ++ "prepMaskedDisjoint_at_the_shipped_bindings") "CertInstances.lean:4119"
    , status := .discharged, isNew := false }
  antiVacuity :=
    { statement := "rules out the UNCONTROLLED loader: on a CLEAR control this gadget is the identity and cPrepConst is not"
    , spec := bcit (GS ++ "PrepMaskedRulesOutUncontrolled") "GadgetSpecs.lean:234"
    , evidence := cit (CI ++ "prepMasked_rulesOutUncontrolled") "CertInstances.lean:1225"
    , status := .discharged, isNew := false }
  defects :=
    [ "SCOPE: PrepMaskedDisjoint is discharged only AT THE SHIPPED BINDINGS, not ∀-parameter"
    , "CAPTURE HAZARD: cPrepMasked rebinds the binder \"i\" that mulAccConst hands it, so Circ.expand is NOT capture-safe here (CertInstances.cPrepMasked_rebinds_the_same_binder, :3083). Use Circ.instantiate." ]

/-- `copyWindowTo w yBase j addrBase` — carries exponent window `j` into the lookup address. -/
def e_copyWindowTo : GadgetSpecEntry where
  name := "copyWindowTo"
  level := 0
  cls := .unitary
  channelReason := ""
  anchor := cit (FTP ++ "copyBody_is_library") "Fold/TwoPass.lean:758"
  rail := .value
  action :=
    { statement := "every address bit is XORed by its source bit: g(addrBase+i) = f(addrBase+i) ⊕ f(yBase+j·w+i)"
    , spec := bcit (GS ++ "CopyWindowRel") "GadgetSpecs.lean:70"
    , evidence := cit (CI ++ "copyWindow_Rel_discharged") "CertInstances.lean:1051"
    , status := .discharged, isNew := false }
  frame :=
    { statement := "source and target bands disjoint; every wire that is not an address bit unchanged"
    , spec := bcit (GS ++ "CopyWindowDisjoint") "GadgetSpecs.lean:83"
    , evidence := cit (CI ++ "copyWindowDisjoint_of_separated_bands") "CertInstances.lean:4070"
    , status := .discharged, isNew := false }
  antiVacuity :=
    { statement := "the identity fails whenever a source bit is set — needs 0 < w"
    , spec := bcit (GS ++ "CopyWindowRulesOutIdentity") "GadgetSpecs.lean:91"
    , evidence := cit (CI ++ "copyWindow_rulesOutIdentity") "CertInstances.lean:963"
    , status := .discharged, isNew := false }
  defects :=
    [ "the anti-vacuity is FALSE at w = 0 and the repo says so (CertInstances.copyWindow_rulesOutIdentity_fails_at_zero, :972) — quote it with its hypothesis"
    , "GadgetSpecs.CopyWindowPre is `fun _ => True`; content-free BY CONSTRUCTION and honestly documented as such (GadgetSpecs.lean:60-63) — it is not one of the §6 findings"
    , "this is the gadget carrying the ideal program's ONLY argument diff (eWin := m, not 0), so its spec is load-bearing for the whole modexp arm" ]

/-- `powerProduct k addrBase ppBase` — builds the full AND table of `k` address bits. -/
def e_powerProduct : GadgetSpecEntry where
  name := "powerProduct"
  level := 0
  cls := .unitary
  channelReason := ""
  anchor := bcit (UB ++ "ppBody_is_library") "Unlookup/Bodies.lean:87"
  rail := .value
  action :=
    { statement := "pp[S] = AND of the address bits in S, for every S < 2^k (pp[0] = 1, pp[2^i] = q_i)"
    , spec := cit (UV ++ "ppSpec") "Unlookup/Value.lean:54"
    , evidence := cit (CI ++ "powerProduct_value_discharged") "CertInstances.lean:1537"
    , status := .discharged, isNew := false }
  frame :=
    { statement := "address band below the table band (addrBase + k ≤ ppBase); table block starts clear, BOUNDED to S < 2^k"
    , spec := noCitation
    , evidence := cit (CI ++ "powerProduct_value_discharged") "CertInstances.lean:1537"
    , status := .discharged, isNew := false }
  antiVacuity :=
    { statement := "powerProduct is not the identity: it always flips pp[0]"
    , spec := bcit (GS ++ "PowerProductRulesOutIdentity") "GadgetSpecs.lean:404"
    , evidence := cit (CI ++ "powerProduct_rulesOutIdentity") "CertInstances.lean:1342"
    , status := .discharged, isNew := false }
  defects :=
    [ "GadgetSpecs.PowerProductEmptyIsOne (:379) specifies ONLY pp[0]; the full table spec is UV.ppSpec and lives outside the spec module — the naming is why a census can miss it"
    , "the `hclean` hypothesis is BOUNDED to S < 2^k, deliberately: an unbounded cleanliness assumption would be false of any surrounding circuit" ]

/-- `maskedPhaseFlips kL kH ppLow ppHigh tOff` — one controlled-`Z` per set table bit.  DIAGONAL. -/
def e_maskedPhaseFlips : GadgetSpecEntry where
  name := "maskedPhaseFlips"
  level := 0
  cls := .unitary
  channelReason := ""
  anchor := bcit (UB ++ "mpfBody_is_library") "Unlookup/Bodies.lean:95"
  rail := .phase
  action :=
    { statement := "π on (ppLow+mL, ppHigh+mH) exactly when table bit mH of Tbar[tOff+mL] is set and BOTH wires are set; 0 otherwise"
    , spec := bcit ("FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetSpecLedger.MaskedPhaseFlipsAngle")
        "GadgetSpecLedger.lean §2a"
    , evidence := cit (UPS ++ "mpfBody_channel_npar") "Unlookup/PhaseStage.lean:217"
    , status := .statedOnly, isNew := true }
  frame :=
    { statement := "the gadget MOVES NOTHING — it is diagonal, so applyNat cannot see it at all"
    , spec := bcit (GS ++ "MaskedPhaseFlipsIsDiagonal") "GadgetSpecs.lean:408"
    , evidence := cit (CI ++ "maskedPhaseFlips_movesNothing_discharged") "CertInstances.lean:1559"
    , status := .discharged, isNew := false }
  antiVacuity :=
    { statement := "the phase FIRES on some table+state, and is SILENT on a clear table — the pair rules out both `skip` and an unconditional ladder"
    , spec := bcit ("FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetSpecLedger.MaskedPhaseFlipsPhaseFires")
        "GadgetSpecLedger.lean §2a"
    , evidence := cit (AVA ++ "maskedPhaseFlips_rulesOutIdentity") "GadgetAntiVacuityArith.lean:521"
    , status := .statedOnly, isNew := true }
  defects :=
    [ "⚠ FINDING: GadgetSpecs.MaskedPhaseFlipsNeedsPhaseClause (:396) unfolds to `∀ f, f = f`; CertInstances.maskedPhaseFlips_needsPhaseClause (:1351) closes it with `fun _ => rfl`. It constrains no circuit. Repaired here as DiagonalityAloneDoesNotDetermineTheGadget (§2b)."
    , "SCOPE: maskedPhaseFlips_movesNothing_discharged is about mpfInner, the loop CELL, not about mpfBody — the repo's own docstring says so"
    , "the SHIPPED failure this gadget has already had: with Tbar unbound every phase is skipped and the gadget is an elaborate identity (AVA.maskedPhaseFlips_is_the_identity_when_Tbar_is_unbound, :574)" ]

/-- `powerProductRelease k addrBase ppBase` — Gidney measured release of the AND table. -/
def e_powerProductRelease : GadgetSpecEntry where
  name := "powerProductRelease"
  level := 0
  cls := .channelDirect
  channelReason := "its own body is H ⨾ measure ⨾ cif per released ancilla (Unlookup/Bodies.lean:51-57)"
  anchor := bcit (UB ++ "relBody_is_library") "Unlookup/Bodies.lean:91"
  rail := .channel
  action :=
    { statement := "each released cell is Gidney's measure-and-correct: X-basis measure, CZ fixup, reset — a Kraus channel, NOT a backwards AND tree"
    , spec := cit (CH ++ "ReleaseIsMeasStepSweep") "Chain.lean:308"
    , evidence := cit (ASD ++ "ppRelease_cell_channel_unconditional") "ArithSemanticDischarge.lean:735"
    , status := .discharged, isNew := false }
  frame :=
    { statement := "descending sweep over layers of an ascending sweep over entries; the address register is the CZ's other leg and is not written"
    , spec := cit (CH ++ "ReleaseIsMeasStepSweep") "Chain.lean:308"
    , evidence := cit (CI ++ "powerProductRelease_meets_measStepSweep") "CertInstances.lean:1771"
    , status := .discharged, isNew := false }
  antiVacuity :=
    { statement := "`Circ.skip` is not a measured-uncompute sweep"
    , spec := cit (CH ++ "MeasStepSweepRulesOutSkip") "Chain.lean:315"
    , evidence := cit (CI ++ "measStepSweep_rulesOutSkip") "CertInstances.lean:1891"
    , status := .discharged, isNew := false }
  defects :=
    [ "SCOPE: the channel discharge is PER CELL (ppRelease_cell_channel_unconditional); the whole sweep's channel is not identified"
    , "the schedule spec is a SHAPE claim — it does not say the released ancillas end in |0⟩ correlated with nothing" ]

/-- `hadamards base n` — the superposition sweep. -/
def e_hadamards : GadgetSpecEntry where
  name := "hadamards"
  level := 0
  cls := .channelDirect
  channelReason := "its own body is forRange i<n (H (base+i)) (Coset/Bodies.lean:53-54)"
  anchor := bcit (CB ++ "hadamards_is_library") "Coset/Bodies.lean:196"
  rail := .channel
  action :=
    { statement := "the lowered channel is `npar n H` at the register's offset, for every dim, env and offset"
    , spec := cit (CH ++ "HadamardsChannelSpec") "Chain.lean:228"
    , evidence := cit (CI ++ "hadamards_channelSpec_discharged") "CertInstances.lean:1499"
    , status := .discharged, isNew := false }
  frame :=
    { statement := "the sweep touches exactly [base, base+n); nothing else is in the lowered term"
    , spec := cit (CH ++ "HadamardsChannelSpec") "Chain.lean:228"
    , evidence := cit (CI ++ "hadamards_channelSpec_discharged") "CertInstances.lean:1499"
    , status := .discharged, isNew := false }
  antiVacuity :=
    { statement := "the channel's op count is zero EXACTLY at width zero — so a nonzero width really emits"
    , spec := noCitation
    , evidence := cit (AVC ++ "hadamards_count_is_zero_exactly_at_width_zero") "GadgetAntiVacuityChannel.lean:342"
    , status := .discharged, isNew := false }
  defects :=
    [ "⚠ THE VALUE RAIL IS DEAD AND SILENTLY SO: Circ.denote of this body is the IDENTITY at every base, width, env and state (CB.hadamardsBody_denote_is_identity), basisDefined = false (CB.hadamardsBody_not_basisDefined), applyNat is the identity (CertInstances.hadamardsBody_applyNat_id, :5708). Any Represents / FunctionalCorrect statement about it is a theorem about a circuit with no Hadamards."
    , "this is why cosetPrepFromZero is a CHANNEL and why its value-rail discharge is per basis state" ]

/-- `gExpAllMeasure wExp expWire recBase numMults` — the whole exponent register, measured once. -/
def e_gExpAllMeasure : GadgetSpecEntry where
  name := "gExpAllMeasure"
  level := 0
  cls := .channelDirect
  channelReason := "its own body is forRange g < numMults·wExp (mzRecord …) (GE2021IdealQFT.lean:173-175)"
  anchor := cit (CI ++ "gExpAllMeasureBody_is_library") "CertInstances.lean:3143"
  rail := .channel
  action :=
    { statement := "wire expWire+g is measured and its outcome recorded at recBase+g, for every g < numMults·wExp; each cell RETURNS ITS WIRE TO |0⟩"
    , spec := cit (CH ++ "RecordCellClearsItsWire") "Chain.lean:530"
    , evidence := cit (CI ++ "gExpAllMeasure_every_cell_clears") "CertInstances.lean:3269"
    , status := .discharged, isNew := false }
  frame :=
    { statement := "the fold is a RECORD fold: source wire and target slot both advance with g, so no two groups share a record slot"
    , spec := cit (CH ++ "IsRecordFold") "Chain.lean:347"
    , evidence := cit (CI ++ "gExpAllMeasure_meets_recordFold") "CertInstances.lean:2045"
    , status := .discharged, isNew := false }
  antiVacuity :=
    { statement := "rules out a COLLAPSED target — a fold writing every outcome to one slot"
    , spec := cit (CH ++ "RecordFoldRulesOutCollapsedTarget") "Chain.lean:351"
    , evidence := cit (CI ++ "recordFold_rulesOutCollapsedTarget") "CertInstances.lean:2225"
    , status := .discharged, isNew := false }
  defects :=
    [ "the value rail is PROVABLY dead here and the repo says so (CertInstances.gExpAllMeasure_value_rail_is_dead, :3158) — the whole fold lowers explicitly instead (gExpAllMeasure_lowers, :3240)" ]

/-- `gIdealIQFTRead wExp expWire m nA` — one group's COHERENT inverse-QFT ladder + closing `H`. -/
def e_gIdealIQFTRead : GadgetSpecEntry where
  name := "gIdealIQFTRead"
  level := 0
  cls := .channelDirect
  channelReason := "its own body closes each bit with `Circ.H` (IdealQFT/Bodies.lean:40)"
  anchor := bcit (IB ++ "idealReadBody_is_library") "IdealQFT/Bodies.lean:58"
  rail := .channel
  action :=
    { statement := "step (m,i,t) contributes the inverse-QFT angle for the GAP (m·wExp+i)−t, and only when BOTH wires are set; the whole in-block fold sums to Spec.ladderAngleSum"
    , spec := bcit (SP ++ "IdealQFTReadSpec") "Spec.lean:278"
    , evidence := cit ("FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Reduction.idealQFTReadSpec_at_shippedSchedule")
        "Reduction.lean:215"
    , status := .discharged, isNew := false }
  frame :=
    { statement := "the ladder never crosses the nA block boundary (lower limit clamped to (m·wExp/nA)·nA); control ≠ target"
    , spec := bcit (BKB ++ "Stage5_BlockRespecting") "GE2021SpecBackbone.lean (Part A, stage 5)"
    , evidence := cit (PS ++ "iqftStage_blockRespecting_at_the_shipped_bindings") "PinnedSeam.lean:752"
    , status := .discharged, isNew := false }
  antiVacuity :=
    { statement := "the ladder's channel is not `cskip` at arbitrary width; it emits EXACTLY the schedule's pairs and no others; and a gap+1 index is ruled out"
    , spec := bcit (SP ++ "LadderEmitsExactly") "Spec.lean:150"
    , evidence := cit (CI ++ "shippedLadder_emitsExactly") "CertInstances.lean:3493"
    , status := .discharged, isNew := false }
  defects :=
    [ "⚠ A DOCSTRING IN THIS REPO IS WRONG ABOUT THIS GADGET: ExpArm/Bodies.lean:48-53 alleges the shipped angle index is the gap PLUS ONE. It is not — GE2021Paper.lean:501 computes the gap, and the gap convention reproduces the closed-form IQFT exactly. Do NOT `repair` the ladder."
    , "IQFTStageBlockRespecting is discharged AT THE SHIPPED BINDINGS; the ∀-parameter form needs nA ∣ wExp (PinnedSeam.iqftStage_blockRespecting_needs_the_divisibility, :767)"
    , "the channel is measurement-free but NOT H-free (CertInstances.ladder_channel_measFree, :568) — this is why it is a channel gadget and not a PhaseCert"
    , "⚠ SCOPE of the aggregate: Reduction.idealQFTReadSpec_at_shippedSchedule discharges IdealQFTReadSpec AT `shippedSchedule` only; it is a schedule-level statement, and the CIRCUIT-level rungs are separate theorems (CertInstances.cRz_step_matches_spec :919, shippedLadder_emits_the_iqft_phase :3315, shippedLadder_emitsExactly :3493, ladderFold_matches_schedule :3714)"
    , "Spec.LadderEmitsExactly is deliberately NOT a conjunct of the aggregate — it is parameterised by the CIRCUIT, so it lives one tier up" ]

/-! ### §3b. L1 — the eight one-level composites -/

/-- `cuccaroMajChain n q` — MAJ on the triple at q+2k, HEAD-FIRST (`forRangeH`). -/
def e_cuccaroMajChain : GadgetSpecEntry where
  name := "cuccaroMajChain"
  level := 1
  cls := .unitary
  channelReason := ""
  anchor := bcit (CB ++ "cuccaroMajChainBody_is_library") "Coset/Bodies.lean:214"
  rail := .value
  action :=
    { statement := "the chain ACTS AS the repo's verified `cuccaro_maj_chain` — identification, not a re-derivation"
    , spec := noCitation
    , evidence := cit (CI ++ "cuccaroMajChain_value_discharged") "CertInstances.lean:2357"
    , status := .discharged, isNew := false }
  frame :=
    { statement := "the chain touches only [q, q+2n+2]"
    , spec := bcit (GS ++ "CuccaroChainConfined") "GadgetSpecs.lean:252"
    , evidence := cit (CI ++ "cuccaroChainConfined_discharged") "CertInstances.lean:4137"
    , status := .discharged, isNew := false }
  antiVacuity :=
    { statement := "for n ≥ 1 the chain is not the identity"
    , spec := bcit (GS ++ "CuccaroChainRulesOutIdentity") "GadgetSpecs.lean:261"
    , evidence := cit (CI ++ "cuccaroChain_rulesOutIdentity") "CertInstances.lean:1184"
    , status := .discharged, isNew := false }
  defects :=
    [ "NO NAMED ACTION Prop: the action spec is the `Equiv.Represents` equation inside the theorem, so `grep cuccaroMajChain GadgetSpecs.lean` finds nothing. That naming gap is why this ledger exists."
    , "SCOPE: CuccaroChainRulesOutIdentity is a statement about MajRel AT THE FIRST TRIPLE, not about the chain as a whole"
    , "SCOPE: CuccaroTriplesOverlap (:257) is a fact about GadgetSpecs' own `cuccaroTriple` helper, not about the emitted circuit"
    , "the loop CONSTRUCTOR is load-bearing: forRangeH here, forRangeDown for the UMA chain; the anchors reject a plain forRange (CB.cuccaroMajChainBody_is_not_plain_forRange)" ]

/-- `cuccaroUmaChainRev n q` — UMA on the same triples, DESCENDING (`forRangeDown`). -/
def e_cuccaroUmaChainRev : GadgetSpecEntry where
  name := "cuccaroUmaChainRev"
  level := 1
  cls := .unitary
  channelReason := ""
  anchor := bcit (CB ++ "cuccaroUmaChainRevBody_is_library") "Coset/Bodies.lean:217"
  rail := .value
  action :=
    { statement := "the chain ACTS AS the repo's verified `cuccaro_uma_chain_reverse`"
    , spec := noCitation
    , evidence := cit (CI ++ "cuccaroUmaChainRev_value_discharged") "CertInstances.lean:2366"
    , status := .discharged, isNew := false }
  frame :=
    { statement := "the chain touches only [q, q+2n+2]"
    , spec := bcit (GS ++ "CuccaroChainConfined") "GadgetSpecs.lean:252"
    , evidence := cit (CI ++ "cuccaroChainConfined_discharged") "CertInstances.lean:4137"
    , status := .discharged, isNew := false }
  antiVacuity :=
    { statement := "for n ≥ 1 the chain is not the identity"
    , spec := bcit (GS ++ "CuccaroChainRulesOutIdentity") "GadgetSpecs.lean:261"
    , evidence := cit (CI ++ "cuccaroChain_rulesOutIdentity") "CertInstances.lean:1184"
    , status := .discharged, isNew := false }
  defects :=
    [ "NO NAMED ACTION Prop — same gap as cuccaroMajChain"
    , "the descent is `forRangeDown`, which is what makes Equiv.adder_toGate apply verbatim (CB.cuccaro_chains_use_different_loop_forms)" ]

/-- `relocMajChain n accBase addBase` — the relocated MAJ ripple, with its `k = 0` special case. -/
def e_relocMajChain : GadgetSpecEntry where
  name := "relocMajChain"
  level := 1
  cls := .unitary
  channelReason := ""
  anchor := bcit (CB ++ "relocMajBody_is_library") "Coset/Bodies.lean:230"
  rail := .value
  action :=
    { statement := "the relocated MAJ ripple on the split layout acc|add, with step 0 taking its carry-in from addBase+n"
    , spec := noCitation
    , evidence := cit (CI ++ "relocMajChain_value_discharged") "CertInstances.lean:2314"
    , status := .discharged, isNew := false }
  frame :=
    { statement := "outside [accBase, accBase+n] ∪ [addBase, addBase+n] nothing changes; and the carry-in wire addBase+n is OUTSIDE the addend's own n wires"
    , spec := bcit (GS ++ "RelocHighScratchIsOutsideTheAddend") "GadgetSpecs.lean:497"
    , evidence := cit (CI ++ "relocHighScratch_is_outside_the_addend") "CertInstances.lean:3981"
    , status := .discharged, isNew := false }
  antiVacuity :=
    { statement := "for n ≥ 1 the relocated chain is not the identity"
    , spec := bcit (GS ++ "RelocChainRulesOutIdentity") "GadgetSpecs.lean:283"
    , evidence := cit (CI ++ "relocChain_rulesOutIdentity") "CertInstances.lean:1198"
    , status := .discharged, isNew := false }
  defects :=
    [ "REFUTED CLAUSE, already recorded: GadgetSpecs.RelocUsesHighScratch (:280) is `x ≥ x` (CertInstances.relocUsesHighScratch_is_content_free, :3971). The repaired form is the `frame` field above."
    , "NO NAMED ACTION Prop" ]

/-- `relocUmaChainRev n accBase addBase` — descent HAND-ENCODED as `n-1-k` over a plain `forRange`. -/
def e_relocUmaChainRev : GadgetSpecEntry where
  name := "relocUmaChainRev"
  level := 1
  cls := .unitary
  channelReason := ""
  anchor := bcit (CB ++ "relocUmaBody_is_library") "Coset/Bodies.lean:234"
  rail := .value
  action :=
    { statement := "the relocated UMA ripple, run in reverse index order"
    , spec := noCitation
    , evidence := cit (CI ++ "relocUmaChainRev_value_discharged") "CertInstances.lean:2328"
    , status := .discharged, isNew := false }
  frame :=
    { statement := "the same two bands as relocMajChain"
    , spec := bcit (GS ++ "RelocChainConfined") "GadgetSpecs.lean:275"
    , evidence := cit (CI ++ "relocChainConfined_discharged") "CertInstances.lean:4210"
    , status := .discharged, isNew := false }
  antiVacuity :=
    { statement := "for n ≥ 1 the relocated chain is not the identity"
    , spec := bcit (GS ++ "RelocChainRulesOutIdentity") "GadgetSpecs.lean:283"
    , evidence := cit (CI ++ "relocChain_rulesOutIdentity") "CertInstances.lean:1198"
    , status := .discharged, isNew := false }
  defects :=
    [ "the descent is HAND-ENCODED as n-1-k over a plain forRange, so neither Equiv.toGate_forRangeH nor toGate_forRangeDown applies (Coset/Bodies.lean:95-99) — transcribed as shipped"
    , "NO NAMED ACTION Prop" ]

/-- `accYSwapG bits aBase aStride yBase yStride` — three CX cascades transposing two registers. -/
def e_accYSwapG : GadgetSpecEntry where
  name := "accYSwapG"
  level := 1
  cls := .unitary
  channelReason := ""
  anchor := bcit (CB ++ "accYSwapBody_is_library") "Coset/Bodies.lean:242"
  rail := .value
  action :=
    { statement := "the two registers are EXCHANGED — the classic three-CNOT swap"
    , spec := bcit (GS ++ "AccYSwapRel") "GadgetSpecs.lean:199"
    , evidence := cit (CI ++ "accYSwapG_Rel_on_circuit") "CertInstances.lean:2203"
    , status := .discharged, isNew := false }
  frame :=
    { statement := "everything outside the two register bands is unchanged (3rd conjunct of AccYSwapRel)"
    , spec := bcit (GS ++ "AccYSwapRel") "GadgetSpecs.lean:199"
    , evidence := cit (CI ++ "accYSwapG_Rel_discharged") "CertInstances.lean:1992"
    , status := .discharged, isNew := false }
  antiVacuity :=
    { statement := "a swap is not the identity when the two registers differ"
    , spec := bcit (GS ++ "AccYSwapRulesOutIdentity") "GadgetSpecs.lean:206"
    , evidence := cit (CI ++ "accYSwap_rulesOutIdentity") "CertInstances.lean:1154"
    , status := .discharged, isNew := false }
  defects :=
    [ "the discharge exists in TWO strengths: on the abstract composition (:1992) and on the REAL EXPANDED circuit (:2203, via accYSwapG_expansion_agrees :2188). Cite the second." ]

/-- `ge2021Unlookup W posBase posStride segLen segStride w addrBase ppLow ppHigh tOff` — measured
√-unlookup.  ⚠ `tOff` (the TABLE SLICE the paired read used) was added 2026-08-12; the fixup is a
function of the table that was read, and without it every window un-read against slice 0. -/
def e_ge2021Unlookup : GadgetSpecEntry where
  name := "ge2021Unlookup"
  level := 1
  cls := .channelDirect
  channelReason := "its own body opens with an X-basis measure sweep (H ⨾ measure) and closes with cif-gated resets (Unlookup/Bodies.lean:124-141)"
  anchor := bcit (UB ++ "unlkAt_is_expansion") "Unlookup/Bodies.lean:155"
  rail := .schedule
  action :=
    { statement := "NO ACTION SPEC. What the released QROM ancillas leave behind — address register unchanged, accumulator unchanged up to the deferred phase — is not stated anywhere."
    , spec := noCitation
    , evidence := noCitation
    , status := .absent, isNew := false }
  frame :=
    { statement := "the FIRST factor is the measure-all sweep and the LAST is the reset-all sweep, with compute / phase-flip / release in between"
    , spec := cit (CH ++ "MeasureFirstResetLast") "Chain.lean:297"
    , evidence := cit (CI ++ "ge2021Unlookup_meets_measureFirstResetLast") "CertInstances.lean:1752"
    , status := .discharged, isNew := false }
  antiVacuity :=
    { statement := "the sweeps are GENUINELY measured (positive measurement count), and the zero-width instance lowers to a UNITARY — so the count is the discriminator, not the shape"
    , spec := noCitation
    , evidence := cit (AVC ++ "unlookup_sweeps_are_genuinely_measured") "GadgetAntiVacuityChannel.lean:485"
    , status := .discharged, isNew := false }
  defects :=
    [ "⚠ THE WHOLE BODY DOES NOT LOWER through toBaseCom (AVC.unlookup_whole_body_does_not_lower, :551) — so no channel equation about the un-instantiated gadget can be non-vacuous"
    , "ordering is load-bearing in BOTH directions: resetting before measuring destroys the outcome the phase corrections read; measuring without the final reset leaves the window dirty — a defect this repo has shipped and repaired"
    , "the anchor is an `expand` at fuel 2 and its non-vacuity rests on UB.unlkAt_hasCall_false (:167)" ]

/-- `unaryQROMSegCoh …` — the SELF-RECURSIVE coherent segmented QROM read. -/
def e_unaryQROMSegCoh : GadgetSpecEntry where
  name := "unaryQROMSegCoh"
  level := 1
  cls := .channelDirect
  channelReason := "its own body contains the measured release leg and a cif (GadgetAntiVacuityChannel.lean:601-611)"
  anchor := cit (QCR ++ "unaryQROMCoh_is_library") "QROM/CoherentReader.lean:450"
  rail := .channel
  action :=
    { statement := "the read's channel is CONJUGATION BY the address-selected CNOT sweep: out ⊕= T[addr], with the address register preserved"
    , spec := cit (CH ++ "ChannelIsConjugationByOn") "Chain.lean:325"
    , evidence := cit (CI ++ "qromCoh_coherenceTransparency_repaired") "CertInstances.lean:2927"
    , status := .discharged, isNew := false }
  frame :=
    { statement := "the leaf hypothesis is BOUNDED to ctrl < dim — the repaired form"
    , spec := noCitation
    , evidence := cit (CI ++ "qromXCoh_c_equiv_bounded") "CertInstances.lean:2853"
    , status := .discharged, isNew := false }
  antiVacuity :=
    { statement := "the leaf is EMPTY at an all-zero table word and NOT always empty — so the read is discriminated by the table, not by the shape"
    , spec := noCitation
    , evidence := cit (AVC ++ "qrom_leaf_is_not_always_empty") "GadgetAntiVacuityChannel.lean:771"
    , status := .discharged, isNew := false }
  defects :=
    [ "⚠ THE ORIGINAL COHERENCE SPEC WAS VACUOUS: its `∀ ctrl, wellTyped` hypothesis is UNSATISFIABLE (CertInstances.forall_ctrl_wellTyped_is_unsatisfiable, :1852; unbounded_wellTyped_forces_empty_read, :2817). Only the REPAIRED theorem (:2927) has content."
    , "SCOPE: the discharge is stated on QCR.qromXCoh, the module's own term; what makes it about the shipped gadget is the anchor QCR.unaryQROMCoh_is_library (:450) — cite BOTH"
    , "the gadget is SELF-RECURSIVE, so GadgetLedger.isChannelDeep needs fuel; exhausting fuel reports `channel`, the conservative direction"
    , "at positive depth the raw body does NOT lower (AVC.qrom_at_positive_depth_does_not_lower, :802)"
    , "a Z-basis release defect for the QROM read is recorded in QROM/ReleaseDefect.lean — read it before quoting the release as clean" ]

/-- `gIdealIQFT wExp expWire numMults nA` — the whole coherent inverse QFT, once, at the end. -/
def e_gIdealIQFT : GadgetSpecEntry where
  name := "gIdealIQFT"
  level := 1
  cls := .channelViaCallees
  channelReason := "its own body is a bare forRange over `call gIdealIQFTRead`; the callee carries the H"
  anchor := bcit (IB ++ "idealIQFT_is_library") "IdealQFT/Bodies.lean:64"
  rail := .channel
  action :=
    -- ⚠★★★★★ CORRECTED 2026-08-11.  `evidence` was `noCitation`, which was WRONG: the STATEMENT is
    -- proved.  `StageComposition.stage_is_two_mirrored_countdowns` (:349) shows the instantiated
    -- stage's unitary IS (mirrored countdown on block B) · (mirrored countdown on block A), i.e.
    -- exactly the per-block inverse transform; `stageU_is_the_two_block_read` (:334) is the block
    -- decomposition; §5 refutes the single-six-wire-read reading; and
    -- `shipped_program_reaches_a_stage_that_lowers_to_stageU` (:195) pins the SUBJECT TERM to the
    -- shipped program's stage (5).  Both hypotheses (`0 < dim`, `off + 406 ≤ dim`) are carried
    -- explicitly because `uc_eval` is the ZERO matrix on an ill-typed leaf.
    { statement := "the stage's CHANNEL is (BR_a ⊗ BR_b) ∘ twoRegQFT a b, relocated to expWire — the per-block inverse transform, NOT a single-register IQFT"
    , spec := bcit (BKB ++ "Stage5_ReadCertified") "GE2021SpecBackbone.lean (Part A, stage 5)"
    , evidence := cit (BCM ++ "shipped_idealRead_certified") "BlockComposition.lean:1101"
    , status := .discharged, isNew := false }
  frame :=
    { statement := "every group's ladder stays inside its own nA block, so the stage is IQFT_a ⊗ IQFT_b"
    , spec := bcit (BKB ++ "Stage5_BlockRespecting") "GE2021SpecBackbone.lean (Part A, stage 5)"
    , evidence := cit (PS ++ "iqftStage_blockRespecting_at_the_shipped_bindings") "PinnedSeam.lean:752"
    , status := .discharged, isNew := false }
  antiVacuity :=
    { statement := "the fold's group index really VARIES — it rules out a fold that calls the same group every trip"
    , spec := cit (CH ++ "IndexedGroupFoldRulesOutConstantIndex") "Chain.lean:393"
    , evidence := cit (CI ++ "indexedGroupFold_rulesOutConstantIndex") "CertInstances.lean:2233"
    , status := .discharged, isNew := false }
  defects :=
    [ "⚠ REFUTED SPEC #1: IQFTStageSpec.IQFTStageIsInverseQFT (:192) demands a SYNTACTIC Com equality and is FALSE for every loop-shaped stage (PinnedSeam.iqftStage_syntactic_spec_is_refuted, :823)"
    , "⚠ REFUTED SPEC #2: IQFTStageSpec.IQFTStageRealisesInverseQFT (:209) is FALSE AT THE SHIPPED STAGE for two independently sufficient reasons — block structure, and the absent bit-reversal swaps (Circ has NO swap constructor). Measured, 32 checks / 8 negative controls: .recycle_design/validate_idealqft_reference_unitary.py. The repaired reference is IQFTStageSpec.idealReadRef (:139)."
    , "⚠ IQFTStageSpec.IQFTStageCertified (:260) is therefore UNINHABITED at the shipped stage; new work must use IdealReadCertified"
    , "the reconciliation with P_phys needs a TWO-SIDED correction and there is provably NO one-sided form (IQFTStageSpec.lean:156-170)"
    , "the anti-vacuity field IdealReadRefIsNotIdentity is OPEN — the syntactic spec got anti-vacuity for free, the semantic one does not"
    , "PARTIAL PROGRESS, not a discharge: ReadIsTwoRegQFT.idealRead_realises_mirrored_countdown_at_shipped_group0 (:700) and _group2 (:711) identify the read at TWO of the three shipped groups. Group 1 is the one that is NOT block-aligned (ReadIsTwoRegQFT.shipped_group1_is_not_block_aligned, :697), so the two closed groups are the easy ones."
    , "★ RESOLVED 2026-08-11 — GROUP 1 IS NOT A DEFECT AND THE PER-GROUP UNIT WAS WRONG. At nA=4, wExp=2, numMults=3 the exponent register splits as block A = wires 0..3 (groups 0,1) and block B = wires 4..5 (group 2); group 1 is the SECOND group INSIDE block A, so it does not START a block and the per-group reference cannot fit it (StageComposition.group1_is_not_a_standalone_read, :273). The correct unit is the BLOCK, which is what this entry's own statement always said. StageComposition.stage_is_two_mirrored_countdowns (:349) closes it, and §6's four named-gate theorems (stageU_contains_cross_group_long_CNOT, :450) show the block-A ladder really is CONTINUED across the group boundary rather than two independent width-2 reads."
    , "⚠★★★★★★ RESOLVED 2026-08-11 — `FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_ReadCertified` IS NOW INHABITED, for the first time in the repo: `BlockComposition.shipped_idealRead_certified` (:1101) supplies ALL FIVE fields at the SHIPPED stage (`PhysFactorScope.idealQFTStageInst` at `arrs`/`idealEnvG` -- the 6th `.seq` factor of `ge2021IdealQFTFullShorInst`, not a transcription), carrying only `0 < dim` and `406 <= dim`. The last field `refIsNotIdentity` went via the new pointwise form `IQFTStageSpec.IdealReadRefMovesAState` and a COMPUTED witness: the reference sends |0..0><0..0| to a matrix whose (0,0) entry is 1/64 while the input's is 1. Its degeneracy control is attributable ON THE CIRCUIT -- `zero_width_ref_is_the_identity_channel` proves that at a = b = 0 the reference IS six `ID expWire` gates, so `BothBlocksNonEmpty` is load-bearing rather than decorative." ]

/-! ### §3c. L2 — the two adders -/

/-- `cuccaroAdder n q` — forward MAJ chain, then reverse UMA chain. -/
def e_cuccaroAdder : GadgetSpecEntry where
  name := "cuccaroAdder"
  level := 2
  cls := .unitary
  channelReason := ""
  anchor := bcit (CB ++ "cuccaroAdderBody_is_library") "Coset/Bodies.lean:220"
  rail := .value
  action :=
    { statement := "ACTS AS the repo's verified `BQAlgo.cuccaro_n_bit_adder_full n q`, at an arbitrary environment"
    , spec := noCitation
    , evidence := cit (CI ++ "cuccaroAdder_value_discharged") "CertInstances.lean:1621"
    , status := .discharged, isNew := false }
  frame :=
    { statement := "the interleaved layout: triples overlap by one wire, which IS the carry"
    , spec := bcit (GS ++ "CuccaroChainConfined") "GadgetSpecs.lean:252"
    , evidence := cit (CI ++ "cuccaroAdder_is_maj_then_uma") "CertInstances.lean:1284"
    , status := .discharged, isNew := false }
  antiVacuity :=
    { statement := "the lowered channel has a POSITIVE op count at positive width, and the count is zero exactly at width zero"
    , spec := noCitation
    , evidence := cit (AVA ++ "cuccaroAdder_rulesOutIdentity") "GadgetAntiVacuityArith.lean:242"
    , status := .discharged, isNew := false }
  defects :=
    [ "at zero width the adder lowers to a `useq` of skips and PASSES the retired shape tests (AVA.cuccaroAdder_at_zero_width_passes_the_retired_shape_tests, :757) — this is why the anti-vacuity is a COUNT and not a shape"
    , "NO NAMED ACTION Prop" ]

/-- `relocAdder n accBase addBase` — the split-layout ripple. -/
def e_relocAdder : GadgetSpecEntry where
  name := "relocAdder"
  level := 2
  cls := .unitary
  channelReason := ""
  anchor := bcit (CB ++ "relocAdderBody_is_library") "Coset/Bodies.lean:238"
  rail := .value
  action :=
    { statement := "ACTS AS the repo's verified `BQAlgo.relocatedAdderCircuit accBase addBase n`"
    , spec := noCitation
    , evidence := cit (CI ++ "relocAdder_value_discharged") "CertInstances.lean:1630"
    , status := .discharged, isNew := false }
  frame :=
    { statement := "THREE clauses: the addend block is restored, the carry ancilla returns to zero (given it started clear), and everything outside [accBase, addBase+n] is untouched"
    , spec := bcit (GS ++ "AdderWorkspaceContract") "GadgetSpecs.lean:449"
    , evidence := cit (CI ++ "relocAdder_workspace_contract") "CertInstances.lean:3868"
    , status := .discharged, isNew := false }
  antiVacuity :=
    { statement := "a gadget dirtying the addend's bit 0 fails clause (1), so the contract is not true of every map"
    , spec := bcit (GS ++ "AdderWorkspaceRulesOutDirtyAddend") "GadgetSpecs.lean:457"
    , evidence := cit (CI ++ "adderWorkspace_rulesOutDirtyAddend") "CertInstances.lean:1677"
    , status := .discharged, isNew := false }
  defects :=
    [ "ERRATUM already recorded upstream: relocAdder_workspace_discharged (:1644) has only TWO conjuncts despite a docstring that once claimed three; the third is relocAdder_framesOutside (:3854) and the assembly is :3868. Cite the assembly."
    , "the workspace clauses need accBase + n ≤ addBase — a LAYOUT hypothesis, not a free one" ]

/-! ### §3d. L3 — constant arithmetic and the carry runway -/

/-- `addConstInto bits c accBase addBase` — load ; relocated add ; unload. -/
def e_addConstInto : GadgetSpecEntry where
  name := "addConstInto"
  level := 3
  cls := .unitary
  channelReason := ""
  anchor := bcit (CB ++ "addConstIntoBody_is_library") "Coset/Bodies.lean:246"
  rail := .value
  action :=
    { statement := "the accumulator gains the constant c (mod 2^bits), on the expanded circuit"
    , spec := noCitation
    , evidence := cit (CI ++ "addConstInto_adds_the_constant") "CertInstances.lean:4946"
    , status := .discharged, isNew := false }
  frame :=
    { statement := "the CONJUGATION contract — the scratch/addend register is restored to its entry value, because the loader is an involution"
    , spec := bcit (GS ++ "ScratchRestored") "GadgetSpecs.lean:345"
    , evidence := cit (CI ++ "addConstInto_scratchRestored") "CertInstances.lean:2428"
    , status := .discharged, isNew := false }
  antiVacuity :=
    { statement := "a HALF conjugation — load without unload — fails ScratchRestored whenever the constant has a set bit"
    , spec := bcit (GS ++ "ScratchRestoredRulesOutHalfConjugation") "GadgetSpecs.lean:350"
    , evidence := cit (CI ++ "scratch_rulesOutHalfConjugation") "CertInstances.lean:1319"
    , status := .discharged, isNew := false }
  defects :=
    [ "the value clause ALONE would be satisfied by a gadget that leaves the constant sitting in the scratch register, corrupting every later use of addBase — which is why the frame clause is not optional here"
    , "NO NAMED ACTION Prop" ]

/-- `ctrlAddConst bits c ctrlIdx accBase addBase` — the masked conjugation. -/
def e_ctrlAddConst : GadgetSpecEntry where
  name := "ctrlAddConst"
  level := 3
  cls := .unitary
  channelReason := ""
  anchor := bcit (CB ++ "ctrlAddConstBody_is_library") "Coset/Bodies.lean:250"
  rail := .value
  action :=
    { statement := "the accumulator gains c IFF the control wire is set"
    , spec := noCitation
    , evidence := cit (CI ++ "ctrlAddConst_adds_conditionally") "CertInstances.lean:5054"
    , status := .discharged, isNew := false }
  frame :=
    { statement := "the CONTROL WIRE is unchanged across the wrapper (or the second load XORs a different mask and leaves the addend dirty while the value clause still passes), and the scratch is restored"
    , spec := bcit (GS ++ "ControlPreserved") "GadgetSpecs.lean:473"
    , evidence := cit (CI ++ "ctrlAddConst_controlPreserved") "CertInstances.lean:2548"
    , status := .discharged, isNew := false }
  antiVacuity :=
    { statement := "a gadget that flipped its own control fails ControlPreserved; and the control is load-bearing IN THE VALUE, not only in the frame"
    , spec := bcit (GS ++ "ControlPreservedRulesOutFlip") "GadgetSpecs.lean:476"
    , evidence := cit (CI ++ "ctrlAddConst_control_is_load_bearing_in_the_value") "CertInstances.lean:5108"
    , status := .discharged, isNew := false }
  defects := [ "NO NAMED ACTION Prop" ]

/-- `gRunwayAdd bits gSep pieceLen q` — GE2021's carry-runway adder, the paper's title result. -/
def e_gRunwayAdd : GadgetSpecEntry where
  name := "gRunwayAdd"
  level := 3
  cls := .unitary
  channelReason := ""
  anchor := bcit (RWB ++ "rwAdder_eq") "Runway/Base.lean:92"
  rail := .value
  action :=
    { statement := "the stage's unitary meets AdderStageSpec at the shipped adder; on the value rail it ACTS AS `RunwayLayout.runwayAddKAt (pieceLen−1) q (pieceCount bits gSep)` — ⌈bits/gSep⌉ pieces, each a Cuccaro add"
    , spec := cit (CH ++ "AdderStageSpec") "Chain.lean:171"
    , evidence := cit (CI ++ "adderStageSpec_at_the_shipped_adder") "CertInstances.lean:4371"
    , status := .discharged, isNew := false }
  frame :=
    -- ⚠★★★★★★ CORRECTED 2026-08-04.  This clause previously read "consecutive pieces SHARE ONE
    -- WIRE — the carry hand-off. A spec asserting strict disjointness would be FALSE", and was
    -- marked `.discharged`.  It is FALSE OF THE EMITTED CIRCUIT, and the truth is its exact
    -- opposite: `cuccaroAdder n q` spans `q … q+2n` (2n+1 wires, not 2n+2), so at stride
    -- 2·pieceLen+1 the pieces TILE with no overlap.  Measured on the shipped object at
    -- pieceLen = 2: piece 0 = [0,1,2,3,4], piece 1 = [5,6,7,8,9], and the two-piece `gRunwayAdd`
    -- touches exactly 10 distinct wires.  The cited spec only ever gave the STRIDE, never the
    -- SPAN, so it could not have supported the overlap claim in either direction.
    { statement := "piece p+1 starts exactly 2·pieceLen+1 above piece p — the STRIDE, which is all the cited spec states"
    , spec := bcit (GS ++ "RunwayPiecesAdjacent") "GadgetSpecs.lean:315"
    , evidence := cit (CI ++ "runwayPieces_adjacent") "CertInstances.lean:1210"
    , status := .discharged, isNew := false }
  antiVacuity :=
    { statement := "the lowered channel has a POSITIVE op count — strictly stronger than `at least one piece runs`"
    , spec := noCitation
    , evidence := cit (AVA ++ "gRunwayAdd_rulesOutIdentity") "GadgetAntiVacuityArith.lean:318"
    , status := .discharged, isNew := false }
  defects :=
    [ "⚠★★★★★★ CORRECTED 2026-08-04. This entry's `frame` clause previously read 'consecutive pieces SHARE ONE WIRE — the carry hand-off. A spec asserting strict disjointness would be FALSE', and was marked .discharged. It is FALSE OF THE EMITTED CIRCUIT and the truth is its exact opposite. `cuccaroAdder n q` spans q…q+2n = 2n+1 wires (its chains use triples (q+2k,q+2k+1,q+2k+2) for k<n, top wire q+2(n-1)+2), NOT 2n+2, so at stride 2·pieceLen+1 the pieces TILE with no overlap. MEASURED on the shipped object at pieceLen=2: piece 0 = [0,1,2,3,4], piece 1 = [5,6,7,8,9], two-piece gRunwayAdd touches exactly 10 distinct wires. There is NO carry hand-off between pieces — that independence is precisely what makes the runway addition constant-depth. The cited spec only ever gave the STRIDE, never the SPAN, so it could not support the overlap claim in either direction; the span clause is GadgetSpecs.RunwayPiecesDoNotOverlap and is NOT yet discharged."
    , "⚠ GadgetSpecs.RunwayHasAPiece (:307) is CONTENT-FREE, not merely weak: SpecContentTest.runwayHasAPiece_is_content_free proves it at EVERY (bits, gSep), so no environment can fail it and it never guarded anything. AVA.gRunwayAdd_pieceCount_alone_does_not_ruleOutIdentity (:353) already showed it does not rule out the identity; this is the stronger statement."
    , "GadgetSpecs.RunwayHasAPiece (:307) is the WEAK anti-vacuity and the repo proves it is not enough: a positive piece count alone does not rule out the identity (AVA.gRunwayAdd_pieceCount_alone_does_not_ruleOutIdentity, :353). Cite the count version."
    , "AdderStageSpec was REPAIRED before it was discharged — it was missing its Pre (see repairedSpecs, §6)"
    , "the VALUE-rail companion is CertInstances.gRunwayAdd_value_discharged (:1666) and it needs 0 < pieceLen — the gadget's own side condition, since at pieceLen = 0 a piece has no data wires" ]

/-! ### §3e. L4–L5 — the lookup-add chain and the constant multipliers -/

/-- `gLaRunwayAt …` — read ⨾ carry-runway add ⨾ measured unlookup.  THREE calls, so the term itself
emits nothing. -/
def e_gLaRunwayAt : GadgetSpecEntry where
  name := "gLaRunwayAt"
  level := 4
  cls := .channelViaCallees
  channelReason := "its body is three bare `Circ.call`s; unaryQROMSegCoh and ge2021Unlookup are the channels"
  anchor := bcit (RCB ++ "laRunwayBody_is_library") "RunwayChain/Bodies.lean:115"
  rail := .schedule
  action :=
    { statement := "NO ACTION SPEC. That the accumulator gains the looked-up table word is not stated for this gadget."
    , spec := noCitation
    , evidence := noCitation
    , status := .absent, isNew := false }
  frame :=
    { statement := "the three legs are read, add, unlookup, RIGHT-NESTED and IN THAT ORDER: the unlookup leg IS present and IS last"
    , spec := cit (CH ++ "ThreeLegChain") "Chain.lean:279"
    , evidence := cit (CI ++ "gLaRunwayAt_meets_threeLegChain") "CertInstances.lean:1737"
    , status := .discharged, isNew := false }
  antiVacuity :=
    { statement := "`Circ.skip` is not a three-leg chain"
    , spec := cit (CH ++ "ThreeLegChainRulesOutSkip") "Chain.lean:283"
    , evidence := cit (CI ++ "threeLegChain_rulesOutSkip") "CertInstances.lean:1885"
    , status := .discharged, isNew := false }
  defects :=
    [ "⚠ THE `.call` TRAP AT ITS EXTREME: this body is three calls in a row, so `Circ.wires` returns [] and `Circ.costN?` returns none. Any footprint, cost or semantics claim about the UN-EXPANDED term is a true claim about the identity circuit (RCB.laRunwayBody_of_calls_wires_nil, :154)."
    , "a chain missing the unlookup leg leaves the QROM ancillas entangled with the accumulator; running it before the add destroys the addend — the order is the content" ]

/-- `mulAccConst bits c srcBase accBase addBase` — shift-and-add over the source bits. -/
def e_mulAccConst : GadgetSpecEntry where
  name := "mulAccConst"
  level := 4
  cls := .unitary
  channelReason := ""
  anchor := bcit (CB ++ "mulAccConstBody_is_library") "Coset/Bodies.lean:255"
  rail := .value
  action :=
    { statement := "the accumulator gains c·(source register) mod 2^bits — bit i of the source controls adding c·2^i.  ⚠ NO NAMED ACTION Prop: the spec is the equation inside the theorem."
    , spec := noCitation
    , evidence := cit (ASD ++ "mulAccConst_instantiate_multiplies_at_any_arguments") "ArithSemanticDischarge.lean:540"
    , status := .discharged, isNew := false }
  frame :=
    { statement := "the addend workspace is restored across the whole fold"
    , spec := noCitation
    , evidence := cit (ASD ++ "mulAccConst_instantiate_workspaceRestored") "ArithSemanticDischarge.lean:502"
    , status := .discharged, isNew := false }
  antiVacuity :=
    { statement := "the fold's control really VARIES with the trip (rules out a fixed control), and the discharge is not an identity at the fuel it is stated at"
    , spec := cit (CH ++ "ShiftAndAddRulesOutFixedControl") "Chain.lean:445"
    , evidence := cit (ASD ++ "mulAccConst_discharge_is_not_an_identity") "ArithSemanticDischarge.lean:586"
    , status := .discharged, isNew := false }
  defects :=
    [ "⚠ FINDING: GadgetSpecs.MulAccUsesShiftedConstant (:347) unfolds to `∀ i, (c·2^i) % 2^bits = (c·2^i) % 2^bits`; CertInstances.mulAcc_usesShiftedConstant (:1328) closes it with `fun _ => rfl`. It constrains no circuit — the schedule claim it appears to make is carried instead by Chain.IsShiftAndAddFold."
    , "⚠ CAPTURE: `Circ.expand` is NOT capture-safe and mulAccConst is EXACTLY the shape — it hands its loop binder \"i\" to a callee that rebinds it (CertInstances.mulAccConst_is_the_capture_shape, :3096). Every discharge must go through `Circ.instantiate`."
    , "⚠ FUEL: at low fuel the instantiation is the IDENTITY and the discharge is silently vacuous (ASD.mulAccConst_at_low_fuel_is_the_identity, :575). Under-fuelling is SILENT." ]

/-- `gLaRwAtLoaded …` — one window's address arithmetic, as a load/act/unload palindrome. -/
def e_gLaRwAtLoaded : GadgetSpecEntry where
  name := "gLaRwAtLoaded"
  level := 5
  cls := .channelViaCallees
  channelReason := "its inner factor is `gLaRunwayAt`, which reaches unaryQROMSegCoh and ge2021Unlookup"
  anchor := cit (FTP ++ "gLaRwAtLoaded_is_loadUnload") "Fold/TwoPass.lean:648"
  rail := .schedule
  action :=
    { statement := "NO ACTION SPEC. What the window contributes to the accumulator is not stated for this gadget."
    , spec := noCitation
    , evidence := noCitation
    , status := .absent, isNew := false }
  frame :=
    { statement := "the body is the five-factor palindrome c₁ c₂ inner c₂ c₁ — the two address loaders appear on both sides in mirrored order, so the load is structurally self-inverse and the address zone is clean between passes"
    , spec := cit (CH ++ "LoadActUnloadPalindrome") "Chain.lean:265"
    , evidence := cit (CI ++ "gLaRwAtLoaded_meets_palindrome") "CertInstances.lean:1725"
    , status := .discharged, isNew := false }
  antiVacuity :=
    { statement := "an ASYMMETRIC wrapper fails the palindrome"
    , spec := cit (CH ++ "PalindromeRulesOutAsymmetric") "Chain.lean:269"
    , evidence := cit (CI ++ "palindrome_rulesOutAsymmetric") "CertInstances.lean:1877"
    , status := .discharged, isNew := false }
  defects :=
    [ "the palindrome is a SHAPE claim: `c₂ ⨾ c₁` being syntactically mirrored does not by itself prove the loaders cancel — that needs copyWindowTo's involutivity (FTP.copyBody_involutive, :894)"
    , "the window layout is pinned only at the SHIPPED numerals (FTP.ldLayout_is_program_anchored, :992)" ]

/-- `mulInPlaceConst bits c cinv regBase accBase addBase` — compute ; swap ; uncompute. -/
def e_mulInPlaceConst : GadgetSpecEntry where
  name := "mulInPlaceConst"
  level := 5
  cls := .unitary
  channelReason := ""
  anchor := bcit (CB ++ "mulInPlaceBody_is_library") "Coset/Bodies.lean:260"
  rail := .value
  action :=
    { statement := "the register is multiplied by c IN PLACE, and the accumulator returns to 0 — the third stage adds (2^bits − cinv)·(c·x), which is −x when c·cinv ≡ 1.  ⚠ NO NAMED ACTION Prop; the PRECONDITION is named (GadgetSpecs.MulInPlaceNeedsInverse, :357)."
    , spec := noCitation
    , evidence := cit (CI ++ "mulInPlaceX_multiplies_in_place") "CertInstances.lean:5599"
    , status := .discharged, isNew := false }
  frame :=
    { statement := "the swap stage's strides are BOTH one, and the uncompute constant is 2^bits − cinv, not cinv"
    , spec := cit (CH ++ "UncomputeNegatesInverse") "Chain.lean:464"
    , evidence := cit (CI ++ "mulInPlace_uncomputeNegatesInverse") "CertInstances.lean:2670"
    , status := .discharged, isNew := false }
  antiVacuity :=
    { statement := "the inverse condition is NOT free (it fails at c=cinv=0, bits=1), and a ZERO uncompute constant is ruled out — the exact defect this repo shipped"
    , spec := bcit (GS ++ "MulInPlaceInverseIsNotFree") "GadgetSpecs.lean:381"
    , evidence := cit (AVA ++ "mulInPlace_rulesOutZeroUncompute") "GadgetAntiVacuityArith.lean:637"
    , status := .discharged, isNew := false }
  defects :=
    [ "⚠ THE SHIPPED DEFECT LIVES HERE: Ninv was the inverse mod 2^5 while bits = 6, so the uncompute became a controlled-add of ZERO and left the accumulator entangled — and all 83 guards passed (GadgetSpecs.lean:352-356; witness AVA.mulInPlace_zeroUncompute_at_the_shipped_defect, :738)"
    , "the CLOSED-FORM register value is blind to that defect: with Ninv = 4111 the register STILL holds k + j·N; what breaks is the SCRATCH. That is why the coset spec has two clauses." ]

/-! ### §3f. L6–L8 — the coset prep and the modexp tower -/

/-- `cosetPrepFromZero bits cm N Ninv k regBase accBase addBase` — the arm's capstone gadget. -/
def e_cosetPrepFromZero : GadgetSpecEntry where
  name := "cosetPrepFromZero"
  level := 6
  cls := .channelViaCallees
  channelReason := "its FIRST factor is `call hadamards` — Chain.lean:40-42 already recorded that it is not a permutation"
  anchor := bcit (CB ++ "cosetPrepBody_is_library") "Coset/Bodies.lean:265"
  rail := .value
  action :=
    { statement := "branch j of the register holds k + j·N mod 2^bits AND the scratch returns to zero — a CLOSED FORM, not a prover-chosen parameter"
    , spec := bcit (GS ++ "CosetPrepPreparesCosetPoint") "GadgetSpecs.lean:548"
    , evidence := cit (CI ++ "cosetPrep_prepares_the_coset_point") "CertInstances.lean:5811"
    , status := .discharged, isNew := false }
  frame :=
    { statement := "block order acc | reg | addend (accBase+bits ≤ regBase ≤ regBase+bits ≤ addBase); the workspace starts at zero, which is what `FromZero` means"
    , spec := bcit (GS ++ "CosetPrepScratchClean") "GadgetSpecs.lean:544"
    , evidence := cit (CI ++ "cosetPrep_prepares_the_coset_point") "CertInstances.lean:5811"
    , status := .discharged, isNew := false }
  antiVacuity :=
    { statement := "the REGISTER clause alone is blind — there is a state matching the closed form whose scratch is dirty; and the 2^cm coset points are DISTINCT, so the state is not a collapsed superposition"
    , spec := bcit (GS ++ "CosetPrepNeedsBothClauses") "GadgetSpecs.lean:558"
    , evidence := cit (CI ++ "cosetPrepNeedsBothClauses_discharged") "CertInstances.lean:5868"
    , status := .discharged, isNew := false }
  defects :=
    [ "⚠ SCOPE — THE BIGGEST ONE IN THIS LEDGER: `cosetPrep_prepares_the_coset_point` runs on the VALUE rail, where the opening Hadamard sweep is the IDENTITY (its proof rewrites by hadamardsBody_applyNat_id). The branch index j is supplied by the HYPOTHESIS `decodeReg … f = j`, i.e. it is the INPUT basis state. So the theorem says: on each basis input the arithmetic is right. It does NOT say the gadget prepares a SUPERPOSITION over the coset — the superposition is exactly what this rail cannot see."
    , "⚠ PROVER-CHOSEN: Chain.CosetPrepProducesState (:115) has both `initial` and `final` as free parameters (CertInstances.cosetPrepProducesState_is_prover_chosen, :4272). GadgetSpecs §16 replaced it; do not quote the old one."
    , "the closed form was validated numerically BEFORE the proof, and the numerics forced the second clause: .recycle_design/validate_prover_chosen_specs.py, checks C2/C3" ]

/-- `gMultiplyAddRwLoaded …` — the window fold with alternating source/target registers. -/
def e_gMultiplyAddRwLoaded : GadgetSpecEntry where
  name := "gMultiplyAddRwLoaded"
  level := 6
  cls := .channelViaCallees
  channelReason := "its body is a bare forRange over `call gLaRwAtLoaded`"
  anchor := cit (AVC ++ "gma_is_the_ideal_program_s") "GadgetAntiVacuityChannel.lean:903"
  rail := .schedule
  action :=
    { statement := "NO ACTION SPEC. That the fold accumulates the windowed product is not stated for this gadget."
    , spec := noCitation
    , evidence := noCitation
    , status := .absent, isNew := false }
  frame :=
    { statement := "the pass parity selects the source/target registers, and the two selectors are COMPLEMENTARY (t % 2 ≠ (t+1) % 2)"
    , spec := cit (CH ++ "IsAlternatingScaledAddition") "Chain.lean:498"
    , evidence := cit (CI ++ "gMultiplyAddRwLoaded_meets_alternating") "CertInstances.lean:2714"
    , status := .discharged, isNew := false }
  antiVacuity :=
    { statement := "the instantiated fold's op count is positive and grows with the window count; at zero windows it is the empty program"
    , spec := noCitation
    , evidence := cit (AVC ++ "gma_instantiated_count") "GadgetAntiVacuityChannel.lean:1001"
    , status := .discharged, isNew := false }
  defects :=
    [ "⚠ THE RAW BODY DOES NOT LOWER: `gma_raw_lowering_is_cskip_or_none` (AVC:927) — a `.call` body gives `cskip` or `none`. Only the INSTANTIATED term has a channel, and every claim must say which it is about."
    , "the value rail is dead at this level and every level above it (Fold/Channel.lean:127-129: applyNatDefined = false for laRwAtInst, multiplyAddRwInst and modExpRwInst)" ]

/-- `gMultiplicationRwLoaded …` — one modular multiplication: two passes. -/
def e_gMultiplicationRwLoaded : GadgetSpecEntry where
  name := "gMultiplicationRwLoaded"
  level := 7
  cls := .channelViaCallees
  channelReason := "its two factors are `call gMultiplyAddRwLoaded`"
  anchor := cit (CI ++ "round9_gadgets_are_the_ideal_program_s") "CertInstances.lean:2768"
  rail := .schedule
  action :=
    { statement := "NO ACTION SPEC. That the product register ends holding x·g^(window) mod N is not stated for this gadget."
    , spec := noCitation
    , evidence := noCitation
    , status := .absent, isNew := false }
  frame :=
    { statement := "TWO passes at table-slice parities 2m and 2m+1; pass 1's source is pass 0's target, so the registers TRADE"
    , spec := cit (CH ++ "IsTwoPassMultiplication") "Chain.lean:480"
    , evidence := cit (CI ++ "gMultiplicationRwLoaded_meets_twoPass") "CertInstances.lean:2691"
    , status := .discharged, isNew := false }
  antiVacuity :=
    { statement := "two IDENTICAL passes are ruled out; and the register trade is vacuous when the two bases coincide, which the shipped bases do not"
    , spec := cit (CH ++ "TwoPassRulesOutIdenticalPasses") "Chain.lean:488"
    , evidence := cit (CI ++ "twoPass_rulesOutIdenticalPasses") "CertInstances.lean:2758"
    , status := .discharged, isNew := false }
  defects :=
    [ "the trade is VACUOUS at equal bases and the repo says so (FTP.trade_is_vacuous_at_equal_bases, :161); the shipped bases are distinct (FTP.shipped_registers_distinct, :146)"
    , "same `.call` caveat as the level below: the un-instantiated body has no channel" ]

/-- `gModExpIdealLoaded …` — GE2021's modexp against a NON-RECYCLED exponent register. -/
def e_gModExpIdealLoaded : GadgetSpecEntry where
  name := "gModExpIdealLoaded"
  level := 8
  cls := .channelViaCallees
  channelReason := "its body is a bare forRange over `call gMultiplicationRwLoaded`"
  anchor := cit (ASD ++ "gModExpIdealLoaded_body_is_library") "ArithSemanticDischarge.lean:628"
  rail := .schedule
  action :=
    { statement := "with the exponent register holding e, the product register should end holding x·g^e mod N. NAMED as a stage reference; NOT discharged, and no rail in this repo can carry it."
    , spec := bcit (SR ++ "modExpAction") "StageReferences.lean:85"
    , evidence := noCitation
    , status := .statedOnly, isNew := false }
  frame :=
    { statement := "the fold's window index is UNPINNED: group m passes eWin := m, not 0 — this one argument is the whole diff from the frozen program"
    , spec := cit (CH ++ "IsUnpinnedMultFold") "Chain.lean:364"
    , evidence := cit (CI ++ "gModExpIdealLoaded_meets_unpinnedFold") "CertInstances.lean:2060"
    , status := .discharged, isNew := false }
  antiVacuity :=
    { statement := "a PINNED index is ruled out, and the frozen sibling provably pins it — a discriminating pair, not a one-sided claim"
    , spec := noCitation
    , evidence := cit (CI ++ "frozen_modexp_pins_the_window") "CertInstances.lean:2098"
    , status := .discharged, isNew := false }
  defects :=
    [ "⚠ INTERFACE FAULT: seventeen parameters are declared and fifteen are read. `recBase` (position 10) and `nA` (position 16) are DEAD — two call sites differing only there compile to the SAME circuit at every fuel and environment (ArithSemanticDischarge.gModExpIdealLoaded_compiles_independently_of_recBase_and_nA, :649). So this gadget REFUTES EveryDeclaredParameterIsLive (§2c) at arity 17, with ParameterIsDead witnessed at 10 and 16."
    , "⚠ Any spec naming recBase or nA can be neither discharged NOR refuted by the circuit. That matters: nA is the Ekerå–Håstad block boundary, and the ideal read's own cross-block repair is stated in terms of it — the modexp is simply not where that parameter acts."
    , "⚠ NOT A DEFECT, corrected upstream: passing `m` to BOTH slot 10 (`eWin`) and slot 11 (`m`) of gMultiplicationRwLoaded is the DOCUMENTED non-recycled-exponent choice, not a misrouted record base (ArithSemanticDischarge.lean:606-614)."
    , "the density rail is DIAGONAL-ONLY, so the off-diagonal blocks |e⟩⟨e'| that carry the period are not expressible — StageReferences.lean:77-84 says so. This is the single largest open gap in the column." ]

/-! ## §4. THE LEDGER -/

/-- ★★★★★★ **ALL 33, IN CALL-GRAPH ORDER.** -/
def ledger : List GadgetSpecEntry :=
  [ e_cuccaroMAJ, e_cuccaroUMA, e_cxCascade, e_cPrepConst, e_cPrepMasked, e_copyWindowTo
  , e_powerProduct, e_maskedPhaseFlips, e_powerProductRelease, e_hadamards, e_gExpAllMeasure
  , e_gIdealIQFTRead
  , e_cuccaroMajChain, e_cuccaroUmaChainRev, e_relocMajChain, e_relocUmaChainRev, e_accYSwapG
  , e_ge2021Unlookup, e_unaryQROMSegCoh, e_gIdealIQFT
  , e_cuccaroAdder, e_relocAdder
  , e_addConstInto, e_ctrlAddConst, e_gRunwayAdd
  , e_gLaRunwayAt, e_mulAccConst
  , e_gLaRwAtLoaded, e_mulInPlaceConst
  , e_cosetPrepFromZero, e_gMultiplyAddRwLoaded
  , e_gMultiplicationRwLoaded
  , e_gModExpIdealLoaded ]

/-- The names, in ledger order. -/
def gadgetNames : List String := ledger.map (·.name)

/-! ## §5. ★ THE BOUND CITATIONS — checked by the ELABORATOR

Every name below is written as a `` `` ``-quotation, so a name that does not exist is a COMPILE
ERROR, not a stale string.  The `#guard`s that follow check that every citation the ledger marks
`bound := true` is one of these — which is what makes the flag mean something.

⚠ This list is deliberately confined to this module's import closure: the SPEC modules and the
`*/Bodies.lean` anchors.  The discharge theorems live in CERTIFICATE-tier modules that this ledger
does not import, and their citations carry `bound := false`. -/
def boundSpecNames : List Lean.Name :=
  [ -- GadgetSpecs — the value-rail specs
    ``GadgetSpecs.CopyWindowRel, ``GadgetSpecs.CopyWindowDisjoint
  , ``GadgetSpecs.CopyWindowRulesOutIdentity, ``GadgetSpecs.CopyWindowPre
  , ``GadgetSpecs.CopyWindowSpec
  , ``GadgetSpecs.CxCascadeRel, ``GadgetSpecs.CxCascadeDisjoint
  , ``GadgetSpecs.CxCascadeRulesOutIdentity
  , ``GadgetSpecs.MajRel, ``GadgetSpecs.UmaRel, ``GadgetSpecs.CuccaroDistinct
  , ``GadgetSpecs.MajRulesOutIdentity, ``GadgetSpecs.UmaRulesOutIdentity
  , ``GadgetSpecs.PrepConstRel, ``GadgetSpecs.PrepConstRulesOutIdentity
  , ``GadgetSpecs.PrepMaskedRel, ``GadgetSpecs.PrepMaskedDisjoint
  , ``GadgetSpecs.PrepMaskedRulesOutUncontrolled
  , ``GadgetSpecs.AccYSwapRel, ``GadgetSpecs.AccYSwapRulesOutIdentity
  , ``GadgetSpecs.CuccaroChainConfined, ``GadgetSpecs.CuccaroTriplesOverlap
  , ``GadgetSpecs.CuccaroChainRulesOutIdentity
  , ``GadgetSpecs.RelocChainConfined, ``GadgetSpecs.RelocChainRulesOutIdentity
  , ``GadgetSpecs.RelocUsesHighScratch, ``GadgetSpecs.RelocHighScratchIsOutsideTheAddend
  , ``GadgetSpecs.RelocHighScratchRulesOutInsideTheBand
  , ``GadgetSpecs.RunwayPiecesAdjacent, ``GadgetSpecs.RunwayHasAPiece
  , ``GadgetSpecs.RunwayPiecesDoNotOverlap
  , ``GadgetSpecs.ScratchRestored, ``GadgetSpecs.ScratchRestoredRulesOutHalfConjugation
  , ``GadgetSpecs.MulAccUsesShiftedConstant, ``GadgetSpecs.MulInPlaceNeedsInverse
  , ``GadgetSpecs.MulInPlaceInverseIsNotFree, ``GadgetSpecs.MulInPlaceUncomputeZeroes
  , ``GadgetSpecs.PowerProductEmptyIsOne, ``GadgetSpecs.PowerProductRulesOutIdentity
  , ``GadgetSpecs.MaskedPhaseFlipsIsDiagonal, ``GadgetSpecs.MaskedPhaseFlipsNeedsPhaseClause
  , ``GadgetSpecs.AdderAddendRestored, ``GadgetSpecs.AdderAncillaClean
  , ``GadgetSpecs.AdderFramesOutside, ``GadgetSpecs.AdderWorkspaceContract
  , ``GadgetSpecs.AdderWorkspaceRulesOutDirtyAddend
  , ``GadgetSpecs.ControlPreserved, ``GadgetSpecs.ControlPreservedRulesOutFlip
  , ``GadgetSpecs.CosetPrepBranchValue, ``GadgetSpecs.CosetPrepScratchClean
  , ``GadgetSpecs.CosetPrepPreparesCosetPoint, ``GadgetSpecs.CosetPrepNeedsBothClauses
  , ``GadgetSpecs.CosetPointsAreDistinct, ``GadgetSpecs.cinvExists
    -- Spec — the ideal read's schedule and angles
  , ``Spec.ReadSchedule, ``Spec.AngleConventionIsIQFT, ``Spec.RespectsBlocks
  , ``Spec.CoversExponent, ``Spec.ControlTargetDistinct, ``Spec.LadderEmitsExactly
  , ``Spec.stepAngle, ``Spec.ladderAngleSum, ``Spec.LadderAngleVanishesOnClear
  , ``Spec.StepSilentOnClearTarget, ``Spec.IdealQFTReadSpec, ``Spec.ControlDisciplineIrrelevant
    -- IQFTStageSpec — including the two refuted forms, kept as the errata's subjects
  , ``IQFTStageSpec.IQFTStageIsInverseQFT, ``IQFTStageSpec.IQFTStageRealisesInverseQFT
  , ``IQFTStageSpec.IQFTReferenceIsNotIdentity, ``FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_BlockRespecting
  , ``IQFTStageSpec.shiftedIQFT
  , ``IQFTStageSpec.idealReadRef, ``FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_RealisesRef
  , ``FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_RefIsNotIdentity, ``FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_ReadCertified
  , ``FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_Fits, ``FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_BothBlocksNonEmpty
  , ``IQFTStageSpec.ReadIndexIsBitReversed
    -- the stage layer
  , ``StageReferences.cosetAction, ``StageReferences.hadamardLayerRef
  , ``StageReferences.holdCtrlAction, ``StageReferences.modExpAction
  , ``StageReferences.expAllMeasureRef, ``StageReferences.readoutRef
  , ``FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.StageChannelIs, ``FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.IdealProgramCertified
  , ``FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.seqAll
    -- the count this ledger is checked against
  , ``GadgetLedger.reachableGadgets, ``GadgetLedger.unitaryGadgets
  , ``GadgetLedger.channelGadgets, ``GadgetLedger.isChannelDeep
    -- the body anchors
  , ``FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.hadamards_is_library
  , ``FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.cxCascade_is_library
  , ``FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.majBody_is_library
  , ``FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.umaBody_is_library
  , ``FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepConstBody_is_library
  , ``FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepMaskedBody_is_library
  , ``FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.relocMajBody_is_library
  , ``FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.relocUmaBody_is_library
  , ``FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.relocAdderBody_is_library
  , ``FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.accYSwapBody_is_library
  , ``FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.addConstIntoBody_is_library
  , ``FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.ctrlAddConstBody_is_library
  , ``FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.mulAccConstBody_is_library
  , ``FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.mulInPlaceBody_is_library
  , ``FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.cosetPrepBody_is_library
  , ``FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.cuccaroMajChainBody_is_library
  , ``FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.cuccaroUmaChainRevBody_is_library
  , ``FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.cuccaroAdderBody_is_library
  , ``FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.hadamardsBody_denote_is_identity
  , ``FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.hadamardsBody_not_basisDefined
  , ``FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.cuccaro_chains_use_different_loop_forms
  , ``FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies.ppBody_is_library
  , ``FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies.relBody_is_library
  , ``FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies.mpfBody_is_library
  , ``FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies.unlkAt_is_expansion
  , ``FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies.unlkAt_hasCall_false
  , ``Bodies.idealReadBody_is_library, ``Bodies.idealIQFT_is_library
  , ``FormalRV.Shor.ProgramAdapters.GE2021RunwayChainBodies.laRunwayBody_is_library
  , ``FormalRV.Shor.ProgramAdapters.GE2021RunwayChainBodies.laRunwayCall_is_library
  , ``FormalRV.Shor.ProgramAdapters.GE2021RunwayChainBodies.laRunwayBody_of_calls_wires_nil
  , ``FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwAdder
  , ``FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwAdder_eq
  , ``FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwAdder_hasCall
    -- the three specs this module writes
  , ``MaskedPhaseFlipsAngle, ``MaskedPhaseFlipsPhaseFires, ``MaskedPhaseFlipsSilentOnClearTable
  , ``DiagonalityAloneDoesNotDetermineTheGadget, ``EveryDeclaredParameterIsLive
  , ``ParameterIsDead ]

/-- The bound names, as strings, for comparison against the ledger's citations. -/
def boundSpecStrings : List String := boundSpecNames.map (·.toString)

/-- Every citation the ledger contains, in one list. -/
def allCitations : List Citation :=
  ledger.flatMap (fun e =>
    [e.anchor, e.action.spec, e.action.evidence, e.frame.spec, e.frame.evidence,
     e.antiVacuity.spec, e.antiVacuity.evidence])

/-- The citations the ledger CLAIMS are elaborator-bound. -/
def claimedBound : List Citation := allCitations.filter (fun c => c.bound)

/-! ## §6. ⚠ THE REFUTATIONS, THE PROVER-CHOSEN AND THE CONTENT-FREE — as data

A ledger that hides these is worse than none.  Each row names the spec, its status, and the theorem
(or measurement) that establishes it. -/

/-- A spec in this column that must not be quoted as if it held. -/
structure BadSpec where
  /-- The spec `Prop`. -/
  spec : Citation
  /-- `refuted` / `contentFree`.  ⚠ `discharged` never appears here. -/
  status : ClauseStatus
  /-- One line: what is wrong. -/
  why : String

  /-- The theorem or measurement that establishes it. -/
  evidence : Citation
  /-- `true` when THIS module is the first to record it. -/
  foundHere : Bool
deriving Repr, DecidableEq

/-- ★★★★★★ **EVERY SPEC IN THIS COLUMN THAT IS FALSE, UNSATISFIABLE, PROVER-CHOSEN OR
CONTENT-FREE.** -/
def badSpecs : List BadSpec :=
  [ { spec := bcit (IQS ++ "IQFTStageIsInverseQFT") "IQFTStageSpec.lean:192"
    , status := .refuted
    , why := "demands a SYNTACTIC Com equality; toBaseCom's forRange arm is a List.foldl seeded with `some Com.cskip` whose accumulator is never a bare `some (Com.embedU _)`. FALSE for EVERY loop-shaped stage."
    , evidence := cit (PS ++ "iqftStage_syntactic_spec_is_refuted") "PinnedSeam.lean:823"
    , foundHere := false }
  , { spec := bcit (IQS ++ "IQFTStageRealisesInverseQFT") "IQFTStageSpec.lean:209"
    , status := .refuted
    , why := "FALSE at the shipped stage, for two independently sufficient reasons: the ladder is clamped to the nA block (so the stage is IQFT_a ⊗ IQFT_b, never IQFT_(a+b)), and Circ has NO swap constructor so the bit-reversal is absent. Repaired reference: idealReadRef."
    , evidence := cit "" ".recycle_design/validate_idealqft_reference_unitary.py (32 checks, 8 negative controls)"
    , foundHere := false }
  , { spec := cit (CH ++ "LadderFoldStageSpec") "Chain.lean:204"
    , status := .refuted
    , why := "UNSATISFIABLE at the shipped ladder. Superseded by Chain.LadderFoldMatchesSchedule, which IS discharged."
    , evidence := cit (CI ++ "ladderFoldStageSpec_conflicts_with_the_ladder") "CertInstances.lean:3907"
    , foundHere := false }
  , { spec := cit (CH ++ "CosetPrepProducesState") "Chain.lean:115"
    , status := .refuted
    , why := "PROVER-CHOSEN: both `initial` and `final` are free parameters, so the obligation is an equation waiting for a witness. Replaced by GadgetSpecs.CosetPrepPreparesCosetPoint."
    , evidence := cit (CI ++ "cosetPrepProducesState_is_prover_chosen") "CertInstances.lean:4272"
    , foundHere := false }
  , { spec := cit (CH ++ "MeasuredLegSpec") "Chain.lean:184"
    , status := .refuted
    , why := "PROVER-CHOSEN: `post` is a free parameter. Repaired shape: GadgetSpecs.MeasuredLegClearsItsWire."
    , evidence := cit (CI ++ "measuredLegSpec_is_prover_chosen") "CertInstances.lean:4265"
    , foundHere := false }
  , { spec := bcit (SP ++ "ControlDisciplineIrrelevant") "Spec.lean:265"
    , status := .refuted
    , why := "PROVER-CHOSEN (B := A is always available), AND RETIRED: it is not an obligation of the ideal arm at all, because gIdealIQFTRead uses QUANTUM control and the read is feed-forward free. Griffiths-Niu belongs to the FROZEN arm."
    , evidence := cit (CI ++ "controlDisciplineIrrelevant_is_prover_chosen") "CertInstances.lean:4412"
    , foundHere := false }
  , { spec := cit (CH ++ "CoreMatchesReference") "Chain.lean:930"
    , status := .refuted
    , why := "PROVER-CHOSEN: `Pref := Q` is always available, so it holds for a correct program, for one that always outputs 0, and for a uniformly random one."
    , evidence := cit (CI ++ "coreMatchesReference_pref_must_be_fixed_externally") "CertInstances.lean:4429"
    , foundHere := false }
  , { spec := bcit (GS ++ "RelocUsesHighScratch") "GadgetSpecs.lean:280"
    , status := .contentFree
    , why := "its definition is `addBase + n ≥ addBase + n`. Holds for every n and addBase, while its docstring claims real content. Repaired: RelocHighScratchIsOutsideTheAddend."
    , evidence := cit (CI ++ "relocUsesHighScratch_is_content_free") "CertInstances.lean:3971"
    , foundHere := false }
  , { spec := bcit (GS ++ "MaskedPhaseFlipsNeedsPhaseClause") "GadgetSpecs.lean:417"
    , status := .contentFree
    , why := "unfolds to `∀ f : Nat → Bool, f = f`. Its docstring claims it records that diagonality alone is not enough; the statement mentions neither the gadget nor Circ.skip nor any phase. Closed by `fun _ => rfl`. Repaired here: DiagonalityAloneDoesNotDetermineTheGadget (§2b), with the missing phase clause at §2a."
    , evidence := cit (CI ++ "maskedPhaseFlips_needsPhaseClause") "CertInstances.lean:1351"
    , foundHere := true }
  , { spec := bcit (GS ++ "MulAccUsesShiftedConstant") "GadgetSpecs.lean:368"
    , status := .contentFree
    , why := "unfolds to `∀ i, (c·2^i) % 2^bits = (c·2^i) % 2^bits`, because mulAccStepConst IS that expression. Closed by `fun _ => rfl`. The schedule claim it appears to make is actually carried by Chain.IsShiftAndAddFold."
    , evidence := cit (CI ++ "mulAcc_usesShiftedConstant") "CertInstances.lean:1328"
    , foundHere := true }
    -- ══════════════════════════════════════════════════════════════════════════════════════
    -- ⚠ THE ELEVEN BELOW WERE MISSING.  An earlier revision of this list had 11 entries and §6
    -- claimed to name EVERY bad spec in the column; that claim was FALSE.  `SpecContentTest`
    -- adjudicates fourteen parameter-only obligations CONTENT-FREE under one uniform test, and
    -- only three of them were recorded here.  These are the other eleven, cited to the theorems
    -- that already prove them — nothing is re-proved.  ⚠ Four of them are the ledger's OWN
    -- REPAIRS of earlier content-free obligations, which is why the omission mattered: a repair
    -- that is itself content-free repairs nothing.
    -- ══════════════════════════════════════════════════════════════════════════════════════
  , { spec := bcit (GS ++ "CuccaroTriplesOverlap") "GadgetSpecs.lean:257"
    , status := .contentFree
    , why := "a linear identity about cuccaroTriple's OWN definition — `q + 2·i + 2 = q + 2·(i+1)` — so it holds at every q. It looks like an overlap CONSTRAINT on the chain's triples and constrains nothing."
    , evidence := cit (SCT ++ "cuccaroTriplesOverlap_is_content_free") "SpecContentTest.lean:117"
    , foundHere := false }
  , { spec := bcit (GS ++ "RunwayPiecesAdjacent") "GadgetSpecs.lean:315"
    , status := .contentFree
    , why := "a linear identity about runwayPieceBase's own definition. Holds at every (q, pieceLen); it does not rule out a layout in which the pieces overlap or are transposed."
    , evidence := cit (SCT ++ "runwayPiecesAdjacent_is_content_free") "SpecContentTest.lean:126"
    , foundHere := false }
  , { spec := bcit (GS ++ "RunwayPiecesDoNotOverlap") "GadgetSpecs.lean:324"
    , status := .contentFree
    , why := "the SPAN clause added alongside RunwayPiecesAdjacent to supply the content that one lacks. It is a TRUE fact about runwayPieceBase, and it is true of every (q, pieceLen) — so it is a second restatement of the definition, not a constraint."
    , evidence := cit (SCT ++ "runwayPiecesDoNotOverlap_is_content_free") "SpecContentTest.lean:234"
    , foundHere := false }
  , { spec := bcit (GS ++ "RunwayHasAPiece") "GadgetSpecs.lean:328"
    , status := .contentFree
    , why := "`0 < gSep → 0 < bits → 0 < (bits + gSep - 1)/gSep`, i.e. ⌈bits/gSep⌉ > 0, which is Nat division arithmetic. No layout can fail it; it does not say the piece FITS."
    , evidence := cit (SCT ++ "runwayHasAPiece_is_content_free") "SpecContentTest.lean:134"
    , foundHere := false }
  , { spec := bcit (GS ++ "RelocHighScratchIsOutsideTheAddend") "GadgetSpecs.lean:497"
    , status := .contentFree
    , why := "★ THIS IS THE REPAIR OF RelocUsesHighScratch (above) AND IT IS ITSELF CONTENT-FREE. Recording the disease and not its cure was the omission that mattered most in this list."
    , evidence := cit (SCT ++ "relocHighScratchIsOutsideTheAddend_is_content_free") "SpecContentTest.lean:145"
    , foundHere := false }
  , { spec := bcit (GS ++ "RelocHighScratchRulesOutInsideTheBand") "GadgetSpecs.lean:504"
    , status := .contentFree
    , why := "★ the repair's own ANTI-VACUITY clause, also content-free. Its docstring claims it distinguishes a correct layout from a broken one; it distinguishes nothing (SpecContentTest.relocHighScratchRulesOutInsideTheBand_distinguishes_nothing, :345)."
    , evidence := cit (SCT ++ "relocHighScratchRulesOutInsideTheBand_is_content_free") "SpecContentTest.lean:151"
    , foundHere := false }
  , { spec := bcit (SL ++ "DiagonalityAloneDoesNotDetermineTheGadget") "GadgetSpecLedger.lean:330"
    , status := .contentFree
    , why := "★ WRITTEN HERE AS THE REPAIR of MaskedPhaseFlipsNeedsPhaseClause, and content-free itself: a closed Prop with no parameters, which its own docstring already calls 'deliberately weak'. The missing phase content is in MaskedPhaseFlipsAngle, not here."
    , evidence := cit (SCT ++ "diagonalityAlone_is_content_free") "SpecContentTest.lean:172"
    , foundHere := false }
  , { spec := bcit (SL ++ "MaskedPhaseFlipsSilentOnClearTable") "GadgetSpecLedger.lean:299"
    , status := .contentFree
    , why := "★ one half of the two-sided anti-vacuity written HERE for MaskedPhaseFlipsAngle: with every table bit clear the accumulated angle is 0 BY CONSTRUCTION of the fold, so the clause holds at every (kH, ppLow, ppHigh)."
    , evidence := cit (SCT ++ "maskedPhaseFlipsSilentOnClearTable_is_content_free") "SpecContentTest.lean:178"
    , foundHere := false }
  , { spec := bcit (SL ++ "MaskedPhaseFlipsPhaseFires") "GadgetSpecLedger.lean:290"
    , status := .contentFree
    , why := "★ the OTHER half, and the worst of the four self-repairs: it is an EXISTENTIAL over tables, so it is satisfied by exhibiting any table at all — including one the gadget never reads. Its docstring says it is false of a zero-table gadget; SpecContentTest.maskedPhaseFlipsPhaseFires_is_false_of_nothing (:339) refutes that."
    , evidence := cit (SCT ++ "maskedPhaseFlipsPhaseFires_is_content_free") "SpecContentTest.lean:202"
    , foundHere := false } ]

/-- ★ **SPECS THAT WERE REPAIRED BEFORE THEY COULD BE DISCHARGED**, as `(spec, repair, discharge)`.

⚠ These are NOT in `badSpecs`: each holds today.  They are recorded because the repair is the
evidence that fixing the spec FIRST worked — and because an earlier draft of this ledger listed
`HoldCtrlStageSpec` as REFUTED, which was an overclaim: `CertInstances.holdCtrl_certified_rel_is_not_the_spec`
(:3889) says the certified `Rel` differs from the spec, not that the spec is false, and
`holdCtrlStageSpec_discharged` (:4247) discharges it. -/
def repairedSpecs : List (String × String × String) :=
  [ ("Chain.HoldCtrlStageSpec (Chain.lean:134)"
    , "added the MISSING precondition `f ctrlWire = false` — a strengthening of the hypothesis, not a weakening of the guarantee"
    , "CertInstances.holdCtrlStageSpec_discharged (:4247)")
  , ("Chain.AdderStageSpec (Chain.lean:171)"
    , "added the missing `Pre`"
    , "CertInstances.adderStageSpec_at_the_shipped_adder (:4371)")
  , ("Spec.stepAngle (Spec.lean:189)"
    , "the first draft fired on the CONTROL bit alone; a controlled phase fires only when control AND target are set. Found by attempting the join to the circuit, fixed in the spec rather than patched in the proof."
    , "CertInstances.cRz_step_matches_spec (:919)")
  , ("Chain.LadderFoldStageSpec (Chain.lean:204)"
    , "UNSATISFIABLE at the shipped ladder; superseded by Chain.LadderFoldMatchesSchedule"
    , "CertInstances.ladderFold_matches_schedule (:3714)")
  , ("GadgetSpecs.CosetPrepBranchValue (GadgetSpecs.lean:516)"
    , "the numerics forced a SECOND clause: a register-only closed form is blind to the shipped Ninv defect, which corrupts the SCRATCH and leaves the register right"
    , "CertInstances.cosetPrep_prepares_the_coset_point (:5811)") ]

/-! ## §6a. ★★★★★★ THE PARAMETER-ONLY CENSUS — a MECHANICAL exhaustiveness claim

⚠ **This section exists because §6's exhaustiveness claim used to be PROSE, and prose was wrong.**
An earlier revision said `§6` "lists every spec in this column that is FALSE, UNSATISFIABLE,
PROVER-CHOSEN or CONTENT-FREE" while `badSpecs` had 11 entries and ELEVEN MORE were already proved
content-free in `SpecContentTest`.  A claim of the form "this list is complete" cannot be checked by
reading it, so it is replaced here by a claim that CAN be:

* `paramOnlyCensus` enumerates, as `` `` ``-quotations, every **parameter-only** obligation of this
  column — one whose truth is decided by its parameters alone, with no circuit and no environment,
  so that `SpecContentTest.Live` / `.ContentFree` apply to it verbatim.  A name that does not exist
  is a COMPILE ERROR.
* `SpecContentTest.live_or_contentFree` (:107) proves those two verdicts are exhaustive and
  `.contentFree_not_live` (:103) proves they are exclusive — so "adjudicated into exactly one side"
  is a real partition, not a filing convention.
* The `#guard`s in §7a check that **every census name sits in exactly one of `badSpecs` and
  `liveSpecs`**, that no name sits in both, and that every `.contentFree` row of `badSpecs` is in
  the census.  Adding an obligation without adjudicating it now breaks the build.

⚠ **SCOPE, stated so it cannot be over-read.**  The census covers the PARAMETER-ONLY obligations.
It does NOT cover the eight `.refuted` rows of `badSpecs` — those are semantic or prover-chosen
obligations over circuits, states and reference unitaries (`IQFTStageIsInverseQFT`,
`LadderFoldStageSpec`, `CoreMatchesReference`, …); `Live`/`ContentFree` do not typecheck against
them and no mechanical completeness claim is made for that class.  And the census is a LIST kept by
hand: the guards prove it is fully adjudicated and duplicate-free, NOT that no parameter-only
obligation was left out of the list itself.  That residue is real and is named here rather than
papered over. -/

/-- A parameter-only obligation adjudicated **LIVE**: some parameter tuple FAILS it, so it really
does exclude something.  The counterpart of `BadSpec` on the other side of the partition. -/
structure LiveSpec where
  /-- The spec `Prop`. -/
  spec : Citation
  /-- The `SpecContentTest.Live` theorem. -/
  evidence : Citation
  /-- The concrete refuting tuple, in prose — the reason the verdict is not vacuous. -/
  witness : String
deriving Repr, DecidableEq

/-- ★ **THE OBLIGATIONS THAT SURVIVE THE TEST.**  Each is falsified at a named tuple, so each one
excludes a layout the compiler could otherwise emit. -/
def liveSpecs : List LiveSpec :=
  [ { spec := bcit (GS ++ "CuccaroDistinct") "GadgetSpecs.lean:163"
    , evidence := cit (SCT ++ "cuccaroDistinct_is_live") "SpecContentTest.lean:314"
    , witness := "fails at (3,3,7): two Cuccaro wires coincide" }
  , { spec := bcit (GS ++ "PrepMaskedDisjoint") "GadgetSpecs.lean:227"
    , evidence := cit (SCT ++ "prepMaskedDisjoint_is_live") "SpecContentTest.lean:318"
    , witness := "fails at (5,5,3): the control sits inside the addend band" }
  , { spec := bcit (GS ++ "MulInPlaceNeedsInverse") "GadgetSpecs.lean:378"
    , evidence := cit (SCT ++ "mulInPlaceNeedsInverse_is_live") "SpecContentTest.lean:322"
    , witness := "fails at (2,2,4): the constant has no inverse mod 2^bits" }
  , { spec := bcit (GS ++ "cinvExists") "GadgetSpecs.lean:565"
    , evidence := cit (SCT ++ "cinvExists_is_live") "SpecContentTest.lean:326"
    , witness := "fails at (3,2): even N has no inverse mod 2^bits" }
  , { spec := bcit (GS ++ "CopyWindowDisjoint") "GadgetSpecs.lean:83"
    , evidence := cit (SCT ++ "copyWindowDisjoint_is_live") "SpecContentTest.lean:329"
    , witness := "fails at (2,0,0,0): source and target bands coincide" } ]

/-- ★★★★★★ **THE CENSUS.**  Every parameter-only obligation of this column, as an elaborator-checked
name.  §7a guards that each appears in exactly one of `badSpecs` / `liveSpecs`. -/
def paramOnlyCensus : List Lean.Name :=
  [ -- adjudicated CONTENT-FREE (all fourteen are `.contentFree` rows of `badSpecs`)
    ``GadgetSpecs.CuccaroTriplesOverlap
  , ``GadgetSpecs.RelocUsesHighScratch
  , ``GadgetSpecs.RelocHighScratchIsOutsideTheAddend
  , ``GadgetSpecs.RelocHighScratchRulesOutInsideTheBand
  , ``GadgetSpecs.RunwayPiecesAdjacent
  , ``GadgetSpecs.RunwayPiecesDoNotOverlap
  , ``GadgetSpecs.RunwayHasAPiece
  , ``GadgetSpecs.MulAccUsesShiftedConstant
  , ``GadgetSpecs.MaskedPhaseFlipsNeedsPhaseClause
  , ``DiagonalityAloneDoesNotDetermineTheGadget
  , ``MaskedPhaseFlipsSilentOnClearTable
  , ``MaskedPhaseFlipsPhaseFires
    -- adjudicated LIVE (all five are rows of `liveSpecs`)
  , ``GadgetSpecs.CuccaroDistinct
  , ``GadgetSpecs.PrepMaskedDisjoint
  , ``GadgetSpecs.MulInPlaceNeedsInverse
  , ``GadgetSpecs.cinvExists
  , ``GadgetSpecs.CopyWindowDisjoint ]

/-- The census as strings, for comparison against the two verdict lists. -/
def paramOnlyCensusStrings : List String := paramOnlyCensus.map (·.toString)

/-- The spec names `badSpecs` adjudicates. -/
def badSpecDecls : List String := badSpecs.map (fun b => b.spec.decl)

/-- The spec names `liveSpecs` adjudicates. -/
def liveSpecDecls : List String := liveSpecs.map (fun l => l.spec.decl)

/-- The `.contentFree` rows of `badSpecs` — the census's content-free side. -/
def contentFreeSpecDecls : List String :=
  (badSpecs.filter (fun b => match b.status with | .contentFree => true | _ => false)).map
    (fun b => b.spec.decl)

/-! ## §7. ★ COVERAGE, AS DATA

Prose counts rot.  These are computed from `ledger`, and the `#guard`s below are the regression
tests that fire if an entry is edited without its summary. -/

private def isDischarged (c : Clause) : Bool :=
  match c.status with | .discharged => true | _ => false

private def isAbsent (c : Clause) : Bool :=
  match c.status with | .absent => true | _ => false

private def isStatedOnly (c : Clause) : Bool :=
  match c.status with | .statedOnly => true | _ => false

private def isUnitary (e : GadgetSpecEntry) : Bool :=
  match e.cls with | .unitary => true | _ => false

private def isChannelDirect (e : GadgetSpecEntry) : Bool :=
  match e.cls with | .channelDirect => true | _ => false

private def isChannelViaCallees (e : GadgetSpecEntry) : Bool :=
  match e.cls with | .channelViaCallees => true | _ => false

private def isSchedule (e : GadgetSpecEntry) : Bool :=
  match e.rail with | .schedule => true | _ => false

/-- ★ Gadgets whose ACTION spec is discharged by a named theorem. -/
def actionDischarged : List String :=
  (ledger.filter (fun e => isDischarged e.action)).map (·.name)

/-- ★ Gadgets whose ACTION spec exists but is NOT discharged. -/
def actionStatedOnly : List String :=
  (ledger.filter (fun e => isStatedOnly e.action)).map (·.name)

/-- ⚠★ Gadgets with NO ACTION SPEC AT ALL — only a shape/schedule claim.  **This is the honest
residue of the whole column.** -/
def actionAbsent : List String :=
  (ledger.filter (fun e => isAbsent e.action)).map (·.name)

/-- ★ Gadgets specified only by the SHAPE of their emitted term. -/
def scheduleOnly : List String := (ledger.filter isSchedule).map (·.name)

/-- ★ Gadgets whose FRAME clause is discharged. -/
def frameDischarged : List String :=
  (ledger.filter (fun e => isDischarged e.frame)).map (·.name)

/-- ★ Gadgets whose ANTI-VACUITY clause is discharged. -/
def antiVacuityDischarged : List String :=
  (ledger.filter (fun e => isDischarged e.antiVacuity)).map (·.name)

/-- ⚠★ Gadgets whose ANTI-VACUITY clause is written but NOT discharged. -/
def antiVacuityStatedOnly : List String :=
  (ledger.filter (fun e => isStatedOnly e.antiVacuity)).map (·.name)

/-- ★ The class split, recomputed from the entries. -/
def unitaryNames : List String := (ledger.filter isUnitary).map (·.name)

/-- Channels by their OWN body. -/
def channelDirectNames : List String := (ledger.filter isChannelDirect).map (·.name)

/-- ⚠ Channels ONLY THROUGH CALLEES — the seven the shallow census mis-filed. -/
def channelViaCalleesNames : List String := (ledger.filter isChannelViaCallees).map (·.name)

/-- ★ The specs this module writes because none existed. -/
def newSpecsWrittenHere : List String :=
  [ "MaskedPhaseFlipsAngle (the phase clause GadgetSpecs §12 calls the gadget's entire content and never writes)"
  , "MaskedPhaseFlipsPhaseFires + MaskedPhaseFlipsSilentOnClearTable (its two-sided anti-vacuity)"
  , "DiagonalityAloneDoesNotDetermineTheGadget (repairing the content-free MaskedPhaseFlipsNeedsPhaseClause)"
  , "EveryDeclaredParameterIsLive + ParameterIsDead (interface faithfulness; REFUTED at gModExpIdealLoaded)" ]

/-- ⚠ Gadgets carrying at least one recorded defect or scope limit. -/
def gadgetsWithDefects : List String :=
  (ledger.filter (fun e => !e.defects.isEmpty)).map (·.name)

/-! ### §7a. THE REGRESSION GUARDS

⚠ `#guard` is Lean's compiled evaluator: it creates no declaration, is invisible to
`#verify_clean`, and is EVIDENCE, not proof.  It is used here for exactly what it is good at —
catching an edit that desynchronises the ledger from `GadgetLedger`'s own census. -/

-- ★ The ledger covers exactly the 33 reachable gadgets, with no duplicates.
#guard gadgetNames.length = 33
#guard gadgetNames.eraseDups.length = 33
#guard gadgetNames.all (fun n => GadgetLedger.reachableGadgets.contains n)
#guard GadgetLedger.reachableGadgets.all (fun n => gadgetNames.contains n)

-- ★★★ THE CROSS-CHECK THAT MATTERS: this module's three-way class split must AGREE with
-- `GadgetLedger`'s two-way one.  If they ever disagree, one of them is the 27/6 error again.
#guard unitaryNames.length = 20
#guard channelDirectNames.length + channelViaCalleesNames.length = 13
#guard unitaryNames.all (fun n => GadgetLedger.unitaryGadgets.contains n)
#guard channelDirectNames.all (fun n => GadgetLedger.channelGadgets.contains n)
#guard channelViaCalleesNames.all (fun n => GadgetLedger.channelGadgets.contains n)

-- ⚠ The seven channels-via-callees are exactly the seven `GadgetLedger.lean:25-34` names as
-- mis-filed by the shallow test.  Stated as a count so a silent reclassification is caught.
#guard channelViaCalleesNames.length = 7

/-! ### §7b. ★★★★★★ THE THREE-WAY SPLIT, COMPUTED FROM THE SHIPPED PROGRAM

The guards above compare this ledger against `GadgetLedger`'s two hand-written lists.  That catches
a typo, but if those lists were wrong the two would agree and both be wrong — which is exactly what
happened at 27/6.  So the split is ALSO recomputed here, from `idealEnv` itself:

    unitary          :=  ¬ deep
    channelDirect    :=  deep ∧ shallow      (the gadget's OWN body has H / measure / cif)
    channelViaCallees:=  deep ∧ ¬ shallow    (only a CALLEE does)

`shallow` is `GadgetLedger.isChannelBody`, the predicate that must never be used as a
classification; used HERE it is not a classification but the discriminator between the two channel
kinds, which is a different job and the one it is correct for. -/

private def deepIsChannel (n : String) : Bool :=
  ((FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find n).map
    (fun d => GadgetLedger.isChannelDeep FormalRV.Shor.Program.GE2021IdealQFT.idealEnv 40 d.body))
    |>.getD true

private def shallowIsChannel (n : String) : Bool :=
  ((FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find n).map
    (fun d => GadgetLedger.isChannelBody d.body)).getD true

-- ★ The ledger's `unitary` label agrees with the DEEP test on the shipped environment.
#guard unitaryNames.all (fun n => !deepIsChannel n)

-- ★ The ledger's `channelDirect` label agrees with deep ∧ shallow.
#guard channelDirectNames.all (fun n => deepIsChannel n && shallowIsChannel n)

-- ★ The ledger's `channelViaCallees` label agrees with deep ∧ ¬shallow.
#guard channelViaCalleesNames.all (fun n => deepIsChannel n && !shallowIsChannel n)

-- ⚠★★★ ATTRIBUTABLE CONTROL — THE DEEP TEST IS DOING THE WORK.
-- If the SHALLOW test were a classification it would call the seven `channelViaCallees` gadgets
-- unitary, reproducing the 27/6 error.  This guard FIRES on that disagreement, so the three guards
-- above are not passing because the two predicates coincide.
#guard channelViaCalleesNames.all (fun n => !shallowIsChannel n) &&
       channelViaCalleesNames.all (fun n => deepIsChannel n) &&
       channelViaCalleesNames.length = 7

-- ★ Every citation flagged `bound` really is an elaborator-checked name.
#guard claimedBound.all (fun c => boundSpecStrings.contains c.decl)

-- ⚠ ...and the flag is not vacuous: some citations are NOT bound, so the guard above is
-- discriminating rather than trivially true of an empty set.
#guard (allCitations.filter (fun c => !c.bound && c.decl ≠ "")).length > 0

-- ★ The coverage lists partition the ledger.
#guard actionDischarged.length + actionStatedOnly.length + actionAbsent.length = 33

-- ⚠ THE RESIDUE, AS A NUMBER: five gadgets have NO action spec of any kind.
#guard actionAbsent.length = 5
#guard scheduleOnly.length = 6

-- ⚠ Two of the bad specs are recorded here for the first time.
#guard (badSpecs.filter (fun b => b.foundHere)).length = 2
-- ⚠ 20 → 19 on 2026-08-12: `IQFTStageSpec.IQFTStageCertified` was not merely adjudicated bad, it was
--   DELETED (it was uninhabited at the shipped stage and the repo already redirected to
--   `IdealReadCertified`).  A ledger row for a declaration that no longer exists is itself a source
--   of confusion, so the row went with it.  The two REFUTED specs it aggregated remain listed above.
#guard badSpecs.length = 19
#guard repairedSpecs.length = 5

-- ★ No entry claims `discharged` for a spec listed in §6.
#guard badSpecs.all (fun b => match b.status with | .discharged => false | _ => true)

/-! ### §7c. ★★★★★★ THE CENSUS GUARDS — §6's exhaustiveness, MECHANICALLY

⚠ These replace a PROSE claim that was FALSE.  See §6a for the scope this does and does not cover.
Each guard below is written so that ADDING a parameter-only obligation to `paramOnlyCensus` without
adjudicating it, or adjudicating one on both sides, breaks the build. -/

-- ★ The census is a set, not a bag, and its size is pinned.
#guard paramOnlyCensus.length = 17
#guard paramOnlyCensusStrings.eraseDups.length = 17

-- ★★★ THE CLAIM: every parameter-only obligation is adjudicated into EXACTLY ONE of the two
-- verdicts.  `SpecContentTest.live_or_contentFree` proves the two verdicts are exhaustive and
-- `.contentFree_not_live` that they are exclusive; this guard is the bookkeeping that the ledger
-- actually files each obligation under one of them.
#guard paramOnlyCensusStrings.all (fun n =>
  (if badSpecDecls.contains n then 1 else 0) + (if liveSpecDecls.contains n then 1 else 0) = 1)

-- ★ ...and the two verdict lists are disjoint, stated separately so the arithmetic above cannot
-- pass by an entry appearing twice on ONE side and zero times on the other.
#guard liveSpecDecls.all (fun n => !badSpecDecls.contains n)
#guard badSpecDecls.all (fun n => !liveSpecDecls.contains n)

-- ★ The other direction: every CONTENT-FREE row of §6 is a census entry, so a content-free
-- obligation cannot be recorded in §6 while escaping the census.
#guard contentFreeSpecDecls.all (fun n => paramOnlyCensusStrings.contains n)

-- ★ ...and every LIVE row is one too.
#guard liveSpecDecls.all (fun n => paramOnlyCensusStrings.contains n)

-- ⚠ THE SPLIT, AS TWO NUMBERS.  Twelve of the seventeen parameter-only obligations of this column
-- ⚠ CORRECTED 2026-08-04: this census once held 19 and badSpecs 22.  `MeasuredLegClearsItsWire` and
-- `ControlDisciplineIrrelevantOfRuns` were REMOVED from both: neither is content-free.  Each has a
-- permissive SHAPE (a free higher-order parameter admits a trivialising choice) but a NON-TRIVIAL
-- discharge — `CertInstances.lean:4554` proves `¬ (∀ A post act, MeasuredLegClearsItsWire post act)`,
-- and `GriffithsNiu.controlDisciplineIrrelevantOfRuns_discharged` (:94-116) discharges the other at
-- two genuinely distinct runs (coherent vs semi-classical, via the Born bridge).
-- ⇒ THE RULE: a free parameter is a reason to LOOK; the DISCHARGE is the verdict.
-- constrain NOTHING; five exclude something.  The eight `.refuted` rows of §6 are deliberately
-- OUTSIDE the census (§6a scope) — this guard records that residue as a number too.
#guard contentFreeSpecDecls.length = 12
#guard liveSpecs.length = 5
-- ⚠ 8 → 7: the deleted aggregate was one of the `.refuted` rows.
#guard (badSpecs.filter (fun b => match b.status with | .refuted => true | _ => false)).length = 7

-- ⚠★★★ ATTRIBUTABLE CONTROL — the partition guard is DISCRIMINATING, not trivially true.
-- If both verdict lists were empty, or the census were empty, the `all` above would pass
-- vacuously.  Both sides must be non-empty and neither may swallow the census.
#guard 0 < liveSpecDecls.length && 0 < contentFreeSpecDecls.length &&
       contentFreeSpecDecls.length < paramOnlyCensusStrings.length &&
       liveSpecDecls.length < paramOnlyCensusStrings.length

-- ★ Every census name is an elaborator-checked spec name (it is a `Lean.Name` quotation, so this
-- is really a check that the census and `boundSpecNames` have not drifted apart).
#guard paramOnlyCensusStrings.all (fun n => boundSpecStrings.contains n)

-- ★ Every citation in the two verdict lists is one of the bound names too.
#guard badSpecs.all (fun b => !b.spec.bound || boundSpecStrings.contains b.spec.decl)
#guard liveSpecs.all (fun l => boundSpecStrings.contains l.spec.decl)

/-! ## §8. ⚠ WHAT THIS LEDGER DOES AND DOES NOT ESTABLISH

**Does.**  It names, for each of the 33 gadgets the ideal-QFT program reaches: the theorem pinning
its body to the shipped library; whether it is unitary, a channel by its own body, or a channel only
through its callees; which rail can see its action; the spec for each of action / frame /
anti-vacuity, with the theorem discharging or refuting it; and its known defects.  The class split
is cross-checked against `GadgetLedger` by `#guard`, and every `bound := true` citation is
elaborator-checked to exist.  §6a/§7c additionally adjudicate every PARAMETER-ONLY obligation of the
column into exactly one of content-free (14) and live (5), mechanically.

**Does not.**

1. It does not prove any cited theorem correct, only that it exists and is aimed where the entry
   says.  A `bound := false` citation is checked only textually.
2. It does not claim the 33 specs are jointly sufficient.  Composition is `Chain`'s and
   `ProgramStageLedger`'s job, and `Chain` §4's own ledger shows what is open there.
3. It does not claim the five `actionAbsent` gadgets are nearly done.  All five —
   `ge2021Unlookup`, `gLaRunwayAt`, `gLaRwAtLoaded`, `gMultiplyAddRwLoaded` and
   `gMultiplicationRwLoaded` — have SHAPE claims only, and shape does not imply action.
4. It does not claim `gModExpIdealLoaded` is specifiable today.  The density rail is diagonal-only,
   so the off-diagonal blocks that carry the period cannot be written down at all.
5. ⚠ It does not claim `paramOnlyCensus` names every parameter-only obligation that EXISTS. The
   census is maintained by hand; §7c proves it is fully adjudicated, duplicate-free and
   elaborator-bound, NOT that nothing was left off the list. That residue is the honest one, and it
   is smaller than the prose claim it replaced, which was simply false.
6. ⚠ `GadgetLedger.lean:176-185`'s status table ("3 of 33 have a spec; 1 of 33 has a discharged
   one") is SUPERSEDED by §7 and is now badly out of date in the optimistic direction for specs and
   the pessimistic direction for discharges.  This module does not edit it — `GadgetLedger.lean` is
   not this module's file — but the disagreement is recorded here so the stale table cannot be
   quoted as current.
-/

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetSpecLedger
