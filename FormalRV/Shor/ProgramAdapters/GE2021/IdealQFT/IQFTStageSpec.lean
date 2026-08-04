/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.IQFTStageSpec
  ══════════════════════════════════════════════════════════════════════════════
  ★★★★★★ **TIER 0 (circuit level) — THE SPEC FOR THE COHERENT INVERSE-QFT STAGE.**

  **ZERO THEOREMS. Written BEFORE any proof about this stage exists.**

  The ideal-QFT program decomposes into seven stages (`QFTSwap.ideal_program_decomposes`, `rfl`):

      cosetStage ⨾ hadamards ⨾ holdCtrlStage( idealModExp ⨾ gIdealIQFT ⨾ gExpAllMeasure ⨾ readout )

  The arithmetic tier (`CertInstances` §49–§54) reaches the FIRST stage's gadget chain, on the
  basis-state rail, per branch.  `gIdealIQFT` is the first stage with nothing at all, and it is the
  one the whole coherent arm is named after — so it is specified here, before it is attacked.

  ## What the stage is

  `gIdealIQFT wExp expWire numMults nA` (`GE2021IdealQFT.lean:163`) is
  `forRange "m" 0 numMults (gIdealIQFTRead wExp expWire m nA)`, and each group's read (`:145`) is

      forRange "i" 0 wExp
        ( forRange "t" ((m*wExp/nA)*nA) (m*wExp+i)
            (cphase (expWire+t) (expWire+(m*wExp+i)) ((m*wExp+i) - t))
          ⨾ H (expWire + (m*wExp+i)) )

  i.e. the textbook inverse-QFT ladder — controlled phases from every earlier exponent qubit, then a
  closing Hadamard — with the ladder's lower limit CLAMPED to the enclosing `nA` block so a group
  never reaches across the `e1`/`e2` register boundary.

  ⚠ The control is QUANTUM (`Circ.cphase = .ctrl _ (.Rz _ _)`), not classical feed-forward:
  `QFTSwap.idealRead_is_feedforward_free`.  That is the entire difference between this arm and the
  frozen one, and the reason Griffiths–Niu is not an obligation here.

  ## Why these specs and not others

  * `IQFTStageRealisesInverseQFT` names the TARGET OBJECT — the repo's own `SQIRPort.IQFT`, shifted
    onto the exponent register — and asserts the stage's CHANNEL is its channel.  Neither side is
    prover-chosen.  Compare the defects `PinnedSeam` §1 records, where the reference was a free
    parameter.
  * `IQFTStageBlockRespecting` names the CROSS-BLOCK condition separately, because it is a property
    of the schedule that must survive even if the unitary identification is done differently.
  * `IQFTReferenceIsNotIdentity` is the anti-vacuity field.  A spec that `Circ.skip` satisfies is not
    a spec — that is exactly what `PinnedSeam.free_pref_seam_holds_for_the_empty_program` proves
    about the obligation this column previously called its last gap.

  ## ⚠⚠ SPEC-FIRST EARNED ITS KEEP HERE

  `IQFTStageIsInverseQFT` was this module's original target, fixed before any proof.  Attempting it
  showed it is **FALSE** — it demands a SYNTACTIC `Com` equality, and a `forRange`'s lowering is a
  `useq` fold, never a bare `embedU`.  `PinnedSeam.iqftStage_syntactic_spec_is_refuted` proves that
  for EVERY loop-shaped stage.  It is kept below so the refutation has a subject.

  Had the target been written after a proof attempt, the natural move would have been to weaken it
  until something went through.  Written first, the failure is a refutation with a name.

  ⚠ The repair costs something, and the cost is stated rather than hidden: the syntactic form ruled
  out `Circ.skip` for free; the semantic one needs `IQFTReferenceIsNotIdentity`, which is OPEN.

  ⚠ **NOT claimed here**: that the stage realises the inverse QFT.  Two of the four fields are closed
  (`PinnedSeam` §14, §15); the identification and the reference-moves field are OPEN.
-/
import FormalRV.Shor.Program.GateLangLower
import FormalRV.QFT.IQFTDef
import FormalRV.QFT.TwoRegisterQFT.Circuit

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.IQFTStageSpec

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang

set_option autoImplicit false

/-! ## §1. THE TARGET OBJECT — the repo's inverse QFT, shifted onto the exponent register -/

/-- The inverse QFT over `n` qubits, relocated so that its qubit `q` is the machine wire
`expWire + q`.

`SQIRPort.IQFT` (`QFT/IQFTDef.lean:52`) is `real_QFTinv_layer`; `SQIRPort.map_qubits` is the same
relabelling primitive `liftedTwoRegQFT` uses. -/
noncomputable def shiftedIQFT (dim expWire n : Nat) : BaseUCom dim :=
  FormalRV.SQIRPort.map_qubits (fun q => expWire + q) (FormalRV.SQIRPort.IQFT n)

/-! ## §1b. ⚠⚠★★★★★★ SECOND SPEC REPAIR — `shiftedIQFT` IS THE WRONG REFERENCE OBJECT

`§1`'s `shiftedIQFT dim expWire nExp` is a SINGLE-register inverse QFT over all `nExp` wires.  The
shipped stage is neither of the two things that would make that right.  Measured by exact matrix
simulation (`.recycle_design/validate_idealqft_reference_unitary.py`, 32 checks, 8 negative
controls, 2 attribution checks, all passing):

    shipped stage  =  (BR_a ⊗ BR_b) ∘ twoRegQFT a b        at  a = nA,  b = nExp − nA

verified at the five block splits `(4,2) (2,2) (3,1) (2,4) (4,4)`.  TWO INDEPENDENTLY SUFFICIENT
reasons defeat `shiftedIQFT`:

  (i)  BLOCK STRUCTURE.  The ladder's lower bound `(m·wExp / nA)·nA` clamps it to the enclosing
       `nA` block, so the stage is `IQFT_a ⊗ IQFT_b`, never `IQFT_(a+b)`.  This module's own
       `IQFTStageBlockRespecting` already says so, and it is DISCHARGED at the shipped bindings
       (`PinnedSeam.iqftStage_blockRespecting_at_the_shipped_bindings`).  Numeric check C6b: even
       after restoring a joint bit-reversal, the stage still differs from `IQFT_(a+b)`.
  (ii) ABSENT SWAPS.  `SQIRPort.IQFT n = seq (bit_reversal_swaps n) (countdown n n)`
       (`QFT/IQFTDefinitions.lean:113-118`), but **`Circ` HAS NO SWAP CONSTRUCTOR**
       (`GateLang.lean:142-193`) and the shipped ladder emits none — it is `countdown`-only.
       Numeric check C6c: even on a SINGLE block the stage differs from `IQFT n` by exactly the
       bit reversal.

⇒ `IQFTStageRealisesInverseQFT` is **FALSE at the shipped stage**.  Proving it would be proving a
false statement, so it is repaired here rather than attempted.  Kept below as the subject of the
erratum, exactly as `IQFTStageIsInverseQFT` is kept as the subject of the syntactic refutation.

⚠ THE COST OF THIS REPAIR, STATED.  `shiftedIQFT` was a single named object; the correct reference
is a composite, and relating it to `P_phys`'s own `liftedTwoRegQFT` needs a TWO-SIDED correction
(`§1d`) — there is provably no one-sided "up to relabelling" form. -/

/-- The PER-BLOCK bit reversal: reverse `[0,a)` within itself and `[a,a+b)` within itself.

⚠ NOT `bit_reversal_swaps (a+b)`, which reverses the JOINT register and therefore crosses the
`a`/`b` boundary.  At `a=4, b=2` the joint map sends wire `0 ↦ 5` while this one sends `0 ↦ 3`;
they coincide only when one block is empty (numeric checks C3a/C3b/C3c). -/
noncomputable def perBlockBitReversal (a b : Nat) : BaseUCom (a + b) :=
  UCom.seq
    (FormalRV.SQIRPort.map_qubits (fun q => q)
      (FormalRV.SQIRPort.bit_reversal_swaps a) : BaseUCom (a + b))
    (FormalRV.SQIRPort.map_qubits (fun q => a + q)
      (FormalRV.SQIRPort.bit_reversal_swaps b) : BaseUCom (a + b))

/-- **★★★★★★ THE CORRECTED REFERENCE, at the core width `a + b`.**

`twoRegQFT a b` first, then the per-block bit reversal — `UCom.seq c₁ c₂` runs `c₁` first
(`uc_eval (seq c₁ c₂) = uc_eval c₂ * uc_eval c₁`, `UnitarySemantics.lean:407`), matching the
measured `L = BR_perblock · twoRegQFT`. -/
noncomputable def idealReadRefCore (a b : Nat) : BaseUCom (a + b) :=
  UCom.seq (FormalRV.QFT.TwoRegisterQFT.twoRegQFT a b) (perBlockBitReversal a b)

/-- **★★★★★★ THE CORRECTED REFERENCE, relocated onto the exponent register.**

At `expWire = 0` and `dim = (a+b)+t` this is `liftedTwoRegQFT a b t` pre-composed with the
per-block reversal — i.e. `P_phys`'s own object, corrected.  That is what makes the junction
reachable at all. -/
noncomputable def idealReadRef (dim expWire a b : Nat) : BaseUCom dim :=
  FormalRV.SQIRPort.map_qubits (fun q => expWire + q) (idealReadRefCore a b)

/-! ## §1c. THE FIT CONDITIONS — fields, not side remarks

⚠ `Circ.toBaseCom` emits gates with NO `< dim` check, and `uc_eval` is the ZERO MATRIX on an
ill-typed leaf.  So at an undersized `dim` BOTH sides of any `uc_eval` equation degenerate to `0`
and the statement says nothing.  The fit condition is therefore load-bearing and is carried as a
field of every spec below. -/

/-- The exponent register `[expWire, expWire + a + b)` fits inside the machine. -/
def ReadFitsTheRegister (dim expWire a b : Nat) : Prop := expWire + (a + b) ≤ dim

/-- Both exponent blocks are non-empty.  ⚠ At `a = 0` or `b = 0` the inverse QFT on that block is
the identity and the whole reference degenerates — the same `nExp = 0` trap `§2` records. -/
def BothBlocksNonEmpty (a b : Nat) : Prop := 0 < a ∧ 0 < b

/-! ## §1d. ⚠ THE RECONCILIATION WITH `P_phys`, NAMED RATHER THAN BURIED

`P_phys` applies `liftedTwoRegQFT a b t ∘ flatControlBitReverse a b t`, where
`flatControlBitReverse a b t = map_qubits id (bit_reversal_swaps (a+b))` — a JOINT reversal.  The
shipped stage carries a PER-BLOCK reversal on the other side.  Measured relation (check C5a):

    stage  =  BR_perblock ∘ ( liftedTwoRegQFT ∘ flatControlBitReverse ) ∘ BR_joint

and **no one-sided wire-permutation correction exists** (check C5b: `stage ∘ physFactor†` is not a
basis permutation).  Both factors are load-bearing (NC-D1, NC-D2) and they do not cancel (NC-D3).

⇒ A weld phrased "the stage equals `P_phys`'s QFT factor up to a relabelling" is UNAVAILABLE, not
merely unproven.  Since `Circ` cannot express a SWAP, the intended discharge is a CLASSICAL index
map on the record band — bit-reversal at a QFT's output is a readout relabelling — and it is stated
here as its own obligation so that it cannot be absorbed silently into the weld. -/
def ReadIndexIsBitReversed (a b : Nat) (idx : Nat → Nat) : Prop :=
  ∀ q, q < a + b → idx q = (if q < a then a - 1 - q else 2 * a + b - 1 - q)

/-- ⚠ **ANTI-VACUITY for `ReadIndexIsBitReversed`** — it is not satisfied by the identity map.

At `a = 4, b = 2` the per-block reversal sends wire `0 ↦ 3`, so `idx = id` fails the clause at
`q = 0`.  Without this, "the readout is relabelled" could be discharged by not relabelling at all. -/
def ReadIndexIsNotIdentity (a b : Nat) : Prop :=
  ¬ ReadIndexIsBitReversed a b id

/-- ⚠ **AND IT IS NOT THE JOINT REVERSAL EITHER** — the distinction the whole of `§1d` turns on.
`bit_reversal_swaps (a+b)` sends `q ↦ a+b-1-q`, which differs from the per-block map whenever both
blocks are non-empty. -/
def ReadIndexIsNotTheJointReversal (a b : Nat) : Prop :=
  ¬ ReadIndexIsBitReversed a b (fun q => a + b - 1 - q)

/-! ## §2. THE SPEC -/

/-- **SPEC — THE COHERENT READ STAGE LOWERS TO THE INVERSE QFT ON THE EXPONENT REGISTER.**

Both sides are determined: the left by the shipped program, the right by a named unitary. -/
def IQFTStageIsInverseQFT (stage : Circ) (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (expWire nExp : Nat) : Prop :=
  stage.toBaseCom aenv dim env 0 = some (Com.embedU (shiftedIQFT dim expWire nExp))

/-- ⚠⚠★★★★★★ **SPEC REPAIR — `IQFTStageIsInverseQFT` ABOVE IS THE WRONG SHAPE.**

It demands a SYNTACTIC `Com` equality.  But `Circ.toBaseCom`'s `.forRange` arm
(`GateLangLower.lean:126-132`) is a `List.foldl` seeded with `some Com.cskip` whose accumulator is
only ever `some (Com.useq _ _)` or `none` — **never** a bare `some (Com.embedU _)`.  `gIdealIQFT` IS
a `forRange` (`PinnedSeam.gIdealIQFT_body_is_the_shipped_one`, `rfl`).

⇒ The obligation is not hard, it is **FALSE**, and `PinnedSeam.iqftStage_syntactic_spec_is_refuted`
proves it.  Kept above rather than deleted, so the refutation has a subject.

**THE REPAIR — semantic, not syntactic.**  The stage's CHANNEL is the inverse QFT's channel.  The
lowering witness is carried existentially, following `RecordBandSeam.progBandDist`'s idiom, so no
conclusion can be about `Com.cskip` by default. -/
def IQFTStageRealisesInverseQFT (stage : Circ) (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (expWire nExp : Nat) : Prop :=
  ∃ c : BaseCom dim,
    stage.toBaseCom aenv dim env 0 = some c
    ∧ BaseCom.c_eval c = BaseCom.c_eval (Com.embedU (shiftedIQFT dim expWire nExp))

/-- **SPEC (anti-vacuity for the REPAIRED form) — THE REFERENCE IS NOT THE IDENTITY CHANNEL.**

⚠ The syntactic spec got its anti-vacuity FREE (`Com.cskip` is not a `Com.embedU`).  The semantic one
does not: `Circ.skip` lowers to `Com.cskip`, whose channel is `id`, so ruling it out now REQUIRES
knowing the inverse QFT moves at least one state.  Stated as its own field rather than assumed —
that is the whole point of the repair being visible instead of silent. -/
def IQFTReferenceIsNotIdentity (dim expWire nExp : Nat) : Prop :=
  BaseCom.c_eval (Com.embedU (shiftedIQFT dim expWire nExp))
    ≠ BaseCom.c_eval (Com.cskip : BaseCom dim)

/-- **SPEC (consolidated) — THE REFERENCE MOVES AT LEAST ONE STATE.**

The pointwise form of `IQFTReferenceIsNotIdentity`.  `PinnedSeam.reference_moves_iff_not_identity`
proves the two are the same obligation, so the whole remaining anti-vacuity question is

    exhibit ONE density matrix that the inverse QFT does not fix.

⚠ Note this is FALSE at `nExp = 0` — the inverse QFT on zero qubits is the identity channel — so any
discharge must carry `0 < nExp`.  Recorded here rather than discovered later. -/
def IQFTReferenceMovesAState (dim expWire nExp : Nat) : Prop :=
  ∃ rho : DensityMat dim,
    BaseCom.c_eval (Com.embedU (shiftedIQFT dim expWire nExp)) rho ≠ rho

/-- **SPEC — THE LADDER NEVER CROSSES THE `nA` REGISTER BOUNDARY.**

Group `m`'s ladder starts at `(m·wExp / nA)·nA`, so every phase it applies has both wires inside the
same `nA`-block.  Stated on the SCHEDULE (pure arithmetic), so it survives any change to how the
unitary identification is carried out. -/
def IQFTStageBlockRespecting (wExp numMults nA : Nat) : Prop :=
  ∀ m i t, m < numMults → i < wExp →
    (m * wExp / nA) * nA ≤ t → t < m * wExp + i →
      t / nA = (m * wExp + i) / nA

/-- **SPEC (anti-vacuity, for the REFUTED syntactic form).**

⚠ Retained only as the subject of `PinnedSeam.iqftStage_rulesOutIdentity`.  It is NOT a field of
`IQFTStageCertified` any more: the form it speaks about is refuted, so `IQFTReferenceIsNotIdentity`
is the anti-vacuity that carries weight. -/
def IQFTStageRulesOutIdentity (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (expWire nExp : Nat) : Prop :=
  ¬ IQFTStageIsInverseQFT Circ.skip aenv dim env expWire nExp

/-- ⚠ **SUPERSEDED AGGREGATE.**  Its `realisesInverseQFT` field is FALSE at the shipped stage
(`§1b`), so this structure is UNINHABITED there.  Retained as the erratum's subject; new work must
use `IdealReadCertified` below. -/
structure IQFTStageCertified (stage : Circ) (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (expWire nExp wExp numMults nA : Nat) : Prop where
  /-- the stage's CHANNEL is the inverse QFT's (the repaired, semantic form) -/
  realisesInverseQFT : IQFTStageRealisesInverseQFT stage aenv dim env expWire nExp
  /-- …and that reference is not the identity, so the field is not free -/
  referenceMoves : IQFTReferenceIsNotIdentity dim expWire nExp
  /-- and its ladder respects the `e1`/`e2` block boundary -/
  blockRespecting : IQFTStageBlockRespecting wExp numMults nA

/-! ## §4. ★★★★★★ THE REPAIRED SPEC, against the reference the stage ACTUALLY realises -/

/-- **SPEC — THE COHERENT READ STAGE REALISES `idealReadRef`.**

Same semantic shape as `IQFTStageRealisesInverseQFT`, with the one thing that was wrong replaced:
the reference is `(BR_a ⊗ BR_b) ∘ twoRegQFT a b`, relocated to `expWire`.  Both sides are still
determined — the left by the shipped program, the right by a named unitary. -/
def IdealReadRealisesRef (stage : Circ) (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (expWire a b : Nat) : Prop :=
  ∃ c : BaseCom dim,
    stage.toBaseCom aenv dim env 0 = some c
    ∧ BaseCom.c_eval c = BaseCom.c_eval (Com.embedU (idealReadRef dim expWire a b))

/-- **SPEC (anti-vacuity) — the corrected reference is not the identity channel.**

⚠ Carries the SAME cost the first repair did, and for the same reason: `Circ.skip` lowers to
`Com.cskip`, whose channel is `id`.  `BothBlocksNonEmpty` is what makes it discharge­able —
at `a = 0` or `b = 0` the claim is FALSE, not merely open. -/
def IdealReadRefIsNotIdentity (dim expWire a b : Nat) : Prop :=
  BaseCom.c_eval (Com.embedU (idealReadRef dim expWire a b))
    ≠ BaseCom.c_eval (Com.cskip : BaseCom dim)

/-- **★ THE REPAIRED AGGREGATE.**  One field per obligation; every parameter pinned; every
degeneracy the numerics exposed carried as a field rather than a remark. -/
structure IdealReadCertified (stage : Circ) (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (expWire a b wExp numMults nA : Nat) : Prop where
  /-- the stage's CHANNEL is the CORRECTED reference's -/
  realisesRef : IdealReadRealisesRef stage aenv dim env expWire a b
  /-- …and that reference is not the identity channel -/
  refIsNotIdentity : IdealReadRefIsNotIdentity dim expWire a b
  /-- the exponent register fits — without this both sides can be the zero matrix -/
  fits : ReadFitsTheRegister dim expWire a b
  /-- both blocks are non-empty — without this the reference degenerates to the identity -/
  nonEmpty : BothBlocksNonEmpty a b
  /-- and its ladder respects the `e1`/`e2` block boundary, which is WHY the reference is
      block-split rather than a single-register IQFT -/
  blockRespecting : IQFTStageBlockRespecting wExp numMults nA

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.IQFTStageSpec
