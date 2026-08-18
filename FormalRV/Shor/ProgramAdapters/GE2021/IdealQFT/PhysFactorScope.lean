/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope
  ══════════════════════════════════════════════════════════════════════════════
  ★★★★★★ **THE IDEAL-QFT PROGRAM'S LOWERED CHANNEL IS NOT THE CHANNEL OF ANY `Gate` — REFUTED
  TWICE, ON TWO INDEPENDENT AXES, EACH WITH ITS OWN ATTRIBUTION CONTROL.**

  ## ⚠ WHAT THIS MODULE DOES **NOT** CLAIM — read this before quoting anything below

  An earlier revision of this module called its headline `WholeProgramRealizesPhys` and presented
  its refutation as attributing the failure to the ORACLE/measurement axis.  Both framings were
  wrong, and both are repaired here:

  * **`P_phys` IS NOT A `Gate` CHANNEL EITHER**, so "the whole program's channel is some `Gate`'s
    channel" was never the seam anyone asserts.  `P_phys`
    (`Audit/GidneyEkera2021/Deviation/Resource/EHResourceRealCircuitPhys.lean:57-91`) is
    `prob_partial_meas` of a product of **FOUR** factors — `liftedTwoRegQFT`,
    `flatControlBitReverse`, a `colReindex`/`permState` wrapper around the oracle, and the init
    gate — and only **ONE** of them, the oracle, is `Gate`-valued.  §6 transcribes the four factors
    as a checked (`rfl`) anchor and states the correctly-scoped per-factor obligation.
  * **`LoweringIsAGateChannel` MEASURES `Gate`-EXPRESSIBILITY, NOT MEASUREMENT-FREEDOM.**
    `FormalRV.Framework.Gate` (`Core/Gate.lean:28-34`) is exactly `I | X | CX | CCX | seq`: it has
    no measurement AND no Hadamard.  So a single `Circ.H` node already falsifies the predicate
    (§3a), and any refutation that only exhibits a measurement is OVER-DETERMINED unless it also
    shows the QFT axis is absent.

  ⇒ Quote §5 as: *the ideal program's lowering is not the channel of any `Gate`*.  Do NOT quote it
  as *`progOutcomeDist ≠ P_phys`*, and do NOT quote it as a statement about measurement alone.

  ## THE TWO AXES, SEPARATED — this is the repair

  | axis | what `Gate` lacks | minimal witness | SHIPPED witness | control that excludes the other axis |
  |---|---|---|---|---|
  | QFT | no `H`, no rotation | `Circ.H q` (ONE node) | stage (5) `gIdealIQFT` | `idealQFTStage_lowering_is_measFree` — the stage's lowering is measurement-FREE, so measurement provably is not the cause |
  | measurement | no measurement | `X ; measure ; CX` | stage (6) `gExpAllMeasure` | `expReadStage_has_only_gate_primitives` — every gate primitive in the stage is one of `Gate`'s five, so the QFT axis provably is not the cause |

  Both rows refute the WHOLE shipped program independently
  (`wholeProgramLowering_is_not_a_gate_channel_via_qft_axis` and `…_via_measurement_axis`), by
  peeling the `.seq` chain with `loweringIsAGateChannel_seq_inv`.  The third route, through the
  modexp stage (§4a, the old headline), is retained but is now explicitly labelled
  **NOT ISOLATING**: `modexpStage_has_a_non_gate_primitive` shows stage (4) FAILS the
  QFT-axis-absence marker, so §4a certifies nothing about which axis is responsible.
  ⚠ `= false` is only the ABSENCE of a certificate — see that theorem's docstring for what it does
  and does not entail.  `= true`, by contrast, is a genuine certificate, and that is the direction
  §4b relies on.

  ## Why the module exists at all — the three prose "would be false"s it replaces

  ⚠ THE THREE SEAM HEADERS ARE QUOTED AS THEY ACTUALLY READ, not as a strawman:

  * `GE2021/Seam/FaithfulEndToEnd.lean:9-22` — "`P_phys` is built from `liftedTwoRegQFT` on a
    REVERSIBLE oracle … `realizes` as stated would be false"; the module's response is to SWAP the
    anchor to `P_meas_SC`, leaving `P_phys` an unproved "would be";
  * `GE2021/Seam/MeasuredEndToEnd.lean:9-34` — "Anchoring the program's `realizes` field to
    `P_phys` would be a weld between two different circuits", then swaps to `P_fused`.  Two axes
    are named there: ORACLE (reversible vs measured) and QFT (coherent vs semi-classical) — this
    module proves BOTH, separately;
  * `GE2021/Seam/RouteBCapstone.lean:28` — "`liftedTwoRegQFT`, `twoRegQFT`, `P_phys` … appear in NO
    statement on this path".  An absence is not a refutation.

  ## ★ WHAT IS STILL REACHABLE

  Only the `Gate` RAIL is closed.  §4c's `idealQFTStage_collapses` still names a single `BaseUCom`
  for the coherent-QFT stage (it is measurement-free), and that `BaseUCom` remains the live weld
  target against `IQFTStageSpec.idealReadRef dim expWire a b = (BR_a ⊗ BR_b) ∘ twoRegQFT a b` at
  `a = nA`, `b = nExp − nA` — measured in `.recycle_design/validate_idealqft_reference_unitary.py`
  (38 checks, 10 negative controls).  The relation to `P_phys`'s QFT factor is TWO-SIDED:
  `stage = BR_perblock ∘ (liftedTwoRegQFT ∘ flatControlBitReverse) ∘ BR_joint`.  Nothing here
  refutes that weld; what is refuted is only the claim that the LOWERING is a `Gate`'s channel.

  ## ⚠ WHAT IS **NOT** PROVED — the exact residue

  §5 refutes `WholeProgramLoweringIsAGateChannel`, the SYNTACTIC form ("the lowering IS a `Gate`'s
  channel").  It does NOT refute `WholeProgramLoweringIsSomeGateUnitaryChannel` (`c_equiv` to
  `Com.embedU (Gate.toUCom dim g)`), and `gateChannel_implies_someGateUnitaryChannel` proves the
  refuted form is STRICTLY STRONGER — so the channel form is open here.  Closing it needs the
  theorem `CircBaseComMeasFragment`'s own header says does not exist: *"no theorem here proves 'no
  `embedU` can equal a `meas` channel'"* (`:22-26`).  And the seam as literally written
  (`CircProgramSeam.ProgramSeam.realizes` — an equation between two REAL-VALUED distributions) is
  weaker still: two different channels can share an outcome distribution at one `rho`.

  ## THE ANTI-VACUITY LEDGER — every control, and what it would catch

  | mode | control | what breaks it |
  |---|---|---|
  | V1 (`cskip`) | every statement is `Option.map`-shaped, never `.getD Com.cskip` | a `none` lowering gives `none ≠ some _` |
  | V2 (empty range) | `powerProductRelease_at_k_one_is_measFree` | at `k = 1` the release loop IS empty and the SAME gadget becomes measurement-free |
  | V3 (free parameter) | `dim`/`off` are ∀-quantified, never chosen | — |
  | V4 (unsatisfiable) | `loweringIsAGateChannel_holds_for_a_reversible_program`, and the ABLATION `skeleton_is_a_gate_channel` — the one-node edit of BOTH axis witnesses | the refuted predicate is INHABITED, and inhabited precisely by the witnesses minus their offending node |
  | V5 (transcription) | `modexpStageCall_is_stage_four`, `idealQFTStageCall_is_stage_five`, `powerProductReleaseInst` resolving through `idealEnv.find`, and `P_phys_is_a_four_factor_product` | a wrong argument list, wrong fuel, or a drifted `P_phys` fails `rfl` |
  | V6 (declared, undischarged) | every clause is a theorem with a `#verify_clean` line | — |
  | V7 (shape, not count) | `idealQFTStage_lowering_has_thirteen_ops` (`comOps = 13`); `HasH` pins the NAMED gate `BaseUCom.H`, not a `≠ cskip` shape | a fold of `Com.cskip`s counts 0; a shape test would pass on `Com.useq cskip cskip` |
  | attribution (QFT axis) | `idealQFTStage_lowering_is_measFree` — the stage that refutes on the QFT axis is measurement-FREE | if `measFreeB` were false there, the refutation would be over-determined |
  | attribution (measurement axis) | `expReadStage_has_only_gate_primitives` — the stage that refutes on the measurement axis has NO `Circ.H`/`Circ.Rz` | if it contained one, the refutation would be over-determined |
  | attribution (honest negative) | `modexpStage_has_a_non_gate_primitive` | the ORIGINAL headline's stage carries NO axis certificate; recorded rather than hidden |

  ⚠ RETRACTED CONTROL.  The previous ledger row *"attribution (discriminating) —
  `idealQFTStage_lowering_is_measFree` — `measFreeB` is not false everywhere"* was
  SELF-UNDERMINING: it cited, as evidence that the refutation was about measurement, a stage that
  is itself a counterexample to that attribution.  That stage is now used for what it actually
  shows — the QFT axis (§4c).

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComMeasFragment
import FormalRV.Shor.ProgramAdapters.SignedLoweringCert
import FormalRV.Audit.GidneyEkera2021.Deviation.Resource.EHResourceRealCircuitPhys
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (arrs)
open FormalRV.Shor.Program.GE2021IdealQFT
  (ge2021IdealQFTFullShor ge2021IdealQFTFullShorInst idealEnv idealEnvG)
open FormalRV.Shor.ProgramAdapters.CircBaseComMeasFragment
  (measFree measFreeB flattenU measFree_collapses measFree_of_measFreeB)
open FormalRV.Shor.ProgramAdapters.CircBaseComBridge (lowerReady lowerReady_sound)
open FormalRV.Shor.ProgramAdapters.SignedTopLevel (comOps)

set_option autoImplicit false

/-! ## §1. ★★★★★ THE LANGUAGE `P_phys`'s ORACLE SLOT IS WRITTEN IN — AND ITS **TWO** HOLES

`P_phys` (`EHResourceRealCircuitPhys.lean:57-91`) puts its modular-exponentiation oracle in the slot
`FormalRV.BQAlgo.Gate.toUCom (ehTwoBaseWindowedInPlaceReducedFoldAtMul …)`.  Everything in this
section is about `FormalRV.Framework.Gate`, that slot's argument type.

⚠ `Gate` HAS TWO HOLES, NOT ONE.  §1a-§1b record that it cannot MEASURE.  §1c records that it
cannot apply a HADAMARD.  Both holes are independently fatal for the shipped program, and the whole
point of the repair in §3-§5 is to keep them apart. -/

/-! ### §1a. The five constructors, and the `BaseCom` a `Gate` denotes -/

/-- **`Gate` is EXACTLY five constructors, and none of them is a measurement — nor a Hadamard.**

Stated as an exhaustive case analysis rather than as a Boolean assertion, so it is ATTRIBUTABLE:
adding ANY constructor to `Core/Gate.lean` makes this proof fail (the `cases` leaves an
undischarged goal), which is precisely the event that would invalidate §1. -/
theorem gate_language_has_five_constructors (g : Gate) :
    g = Gate.I ∨ (∃ q, g = Gate.X q) ∨ (∃ c t, g = Gate.CX c t)
      ∨ (∃ a b t, g = Gate.CCX a b t) ∨ (∃ a b, g = Gate.seq a b) := by
  cases g with
  | I => exact Or.inl rfl
  | X q => exact Or.inr (Or.inl ⟨q, rfl⟩)
  | CX c t => exact Or.inr (Or.inr (Or.inl ⟨c, t, rfl⟩))
  | CCX a b t => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, t, rfl⟩)))
  | seq a b => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, rfl⟩)))

/-- The `BaseCom` a reversible `Gate` denotes, STRUCTURALLY — `Gate.seq` becomes `Com.useq`, so the
inductions below really do visit every constructor rather than hiding the whole gate inside one
opaque `Com.embedU`.

⚠ ANCHORED, not invented: `gateCom_flattens_to_phys_slot` proves this is the same object as the
slot occupant `FormalRV.BQAlgo.Gate.toUCom`, so §1 is about `P_phys`'s actual oracle language. -/
noncomputable def gateCom (dim : Nat) : Gate → BaseCom dim
  | Gate.I         => Com.cskip
  | Gate.X q       => Com.embedU (BaseUCom.X q)
  | Gate.CX c t    => Com.embedU (BaseUCom.CNOT c t)
  | Gate.CCX a b t => Com.embedU (BaseUCom.CCX a b t)
  | Gate.seq a b   => Com.useq (gateCom dim a) (gateCom dim b)

/-- ⚠ **THE ANCHOR (V5).**  `gateCom` is not a transcription that could drift: flattening it gives
back `FormalRV.BQAlgo.Gate.toUCom` — the function that literally occupies `P_phys`'s oracle slot at
`EHResourceRealCircuitPhys.lean:83-86`. -/
theorem gateCom_flattens_to_phys_slot (dim : Nat) (g : Gate) :
    flattenU (gateCom dim g) = FormalRV.BQAlgo.Gate.toUCom dim g := by
  induction g with
  | I => rfl
  | X q => rfl
  | CX c t => rfl
  | CCX a b t => rfl
  | seq a b iha ihb => simp only [gateCom, flattenU, iha, ihb, FormalRV.BQAlgo.Gate.toUCom_seq]

/-- **★★★★★ DELIVERABLE 1 — THE ORACLE SLOT IS REVERSIBLE.**

Every `Gate`'s channel is measurement-free, by structural induction over all five constructors.  So
no program written in `P_phys`'s oracle language can measure, at any width, at any wiring. -/
theorem phys_oracle_slot_is_reversible (dim : Nat) (g : Gate) :
    measFreeB (gateCom dim g) = true := by
  induction g with
  | I => rfl
  | X q => rfl
  | CX c t => rfl
  | CCX a b t => rfl
  | seq a b iha ihb => simp [gateCom, measFreeB, iha, ihb]

/-- …and the `Prop` form, so `measFree_collapses` applies directly. -/
theorem phys_oracle_slot_measFree (dim : Nat) (g : Gate) : measFree (gateCom dim g) :=
  measFree_of_measFreeB _ (phys_oracle_slot_is_reversible dim g)

/-- **★★★★ THE SEMANTIC CONSEQUENCE.**  A `Gate`-slotted oracle's channel is a SINGLE unitary
conjugation — `c_equiv` to `Com.embedU (Gate.toUCom dim g)`.  This is what `P_phys` assumes of its
oracle when it writes that factor as a `uc_eval` applied to a state. -/
theorem gateCom_is_a_single_unitary {dim : Nat} (hd : 0 < dim) (g : Gate) :
    BaseCom.c_equiv (gateCom dim g)
      (Com.embedU (FormalRV.BQAlgo.Gate.toUCom dim g)) := by
  have h := measFree_collapses hd (gateCom dim g) (phys_oracle_slot_measFree dim g)
  rwa [gateCom_flattens_to_phys_slot dim g] at h

/-- **THE `.seq` INVERSION FOR `gateCom`.**  If a `Gate`'s `BaseCom` is a `Com.useq`, the `Gate` was
a `Gate.seq` and BOTH halves are themselves `gateCom`s.  This is what makes the whole-program peels
in §5 possible without ever evaluating the program. -/
theorem gateCom_useq_inv {dim : Nat} {g : Gate} {x y : BaseCom dim}
    (h : gateCom dim g = Com.useq x y) :
    ∃ g1 g2 : Gate, x = gateCom dim g1 ∧ y = gateCom dim g2 := by
  cases g with
  | I => exact absurd h (by simp [gateCom])
  | X q => exact absurd h (by simp [gateCom])
  | CX c t => exact absurd h (by simp [gateCom])
  | CCX a b t => exact absurd h (by simp [gateCom])
  | seq a b =>
      refine ⟨a, b, ?_, ?_⟩
      · injection h with h1 _; exact h1.symm
      · injection h with _ h2; exact h2.symm

/-! ### §1b. ⚠ HOLE ONE — `Gate` CANNOT MEASURE, but `Circ` CAN -/

/-- ⚠★★★★★ **THE ATTRIBUTABLE CONTROL FOR HOLE ONE.**  The measurement-freedom statement, over the
language the PROGRAM is written in, is FALSE — and it fails for exactly the stated reason: `Circ`
HAS a `.measure` constructor, and `toBaseCom` sends it to `Com.meas` (`GateLangLower.lean:78`).

A control that could not fail would prove nothing; this one fails on a one-node program. -/
theorem circ_language_is_not_measurement_free (dim off : Nat) (aenv : ArrEnv) (env : VarEnv)
    (q c : GExpr) :
    (((Circ.measure q c).toBaseCom aenv dim env off).map measFreeB) = some false := rfl

/-- ★ …and the SPECIFIC `Com.meas` node the control produces, named: `Circ.measure q c` lowers to a
measurement on the wire `off + q`, not on the classical slot `c`. -/
theorem circ_measure_lowers_to_a_named_meas_node (dim off : Nat) (aenv : ArrEnv) (env : VarEnv)
    (q c : GExpr) :
    (Circ.measure q c).toBaseCom aenv dim env off
      = some (Com.meas (off + q.eval env aenv) Com.cskip Com.cskip) := rfl

/-! ### §1c. ⚠★★★★★★ HOLE TWO — `Gate` HAS NO HADAMARD

This is the hole the previous revision of this module did not record, and its absence is what made
the old headline over-determined.  `Circ` HAS a `.H` constructor and `toBaseCom` sends it to
`Com.embedU (BaseUCom.H …)` (`GateLangLower.lean:73`); `gateCom` can never produce that node.

⚠ THIS IS NOT A `rfl`.  `BaseUCom.H` and `BaseUCom.X` are BOTH `UCom.app1 (BaseUnitary.R _ _ _)`;
they differ only in a REAL parameter (`π/2` vs `π`).  Discriminating them is a real-number
argument, and `Real.pi_ne_zero` is where it bottoms out.  `Gate.CCX` is not a counterexample even
though its `BaseUCom` expansion CONTAINS Hadamards: those sit inside a single `Com.embedU`, whereas
a `Circ.H` node produces a bare `Com.embedU (BaseUCom.H w)` leaf. -/

/-- **THE REAL-NUMBER CORE.**  `U_H = R (π/2) 0 π` and `U_X = R π 0 π` are different primitives:
equality would force `π/2 = π`, i.e. `π = 0`. -/
theorem u_H_ne_u_X : (BaseUCom.U_H : BaseUnitary 1) ≠ BaseUCom.U_X := by
  intro h
  rw [BaseUCom.U_H, BaseUCom.U_X] at h
  injection h with h1 _ _
  have hpi : Real.pi = 0 := by linarith
  exact Real.pi_ne_zero hpi

/-- **★★★★★★ NO `Gate` LOWERS TO A BARE HADAMARD.**  At every `dim`, every wire, every `Gate`. -/
theorem gateCom_ne_embedU_H {dim : Nat} (w : Nat) (g : Gate) :
    gateCom dim g ≠ (Com.embedU (BaseUCom.H w) : BaseCom dim) := by
  cases g with
  | I => intro h; exact absurd h (by simp [gateCom])
  | X q =>
      intro h
      injection h with h1
      rw [BaseUCom.X, BaseUCom.H] at h1
      injection h1 with h2 _
      exact u_H_ne_u_X h2.symm
  | CX c t =>
      intro h
      injection h with h1
      rw [BaseUCom.CNOT, BaseUCom.H] at h1
      exact absurd h1 (by simp)
  | CCX a b t =>
      intro h
      injection h with h1
      rw [BaseUCom.H, BaseUCom.CCX] at h1
      exact absurd h1 (by simp)
  | seq a b => intro h; exact absurd h (by simp [gateCom])

/-- "This `BaseCom` contains a BARE Hadamard leaf."

⚠ V7 — this is a NAMED GATE, not a shape.  `HasH` is false on `Com.useq Com.cskip Com.cskip`, on
every `Com.meas`, and on `Com.embedU (BaseUCom.CCX a b c)` (whose Hadamards are interior to one
`embedU`).  It fires only on a leaf that a `Circ.H` node produced. -/
inductive HasH {dim : Nat} : BaseCom dim → Prop
  | here (w : Nat) : HasH (Com.embedU (BaseUCom.H w))
  | l {a b : BaseCom dim} : HasH a → HasH (Com.useq a b)
  | r {a b : BaseCom dim} : HasH b → HasH (Com.useq a b)

/-- **★★★★★★ DELIVERABLE 1c — A `BaseCom` WITH A BARE HADAMARD IS NOT ANY `Gate`'s.**

Induction on `HasH`, using `gateCom_useq_inv` to descend and `gateCom_ne_embedU_H` at the leaf.  No
evaluation of any program is involved, so this applies at shipped scale. -/
theorem gateCom_never_hasH {dim : Nat} :
    ∀ (c : BaseCom dim), HasH c → ∀ g : Gate, gateCom dim g ≠ c := by
  intro c hc
  induction hc with
  | here w => intro g; exact gateCom_ne_embedU_H w g
  | l _ ih =>
      intro g hg
      obtain ⟨g1, _, h1, _⟩ := gateCom_useq_inv hg
      exact ih g1 h1.symm
  | r _ ih =>
      intro g hg
      obtain ⟨_, g2, _, h2⟩ := gateCom_useq_inv hg
      exact ih g2 h2.symm

/-! ### §1d. ★ THE ACTUAL ORACLE OF `P_phys`, not merely an arbitrary `Gate`

Instantiating §1a at the literal term in `EHResourceRealCircuitPhys.lean:85-86` removes any doubt
that §1 is about a lookalike. -/

open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase (ehTwoBaseWindowedInPlaceReducedFoldAtMul)

/-- **★★★★ `P_phys`'s OWN ORACLE FACTOR IS MEASUREMENT-FREE.**  Not "some `Gate`" — the very term
`ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv`
that `P_phys` feeds to `Gate.toUCom`.  This is the ONE factor of the four that is `Gate`-valued
(§6). -/
theorem phys_oracle_of_P_phys_is_reversible (dim wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ)
    (nX nY g ginv y_inv y_inv_inv : Nat) :
    measFreeB (gateCom dim
        (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax bits N wY wX nX nY g ginv y_inv
          y_inv_inv)) = true :=
  phys_oracle_slot_is_reversible dim _

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.gate_language_has_five_constructors
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.gateCom_flattens_to_phys_slot
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.phys_oracle_slot_is_reversible
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.phys_oracle_slot_measFree
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.gateCom_is_a_single_unitary
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.gateCom_useq_inv
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.circ_language_is_not_measurement_free
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.circ_measure_lowers_to_a_named_meas_node
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.u_H_ne_u_X
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.gateCom_ne_embedU_H
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.gateCom_never_hasH
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.phys_oracle_of_P_phys_is_reversible

/-! ## §2. ★★★★★ THE PREDICATE, NAMED FOR WHAT IT ACTUALLY MEASURES

⚠ READ THE NAME LITERALLY.  `LoweringIsAGateChannel` says *the program's lowering IS syntactically
the `BaseCom` of some `Gate`* — i.e. `Gate`-EXPRESSIBILITY.  Because `Gate` = `{I,X,CX,CCX,seq}`
lacks BOTH measurement and the Hadamard, this predicate is falsified by either.  It is NOT a
measurement-freedom test, and §3 is the demonstration. -/

/-- "This program's lowered channel IS a reversible `Gate` circuit's" — the property `P_phys` needs
of whatever it puts in its ORACLE SLOT (and only there; see §6). -/
def LoweringIsAGateChannel (prog : Circ) (aenv : ArrEnv) (env : VarEnv) (dim off : Nat) : Prop :=
  ∃ g : Gate, prog.toBaseCom aenv dim env off = some (gateCom dim g)

/-- ⚠★★★★★ **THE SATISFIABILITY CONTROL (V4) — the predicate is not empty.**

If `LoweringIsAGateChannel` were unsatisfiable for trivial reasons, every refutation below would be
about the predicate rather than about the program.  It is not: a genuinely composite two-gate
reversible program satisfies it ON THE NOSE, for every width, offset, environment and wiring. -/
theorem loweringIsAGateChannel_holds_for_a_reversible_program
    (aenv : ArrEnv) (env : VarEnv) (dim off : Nat) (a b c : GExpr) :
    LoweringIsAGateChannel (Circ.seq (Circ.X a) (Circ.CX b c)) aenv env dim off :=
  ⟨Gate.seq (Gate.X (off + a.eval env aenv))
      (Gate.CX (off + b.eval env aenv) (off + c.eval env aenv)), rfl⟩

/-- Structural inverse of `CircBaseComBridge.toBaseCom_seq`: if a `.seq` lowers, both halves do, and
the result is their `Com.useq`. -/
theorem seq_lower_inv {dim : Nat} {aenv : ArrEnv} {env : VarEnv} {off : Nat} {a b : Circ}
    {c : BaseCom dim} (h : (Circ.seq a b).toBaseCom aenv dim env off = some c) :
    ∃ x y : BaseCom dim, a.toBaseCom aenv dim env off = some x
      ∧ b.toBaseCom aenv dim env off = some y ∧ c = Com.useq x y := by
  have hu : (Circ.seq a b).toBaseCom aenv dim env off
      = (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
         | some x, some y => some (Com.useq x y)
         | _, _ => none) := rfl
  rw [hu] at h
  cases ha : a.toBaseCom aenv dim env off with
  | none => rw [ha] at h; exact absurd h (by simp)
  | some x =>
    cases hb : b.toBaseCom aenv dim env off with
    | none => rw [ha, hb] at h; exact absurd h (by simp)
    | some y =>
      rw [ha, hb] at h
      exact ⟨x, y, rfl, rfl, (Option.some.inj h).symm⟩

/-- **★★★★★ THE PEEL.**  `LoweringIsAGateChannel` is INHERITED BY BOTH HALVES of a `.seq`.

This is what makes the shipped-scale refutations in §5 attributable: they never evaluate the whole
program, they peel down to ONE named stage and refute there.  Contrapositively, refuting ANY stage
refutes the whole program. -/
theorem loweringIsAGateChannel_seq_inv {aenv : ArrEnv} {env : VarEnv} {dim off : Nat} {a b : Circ}
    (h : LoweringIsAGateChannel (Circ.seq a b) aenv env dim off) :
    LoweringIsAGateChannel a aenv env dim off ∧ LoweringIsAGateChannel b aenv env dim off := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨x, y, hx, hy, e⟩ := seq_lower_inv hg
  obtain ⟨g1, g2, e1, e2⟩ := gateCom_useq_inv e
  exact ⟨⟨g1, by rw [hx, e1]⟩, ⟨g2, by rw [hy, e2]⟩⟩

/-! ### §2a. ⚠★★★★★★ THE SOURCE-SIDE MEASUREMENT MARKER — how a 27661-NODE STAGE IS REACHED
WITHOUT A WHOLE-STAGE KERNEL REDUCTION

`Option.map measFreeB (c.toBaseCom …) = some false` is not short-circuitable: the `Option.map`
forces `toBaseCom` to whnf `some _`, and `toBaseCom (.seq a b)` matches on BOTH halves, so proving
it by `rfl` visits every node of `c` and builds the whole `BaseCom`.  After the `numWinMul`
parameter split that is 27661 of the instantiated program's 30674 `Circ` nodes for stage (4) alone,
and the `rfl` dies with `(kernel) excessive memory consumption detected` inside this module.

⚠ MEASURED, not inferred (2026-08-13, three separate runs):

* at the DEFAULT 200000 heartbeats the ELABORATOR times out at `whnf`;
* at `maxHeartbeats 2000000`, IN THIS FILE, `-M 8000`: `(kernel) excessive memory consumption
  detected` — so the budget was never the binding constraint;
* the SAME `rfl`, at `maxHeartbeats 4000000`, ALONE IN A FRESH PROCESS (`lake env lean -M 8000` on
  a file containing only it): **EXIT 0, 91 s wall including imports**.

⇒ It is a CAPACITY wall, not a budget wall, and a bigger number is not the repair — the same
diagnosis `Semantics.lean:67-85` records for its whole-program reductions.

The repair is the same shape as `Semantics.lean` §2.0 — factor the one expensive reduction into
parts the kernel can afford, changing NO statement:

* `lowerReady` supplies "it lowers" WITHOUT evaluating `toBaseCom` at all, and this module does not
  even pay for that: `Semantics.idealStage5_sane` already proved it, per stage, for the SAME term;
* `hasMeasNode` supplies "and it measures" by a SHORT-CIRCUITING `Bool` traversal that stops at the
  first `.measure`/`.cif` node in program order;
* `measFreeB_eq_false_of_hasMeasNode` glues them, by structural induction at ABSTRACT circuits.

⚠ NOTHING IS WEAKENED.  `modexpStage_lowering_is_not_measFree` keeps its exact statement — one
equation that still asserts BOTH that the stage lowers (V1: no `Com.cskip` default anywhere) and
that its channel carries a `Com.meas`. -/

/-- "This circuit has a MEASUREMENT NODE that `toBaseCom` must turn into a `Com.meas`."

⚠ DELIBERATELY CONSERVATIVE, and that is what makes it usable.  It descends ONLY through `.seq` and
`.embed` — the two constructors `toBaseCom` sends to a transparent `Com.useq` / offset shift — and
is `false` on `.ctrl`, `.ite` and all three loop formers even when their bodies measure.  So it can
never fire on a node `toBaseCom` would swallow (a `.ctrl` body goes through `toGate?` into ONE
`Com.embedU`) nor on a ZERO-TRIP loop, which is this repo's standard vacuity trap
(`rots? = some []`).  Being conservative it is one-directional: `= true` is a certificate, `= false`
is not a refutation. -/
def hasMeasNode : Circ → Bool
  | .measure _ _ => true
  | .cif _ _     => true
  | .seq a b     => hasMeasNode a || hasMeasNode b
  | .embed _ b   => hasMeasNode b
  | _            => false

/-- **★★★★★★ THE TRANSFER, AT ABSTRACT CIRCUITS.**  A measurement node in the SOURCE forces the
lowered channel to be non-measurement-free — at every `dim`, `aenv`, `env` and `off`.

Structural induction over all eighteen `Circ` constructors; no program is evaluated, so this costs
the kernel nothing at shipped scale.  The `.seq` case is where the work is: `measFreeB` of a
`Com.useq` is the `&&` of its halves, and the induction hypothesis kills whichever half the marker
fired on. -/
theorem measFreeB_eq_false_of_hasMeasNode {dim : Nat} (aenv : ArrEnv) :
    ∀ (c : Circ) (env : VarEnv) (off : Nat) (b : BaseCom dim),
      hasMeasNode c = true → c.toBaseCom aenv dim env off = some b → measFreeB b = false := by
  intro c
  induction c with
  | skip => intro _ _ _ h _; exact absurd h (by simp [hasMeasNode])
  | X _ => intro _ _ _ h _; exact absurd h (by simp [hasMeasNode])
  | CX _ _ => intro _ _ _ h _; exact absurd h (by simp [hasMeasNode])
  | CCX _ _ _ => intro _ _ _ h _; exact absurd h (by simp [hasMeasNode])
  | H _ => intro _ _ _ h _; exact absurd h (by simp [hasMeasNode])
  | Rz _ _ => intro _ _ _ h _; exact absurd h (by simp [hasMeasNode])
  | measure q cc =>
      intro env off b _ hb
      have h0 : (Circ.measure q cc).toBaseCom aenv dim env off
          = some (Com.meas (off + q.eval env aenv) Com.cskip Com.cskip) := rfl
      rw [h0] at hb
      rw [← Option.some.inj hb]
      rfl
  | cif cc body _ =>
      intro env off b _ hb
      have h0 : (Circ.cif cc body).toBaseCom aenv dim env off
          = (match body.toBaseCom aenv dim env off with
             | some b' => some (Com.meas (off + cc.eval env aenv) b' Com.cskip)
             | none    => none) := rfl
      rw [h0] at hb
      cases hbody : body.toBaseCom aenv dim env off with
      | none => rw [hbody] at hb; exact absurd hb (by simp)
      | some b' =>
          rw [hbody] at hb
          rw [← Option.some.inj hb]
          rfl
  | prim _ _ => intro _ _ _ h _; exact absurd h (by simp [hasMeasNode])
  | call _ _ => intro _ _ _ h _; exact absurd h (by simp [hasMeasNode])
  | ctrl _ _ _ => intro _ _ _ h _; exact absurd h (by simp [hasMeasNode])
  | embed o body ih =>
      intro env off b h hb
      have h0 : (Circ.embed o body).toBaseCom aenv dim env off
          = body.toBaseCom aenv dim env (off + o.eval env aenv) := rfl
      rw [h0] at hb
      exact ih env (off + o.eval env aenv) b (by simpa [hasMeasNode] using h) hb
  | ite _ _ _ _ _ => intro _ _ _ h _; exact absurd h (by simp [hasMeasNode])
  | seq a b iha ihb =>
      intro env off c0 h hc
      obtain ⟨x, y, ha, hb, rfl⟩ := seq_lower_inv hc
      have hsplit : hasMeasNode a = true ∨ hasMeasNode b = true := by
        have hor : (hasMeasNode a || hasMeasNode b) = true := by simpa [hasMeasNode] using h
        exact Bool.or_eq_true_iff.mp hor
      show (measFreeB x && measFreeB y) = false
      rcases hsplit with h1 | h1
      · rw [iha env off x h1 ha]; rfl
      · rw [ihb env off y h1 hb]; exact Bool.and_false _
  | forRange _ _ _ _ _ => intro _ _ _ h _; exact absurd h (by simp [hasMeasNode])
  | forRangeH _ _ _ _ _ => intro _ _ _ h _; exact absurd h (by simp [hasMeasNode])
  | forRangeDown _ _ _ _ => intro _ _ _ h _; exact absurd h (by simp [hasMeasNode])
  | inv _ _ => intro _ _ _ h _; exact absurd h (by simp [hasMeasNode])

/-- ⚠★★★★★ **THE MARKER IS NOT CONSTANTLY TRUE — the attributable negative control.**

`hasMeasNode` is `false` on a genuinely composite, genuinely non-trivial circuit: the two-gate
reversible program of `loweringIsAGateChannel_holds_for_a_reversible_program`.  A marker that fired
everywhere would make `modexpStage_has_a_measure_node` content-free.  The SHIPPED-scale companion
is `idealQFTStage_has_no_measure_node` (§4c). -/
theorem hasMeasNode_is_false_on_a_reversible_program (a b c : GExpr) :
    hasMeasNode (Circ.seq (Circ.X a) (Circ.CX b c)) = false := rfl

/-- **THE SOURCE-SIDE AXIS MARKER.**  `true` iff every gate PRIMITIVE the program mentions is one
`Gate` has: `skip`/`X`/`CX`/`CCX` (and the structural formers, plus `measure`/`cif`).

It is `false` on `.H` and `.Rz` — the language's two non-`Gate` unitary primitives, and hence the
two carriers of the QFT axis — and conservatively `false` on `.prim`/`.call`/`.inv`, which
`toBaseCom` refuses outright.

⇒ `gatePrimitivesOnlyB p = true` together with a refutation of `LoweringIsAGateChannel p` ISOLATES
the measurement axis: no Hadamard and no rotation can be responsible.

⚠ IT IS AN AXIS MARKER, NOT A COMPLETENESS TEST.  `gatePrimitivesOnlyB p = true` does NOT imply
`LoweringIsAGateChannel p`: a `.ctrl` over a COMPOSITE body lowers to one `Com.embedU (UCom.seq …)`
where `gateCom` would have built a `Com.useq`.  Nothing here needs the converse — the refutations
that use this marker are proved through `measFreeB`, and the marker only rules the QFT axis out. -/
def gatePrimitivesOnlyB : Circ → Bool
  | .skip                 => true
  | .X _                  => true
  | .CX _ _               => true
  | .CCX _ _ _            => true
  | .H _                  => false
  | .Rz _ _               => false
  | .measure _ _          => true
  | .cif _ b              => gatePrimitivesOnlyB b
  | .prim _ _             => false
  | .call _ _ _             => false
  | .ctrl _ b             => gatePrimitivesOnlyB b
  | .embed _ b            => gatePrimitivesOnlyB b
  | .ite _ a b            => gatePrimitivesOnlyB a && gatePrimitivesOnlyB b
  | .seq a b              => gatePrimitivesOnlyB a && gatePrimitivesOnlyB b
  | .forRange _ _ _ b     => gatePrimitivesOnlyB b
  | .forRangeH _ _ _ b    => gatePrimitivesOnlyB b
  | .forRangeDown _ _ b   => gatePrimitivesOnlyB b
  | .inv _                => false

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.loweringIsAGateChannel_holds_for_a_reversible_program
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.seq_lower_inv
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.loweringIsAGateChannel_seq_inv
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.measFreeB_eq_false_of_hasMeasNode
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.hasMeasNode_is_false_on_a_reversible_program

/-! ## §3. ★★★★★★ THE TWO AXES, SEPARATED AT MINIMAL SCALE

Three programs, differing in ONE node:

    skeleton  =  X a ; ( skip        ; CX b d )      IS a `Gate` channel
    qftAxis   =  X a ; ( H q         ; CX b d )      is NOT — and its lowering is measFree
    measAxis  =  X a ; ( measure q c ; CX b d )      is NOT — and it has only `Gate` primitives

`skeleton` is the common ABLATION of both witnesses, so each refutation is attributable to exactly
the node that was removed.  This is the V4 control the previous revision lacked: its satisfiability
witness was disjoint from the failing programs and could not localise anything. -/

/-- The common ABLATION: both axis witnesses with their offending node replaced by `skip`. -/
def gateExpressibleSkeleton (a b d : GExpr) : Circ :=
  Circ.seq (Circ.X a) (Circ.seq Circ.skip (Circ.CX b d))

/-- The QFT-axis witness: the skeleton with a HADAMARD in the hole. -/
def qftAxisWitness (a q b d : GExpr) : Circ :=
  Circ.seq (Circ.X a) (Circ.seq (Circ.H q) (Circ.CX b d))

/-- The MEASUREMENT-axis witness: the skeleton with a MEASUREMENT in the hole. -/
def measAxisWitness (a q c b d : GExpr) : Circ :=
  Circ.seq (Circ.X a) (Circ.seq (Circ.measure q c) (Circ.CX b d))

/-- ⚠★★★★★ **THE ABLATION CONTROL, AND IT FIRES.**  Put `skip` in the hole and the program IS a
`Gate` channel — at every width, offset, environment and wiring.  So neither refutation below is
about the surrounding `X`/`CX`. -/
theorem skeleton_is_a_gate_channel (aenv : ArrEnv) (env : VarEnv) (dim off : Nat)
    (a b d : GExpr) :
    LoweringIsAGateChannel (gateExpressibleSkeleton a b d) aenv env dim off :=
  ⟨Gate.seq (Gate.X (off + a.eval env aenv))
      (Gate.seq Gate.I (Gate.CX (off + b.eval env aenv) (off + d.eval env aenv))), rfl⟩

/-! ### §3a. THE QFT AXIS — one `Circ.H` node is already outside the predicate -/

/-- **★★★★★★ DELIVERABLE 2 — A SINGLE HADAMARD FALSIFIES `LoweringIsAGateChannel`.**

One node.  No measurement anywhere.  This is the theorem that makes any refutation which exhibits
only a measurement OVER-DETERMINED, and it is why the old headline had to be renamed. -/
theorem hadamard_alone_is_not_a_gate_channel (aenv : ArrEnv) (env : VarEnv) (dim off : Nat)
    (q : GExpr) : ¬ LoweringIsAGateChannel (Circ.H q) aenv env dim off := by
  rintro ⟨g, hg⟩
  have h0 : (Circ.H q).toBaseCom aenv dim env off
      = some (Com.embedU (BaseUCom.H (off + q.eval env aenv)) : BaseCom dim) := rfl
  rw [h0] at hg
  exact gateCom_ne_embedU_H _ g (Option.some.inj hg).symm

/-- ⚠★★★★★ **THE ATTRIBUTION CONTROL FOR THE QFT AXIS.**  The witness's lowering is
MEASUREMENT-FREE, so measurement cannot be what falsifies the predicate on it. -/
theorem qftAxisWitness_lowering_is_measFree (aenv : ArrEnv) (env : VarEnv) (dim off : Nat)
    (a q b d : GExpr) :
    (((qftAxisWitness a q b d).toBaseCom aenv dim env off).map measFreeB) = some true := rfl

/-- The witness carries a non-`Gate` primitive; the ablation does not. -/
theorem qftAxisWitness_has_a_non_gate_primitive (a q b d : GExpr) :
    gatePrimitivesOnlyB (qftAxisWitness a q b d) = false := rfl

/-- Companion: the ABLATION has only `Gate` primitives. -/
theorem skeleton_has_only_gate_primitives (a b d : GExpr) :
    gatePrimitivesOnlyB (gateExpressibleSkeleton a b d) = true := rfl

/-- **★★★★★ THE QFT AXIS AT COMPOSITE SCALE.**  Same three-node program as the ablation, with the
Hadamard restored: not a `Gate` channel.  Proof is a peel to the `H` leaf, not an evaluation. -/
theorem qftAxisWitness_is_not_a_gate_channel (aenv : ArrEnv) (env : VarEnv) (dim off : Nat)
    (a q b d : GExpr) :
    ¬ LoweringIsAGateChannel (qftAxisWitness a q b d) aenv env dim off := by
  rintro ⟨g, hg⟩
  have h0 : (qftAxisWitness a q b d).toBaseCom aenv dim env off
      = some (Com.useq (Com.embedU (BaseUCom.X (off + a.eval env aenv)))
          (Com.useq (Com.embedU (BaseUCom.H (off + q.eval env aenv)))
            (Com.embedU (BaseUCom.CNOT (off + b.eval env aenv) (off + d.eval env aenv))))
          : BaseCom dim) := rfl
  rw [h0] at hg
  obtain ⟨_, g2, _, h2⟩ := gateCom_useq_inv (Option.some.inj hg).symm
  obtain ⟨g3, _, h3, _⟩ := gateCom_useq_inv h2.symm
  exact gateCom_ne_embedU_H _ g3 h3.symm

/-! ### §3b. THE MEASUREMENT AXIS — ISOLATED, on an H-FREE witness -/

/-- ⚠★★★★★ **THE ATTRIBUTION CONTROL FOR THE MEASUREMENT AXIS.**  The witness contains NO `Circ.H`
and NO `Circ.Rz` — every gate primitive in it is one of `Gate`'s five.  So the QFT axis provably
cannot be what falsifies the predicate on it. -/
theorem measAxisWitness_has_only_gate_primitives (a q c b d : GExpr) :
    gatePrimitivesOnlyB (measAxisWitness a q c b d) = true := rfl

/-- The witness's lowering carries a `Com.meas`. -/
theorem measAxisWitness_lowering_is_not_measFree (aenv : ArrEnv) (env : VarEnv) (dim off : Nat)
    (a q c b d : GExpr) :
    (((measAxisWitness a q c b d).toBaseCom aenv dim env off).map measFreeB) = some false := rfl

/-- **★★★★★★ DELIVERABLE 3 — THE MEASUREMENT AXIS ALONE FALSIFIES THE PREDICATE.**

H-free by `measAxisWitness_has_only_gate_primitives`, ablatable to a `Gate` channel by
`skeleton_is_a_gate_channel`.  So this refutation is attributable to the `measure` node and to
nothing else. -/
theorem measAxisWitness_is_not_a_gate_channel (aenv : ArrEnv) (env : VarEnv) (dim off : Nat)
    (a q c b d : GExpr) :
    ¬ LoweringIsAGateChannel (measAxisWitness a q c b d) aenv env dim off := by
  rintro ⟨g, hg⟩
  have h1 := measAxisWitness_lowering_is_not_measFree aenv env dim off a q c b d
  rw [hg, Option.map_some, phys_oracle_slot_is_reversible dim g] at h1
  simp at h1

/-- ★ The one-node form of §3b, kept because it is the smallest possible failure. -/
theorem loweringIsAGateChannel_fails_on_one_measurement
    (aenv : ArrEnv) (env : VarEnv) (dim off : Nat) (q c : GExpr) :
    ¬ LoweringIsAGateChannel (Circ.measure q c) aenv env dim off := by
  rintro ⟨g, hg⟩
  have h1 := circ_language_is_not_measurement_free dim off aenv env q c
  rw [hg, Option.map_some, phys_oracle_slot_is_reversible dim g] at h1
  simp at h1

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.skeleton_is_a_gate_channel
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.skeleton_has_only_gate_primitives
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.hadamard_alone_is_not_a_gate_channel
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.qftAxisWitness_lowering_is_measFree
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.qftAxisWitness_has_a_non_gate_primitive
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.qftAxisWitness_is_not_a_gate_channel
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.measAxisWitness_has_only_gate_primitives
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.measAxisWitness_lowering_is_not_measFree
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.measAxisWitness_is_not_a_gate_channel
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.loweringIsAGateChannel_fails_on_one_measurement

/-! ## §4. ★★★★★★ THE SHIPPED PROGRAM'S STAGES — EACH LABELLED WITH THE AXIS IT ATTRIBUTES TO

Every stage below is reached from `ge2021IdealQFTFullShorInst` by a CHECKED `rfl` anchor, so none of
this is about a lookalike. -/

/-! ### §4a. ⚠ Stage (4), the modular exponentiation — **NOT ISOLATING**, recorded honestly

This is the stage the previous revision used for its headline.  It does carry a `Com.meas`, and it
does occupy the slot `P_phys` fills with a `Gate`.  But it FAILS the QFT-axis-absence marker
(`modexpStage_has_a_non_gate_primitive`), so it certifies nothing about which axis is responsible.
§4b and §4c do. -/

/-- The program's stage-(4) call, transcribed from `GE2021IdealQFT.lean:229-232`.

⚠ **EIGHTEEN ARGUMENTS.**  `gModExpIdealLoaded`'s parameter list is
`["wExp","wMul","W","bits","gSep","pieceLen","pBase","wBase","addrZone","expWire","recBase",
"numMults","numWin","numWinMul","tSize","ctrl","cb","nA"]` (`GE2021IdealQFT.lean:185-186`), and
`numWinMul` — the 2026-08-13 window-parameter SPLIT that drives the RUNWAY chain — sits BETWEEN
`numWin` and `tSize`.  A revision of this module transcribed the call with SEVENTEEN arguments,
omitting exactly that one.  `GadgetDef.params.zip args` TRUNCATES rather than errors
(`GateLang.lean`), so the omission does not fail loudly at the call: it silently re-binds the
remaining five parameters one slot to the left (`numWinMul := tSize`, `tSize := ctrl`,
`ctrl := cb`, `cb := nA`, `nA` unbound).  What DID fail was the anchor `rfl` below, and the two
whole-stage reductions after it, by heartbeat timeout — see the module's git history.

⇒ The list is written out in full here so it is readable in place, and
`modexpStageCall_is_the_shared_ideal_modexp` pins it to `QFTSwap.idealModExp` by `rfl` so it can
never drift from the definition `Semantics.idealStage5` uses. -/
def modexpStageCall : Circ :=
  Circ.call "gModExpIdealLoaded"
    [ GExpr.var "wExp", GExpr.var "wMul", GExpr.var "W", GExpr.var "bits", GExpr.var "gSep"
    , GExpr.var "pieceLen", GExpr.var "pBase", GExpr.var "wBase", GExpr.var "addrZone"
    , GExpr.var "expWire", GExpr.var "recBase", GExpr.var "numMults", GExpr.var "numWin"
    , GExpr.var "numWinMul", GExpr.var "tSize", GExpr.var "ctrl", GExpr.var "cb"
    , GExpr.var "nA" ] MapExpr.idM

/-- ★★★★★ **THE ANTI-DRIFT ANCHOR (V5), AT ZERO KERNEL COST.**  This module's transcription is the
SAME TERM as `QFTSwap.idealModExp`, which `Semantics.idealStage5` is defined to be.  So the three
modules cannot disagree about stage (4)'s argument list: a re-split of the window parameters that
touches one of them breaks this `rfl`. -/
theorem modexpStageCall_is_the_shared_ideal_modexp :
    modexpStageCall = FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QFTSwap.idealModExp := rfl

/-- ★ **THE TRANSCRIPTION, CHECKED AGAINST THE FROZEN (UNINSTANTIATED) PROGRAM.** -/
theorem modexpStageCall_is_stage_four :
    ∃ p1 p2 p3 p4 tail : Circ,
      ge2021IdealQFTFullShor
        = Circ.seq p1 (Circ.seq p2 (Circ.seq p3 (Circ.seq p4 (Circ.seq modexpStageCall tail)))) :=
  ⟨_, _, _, _, _, rfl⟩

/-! ⚠★★★★★ **THE GATE-4 ARITY PROBES — AN `#eval`/`#guard` COLUMN, NOT A PROOF COLUMN.**

`#guard` runs Lean's UNTRUSTED compiled evaluator and creates no declaration; it is invisible to
`#verify_clean`.  It is here because it catches the ONE failure mode the `rfl`s above catch only
expensively: `GadgetDef.params.zip args` TRUNCATES, so a short argument list re-binds the tail of
the parameter list one slot to the left instead of failing.  MEASURED on the 17-argument list that
used to be here: the pairing became `("numWinMul","tSize"), ("tSize","ctrl"), ("ctrl","cb"),
("cb","nA")` with the 18th parameter `nA` dropped entirely — and `Circ.callsWellFormed` reports
`false` on it, which is exactly the check this module never ran on its own transcription.

⇒ These three lines make that impossible to land silently again. -/

#guard modexpStageCall.callsWellFormed idealEnv
#guard (match idealEnv.find "gModExpIdealLoaded", modexpStageCall with
        | some d, .call _ a _ => d.params.length == a.length
        | _, _ => false)

/-- The modexp stage AS THE SHIPPED PROGRAM INSTANTIATES IT.  `Circ.instantiate` decrements fuel at
every `.seq`, and stage (4) sits five `.seq` levels down from `60000`, hence `59995`. -/
noncomputable def modexpStageInst : Circ :=
  Circ.instantiate idealEnv arrs 59995 idealEnvG modexpStageCall

/-- ⚠★★★★★ **THE ANCHOR (V5).**  `modexpStageInst` is literally the fifth factor of the shipped
instantiation, fuel included. -/
theorem idealQFTInst_reaches_the_modexp_stage :
    ∃ p1 p2 p3 p4 tail : Circ,
      ge2021IdealQFTFullShorInst
        = Circ.seq p1 (Circ.seq p2 (Circ.seq p3 (Circ.seq p4 (Circ.seq modexpStageInst tail)))) :=
  ⟨_, _, _, _, _, rfl⟩

/-- ★ **THE STAGE LOWERS — AT NO KERNEL COST IN THIS MODULE.**

`Semantics.idealStage5_sane` is the per-stage `lowerReady && !hasCall && classicalOK` reduction for
`Circ.instantiate idealEnv arrs 59995 idealEnvG Semantics.idealStage5`, and `idealStage5` IS
`QFTSwap.idealModExp` IS `modexpStageCall`
(`modexpStageCall_is_the_shared_ideal_modexp`) — so the term is literally the same one and the
`lowerReady` projection transfers by `rfl` on the definitions, without re-reducing the stage. -/
theorem modexpStage_lowerReady : lowerReady modexpStageInst = true :=
  ((FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.sane_iff _).mp
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealStage5_sane).1

/-- ★★★★★ **AND IT MEASURES — by a SHORT-CIRCUITING traversal, not a whole-stage reduction.**

`hasMeasNode` stops at the first `.measure`/`.cif` node in program order, so the kernel visits a
prefix of the stage rather than all 27661 nodes.  ⚠ This is a certificate, not a shape test: the
marker never descends into `.ctrl`, `.ite` or any loop former, so it cannot fire on a node
`toBaseCom` would swallow into one `Com.embedU`, nor on a zero-trip loop. -/
theorem modexpStage_has_a_measure_node : hasMeasNode modexpStageInst = true := rfl

/-- **THE MODEXP STAGE'S LOWERING CARRIES A `Com.meas`.**

`.map measFreeB = some false` — one equation stating BOTH that the stage lowers (so this is not a
theorem about `Com.cskip`, V1) and that its channel is not measurement-free.

⚠ PROOF ROUTE CHANGED 2026-08-13, STATEMENT UNCHANGED.  This used to be one `rfl`.  After the
`numWinMul` parameter split that `rfl` is a 27661-node whole-stage reduction which dies with
`(kernel) excessive memory consumption detected` in this module (MEASURED; the same `rfl` still
succeeds ALONE IN A FRESH PROCESS in 91 s, so it is a capacity wall and a bigger heartbeat budget
is the wrong repair — see §2a).  It is now composed from `modexpStage_lowerReady` (free) and
`modexpStage_has_a_measure_node` (a short-circuiting prefix traversal) through
`measFreeB_eq_false_of_hasMeasNode`. -/
theorem modexpStage_lowering_is_not_measFree (dim off : Nat) :
    ((modexpStageInst.toBaseCom arrs dim idealEnvG off).map measFreeB) = some false := by
  obtain ⟨b, hb⟩ :=
    Option.isSome_iff_exists.mp
      (lowerReady_sound dim arrs _ modexpStage_lowerReady idealEnvG off)
  rw [hb, Option.map_some]
  exact congrArg some
    (measFreeB_eq_false_of_hasMeasNode arrs modexpStageInst idealEnvG off b
      modexpStage_has_a_measure_node hb)

/-- ⚠★★★★★★ **THE LOST ATTRIBUTION, AS A THEOREM.**  Stage (4) FAILS the QFT-axis-absence marker.

⚠ STATED EXACTLY.  `gatePrimitivesOnlyB = false` means SOME node is `.H`, `.Rz`, `.prim`, `.call`
or `.inv`; it does not by itself say WHICH.  (Design intent says `.H`: `unaryQROMSegCoh`,
`GidneyPrograms.lean:238-279`, applies `H;CX;H` to the live address wire — but that is a reading of
the source, not a theorem, and this module does not prove it.)  What IS proved is the negative fact
that matters: stage (4) carries no certificate of QFT-axis absence, so
`modexpStage_is_not_a_gate_channel` — the previous revision's headline — attributes to NOTHING.
§4b and §4c are the attributable statements. -/
theorem modexpStage_has_a_non_gate_primitive :
    gatePrimitivesOnlyB modexpStageInst = false := rfl

/-- The stage is not a `Gate` channel.  ⚠ NOT ATTRIBUTABLE to an axis — see
`modexpStage_has_a_non_gate_primitive`. -/
theorem modexpStage_is_not_a_gate_channel (dim off : Nat) :
    ¬ LoweringIsAGateChannel modexpStageInst arrs idealEnvG dim off := by
  rintro ⟨g, hg⟩
  have h1 := modexpStage_lowering_is_not_measFree dim off
  rw [hg, Option.map_some, phys_oracle_slot_is_reversible dim g] at h1
  simp at h1

/-- **THE SHIPPED INSTANTIATED PROGRAM'S LOWERING IS NOT MEASUREMENT-FREE, AND THE `Com.meas` IS
INSIDE THE MODEXP.**  The proof is a peel, not an evaluation: five uses of `seq_lower_inv`. -/
theorem idealPhysInst_lowering_is_not_measFree {dim : Nat} (off : Nat) (c : BaseCom dim)
    (h : ge2021IdealQFTFullShorInst.toBaseCom arrs dim idealEnvG off = some c) :
    measFreeB c = false := by
  obtain ⟨p1, p2, p3, p4, tail, hchain⟩ := idealQFTInst_reaches_the_modexp_stage
  rw [hchain] at h
  obtain ⟨x1, y1, _, h1, rfl⟩ := seq_lower_inv h
  obtain ⟨x2, y2, _, h2, rfl⟩ := seq_lower_inv h1
  obtain ⟨x3, y3, _, h3, rfl⟩ := seq_lower_inv h2
  obtain ⟨x4, y4, _, h4, rfl⟩ := seq_lower_inv h3
  obtain ⟨x5, y5, h5, _, rfl⟩ := seq_lower_inv h4
  have hx5 : measFreeB x5 = false := by
    have hm := modexpStage_lowering_is_not_measFree dim off
    rw [h5] at hm
    simpa using hm
  simp [measFreeB, hx5]

/-- …and the parameter-free form, using `Semantics.idealQFT_program_lowers` to discharge that the
program lowers at all.  `Option.map` again keeps `Com.cskip` out of the statement. -/
theorem idealPhysInst_lowering_map_is_not_measFree (dim off : Nat) :
    ((ge2021IdealQFTFullShorInst.toBaseCom arrs dim idealEnvG off).map measFreeB) = some false := by
  obtain ⟨c, hc⟩ :=
    Option.isSome_iff_exists.mp
      (FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Semantics.idealQFT_program_lowers
        dim arrs idealEnvG off)
  rw [hc, Option.map_some]
  exact congrArg some (idealPhysInst_lowering_is_not_measFree off c hc)

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.modexpStageCall_is_the_shared_ideal_modexp
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.modexpStageCall_is_stage_four
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.idealQFTInst_reaches_the_modexp_stage
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.modexpStage_lowerReady
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.modexpStage_has_a_measure_node
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.modexpStage_lowering_is_not_measFree
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.modexpStage_has_a_non_gate_primitive
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.modexpStage_is_not_a_gate_channel
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.idealPhysInst_lowering_is_not_measFree
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.idealPhysInst_lowering_map_is_not_measFree

/-! ### §4a′. ★ THE NAMED GADGET THAT PRODUCES THE `Com.meas` — with its V2 control

⚠ ANCHORING, exactly: nothing is transcribed.  `Circ.instantiate` resolves `"powerProductRelease"`
through `idealEnv.find`, so the circuit below IS the shipped body (`GidneyPrograms.lean:439-449`) by
construction — the strongest available form of V5 protection.

⚠ REACHABILITY, honestly: that this gadget is among the 33 the ideal program reaches is
`GadgetLedger.channelGadgets` — a `#guard`, i.e. evidence, not proof.  What IS proved here is that
the gadget exists in `idealEnv` (otherwise `instantiate` would leave a `.call` and the lowering
would be `none`, not `some false`) and that it measures. -/

/-- GE2021's measured √-unlookup release at `k = 2`, resolved through `idealEnv.find`. -/
noncomputable def powerProductReleaseInst : Circ :=
  Circ.instantiate idealEnv arrs 40 idealEnvG
    (Circ.call "powerProductRelease" [GExpr.lit 2, GExpr.lit 0, GExpr.lit 8] MapExpr.idM)

/-- **★★★★★ THE NAMED GADGET MEASURES.**  `some false` — so it resolves (no residual `.call`), it
lowers, and its channel carries a `Com.meas`. -/
theorem powerProductRelease_lowering_is_not_measFree (dim off : Nat) :
    ((powerProductReleaseInst.toBaseCom arrs dim idealEnvG off).map measFreeB) = some false := rfl

/-- ⚠★★★★★ **THE V2 CONTROL, AND IT FIRES.**  `powerProductRelease`'s release loop is
`forRange "S" 1 (2^i)`, which is EMPTY at `i = 0`.  At `k = 1` the outer `forRangeDown` only reaches
`i = 0`, so the whole measured half vanishes and the SAME gadget lowers to a MEASUREMENT-FREE
channel.

⇒ §4a′'s witness is attributable to a NON-EMPTY range, not to the gadget's name. -/
theorem powerProductRelease_at_k_one_is_measFree (dim off : Nat) :
    (((Circ.instantiate idealEnv arrs 40 idealEnvG
        (Circ.call "powerProductRelease" [GExpr.lit 1, GExpr.lit 0, GExpr.lit 8] MapExpr.idM)).toBaseCom
      arrs dim idealEnvG off).map measFreeB) = some true := rfl

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.powerProductRelease_lowering_is_not_measFree
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.powerProductRelease_at_k_one_is_measFree

/-! ### §4b. ★★★★★★ Stage (6), the exponent readout — **THE MEASUREMENT AXIS, ISOLATED, ON THE
SHIPPED PROGRAM**

⚠ THIS STAGE IS NOT A WITNESS AGAINST `P_phys` — `P_phys` ends in `prob_partial_meas`, so it has a
final readout too, and a `P_phys`-mismatch argument built here would be unattributable.  What it IS
a witness for is the `Gate`-RAIL question, and there it is the BEST witness in the program: it
contains no `Circ.H` and no `Circ.Rz` at all (`expReadStage_has_only_gate_primitives`), so its
failure is attributable to measurement and to nothing else. -/

/-- Stage (6): the exponent readout `gExpAllMeasure` (`GE2021IdealQFT.lean:233`), at its shipped
fuel. -/
noncomputable def expReadStageInst : Circ :=
  Circ.instantiate idealEnv arrs 59993 idealEnvG
    (Circ.call "gExpAllMeasure"
      [ GExpr.var "wExp", GExpr.var "expWire", GExpr.var "recBase", GExpr.var "numMults" ] MapExpr.idM)

/-- The anchor for stage (6) — seven `.seq` levels down. -/
theorem idealQFTInst_reaches_the_exponent_read :
    ∃ p1 p2 p3 p4 p5 p6 tail : Circ,
      ge2021IdealQFTFullShorInst
        = Circ.seq p1 (Circ.seq p2 (Circ.seq p3 (Circ.seq p4 (Circ.seq p5
            (Circ.seq p6 (Circ.seq expReadStageInst tail)))))) :=
  ⟨_, _, _, _, _, _, _, rfl⟩

/-- The exponent readout's lowering carries a `Com.meas`. -/
theorem expReadStage_lowering_is_not_measFree (dim off : Nat) :
    ((expReadStageInst.toBaseCom arrs dim idealEnvG off).map measFreeB) = some false := rfl

/-- ⚠★★★★★★ **THE ATTRIBUTION CONTROL, ON THE SHIPPED PROGRAM.**  Every gate primitive of stage (6)
is one of `Gate`'s five: no `Circ.H`, no `Circ.Rz`, no unresolved `.call`/`.prim`/`.inv`.  So the
QFT axis is provably absent here, and §4b's refutation is attributable to measurement alone.

This is what the previous revision's satisfiability control could not do — it lived on a two-gate
program disjoint from anything shipped. -/
theorem expReadStage_has_only_gate_primitives :
    gatePrimitivesOnlyB expReadStageInst = true := rfl

/-- **★★★★★★ DELIVERABLE 4 — A SHIPPED STAGE THAT FAILS ON THE MEASUREMENT AXIS ALONE.** -/
theorem expReadStage_is_not_a_gate_channel (dim off : Nat) :
    ¬ LoweringIsAGateChannel expReadStageInst arrs idealEnvG dim off := by
  rintro ⟨g, hg⟩
  have h1 := expReadStage_lowering_is_not_measFree dim off
  rw [hg, Option.map_some, phys_oracle_slot_is_reversible dim g] at h1
  simp at h1

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.idealQFTInst_reaches_the_exponent_read
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.expReadStage_lowering_is_not_measFree
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.expReadStage_has_only_gate_primitives
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.expReadStage_is_not_a_gate_channel

/-! ### §4c. ★★★★★★ Stage (5), the coherent inverse QFT — **THE QFT AXIS, ISOLATED, ON THE SHIPPED
PROGRAM**

This is the stage the previous revision cited as evidence that its refutation was about measurement.
It is the OPPOSITE: the stage is measurement-FREE and STILL not a `Gate` channel, because `Gate`
has no Hadamard.  Used here for what it actually shows.

⚠ NOTHING HERE REFUTES THE QFT WELD.  `idealQFTStage_collapses` still names a single `BaseUCom` for
this stage; the live target `IQFTStageSpec.idealReadRef` is a `BaseUCom`, not a `Gate`, and is
untouched by §4c. -/

/-- Stage (5): the coherent inverse QFT call (`GE2021IdealQFT.lean:231`). -/
def idealQFTStageCall : Circ :=
  Circ.call "gIdealIQFT"
    [ GExpr.var "wExp", GExpr.var "expWire", GExpr.var "numMults", GExpr.var "nA" ] MapExpr.idM

/-- ★ The same uninstantiated transcription check as for stage (4). -/
theorem idealQFTStageCall_is_stage_five :
    ∃ p1 p2 p3 p4 p5 tail : Circ,
      ge2021IdealQFTFullShor
        = Circ.seq p1 (Circ.seq p2 (Circ.seq p3 (Circ.seq p4 (Circ.seq p5
            (Circ.seq idealQFTStageCall tail))))) :=
  ⟨_, _, _, _, _, _, rfl⟩

-- ⚠ the same untrusted arity probe for stage (5); `gIdealIQFT` takes FOUR parameters.
#guard idealQFTStageCall.callsWellFormed idealEnv
#guard (match idealEnv.find "gIdealIQFT", idealQFTStageCall with
        | some d, .call _ a _ => d.params.length == a.length
        | _, _ => false)

/-- Stage (5) at its shipped fuel. -/
noncomputable def idealQFTStageInst : Circ :=
  Circ.instantiate idealEnv arrs 59994 idealEnvG idealQFTStageCall

/-- The anchor for stage (5) — six `.seq` levels down. -/
theorem idealQFTInst_reaches_the_qft_stage :
    ∃ p1 p2 p3 p4 p5 tail : Circ,
      ge2021IdealQFTFullShorInst
        = Circ.seq p1 (Circ.seq p2 (Circ.seq p3 (Circ.seq p4 (Circ.seq p5
            (Circ.seq idealQFTStageInst tail))))) :=
  ⟨_, _, _, _, _, _, rfl⟩

/-- ⚠★★★★★★ **THE ATTRIBUTION CONTROL FOR THE QFT AXIS, ON THE SHIPPED PROGRAM.**  Stage (5)'s
lowering IS measurement-free.  So its failure below cannot be attributed to measurement — and, read
the other way, `measFreeB` is not `false` everywhere on this program, which is what makes §4a/§4b's
`some false` results informative. -/
theorem idealQFTStage_lowering_is_measFree (dim off : Nat) :
    ((idealQFTStageInst.toBaseCom arrs dim idealEnvG off).map measFreeB) = some true := rfl

/-- ⚠★★★★★ **NON-DEGENERACY BY COUNT, NOT BY SHAPE (V7).**

`measFreeB` is `true` on `Com.cskip` and on every fold of `Com.cskip`s, so the theorem above would
also hold of an EMPTY stage — and `toBaseCom`'s three loop arms seed at `some Com.cskip`, so an
empty range is exactly the way that happens.  It does not happen here: `SignedLoweringCert.comOps`
counts `embedU`/`meas` LEAVES and returns **13**.

13 is the arithmetic of the shipped ladder at `idealEnvG` (`wExp = 2`, `numMults = 3`, `nA = 4`):
group `m` runs `i < 2`, and `t` runs from `(m·wExp / nA)·nA` to `m·wExp + i`, giving `0 + 1`,
`2 + 3` and `0 + 1` controlled phases for `m = 0, 1, 2`, plus one closing `H` per `i` — that is
`(1 + 5 + 1) + 6 = 13`.  So the count also witnesses that the CROSS-BLOCK boundary is exercised
(`m = 2` starts at `t = 4`, not at `t = 0`) rather than collapsing to a single block. -/
theorem idealQFTStage_lowering_has_thirteen_ops (dim off : Nat) :
    ((idealQFTStageInst.toBaseCom arrs dim idealEnvG off).map comOps) = some 13 := rfl

/-- The stage carries `Circ.H`/`Circ.Rz` nodes — the source-side marker of the QFT axis. -/
theorem idealQFTStage_has_a_non_gate_primitive :
    gatePrimitivesOnlyB idealQFTStageInst = false := rfl

/-- ⚠★★★★★ **THE SHIPPED-SCALE NEGATIVE CONTROL FOR §2a's MARKER, AND IT FIRES.**

`hasMeasNode` is `false` on stage (5) — a SHIPPED, 13-operation, non-degenerate stage of the same
program, resolved through the same `idealEnv` at the same `idealEnvG`.  So
`modexpStage_has_a_measure_node` is a real discrimination between two stages of one program and not
a marker that is true of everything `Circ.instantiate` produces.

⇒ Read together with `idealQFTStage_lowering_is_measFree`: the marker agrees with the semantic
predicate on the stage where the semantic predicate is affordable to compute. -/
theorem idealQFTStage_has_no_measure_node : hasMeasNode idealQFTStageInst = false := rfl

/-- **★★★★★★ THE BARE HADAMARD, LOCATED IN THE SHIPPED LOWERING.**

`HasH` fires on the closing `H` of the last read cell.  ⚠ V7: this pins the NAMED gate
`BaseUCom.H`, not a `≠ cskip` shape, and it is not `Com.embedU (BaseUCom.CCX …)` (whose Hadamards
are interior to one `embedU` and therefore invisible to `HasH`). -/
theorem idealQFTStage_lowering_hasH (dim off : Nat) :
    ∃ c : BaseCom dim, idealQFTStageInst.toBaseCom arrs dim idealEnvG off = some c ∧ HasH c := by
  refine ⟨_, rfl, ?_⟩
  exact HasH.r (HasH.r (HasH.r (HasH.here _)))

/-- **★★★★★★ DELIVERABLE 5 — A SHIPPED, MEASUREMENT-FREE STAGE THAT IS STILL NOT A `Gate` CHANNEL.**

This is the QFT axis in isolation at shipped scale: `idealQFTStage_lowering_is_measFree` excludes
the measurement axis by theorem, and `gateCom_never_hasH` does the rest. -/
theorem idealQFTStage_is_not_a_gate_channel (dim off : Nat) :
    ¬ LoweringIsAGateChannel idealQFTStageInst arrs idealEnvG dim off := by
  rintro ⟨g, hg⟩
  obtain ⟨c, hc, hH⟩ := idealQFTStage_lowering_hasH (dim := dim) off
  rw [hc] at hg
  exact gateCom_never_hasH c hH g (Option.some.inj hg).symm

/-- ★★★★ …and the stage's channel STILL COLLAPSES to a single named `BaseUCom`
(`measFree_collapses`), which is exactly the form a weld against `P_phys`'s outermost factor needs.
`Gate`-inexpressibility and `BaseUCom`-collapse are different questions, and only the first is
refuted. -/
theorem idealQFTStage_collapses {dim : Nat} (hd : 0 < dim) (off : Nat) (c : BaseCom dim)
    (h : idealQFTStageInst.toBaseCom arrs dim idealEnvG off = some c) :
    BaseCom.c_equiv c (Com.embedU (flattenU c)) := by
  refine measFree_collapses hd c (measFree_of_measFreeB c ?_)
  have hm := idealQFTStage_lowering_is_measFree dim off
  rw [h] at hm
  simpa using hm

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.idealQFTStageCall_is_stage_five
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.idealQFTInst_reaches_the_qft_stage
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.idealQFTStage_lowering_is_measFree
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.idealQFTStage_lowering_has_thirteen_ops
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.idealQFTStage_has_a_non_gate_primitive
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.idealQFTStage_has_no_measure_node
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.idealQFTStage_lowering_hasH
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.idealQFTStage_is_not_a_gate_channel
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.idealQFTStage_collapses

/-! ## §5. ★★★★★★ THE HEADLINE — RENAMED TO WHAT IT PROVES, AND PROVED TWICE

⚠ THE OLD NAME `WholeProgramRealizesPhys` IS RETIRED.  It suggested a statement about `P_phys`; the
`Prop` never mentioned `P_phys` and could not have, since `P_phys` is a REAL-VALUED distribution
built from FOUR factors (§6).  What the `Prop` says is: the shipped program's lowering is
syntactically the `BaseCom` of some `Gate`.  It is named for that now. -/

/-- **THE STATEMENT, HONESTLY NAMED.**  "The shipped ideal-QFT program's lowering IS the `BaseCom`
of some `Gate`."  ⚠ This is `Gate`-EXPRESSIBILITY.  It is NOT `realizes P_phys`, and refuting it is
NOT refuting `realizes P_phys` — see the module header. -/
def WholeProgramLoweringIsAGateChannel (dim off : Nat) : Prop :=
  LoweringIsAGateChannel ge2021IdealQFTFullShorInst arrs idealEnvG dim off

/-- The shipped program FAILS the QFT-axis-absence marker (some node is `.H`, `.Rz`, `.prim`,
`.call` or `.inv`; the marker does not say which).  Together with
`hadamard_alone_is_not_a_gate_channel` this is why an argument that exhibits only a measurement
CANNOT attribute the whole-program failure to the measurement axis. -/
theorem wholeProgram_has_a_non_gate_primitive :
    gatePrimitivesOnlyB ge2021IdealQFTFullShorInst = false := rfl

/-- **★★★★★★ DELIVERABLE 6a — REFUTED VIA THE QFT AXIS.**

Peel six `.seq` levels with `loweringIsAGateChannel_seq_inv` to stage (5), which is
MEASUREMENT-FREE (`idealQFTStage_lowering_is_measFree`) and still not a `Gate` channel.  No
measurement is used anywhere in this proof. -/
theorem wholeProgramLowering_is_not_a_gate_channel_via_qft_axis (dim off : Nat) :
    ¬ WholeProgramLoweringIsAGateChannel dim off := by
  intro h0
  have h : LoweringIsAGateChannel ge2021IdealQFTFullShorInst arrs idealEnvG dim off := h0
  obtain ⟨p1, p2, p3, p4, p5, tail, hchain⟩ := idealQFTInst_reaches_the_qft_stage
  rw [hchain] at h
  exact idealQFTStage_is_not_a_gate_channel dim off
    (loweringIsAGateChannel_seq_inv
      (loweringIsAGateChannel_seq_inv
        (loweringIsAGateChannel_seq_inv
          (loweringIsAGateChannel_seq_inv
            (loweringIsAGateChannel_seq_inv
              (loweringIsAGateChannel_seq_inv h).2).2).2).2).2).1

/-- **★★★★★★ DELIVERABLE 6b — REFUTED VIA THE MEASUREMENT AXIS, INDEPENDENTLY.**

Peel seven `.seq` levels to stage (6), whose gate primitives are ALL `Gate`'s
(`expReadStage_has_only_gate_primitives`).  No Hadamard is used anywhere in this proof.

⇒ The two refutations are genuinely independent, and this is checkable rather than rhetorical: 6a's
witness stage is proved MEASUREMENT-FREE and its proof uses no `measFreeB` fact about the failing
stage; 6b's witness stage is proved free of `Circ.H`/`Circ.Rz` and its proof uses no `HasH` fact.
⚠ Neither theorem is a statement about a MODIFIED program — no measurement is actually deleted
anywhere; what is shown is that each axis suffices on its own witness. -/
theorem wholeProgramLowering_is_not_a_gate_channel_via_measurement_axis (dim off : Nat) :
    ¬ WholeProgramLoweringIsAGateChannel dim off := by
  intro h0
  have h : LoweringIsAGateChannel ge2021IdealQFTFullShorInst arrs idealEnvG dim off := h0
  obtain ⟨p1, p2, p3, p4, p5, p6, tail, hchain⟩ := idealQFTInst_reaches_the_exponent_read
  rw [hchain] at h
  exact expReadStage_is_not_a_gate_channel dim off
    (loweringIsAGateChannel_seq_inv
      (loweringIsAGateChannel_seq_inv
        (loweringIsAGateChannel_seq_inv
          (loweringIsAGateChannel_seq_inv
            (loweringIsAGateChannel_seq_inv
              (loweringIsAGateChannel_seq_inv
                (loweringIsAGateChannel_seq_inv h).2).2).2).2).2).2).1

/-- **★★★★★★ THE HEADLINE.**  `WholeProgramLoweringIsAGateChannel` is FALSE, at every width and
every offset.  Stated once, so downstream modules have a single name to cite; the ATTRIBUTION lives
in the two theorems above, not here. -/
theorem wholeProgramLowering_is_not_a_gate_channel (dim off : Nat) :
    ¬ WholeProgramLoweringIsAGateChannel dim off :=
  wholeProgramLowering_is_not_a_gate_channel_via_qft_axis dim off

/-- ★ **THE OLD ROUTE, KEPT AND LABELLED.**  Refutation through stage (4), the modexp — the route
the previous revision used as its headline.  It is TRUE, and it is the route that lands in the slot
`P_phys` fills with a `Gate`; but it is NOT ATTRIBUTABLE to an axis
(`modexpStage_has_a_non_gate_primitive`). -/
theorem wholeProgramLowering_is_not_a_gate_channel_via_the_modexp_stage (dim off : Nat) :
    ¬ WholeProgramLoweringIsAGateChannel dim off := by
  intro h0
  have h : LoweringIsAGateChannel ge2021IdealQFTFullShorInst arrs idealEnvG dim off := h0
  obtain ⟨p1, p2, p3, p4, tail, hchain⟩ := idealQFTInst_reaches_the_modexp_stage
  rw [hchain] at h
  exact modexpStage_is_not_a_gate_channel dim off
    (loweringIsAGateChannel_seq_inv
      (loweringIsAGateChannel_seq_inv
        (loweringIsAGateChannel_seq_inv
          (loweringIsAGateChannel_seq_inv
            (loweringIsAGateChannel_seq_inv h).2).2).2).2).1

/-- The weaker, CHANNEL-level form: the program's lowering is merely `c_equiv` to some `Gate`'s
unitary.  This is the strongest form §1+§4 do NOT decide. -/
def WholeProgramLoweringIsSomeGateUnitaryChannel (dim off : Nat) : Prop :=
  ∃ (g : Gate) (c : BaseCom dim),
    ge2021IdealQFTFullShorInst.toBaseCom arrs dim idealEnvG off = some c
      ∧ BaseCom.c_equiv c (Com.embedU (FormalRV.BQAlgo.Gate.toUCom dim g))

/-- ⚠★★★★★ **THE SCOPE OF THE REFUTATION, AS A THEOREM.**  The refuted `Prop` is STRICTLY STRONGER
than the channel-level one, so §5 does NOT close the channel form.

⇒ Nobody may cite §5 as "the ideal program's channel is not unitary".  What is closed is the
SYNTACTIC route: the lowering is not a `Gate` circuit's, so the only total namer available —
`flattenU` — cannot be trusted on it, and `flattenU` is precisely the map that
`CircBaseComMeasFragment.flattenU_forgets_every_measurement` shows destroys every measurement. -/
theorem gateChannel_implies_someGateUnitaryChannel {dim : Nat} (hd : 0 < dim) (off : Nat) :
    WholeProgramLoweringIsAGateChannel dim off →
      WholeProgramLoweringIsSomeGateUnitaryChannel dim off := by
  rintro ⟨g, hg⟩
  exact ⟨g, gateCom dim g, hg, gateCom_is_a_single_unitary hd g⟩

/-- ★★★ **THE REMAINING GAP, STATED AS AN IMPLICATION RATHER THAN AS PROSE.**

Whoever wants to refute the channel-level form must supply exactly one thing: a proof that the
shipped program's channel is not a unitary conjugation.  Given that, the channel form dies too. -/
theorem upToChannel_is_false_of_no_unitary_conjugation {dim : Nat} (off : Nat)
    (hno : ∀ (c : BaseCom dim) (u : BaseUCom dim),
      ge2021IdealQFTFullShorInst.toBaseCom arrs dim idealEnvG off = some c →
        ¬ BaseCom.c_equiv c (Com.embedU u)) :
    ¬ WholeProgramLoweringIsSomeGateUnitaryChannel dim off := by
  rintro ⟨g, c, hc, heq⟩
  exact hno c (FormalRV.BQAlgo.Gate.toUCom dim g) hc heq

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.wholeProgram_has_a_non_gate_primitive
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.wholeProgramLowering_is_not_a_gate_channel_via_qft_axis
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.wholeProgramLowering_is_not_a_gate_channel_via_measurement_axis
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.wholeProgramLowering_is_not_a_gate_channel
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.wholeProgramLowering_is_not_a_gate_channel_via_the_modexp_stage
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.gateChannel_implies_someGateUnitaryChannel
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.upToChannel_is_false_of_no_unitary_conjugation

/-! ## §6. ⚠★★★★★★ SCOPE — `P_phys` HAS **FOUR** FACTORS, AND ONLY ONE IS `Gate`-VALUED

This section exists to make one thing impossible to misread: **no whole-program `Gate` statement
could ever have been the `P_phys` seam.**

`P_phys` (`EHResourceRealCircuitPhys.lean:57-91`) is `prob_partial_meas` of

    (1)  uc_eval (map_qubits id (liftedTwoRegQFT …))            — a `BaseUCom`, NOT a `Gate`
    (2)  uc_eval (map_qubits id (flatControlBitReverse …))      — a `BaseUCom`, NOT a `Gate`
    (3)  colReindex … (permState (liftPermLowFix …) (…))        — a re-indexing / permutation wrapper
    (3′) uc_eval (map_qubits id (Gate.toUCom … (ehTwoBase…)))   — ★ THE ONE `Gate`-VALUED FACTOR
    (4)  uc_eval (ehTwoBaseAtMulInitGateWithScratch …) * basis0 — the init gate on |0…0⟩

applied in that nesting.  Factors (1), (2) and (4) are `BaseUCom`s reached by `uc_eval` directly —
`ehTwoBaseAtMulInitGateWithScratch`'s return type is literally `FormalRV.Framework.BaseUCom`
(`EHMulFromZeroCapstone.lean:341-347`), despite the word "Gate" in its name — and only (3′) goes
through `FormalRV.BQAlgo.Gate.toUCom`.  So:

* `P_phys` is itself **not** the channel of a single `Gate` — it is not a channel at all, it is a
  real number;
* the per-factor obligation that DOES correspond to `P_phys`'s `Gate` slot is about the program's
  MODEXP STAGE, not about the whole program.  That obligation is
  `oracleStageLoweringIsAGateChannel`, and §4a refutes it (over-determinedly);
* refuting the WHOLE-program statement is strictly WEAKER than refuting the stage statement —
  `wholeProgram_gate_channel_implies_oracle_stage_gate_channel` proves the implication, so the old
  headline was the weaker of the two dressed as the stronger. -/

open FormalRV.SQIRPort (prob_partial_meas map_qubits)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore (basis0)
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState)
open FormalRV.QFT.TwoRegisterQFT (liftedTwoRegQFT)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared (colReindex)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter (flatControlBitReverse)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset
  (eBaseDefaultVMul expTopIdxVMul cosetBandSwapVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep (totalTC)
open FormalRV.Audit.GidneyEkera2021.EHMulSuccess (adapterDim_eqVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone
  (ehTwoBaseAtMulInitGateWithScratch liftPermLowFix)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting)
open FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitCapstone (pairIdx)
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (goodOutcomes)
open FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitPhys (P_phys)

/-- ⚠★★★★★★ **THE FOUR FACTORS, TRANSCRIBED AND CHECKED (V5).**

`rfl` against the shipped `P_phys`, so this is not a paraphrase: if anyone reorders the product,
inserts a factor, or moves the `Gate` slot, this theorem stops elaborating.

⚠ HONEST ABOUT ITS OWN STRENGTH: this is a transcription, not a mathematical claim.  Its only job
is to put the four factors in front of the reader IN THIS MODULE, so that the scope note above is
checkable rather than trusted.  Exactly ONE `FormalRV.BQAlgo.Gate.toUCom` occurs on the right-hand
side. -/
theorem P_phys_is_a_four_factor_product (S : EHWeldSetting) (wEmax wMmax cm rest restDim : Nat)
    (wY wX : ℕ → ℕ) (nX nY ginv y_inv_inv : Nat) (hb1 : 1 ≤ cm + rest) (hN : 0 < S.N)
    (h1N : 1 < S.N) (hbudget2 : 2 ^ cm * S.N ≤ 2 ^ (cm + rest))
    (hstc : totalTC (cm + rest) restDim
      = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ)
    (x : Fin (2 ^ (S.ℓ + S.m))) :
    P_phys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv hb1 hN h1N hbudget2 hstc hA hB x
      = if hx : (x : ℕ) ∈ goodOutcomes S.ℓ S.m S.d then
          prob_partial_meas
            (FormalRV.SQIRPort.basis_vector (2 ^ (prefixW wX nX + prefixW wY nY))
              (pairIdx S wX wY nX nY hA hB (x : ℕ) hx).val)
            (uc_eval (map_qubits (fun q => q)
                  (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY)
                    (eBaseDefaultVMul wEmax wMmax (cm + rest)))
                : BaseUCom (((prefixW wX nX + prefixW wY nY)
                    + eBaseDefaultVMul wEmax wMmax (cm + rest)) + 2 * (cm + rest)))
              * (uc_eval (map_qubits (fun q => q)
                    (flatControlBitReverse (prefixW wX nX) (prefixW wY nY)
                      (eBaseDefaultVMul wEmax wMmax (cm + rest)))
                  : BaseUCom (((prefixW wX nX + prefixW wY nY)
                      + eBaseDefaultVMul wEmax wMmax (cm + rest)) + 2 * (cm + rest)))
                  * colReindex
                      (congrArg (· + 2 * (cm + rest))
                        (adapterDim_eqVMul wEmax wMmax (cm + rest) wY wX nX nY).symm)
                      (permState
                        (liftPermLowFix
                          (cosetBandSwapVMul wEmax wMmax (cm + rest)
                            (prefixW wY nY + prefixW wX nX))
                          (2 * (cm + rest)))
                        (uc_eval (map_qubits (fun q => q)
                              (FormalRV.BQAlgo.Gate.toUCom
                                (expTopIdxVMul wEmax wMmax (cm + rest)
                                  (prefixW wY nY + prefixW wX nX))
                                (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax (cm + rest)
                                  S.N wY wX nX nY S.g ginv S.y_inv y_inv_inv)))
                          * (uc_eval (ehTwoBaseAtMulInitGateWithScratch wEmax wMmax cm rest S.N
                                restDim wY wX nX nY hb1 hN h1N hbudget2 hstc)
                              * basis0 ((eBaseDefaultVMul wEmax wMmax (cm + rest)
                                    + (prefixW wY nY + prefixW wX nX)) + 2 * (cm + rest)))))))
        else 0 := rfl

/-- **THE CORRECTLY-SCOPED OBLIGATION.**  `P_phys` puts a `Gate` in ONE slot — the oracle.  The
program-side counterpart of that slot is the MODEXP STAGE, so this, not the whole-program `Prop`,
is the statement that corresponds to a factor of `P_phys`. -/
def OracleStageLoweringIsAGateChannel (dim off : Nat) : Prop :=
  LoweringIsAGateChannel modexpStageInst arrs idealEnvG dim off

/-- ★★★★★ **THE WHOLE-PROGRAM `Prop` IS STRICTLY STRONGER THAN THE PER-FACTOR ONE.**

So refuting the whole-program statement — the previous revision's headline — was the WEAKER of the
two results, and it was presented as the stronger.  The per-factor refutation is
`oracleStageLowering_is_not_a_gate_channel`. -/
theorem wholeProgram_gate_channel_implies_oracle_stage_gate_channel (dim off : Nat) :
    WholeProgramLoweringIsAGateChannel dim off → OracleStageLoweringIsAGateChannel dim off := by
  intro h0
  have h : LoweringIsAGateChannel ge2021IdealQFTFullShorInst arrs idealEnvG dim off := h0
  show LoweringIsAGateChannel modexpStageInst arrs idealEnvG dim off
  obtain ⟨p1, p2, p3, p4, tail, hchain⟩ := idealQFTInst_reaches_the_modexp_stage
  rw [hchain] at h
  have s1 := (loweringIsAGateChannel_seq_inv h).2
  have s2 := (loweringIsAGateChannel_seq_inv s1).2
  have s3 := (loweringIsAGateChannel_seq_inv s2).2
  have s4 := (loweringIsAGateChannel_seq_inv s3).2
  exact (loweringIsAGateChannel_seq_inv s4).1

/-- **★★★★★ THE PER-FACTOR REFUTATION.**  ⚠ NOT ATTRIBUTABLE — stage (4) carries no axis
certificate (`modexpStage_has_a_non_gate_primitive`), so this theorem is true but attributes to
neither axis on its own.  §4b and §4c are the attributable statements; this one is the correctly-SCOPED
one. -/
theorem oracleStageLowering_is_not_a_gate_channel (dim off : Nat) :
    ¬ OracleStageLoweringIsAGateChannel dim off :=
  modexpStage_is_not_a_gate_channel dim off

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.P_phys_is_a_four_factor_product
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.wholeProgram_gate_channel_implies_oracle_stage_gate_channel
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.oracleStageLowering_is_not_a_gate_channel

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope
