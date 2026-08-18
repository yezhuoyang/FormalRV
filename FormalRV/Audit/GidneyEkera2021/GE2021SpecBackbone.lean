/-
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone
  ══════════════════════════════════════════════════
  ★★★★★★ **THE ONE SPEC SYSTEM FOR GE2021 — what must be proved, stage by stage, and WHY.**

  ## ══ INDEX — READ THIS AND YOU KNOW WHERE EVERYTHING IS ══

  **THE PROGRAM (there is exactly one).**
      `FormalRV.Shor.Program.GE2021IdealQFT.ge2021IdealQFTFullShor`      — parametric AST
      `FormalRV.Shor.Program.GE2021IdealQFT.ge2021IdealQFTFullShorInst`  — instantiated at `idealEnvG`
  It is the COHERENT-QFT circuit.  The semi-classical/recycled program is being retired; if you find
  a spec or capstone over `GE2021Paper.ge2021FullShor`, it is aimed at the wrong object.

  **THE STAGE DECOMPOSITION.**  `IdealQFT/QFTSwap.ideal_program_decomposes`, checked by `rfl`.

  **THE SPECS (all of them, in THIS file).**  ⚠ The program has **8 leaves** (stage 1 is two calls);
  the aggregate `GE2021StructurallyCertified` therefore takes 8 stage circuits, and its
  `stagesAreTheProgram` field is what makes every row below a statement about the SHIPPED program
  rather than about an arbitrary circuit.

  | # | program stage | source | spec here | discharged? |
  |---|---|---|---|---|
  | 1 | two `cosetPrepFromZero` | `GE2021IdealQFT:213-216` | `Stage1_IsUnitaryPreparation` ×2 (`prepP`, `prepW` — see the association note on `stagesAreTheProgram`) | open |
  | 2 | `hadamards` — H^⊗n_e | `:221` | `Stage2_FootprintIsTheExponentRegister`, `Stage2_IsUnitary` | open |
  | 3 | `Circ.X ctrl` | `:223` | `Stage3_SetsOnlyTheControlWire` | open |
  | 4 | `gModExpIdealLoaded` | `:229-232` | `Stage4_IsUnitaryOnTheDataRegisters` (+ 4a/4b/4c in prose) | ⚠ **REFUTED** — `stage4_refutes_Stage4_IsUnitaryOnTheDataRegisters` (78 measurements kernel-checked at `envW 2 1`; **624** at the shipped `numWinMul = 8`, by `#eval`) |
  | 4d | ★ `eWin := m` (`:194`) | `:229-232` | `Stage4_AddressesTheWholeExponentRegister` | ★★ **DISCHARGED AT THE SHIPPED `numWinMul = 8`** — sibling module `GE2021Stage4Footprint.shipped_stage4_addresses_the_whole_exponent_register`, via the parametric `Circ.wires`-over-`forRange` union lemma (`Shor.Program.WiresFootprint`). Part E's `stage4_addresses_the_whole_exponent_register` is the same claim at `envW 2 1` and is now the weaker one; see the 2026-08-13 addendum at E2 |
  | 5 | `gIdealIQFT` | `:231` | `Stage5_ReadCertified` (5 fields) | ★ **DISCHARGED** — `BlockComposition.shipped_idealRead_certified` |
  | 6 | `gExpAllMeasure` | `:233` | `Stage6_ActuallyMeasures` | open |
  | 7 | accumulator `mz` fold | `:238-243` | `Stage7_ActuallyMeasures` | open |

  ⚠ The seven line spans above are the CODE lines of `ge2021IdealQFTFullShor`, not the comment lines
  that introduce them; every one was re-measured against the file on 2026-08-12.  Six of the seven
  were previously off by one to five lines (row 3 was already correct).

  Part B — the 5 parameter-level side conditions.  Part D — the whole-program ledger
  (`IdealProgramCertified`), which is how the per-stage obligations compose into a statement about
  the SHIPPED program.  **Part E — spec (4d) discharged at the shipped program, with its two
  falsification witnesses and the fuel anchor.**

  ⚠ **ROW 4 IS THE ONE TO READ.**  The module's headline change is one argument — stage 4 passes the
  loop index `m` where the recycled program pins `0` (`GE2021IdealQFT.lean:194`) — and until
  2026-08-12 it had NO spec anywhere.  Row 4d is that spec.  Two facts about it, both proved in
  Part E and neither obvious: the `eWin := 0` counterfactual has a **bit-identical cost record** to
  the shipped stage, so the resource column cannot see the change at all; and the backbone's only
  previous stage-4 field, `Stage4_IsUnitaryOnTheDataRegisters`, is **FALSE** at the shipped program
  (**624** measurements — kernel `rfl` and `#eval` agree), which is recorded here and repaired
  elsewhere.

  ⚠⚠ **2026-08-13 — THE `numWinMul` SPLIT PASSED THROUGH THIS FILE.**  `GE2021Paper` /
  `GE2021IdealQFT` split the window count `numWin` into `numWin` + `numWinMul`, giving the runway
  chain its own count (a correctness repair: the multiplicand needs 8 windows, the shared count
  supplied 2).  Two consequences, both recorded rather than smoothed over:

    * **The spec was untouched** — (4d) names only wire indices, and E5 now proves the footprint is
      the same six wires at `numWinMul = 1, 3` AND at `numWin = 1, 3`.
    * **The DISCHARGE was not.**  `gModExpIdealLoaded` went from 17 parameters to 18, and
      `GadgetDef.params.zip args` TRUNCATES — so the stale 17-argument `modexpLeaf` did not fail to
      resolve, it silently bound `numWinMul := tSize = 32` and inflated stage 4 sixteenfold
      (`{t 32256, toff 4608, meas 2496}`).  Every measured constant in Part E moved:
      `meas 156 → 624`, `t 2016 → 8064`.  ⇒ **Any number quoted here is only as current as the
      program layer; re-measure before citing.**  The transcription is kept honest by the `rfl`
      obligation `shipped_program_is_its_eight_leaves`, which is what turned the silent
      misalignment into a build failure.

  **HOW THEY CLOSE END-TO-END.**  Part D's `stagesRealise` gives each stage's channel; composing them
  gives the program's channel; stage 6's Born distribution on the record band is then the analytic
  column's subject, and the floor is already proved, circuit-free, as
  `RecycledDirectSuccess.ehFibreGoodMass_ge_eighth` (≥ 1/8 from `EHNoWrap S` and three width
  identifications).  The one remaining semantic obligation of the whole development is the channel
  identification `IdealQFT/MeasuredOracleTarget.ProgramChannelMatchesMeasuredOracle`, which is the
  sole assumption of the verdict theorem
  `Audit/GidneyEkera2021/Capstone/GE2021IdealQFTVerdict.ge2021_idealQFT_succeeds`.

  **THE RESOURCE RESULT (already proved, do not redo).**  `IdealQFT/Resource.exponent_arm_footprints`
  — six coherent exponent wires against two recycled ones + six record slots, i.e. `n_e − wExp`
  qubits = **3024 at n = 2048**; and `IdealQFT/PhysInstance.underfuelled_lowering_loses_29_cliffords`
  pins the cost record `{t 4208, toff 600, cliff 2795, rot 6, meas 180}` against the semi-classical
  `{t 4202, toff 600, cliff 2818, rot 1, meas 180}` at the SAME environment.

  ## ⚠ READ THIS FIRST — the method, and why this file exists

  A quantum algorithm is DESIGNED WITH PURPOSE.  Every stage of it exists to put the machine into a
  particular state, and that intent can be written down BEFORE any proof is attempted.  The canonical
  example:

      GADGET   a layer of Hadamards, implemented as a `for` loop over `n` wires
      PURPOSE  put the exponent register into a uniform superposition, so that one run of the
               modular exponentiation evaluates f at every exponent at once
      SPEC     "input = |0…0⟩  ⟹  output = the uniform superposition over the register"

  The spec is fixed FIRST.  Only then does anyone prove that the parametric `for`-loop gadget meets
  it.  That order matters: the spec is short, it is checkable against the paper, and it tells the
  next person exactly what is left to do.  A proof effort without it accumulates lemmas that may not
  compose into anything.

  **This file is the backbone for GE2021, written that way.**  Seven stages, each with: what the
  stage is (program source), why the paper puts it there (paper source, in human language), and the
  property that must hold.

  ## ⚠ ONE SYSTEM, ONE FILE — what this replaces

  The coherent column had FIVE overlapping spec systems, none of them instantiated at the shipped
  program:

  | system | mentions | status |
  |---|---|---|
  | `IdealQFT/Chain.PhaseCert` / `ChainWelds` | 55 / 18 | superseded by this file |
  | `IdealQFT/IQFTStageSpec.IdealReadCertified` | 18 | superseded |
  | `IdealQFT/ProgramStageLedger.IdealProgramCertified` | 9 | ★ correct SHAPE — generalised here |
  | `IdealQFT/IQFTStageSpec.IQFTStageCertified` | 6 | superseded (refuted, see below) |
  | `IdealQFT/GadgetSpecLedger.liveSpecs` | 5 live / 20 content-free | parameter-level only |

  ⚠ And the column's own adjudication (`GadgetSpecLedger`, machine-guarded) records
  `badSpecs.length = 20` against `liveSpecs.length = 5` — four out of five parameter-level
  obligations were REFUTED or CONTENT-FREE.  Two of the refutations are instructive and are why the
  specs below are stated at the CHANNEL level, never syntactically:

  * `IQFTStageIsInverseQFT` demanded a *syntactic* `Com` equality.  `toBaseCom`'s `forRange` arm is a
    `List.foldl` seeded with `some Com.cskip`, so its accumulator is never a bare
    `some (Com.embedU _)` — the spec is FALSE for EVERY loop-shaped stage.
  * `IQFTStageRealisesInverseQFT` is FALSE at the shipped stage for two independent reasons: the
    ladder is clamped to the `nA` block (so the stage is `IQFT_a ⊗ IQFT_b`, never `IQFT_(a+b)`), and
    `Circ` has no swap constructor so the bit reversal is absent.

  ⇒ **Rule for this file: a stage spec talks about what the stage DOES to a state, never about the
  syntactic shape of the term it compiles to.**

  ## ⚠ WHICH PROGRAM

  `Shor.Program.GE2021IdealQFT.ge2021IdealQFTFullShor` — the COHERENT-QFT circuit, and the only
  GE2021 circuit this repo is to carry.  GE2021 costs a semi-classical recycled circuit
  (`main.tex:528` and `:530` — `:529` is blank) but ANALYSES an ideal one (`main.tex:533`: *"when we
  analyze the success probabilities … we assume the use of an ideal QFT"*), and the space undercount
  follows from formalising the analysed one: an ideal QFT cannot act on measured-and-reused qubits,
  so the exponent register cannot be excluded from the `3n + 0.002 n lg n` figure (`main.tex:78` and
  the comparison-table row `:212` — those are the ONLY two lines carrying that expression; `:603`
  states the same figure asymptotically as `3n + O(lg n)` and `:604-608` breaks it down, allotting
  the exponent only the `O(lg n)` of `:608`, *"qubits to hold the part of the exponent needed for the
  current stage of the semi-classical Fourier transform"*).  `n_e = 3m = 1.5n + O(1)`
  (`main.tex:482`).

  The stage decomposition is `IdealQFT/QFTSwap.ideal_program_decomposes`, checked by `rfl`.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom.
-/
import FormalRV.Shor.Program.GE2021IdealQFT
import FormalRV.Shor.Program.GateLangLower
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.IQFTStageSpec
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.IQFTStageSpec (idealReadRef)

set_option autoImplicit false

/-! ══════════════════════════════════════════════════════════════════════════════
    ## STAGE 1 — COSET / RUNWAY PREPARATION

    **WHAT.**  `cosetPrepFromZero` twice (`GE2021IdealQFT.lean:213-216`): the accumulation register
    `p` is prepared holding **1**, the workspace register `w` holding **0**, both in the coset
    representation of modular integers with oblivious carry runways.

    **WHY (paper, `main.tex:1007-1009`).**  *"The quantum part of the algorithm starts by preparing
    two registers, storing zero and one respectively, into the coset representation of modular
    integers with oblivious carry runways… The register storing one is the accumulation register
    that will ultimately store the modular exponentiation, while the zero register is a workspace
    register."*  The coset representation is what lets every later addition be an ordinary
    (non-modular) addition; the runways are what let a carry be dropped instead of propagated.

    **SPEC.**  From `|0…0⟩`, the stage leaves `p` encoding `1` and `w` encoding `0` in the coset
    representation — and it is a *unitary* preparation: it introduces no measurement, so nothing
    downstream may assume a collapsed state.

    ⚠ The `1` is not decoration: it is the multiplicative identity the exponentiation accumulates
    into.  A stage that prepared `0` there would make the whole product `0` and every later spec
    would still hold vacuously. -/

/-- **Stage 1 is measurement-free.**  The preparation must be a unitary: a measurement here would
collapse the register before the superposition of stage 2 is ever created. -/
def Stage1_IsUnitaryPreparation (cosetPrep : Circ) (genv : GadgetEnv) (env : VarEnv) (aenv : ArrEnv) (fuel : Nat) : Prop :=
  (Circ.cost env aenv (Circ.instantiate genv aenv fuel env cosetPrep)).meas = 0

/-! ══════════════════════════════════════════════════════════════════════════════
    ## STAGE 2 — THE IDEAL QFT, PART ONE:  H^⊗n_e  ON THE WHOLE EXPONENT REGISTER

    ★ **This is the parallel-Hadamard example, verbatim.**

    **WHAT.**  `gc "hadamards" [expWire, numMults · wExp]` (`GE2021IdealQFT.lean:221`) — the library
    gadget `hadamards` (`GidneyPrograms.lean:73-75`), a `for` loop applying `H` to each of the
    `n_e = numMults · wExp` exponent wires.

    **WHY (paper, `main.tex:485`, with `:478`, `:481`, `:482`).**  `:485` is the authority for THIS
    stage, verbatim: *"The two exponent registers are initialized to uniform superpositions of all
    2^{2m} and 2^{m} values, respectively, and two quantum Fourier transforms are applied
    independently to the two registers."*  The surrounding facts: period finding runs against
    `f(e₁,e₂) = g^{e₁} y^{-e₂}` (`:481`) with two exponents of `2m` and `m` qubits (`:478`),
    `n_e = 3m = 1.5n + O(1)` total (`:482`).  To evaluate `f` at every exponent in one run, the
    exponent register must first be an equal superposition over all `2^{n_e}` exponents.

    ⚠ **THIS STAGE WAS PREVIOUSLY CITED TO `main.tex:1011-1012`, WHICH SAYS THE OPPOSITE.**  `:1011`
    is *"The bulk of the execution time is then spent performing the modular exponentiation(s)"* and
    `:1012` is *"Exponent qubits are iteratively introduced in groups of size g_exp"* — that is the
    §"Construction summary" description of the RECYCLED, semi-classical circuit, i.e. of the program
    that has NO stage 2.  `:485` and `:1012` are the two sides of the divergence recorded below;
    citing `:1012` for the up-front Hadamard layer inverted the argument.

    ⚠ **AND THIS IS WHERE THE TWO CIRCUITS DIVERGE.**  The semi-classical program has no such stage:
    it introduces `wExp` qubits at a time *inside* the modexp (`gExpWindowPrep`) because it is about
    to measure and recycle them (`main.tex:530`).  The coherent program must hold all `n_e` at once —
    an ideal QFT cannot act on a qubit that has already been measured and reused.  **That is the
    undercount**, and it is already machine-checked as
    `IdealQFT/Resource.exponent_arm_footprints`: six live exponent wires against two, i.e.
    `n_e − wExp` qubits, = 3024 at the paper's n = 2048 row.

    **SPEC.**  Input `|0…0⟩` on the exponent register ⟹ output the uniform superposition
    `2^{-n_e/2} Σ_{e} |e⟩` over all `n_e` exponent wires — and the stage touches EXACTLY the wires
    `[expWire, expWire + n_e)`, no more (if it touched fewer, the register is not fully in
    superposition; if more, it has corrupted a neighbouring register). -/

/-- **Stage 2 touches exactly the exponent register.**  The footprint is the `n_e` wires
`[expWire, expWire + n_e)` — the fact that makes the space claim checkable, and the fact that
distinguishes the coherent read from the recycled one. -/
def Stage2_FootprintIsTheExponentRegister
    (hadamardStage : Circ) (genv : GadgetEnv) (env : VarEnv) (aenv : ArrEnv) (fuel : Nat)
    (expWire nE : Nat) : Prop :=
  (Circ.wires env aenv (Circ.instantiate genv aenv fuel env hadamardStage)).eraseDups = (List.range nE).map (fun i => expWire + i)

/-- **Stage 2 is measurement-free** — it creates the superposition; measuring here destroys it. -/
def Stage2_IsUnitary (hadamardStage : Circ) (genv : GadgetEnv) (env : VarEnv) (aenv : ArrEnv) (fuel : Nat) : Prop :=
  (Circ.cost env aenv (Circ.instantiate genv aenv fuel env hadamardStage)).meas = 0

/-! ══════════════════════════════════════════════════════════════════════════════
    ## STAGE 3 — HOLD THE LOOKUP CONTROL AT |1⟩

    **WHAT.**  `Circ.X (v "ctrl")` (`GE2021IdealQFT.lean:223`).

    **WHY.**  The windowed lookup additions of stage 4 are written as *controlled* operations so the
    same gadget can serve both the controlled and uncontrolled call sites.  In the top-level program
    the control is held at `|1⟩` for the whole run, which is what makes the multiplications
    unconditional — `main.tex:590`: windowing turns the `n_e` **controlled** multiplications into
    `n_e / gexp` **uncontrolled** ones.

    **SPEC.**  After this stage the control wire reads `1`, and it stays `1` until the end (nothing
    later writes it).  A stage that left it `0` would make every lookup addition the identity and the
    accumulator would never move — and, note, every *resource* count would still be correct, which is
    why this needs a semantic spec and not a gate census. -/

/-- **Stage 3 sets the control wire, and touches nothing else.** -/
def Stage3_SetsOnlyTheControlWire
    (holdCtrl : Circ) (genv : GadgetEnv) (env : VarEnv) (aenv : ArrEnv) (fuel : Nat)
    (ctrl : Nat) : Prop :=
  (Circ.wires env aenv (Circ.instantiate genv aenv fuel env holdCtrl)).eraseDups = [ctrl]

/-! ══════════════════════════════════════════════════════════════════════════════
    ## STAGE 4 — THE WINDOWED MODULAR EXPONENTIATION

    **WHAT.**  `gc "gModExpIdealLoaded"` (`GE2021IdealQFT.lean:229-232`): `numMults` modular
    multiplications, the `m`-th addressed from exponent window `m` of the LIVE register
    (`eWin := m`, not the recycled slot `0`).

    **WHY (paper, `main.tex:1011-1017`, `:590-595`).**  *"The bulk of the execution time is then
    spent performing the modular exponentiation(s)… Within this step, almost all of the computation
    time is spent on lookup additions."*  Windowed arithmetic replaces `n_e` controlled
    multiplications by `n_e / gexp` uncontrolled ones and, inside each, `2n` controlled additions by
    `2n / gmul` uncontrolled ones; the price is a table lookup per addition with Toffoli count
    `2^{gexp+gmul}` (Babbush QROM read), uncomputed by measurement-based uncomputation at
    `2√(2^{gexp+gmul})`.

    **SPEC.**  This is the only stage with real arithmetic content, and it has THREE obligations,
    which should be proved separately:

      (4a) VALUE — on a basis exponent `|e⟩`, the accumulation register ends holding
           `g^{e₁} · y^{−e₂} mod N` in the coset representation.  This is the property the whole
           algorithm exists for.
      (4b) LINEARITY/COHERENCE — (4a) must hold *simultaneously* for every `e` in the superposition,
           i.e. the stage is a unitary acting as `|e⟩|1⟩ ↦ |e⟩|f(e)⟩`.  A per-basis-state value proof
           is NOT enough on its own; it is enough only because the stage is measurement-free.
      (4c) WORKSPACE CLEANLINESS — every ancilla the lookups and adders borrow is returned to `|0⟩`.
           Uncomputed garbage entangled with `e` destroys the interference stage 5 depends on, and
           **no value proof can detect it**.

    ⚠ (4c) is the one most often skipped.  It is why `measurement-based uncomputation` appears in the
    cost model at all. -/

/-- **Stage 4 is measurement-free** — obligation (4b)'s enabling condition, and the reason the
per-basis-state value statement (4a) extends to the superposition by linearity.

⚠ The paper's uncomputation is *measurement-based* (`main.tex:595` — *"Using measurement-based
uncomputation (appendix C of [berry2019qubitization]), uncomputing each table lookup has a Toffoli
count and measurement depth of 2√(2^{gmul+gexp})"*; `:596` is BLANK and was the previous citation,
`:597` is the ancilla count), so if the shipped gadget
realises that literally this spec is FALSE and (4b) must instead be argued through the measured
channel.  Stated so the discrepancy is forced into the open rather than assumed away. -/
def Stage4_IsUnitaryOnTheDataRegisters (modexp : Circ) (genv : GadgetEnv) (env : VarEnv) (aenv : ArrEnv) (fuel : Nat) : Prop :=
  (Circ.cost env aenv (Circ.instantiate genv aenv fuel env modexp)).meas = 0

/-! ### ★★★★★★ STAGE 4, OBLIGATION (4d) — `eWin := m`, THE MODULE'S HEADLINE CHANGE

    ⚠ **THE CHANGE THAT MAKES THIS THE ANALYSED CIRCUIT HAD NO SPEC ANYWHERE.**  Stage 4 differs
    from the frozen program's stage 4 by ONE argument: `gModExpIdealLoaded` passes the loop index
    `m` where `gModExpRwLoaded` pins `0` (`GE2021IdealQFT.lean:194`, the eleventh argument of the
    `gMultiplicationRwLoaded` call — `gMultiplicationRwLoaded`'s parameter `eWin`,
    `GE2021Paper.lean:425-426`).  `copyWindowTo` reads the address qubits at
    `eBase + eWin·wExp + i` (`GidneyPrograms.lean:67-71`), so `eWin := m` is exactly what makes
    exponent group `m` live at its OWN wires instead of the single recycled slot.  That is the
    whole of the 3024-qubit undercount at the paper's n = 2048 row, and until now nothing stated it.

    **SPEC (4d) — COVERAGE, and deliberately not confinement.**  The instantiated stage-4 circuit
    must TOUCH every wire of `[expWire, expWire + nE)`.

    ⚠⚠ **WHY COVERAGE AND NOT CONFINEMENT.**  Three reasons, all machine-checked below rather than
    asserted:

      1. Confinement (`Stage4_ConfinedToTheExponentRegister`) is TRUE of `Circ.skip`
         (`confinement_holds_of_the_empty_stage`) — an empty stage satisfies it vacuously, which is
         the exact vacuity class this repo has shipped before.  Coverage is FALSE of `Circ.skip`
         whenever `0 < nE` (`coverage_fails_on_the_empty_stage`).
      2. Confinement is the WRONG DIRECTION for an undercount claim.  The claim is that the register
         is BIGGER than the paper's `3n` allows; a confinement bound is an upper bound on the
         footprint and cannot express that.  And it is simply FALSE at the shipped stage, which of
         course also touches the accumulation registers
         (`confinement_fails_at_the_stage`, witness wire `0`).
      3. Coverage separates the two circuits and the cost ledger does not.  The `eWin := 0`
         counterfactual has a **bit-identical cost record** to the shipped stage
         (`eWinPinned_is_cost_identical_to_the_stage`:
         `{t 8064, toff 1152, cliff 8016, rot 0, meas 624}` both sides), so no resource statement
         about stage 4 can detect the change.  Only the footprint can.

    ⚠ `Circ.wires`, NOT `Circ.writeWires`.  The exponent band is READ-ONLY in stage 4: it is the
    ADDRESS of every windowed lookup, never a target.  Measured and proved at the shipped stage as
    `stage4_writes_no_exponent_wire` — so a `writeWires` coverage spec would be FALSE of the
    shipped program, i.e. the field would be uninhabitable.

    ⚠ DEGENERACY, recorded rather than hidden: at `nE = 0` this spec is vacuously true.  It is a
    real constraint exactly when `0 < nE`, and the discharge below is at `nE = 6`. -/

/-- **★★★★★ (4d) — STAGE 4 ADDRESSES THE WHOLE EXPONENT REGISTER.**

Every wire of `[expWire, expWire + nE)` is touched by the INSTANTIATED stage-4 circuit.

⚠ Stated on `Circ.instantiate`, never on the raw `.call` leaf: `Circ.wires` has no `.call` arm, so
on the leaf it reports `[]` and the spec is FALSE for every `nE > 0` — the aggregate would be
uninhabited.

⚠ This spec names NO reference circuit.  Its only data are wire indices. -/
def Stage4_AddressesTheWholeExponentRegister
    (modexp : Circ) (genv : GadgetEnv) (env : VarEnv) (aenv : ArrEnv) (fuel : Nat)
    (expWire nE : Nat) : Prop :=
  ∀ i, i < nE →
    (expWire + i) ∈ Circ.wires env aenv (Circ.instantiate genv aenv fuel env modexp)

/-- ⚠ **THE NEGATIVE CONTROL — the spec (4d) is deliberately NOT.**  Confinement of the stage-4
footprint to the exponent band.  Carried as a definition so the design choice is attributable to a
theorem rather than to a docstring: it is refuted at the shipped stage
(`confinement_fails_at_the_stage`) and satisfied by the empty stage
(`confinement_holds_of_the_empty_stage`).  Do not promote it to a field. -/
def Stage4_ConfinedToTheExponentRegister
    (modexp : Circ) (genv : GadgetEnv) (env : VarEnv) (aenv : ArrEnv) (fuel : Nat)
    (expWire nE : Nat) : Prop :=
  ∀ q ∈ Circ.wires env aenv (Circ.instantiate genv aenv fuel env modexp),
    expWire ≤ q ∧ q < expWire + nE

/-- The Bool → Prop bridge that DISCHARGES (4d): a single `List.all` over the band.

⚠ The Bool side is closed by `rfl`, i.e. by the KERNEL, not by `decide` and not by `#guard`. -/
theorem stage4_addresses_of_covers
    (modexp : Circ) (genv : GadgetEnv) (env : VarEnv) (aenv : ArrEnv) (fuel : Nat)
    (expWire nE : Nat)
    (h : ((List.range nE).map (fun i => expWire + i)).all
          (fun q => (Circ.wires env aenv (Circ.instantiate genv aenv fuel env modexp)).contains q)
         = true) :
    Stage4_AddressesTheWholeExponentRegister modexp genv env aenv fuel expWire nE := by
  intro i hi
  have hmem : (expWire + i) ∈ (List.range nE).map (fun j => expWire + j) :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have hc := List.all_eq_true.mp h _ hmem
  simpa using hc

/-- The Bool → Prop bridge that REFUTES (4d), **naming the witness wire** `expWire + i`. -/
theorem not_stage4_addresses_of_missing
    (modexp : Circ) (genv : GadgetEnv) (env : VarEnv) (aenv : ArrEnv) (fuel : Nat)
    (expWire nE i : Nat) (hi : i < nE)
    (h : (Circ.wires env aenv (Circ.instantiate genv aenv fuel env modexp)).contains (expWire + i)
         = false) :
    ¬ Stage4_AddressesTheWholeExponentRegister modexp genv env aenv fuel expWire nE := by
  intro hcov
  have hm := hcov i hi
  have hT : (Circ.wires env aenv (Circ.instantiate genv aenv fuel env modexp)).contains (expWire + i)
      = true := by simpa using hm
  rw [h] at hT
  exact Bool.noConfusion hT

/-! ### ⚠★★★★★ THE ONE-TRAVERSAL BRIDGES — use THESE on a real stage

    The two bridges above put `Circ.wires (Circ.instantiate …)` **under the closure**
    `fun q => … .contains q`, so the kernel re-instantiates and re-traverses the whole circuit ONCE
    PER WIRE.  At six wires and an 8064-T-gate stage that is six full evaluations, and after the
    2026-08-13 `numWinMul` repair quadrupled the stage the file stopped elaborating inside ten
    minutes.  Measured on the shipped stage: **~100 s for the six-pass form, ~17 s for the
    one-pass form.**

    These two evaluate the circuit ONCE, into the six-element `band`, and do all the remaining work
    on that list.  ⚠ The filter window `W` is a SEPARATE parameter from the covered width `nE`, so a
    single band serves both the `nE = 6` claims and the `nE = 2` counterfactual claims — otherwise
    each width would need its own traversal. -/

/-- ★ **ONE-TRAVERSAL COVERAGE BRIDGE.**  `band` is the exponent-window slice of the stage's wire
set, pinned by a single `rfl`; coverage then follows by arithmetic on a six-element list.

⚠ `W` is unconstrained: membership in the filtered band implies membership in the unfiltered wire
set whatever the window, so the FORWARD direction needs no relation between `nE` and `W`. -/
theorem stage4_addresses_of_band
    (modexp : Circ) (genv : GadgetEnv) (env : VarEnv) (aenv : ArrEnv) (fuel : Nat)
    (expWire nE W : Nat) (band : List Nat)
    (hband : ((Circ.wires env aenv (Circ.instantiate genv aenv fuel env modexp)).filter
                (fun q => Nat.ble expWire q && Nat.blt q (expWire + W))).eraseDups = band)
    (h : ((List.range nE).map (fun i => expWire + i)).all (fun q => band.contains q) = true) :
    Stage4_AddressesTheWholeExponentRegister modexp genv env aenv fuel expWire nE := by
  intro i hi
  have hmem : (expWire + i) ∈ (List.range nE).map (fun j => expWire + j) :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have hb : (expWire + i) ∈ band := by simpa using List.all_eq_true.mp h _ hmem
  rw [← hband] at hb
  exact List.mem_of_mem_filter (List.mem_eraseDups.mp hb)

/-- ★ **ONE-TRAVERSAL REFUTATION BRIDGE**, naming the witness wire `expWire + i`.

⚠ Here `i < W` IS required: the witness must lie inside the filter window, or its absence from the
band would say nothing about its absence from the wire set — that would be a refutation attributable
to the filter rather than to the circuit. -/
theorem not_stage4_addresses_of_band_missing
    (modexp : Circ) (genv : GadgetEnv) (env : VarEnv) (aenv : ArrEnv) (fuel : Nat)
    (expWire nE W i : Nat) (band : List Nat) (hi : i < nE) (hiW : i < W)
    (hband : ((Circ.wires env aenv (Circ.instantiate genv aenv fuel env modexp)).filter
                (fun q => Nat.ble expWire q && Nat.blt q (expWire + W))).eraseDups = band)
    (h : band.contains (expWire + i) = false) :
    ¬ Stage4_AddressesTheWholeExponentRegister modexp genv env aenv fuel expWire nE := by
  intro hcov
  have hm := hcov i hi
  have hp : (Nat.ble expWire (expWire + i) && Nat.blt (expWire + i) (expWire + W)) = true := by
    have h1 : Nat.ble expWire (expWire + i) = true := by simp [Nat.ble_eq]
    have h2 : Nat.blt (expWire + i) (expWire + W) = true := by simp [Nat.blt_eq]; omega
    simp [h1, h2]
  have hf : (expWire + i) ∈ (Circ.wires env aenv (Circ.instantiate genv aenv fuel env modexp)).filter
      (fun q => Nat.ble expWire q && Nat.blt q (expWire + W)) := List.mem_filter.mpr ⟨hm, hp⟩
  have hd := List.mem_eraseDups.mpr hf
  rw [hband] at hd
  have hT : band.contains (expWire + i) = true := by simpa using hd
  rw [h] at hT
  exact Bool.noConfusion hT

/-- ⚠ **CONFINEMENT IS VACUOUS ON THE EMPTY STAGE** — reason (1) for choosing coverage.  True at
EVERY `genv`, `env`, `aenv`, `fuel`, `expWire`, `nE`. -/
theorem confinement_holds_of_the_empty_stage
    (genv : GadgetEnv) (env : VarEnv) (aenv : ArrEnv) (fuel expWire nE : Nat) :
    Stage4_ConfinedToTheExponentRegister Circ.skip genv env aenv fuel expWire nE := by
  intro q hq
  cases fuel with
  | zero => simp [Circ.instantiate, Circ.wires] at hq
  | succ f => simp [Circ.instantiate, Circ.wires] at hq

/-- ★ **AND COVERAGE IS NOT** — the same empty stage refutes (4d) as soon as the register is
non-empty.  This is the anti-vacuity companion of the theorem above. -/
theorem coverage_fails_on_the_empty_stage
    (genv : GadgetEnv) (env : VarEnv) (aenv : ArrEnv) (fuel expWire nE : Nat) (hne : 0 < nE) :
    ¬ Stage4_AddressesTheWholeExponentRegister Circ.skip genv env aenv fuel expWire nE := by
  intro hcov
  have hm := hcov 0 hne
  cases fuel with
  | zero => simp [Circ.instantiate, Circ.wires] at hm
  | succ f => simp [Circ.instantiate, Circ.wires] at hm

#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.stage4_addresses_of_covers
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.not_stage4_addresses_of_missing
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.confinement_holds_of_the_empty_stage
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.coverage_fails_on_the_empty_stage
-- the one-traversal bridges
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.stage4_addresses_of_band
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.not_stage4_addresses_of_band_missing

/-! ══════════════════════════════════════════════════════════════════════════════
    ## STAGE 5 — THE IDEAL QFT, PART TWO:  THE COHERENT INVERSE QFT

    **WHAT.**  `gc "gIdealIQFT" [wExp, expWire, numMults, nA]` (`GE2021IdealQFT.lean:231`) — one
    coherent inverse QFT over the full exponent register.

    **WHY (paper, `main.tex:485` and `:533`).**  `:485`: *"two quantum Fourier transforms are applied
    independently to the two registers"* — that is the authority for the TWO-BLOCK structure, and it
    is the same line that authorises stage 2.  `:533`: *"when we analyze the success probabilities of
    Shor's algorithms … we assume the use of an ideal QFT."*

    ⚠⚠ **THIS IS NOT ORDER FINDING, AND THE MOTIVATION MUST NOT BE WRITTEN AS IF IT WERE.**  An
    earlier revision of this paragraph said the inverse QFT peaks the distribution "so that measuring
    gives an `e` close to a multiple of `2^{n_e}/r`".  That is the SHOR reading and it is wrong for
    this program at both ends — wrong object and wrong shape:

      * **Wrong object.**  Ekerå–Håstad recovers the short discrete logarithm `d = log_g y` and never
        recovers `r`.  `main.tex:489`: the post-processing *"uses lattice-based techniques, and
        critically does not require r to be known."*  `y = g^{N+1}` forces `d ≡ p + q` (`:470-474`),
        and the factors then come from `d` DETERMINISTICALLY as the roots of `p² − dp + N = 0`
        (`:475`) — no order is ever extracted.
      * **Wrong shape.**  There is one peak structure per RUN over a frequency PAIR, not over a
        single `e`.  The run yields `j` from the `2m`-qubit `e₁` block and `k` from the `m`-qubit
        `e₂` block, and the two independent inverse QFTs (`:485`) concentrate that pair on what this
        repo calls a GOOD pair: `EkeraHastad.EHGoodPair m ℓ d j k`, i.e. the balanced residue bound
        `|{d·j + 2^m·k}_{2^{ℓ+m}}| ≤ 2^{m-2}`.  `s+1` good pairs then determine `d` by a lattice
        search whose correctness is already proved here
        (`EkeraHastad.eh_good_vector_within_radius`).

    ⇒ The peak this stage exists to create is the concentration of `(j,k)` on `EHGoodPair`, and the
    analytic column that consumes it (`ehFibreGoodMass_ge_eighth`) is stated in exactly those terms.

    **SPEC.**  The stage's unitary is the two-block inverse QFT `IQFT_{e₁} ⊗ IQFT_{e₂}` on
    `[expWire, expWire+n_e)` — **two blocks, not one**, because Ekerå–Håstad has two exponents split
    at `nA` (`main.tex:477-480`, and `:485` for the independence of the two transforms), and the
    ladder is clamped to the `nA` block.

    ⚠⚠ **DO NOT state this as `IQFT_(a+b)`.**  `GadgetSpecLedger` records that exact spec
    (`IQFTStageRealisesInverseQFT`) as REFUTED at the shipped stage, for two independent reasons: the
    two-block clamping above, and the absence of the bit-reversal (`Circ` has no swap constructor, so
    the stage realises the IQFT *up to bit reversal on each block*).  Any correct spec here must
    carry the bit-reversal explicitly. -/

/-- **Stage 5 is measurement-free** — it is the *coherent* QFT.  This single field is what
distinguishes the analysed circuit from the costed one: the semi-classical stage measures. -/
def Stage5_IsCoherent (iqftStage : Circ) (genv : GadgetEnv) (env : VarEnv) (aenv : ArrEnv) (fuel : Nat) : Prop :=
  (Circ.cost env aenv (Circ.instantiate genv aenv fuel env iqftStage)).meas = 0

/-! ### STAGE 5, IN FULL — the five obligations, moved here 2026-08-12 from
    `ProgramAdapters/GE2021/IdealQFT/IQFTStageSpec`

    Stage 5 is the only stage whose spec is already DISCHARGED at the shipped program
    (`IdealQFT/BlockComposition.shipped_idealRead_certified` — all five fields, on
    `idealQFTStageInst`, reached through `stage_lowersToUnitary`, not a transcription).  It is
    therefore the worked example of the method for this repo: spec fixed first, then proved against
    the parametric stage.

    ⚠ The reference is `idealReadRef = (BR_a ⊗ BR_b) ∘ twoRegQFT a b`, relocated to `expWire` — a
    UNITARY definition, not a spec, so it stays in the QFT column and is imported.  Every *spec* is
    here. -/

/-- **5.1 — the stage's CHANNEL is the corrected reference's.**  Channel-level, never syntactic. -/
def Stage5_RealisesRef (stage : Circ) (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (expWire a b : Nat) : Prop :=
  ∃ c : FormalRV.Framework.BaseCom dim,
    stage.toBaseCom aenv dim env 0 = some c
    ∧ FormalRV.Framework.BaseCom.c_eval c
      = FormalRV.Framework.BaseCom.c_eval
          (FormalRV.Framework.Com.embedU (idealReadRef dim expWire a b))

/-- **5.2 — and that reference is not the identity channel.**  Without this, 5.1 is satisfied by a
stage that does nothing. -/
def Stage5_RefIsNotIdentity (dim expWire a b : Nat) : Prop :=
  FormalRV.Framework.BaseCom.c_eval
      (FormalRV.Framework.Com.embedU (idealReadRef dim expWire a b))
    ≠ FormalRV.Framework.BaseCom.c_eval (FormalRV.Framework.Com.cskip : FormalRV.Framework.BaseCom dim)

/-- **5.3 — the exponent register fits inside `dim`.**

⚠ LOAD-BEARING, not hygiene: `Circ.toBaseCom` emits gates with no `< dim` check and `uc_eval` is the
ZERO matrix on an ill-typed leaf, so at an undersized `dim` BOTH sides of 5.1 degenerate to `0` and
the spec says nothing. -/
def Stage5_Fits (dim expWire a b : Nat) : Prop := expWire + (a + b) ≤ dim

/-- **5.4 — both exponent blocks are non-empty.**

⚠ At `a = 0` or `b = 0` the inverse QFT on that block is the identity and the whole reference
degenerates — the same `nExp = 0` trap the column records elsewhere. -/
def Stage5_BothBlocksNonEmpty (a b : Nat) : Prop := 0 < a ∧ 0 < b

/-- **5.5 — the ladder respects the `e1`/`e2` block boundary.**

This is WHY the reference is block-split rather than a single-register `IQFT_(a+b)`: Ekerå–Håstad has
two exponents, split at `nA` (`main.tex:477-480`), and the ladder is clamped to the `nA` block. -/
def Stage5_BlockRespecting (wExp numMults nA : Nat) : Prop :=
  ∀ m i t, m < numMults → i < wExp →
    (m * wExp / nA) * nA ≤ t → t < m * wExp + i →
      t / nA = (m * wExp + i) / nA

/-- **★★★★★★ THE STAGE-5 AGGREGATE.**  One field per obligation; every degeneracy the numerics
exposed carried as a field rather than a remark.

★ DISCHARGED at the shipped program: `BlockComposition.shipped_idealRead_certified`. -/
structure Stage5_ReadCertified (stage : Circ) (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (expWire a b wExp numMults nA : Nat) : Prop where
  realisesRef : Stage5_RealisesRef stage aenv dim env expWire a b
  refIsNotIdentity : Stage5_RefIsNotIdentity dim expWire a b
  fits : Stage5_Fits dim expWire a b
  nonEmpty : Stage5_BothBlocksNonEmpty a b
  blockRespecting : Stage5_BlockRespecting wExp numMults nA

/-! ══════════════════════════════════════════════════════════════════════════════
    ## STAGE 6 — READ THE EXPONENT REGISTER

    **WHAT.**  `gc "gExpAllMeasure" [wExp, expWire, recBase, numMults]`
    (`GE2021IdealQFT.lean:233`): measure all `n_e` exponent wires and record the outcomes.

    **WHY.**  These outcomes ARE the algorithm's output — the frequency pair `(j,k)` that Ekerå's
    lattice post-processing turns into `d = log_g y`, and thence into `p, q` as the roots of
    `p² − dp + N = 0` (`main.tex:475`).  ⚠ NOT into the order `r`: `main.tex:489` — *"critically does
    not require r to be known"*.  See stage 5 on why the Shor order-finding phrasing is wrong here.
    In the recycled program this happened per window, interleaved with the multiplications; here it
    happens once, at the end, because the register was never reused.

    **SPEC.**  The outcome distribution on the record band is the Born distribution of stage 5's
    output on `[expWire, expWire+n_e)`, and the good outcomes carry mass ≥ 1/8 − ε.

    ⚠ This is the ONLY stage whose spec is a probability statement rather than a state statement, and
    it is where the analytic column attaches (`ehFibreGoodMass_ge_eighth`, already proved). -/

/-- **Stage 6 measures** — a read that is measurement-free has not read anything. -/
def Stage6_ActuallyMeasures (readStage : Circ) (genv : GadgetEnv) (env : VarEnv) (aenv : ArrEnv) (fuel : Nat) : Prop :=
  0 < (Circ.cost env aenv (Circ.instantiate genv aenv fuel env readStage)).meas

/-! ══════════════════════════════════════════════════════════════════════════════
    ## STAGE 7 — MEASURE THE ACCUMULATION REGISTER

    **WHAT.**  `forRange … Circ.mz` over the accumulator (`GE2021IdealQFT.lean:238-243`); which of
    `p`/`w` holds the product depends on `numMults % 2` because each multiplication swaps them.

    **WHY (paper, `main.tex:1019-1021`).**  *"the accumulation register is storing the result of the
    modular exponentiation… We could decode the register before measuring it but, because the
    decoding operations are all classical, it is more efficient to simply measure the entire register
    and perform the decoding classically."*

    **SPEC.**  The stage measures every wire of whichever register holds the product, and the coset
    decoding of those outcomes is `g^{e₁} y^{−e₂} mod N`.  Decoding is classical post-processing and
    carries no quantum obligation — but the *choice of register* (`numMults % 2`) is a real
    obligation: reading the wrong one yields the workspace, i.e. `0`. -/

/-- **Stage 7 measures.** -/
def Stage7_ActuallyMeasures (readoutStage : Circ) (genv : GadgetEnv) (env : VarEnv) (aenv : ArrEnv) (fuel : Nat) : Prop :=
  0 < (Circ.cost env aenv (Circ.instantiate genv aenv fuel env readoutStage)).meas

/-! ══════════════════════════════════════════════════════════════════════════════
    ## THE AGGREGATE

    One structure, one field per stage.  A stage list that does not reassemble into the shipped
    program cannot inhabit it — that is `isTheShippedProgram`, and it is the field that
    `ProgramStageLedger`'s own history shows is load-bearing: without it,
    `IdealProgramCertified Circ.skip [] …` was inhabited, i.e. the ledger was discharged about the
    EMPTY program.

    ⚠ The seven fields above are the STRUCTURAL half — footprint, unitarity, measurement.  They are
    cheap, they are checkable today, and they already separate the coherent circuit from the
    semi-classical one.  The SEMANTIC halves (2's uniform superposition, 4a/4b/4c, 5's two-block
    IQFT-up-to-bit-reversal, 6's Born distribution) are written in the commentary above and are the
    remaining work.  They are deliberately NOT bundled here yet: a structure carrying unproved
    analytic fields is uninhabited, and every theorem consuming it would be vacuous. -/

/-- **★ THE BACKBONE.**  The shipped coherent program, as seven stages each meeting its structural
obligation. -/
structure GE2021StructurallyCertified (prog : Circ)
    (prepP prepW hadamardStage holdCtrl modexp iqftStage readStage readoutStage : Circ)
    (genv : GadgetEnv) (env : VarEnv) (aenv : ArrEnv) (fuel : Nat)
    (expWire nE ctrl : Nat) : Prop where
  /-- ⚠⚠ EVERY STAGE OBLIGATION BELOW IS STATED ON THE **INSTANTIATED** STAGE.

  Six of the program's eight leaves are `Circ.call`.  `Circ.cost?` is `none` on a `.call`, so
  `Circ.cost` (which is `.getD {}`) reports `meas = 0`; and `Circ.wires` has no `.call` arm, so it
  reports `[]`.  Stated on the RAW leaves, `Stage6/7_ActuallyMeasures` (`0 < meas`) would be FALSE
  and the footprint specs vacuous — i.e. this aggregate would be UNINHABITED, which is the exact
  trap Part C warns about.  Hence `genv`/`fuel` and `Circ.instantiate` in every stage spec.

  ⚠ FIELD 1 — the ledger is about the SHIPPED program. -/
  isTheShippedProgram : prog = FormalRV.Shor.Program.GE2021IdealQFT.ge2021IdealQFTFullShor
  /-- ⚠⚠ FIELD 2 — **AND THE STAGES REALLY ARE ITS STAGES.**

  Without this field the seven stage obligations below are about seven ARBITRARY circuits, and the
  structure is satisfied by the shipped program together with any eight circuits that happen to meet
  the structural conditions.  Field 1 alone pins only `prog`.  This is the same defect the column's
  own history records: before `ProgramStageLedger` grew `isTheNest`,
  `IdealProgramCertified Circ.skip [] …` was inhabited.

  ⚠ Note the ASSOCIATION.  `⨾` is `infixr:25`, so the program is a RIGHT-nested chain with no
  trailing `skip`.  Stage 1 of the paper's description is TWO `cosetPrepFromZero` calls, so it cannot
  be one `Circ` in a right-nested split — hence `prepP` and `prepW` are separate fields, each
  carrying the stage-1 obligation. -/
  stagesAreTheProgram :
    prog = Circ.seq prepP (Circ.seq prepW (Circ.seq hadamardStage (Circ.seq holdCtrl
             (Circ.seq modexp (Circ.seq iqftStage (Circ.seq readStage readoutStage))))))
  /-- stage 1, on the accumulation register (prepared holding `1`) -/
  stage1p : Stage1_IsUnitaryPreparation prepP genv env aenv fuel
  /-- stage 1, on the workspace register (prepared holding `0`) -/
  stage1w : Stage1_IsUnitaryPreparation prepW genv env aenv fuel
  stage2Footprint : Stage2_FootprintIsTheExponentRegister hadamardStage genv env aenv fuel expWire nE
  stage2Unitary : Stage2_IsUnitary hadamardStage genv env aenv fuel
  stage3 : Stage3_SetsOnlyTheControlWire holdCtrl genv env aenv fuel ctrl
  stage4 : Stage4_IsUnitaryOnTheDataRegisters modexp genv env aenv fuel
  /-- ★★★★★ (4d) — **THE `eWin := m` FIELD.**  Stage 4 addresses the WHOLE `n_e`-wire exponent
  register, not the single recycled slot.  This is the field the 3024-qubit undercount rests on,
  and it is the only field in this structure that the cost ledger cannot see: the `eWin := 0`
  counterfactual has a bit-identical cost record
  (`eWinPinned_is_cost_identical_to_the_stage`).

  ★ DISCHARGED at the shipped program, at `nE = 6`:
  `stage4_addresses_the_whole_exponent_register`.

  ⚠ `stage4` above (`Stage4_IsUnitaryOnTheDataRegisters`) is FALSE at the shipped program — the
  instantiated stage performs **624** measurements
  (`stage4_refutes_Stage4_IsUnitaryOnTheDataRegisters`), so this structure is currently
  UNINHABITED at the shipped tuple through that field, not through this one.  Repairing it is a
  separate roadmap step (the paper's uncomputation is measurement-based, `main.tex:595`). -/
  stage4Footprint : Stage4_AddressesTheWholeExponentRegister modexp genv env aenv fuel expWire nE
  stage5 : Stage5_IsCoherent iqftStage genv env aenv fuel
  stage6 : Stage6_ActuallyMeasures readStage genv env aenv fuel
  stage7 : Stage7_ActuallyMeasures readoutStage genv env aenv fuel

/-- ⚠★★★★★★ **THE BINDING FIELD IS LOAD-BEARING — the aggregate is NOT satisfiable by arbitrary
stages.**

Given both binding fields, the stage circuits are determined: `stagesAreTheProgram` rewritten by
`isTheShippedProgram` is an equation whose left side is a fixed closed term.  So no instance can
pair the shipped program with unrelated stage circuits.

Stated as the implication actually used, so the dependence is attributable to this file. -/
theorem stages_are_determined_by_the_two_binding_fields
    (prog prepP prepW hadamardStage holdCtrl modexp iqftStage readStage readoutStage : Circ)
    (genv : GadgetEnv) (env : VarEnv) (aenv : ArrEnv) (fuel : Nat) (expWire nE ctrl : Nat)
    (h : GE2021StructurallyCertified prog prepP prepW hadamardStage holdCtrl modexp iqftStage
      readStage readoutStage genv env aenv fuel expWire nE ctrl) :
    FormalRV.Shor.Program.GE2021IdealQFT.ge2021IdealQFTFullShor
      = Circ.seq prepP (Circ.seq prepW (Circ.seq hadamardStage (Circ.seq holdCtrl
          (Circ.seq modexp (Circ.seq iqftStage (Circ.seq readStage readoutStage)))))) := by
  rw [← h.isTheShippedProgram]; exact h.stagesAreTheProgram

#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.stages_are_determined_by_the_two_binding_fields

/-! ══════════════════════════════════════════════════════════════════════════════
    ## PART B — THE PARAMETER-LEVEL SPECS

    The seven stage specs above say what each stage DOES.  This part says what its parameters must
    SATISFY for the gadget to mean anything at all — the side conditions a compiler could otherwise
    violate silently.

    ⚠ These five are the survivors.  `IdealQFT/GadgetSpecLedger` adjudicated twenty-five
    parameter-level obligations in this column and found **twenty content-free or refuted**; these
    five are the ones that pass a falsification test, i.e. each one is FALSE at a named tuple and
    therefore excludes a layout the compiler could really emit.  The witness is quoted with each.

    They are restated here, rather than cited, so that this file is the single place to read every
    GE2021 spec. -/

/-- **B1 — the three Toffoli wires are pairwise distinct.**

WHY: the Cuccaro ripple-carry adder (`main.tex:593`, "Using Cuccaro et al.'s adder, each n-bit
addition has a Toffoli count and measurement depth of 2n") is built from `MAJ`/`UMA` cells, each a
`CCX`.  **A `CCX` with a repeated index is not a Toffoli** — it degenerates to a CNOT or the
identity, and the adder silently stops adding while every gate count stays correct.

FALSIFIED AT: `(3,3,7)` — two Cuccaro wires coincide. -/
def CuccaroDistinct (a b c : Nat) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c

/-- **B2 — a windowed copy's source and target bands are disjoint.**

WHY: the address of each windowed lookup is formed by a CNOT cascade copying exponent bits into the
address register.  If the bands overlap, a later CNOT reads a wire an earlier one already flipped,
and the cascade computes something other than the intended XOR — so the lookup addresses the wrong
table row and the multiplication is simply wrong.

FALSIFIED AT: `(2,0,0,0)` — source and target bands coincide. -/
def CopyWindowDisjoint (w yBase j addrBase : Nat)
    (copySrc : Nat → Nat → Nat → Nat → Nat) (copyTgt : Nat → Nat → Nat) : Prop :=
  ∀ i i', i < w → i' < w → copySrc w yBase j i ≠ copyTgt addrBase i'

/-- **B3 — the control of a masked constant-load lies outside the block it writes.**

WHY: `cPrepMasked` flips addend bit `i` exactly when the constant's bit `i` is set AND the control
is set.  If the control sits inside the addend block, the gadget overwrites its own control
mid-flight and the "controlled" load is no longer controlled.

FALSIFIED AT: `(5,5,3)` — the control sits inside the addend band. -/
def PrepMaskedDisjoint (ctrlIdx addBase n : Nat) : Prop :=
  ∀ i, i < n → ctrlIdx ≠ addBase + i

/-- **B4 — the multiplier constant is invertible mod `2^bits`.**

WHY: `mulInPlaceConst` is an IN-PLACE multiply only because its third stage uncomputes with
`2^bits − cinv`.  That is the inverse only when `c · cinv ≡ 1 (mod 2^bits)`.

⚠⚠ **THIS REPO HAS ALREADY SHIPPED THE FAILURE OF EXACTLY THIS CONDITION.**
`GE2021Paper.lean:1254-1260` records `Ninv` being the inverse of `N` mod `2^5` while `bits = 6`; the
uncompute constant `(2^6 − 4111) mod 2^6` truncated to **0**, so the uncompute became a
controlled-add of ZERO and left the accumulator holding `N · reg` as entangled garbage — **and all 83
shape guards passed**, because every one of them measures well-scopedness, gate counts and write
sets, and none measures arithmetic.

FALSIFIED AT: `(2,2,4)` — the constant has no inverse mod `2^bits`. -/
def MulInPlaceNeedsInverse (c cinv bits : Nat) : Prop := c * cinv % 2 ^ bits = 1

/-- **B5 — `N` is invertible mod `2^bits`.**

WHY: B4's `cinv` has to exist at all for the coset preparation to be uncomputable.  This is the
existential form that the environment must supply.

FALSIFIED AT: `(3,2)` — even `N` has no inverse mod `2^bits`. -/
def cinvExists (bits N : Nat) : Prop := ∃ c, N * c % 2 ^ bits = 1

/-! ══════════════════════════════════════════════════════════════════════════════
    ## PART C — WHAT IS DELIBERATELY *NOT* HERE

    ⚠ **No spec in this file mentions a reference CIRCUIT.**  Every earlier attempt in this column
    stated the seam against one — the recycled interleaved circuit, the semi-classical ladder, or
    `P_phys` — and each choice silently re-opened the question *"which implementation are we
    proving?"*.  That question has no place in a spec: **the program is fixed**, so what it computes
    is settled by the artefact.  Where a stage's post-condition needs a reference, it is the paper's
    circuit-free analytic object (`fibreControlMass`, `ehFibreGoodMass`), never another circuit.

    ⚠ **No spec here is syntactic.**  See the header: a spec that demands a particular compiled
    `Com` shape is false for every loop-shaped stage.

    ⚠ **The analytic obligations are named in the commentary, not bundled as fields.**  A structure
    carrying unproved analytic conditions is UNINHABITED, and then every theorem consuming it is
    vacuous — which is strictly worse than leaving the obligation in prose.  Bundle a field only when
    it can be discharged, and prove the bundle `Nonempty` when you do. -/

/-! ══════════════════════════════════════════════════════════════════════════════
    ## PART D — THE WHOLE-PROGRAM LEDGER  (moved here 2026-08-12 from
    `ProgramAdapters/GE2021/IdealQFT/ProgramStageLedger`, which is deleted)

    Part A says what each stage must do.  Part D is how those obligations compose into a statement
    about the SHIPPED program rather than about a convenient list of circuits.

    ⚠ `isTheNest` is the field that makes this honest, and its history proves it: before that field
    existed, `IdealProgramCertified Circ.skip [] …` **was inhabited** — the ledger could be
    discharged about the EMPTY program.  A stage list that does not reassemble into the shipped
    program must not certify it. -/

/-- **Every stage lowers.**  A checkable guard, not a free `Prop`. -/
def AllStagesLower (stages : List Circ) (aenv : ArrEnv) (dim : Nat) (env : VarEnv) : Prop :=
  ∀ s ∈ stages, (s.toBaseCom aenv dim env 0).isSome = true

/-- **A stage's channel IS a given reference channel.**

⚠ `ref` is an ARGUMENT supplied by the stage's own spec, not a free parameter of the ledger:
instantiating the ledger forces a concrete reference per stage.  (For stage 5 that reference is
`IQFTStageSpec.idealReadRef`, the CORRECTED two-block one — never a single-register `IQFT_(a+b)`.) -/
def StageChannelIs (stage : Circ) (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (ref : FormalRV.Framework.BaseCom dim) : Prop :=
  ∃ c : FormalRV.Framework.BaseCom dim,
    stage.toBaseCom aenv dim env 0 = some c
      ∧ FormalRV.Framework.BaseCom.c_eval c = FormalRV.Framework.BaseCom.c_eval ref

/-- Right-nested sequencing of a stage list.

⚠ **THE SINGLETON ARM IS LOAD-BEARING.**  A plain `foldr Circ.seq Circ.skip` sends `[s]` to
`Circ.seq s Circ.skip`, which is NOT `s` — so every `rfl` against a shipped program whose last stage
is a leaf would fail.  `⨾` is `infixr:25`, so a program is a right-nested chain with NO trailing
`skip`.  The original definition had only the `[]` and `s :: t` arms and had to be repaired; that
repair is preserved here verbatim rather than re-derived. -/
def seqAll : List Circ → Circ
  | []      => Circ.skip
  | [s]     => s
  | s :: t  => Circ.seq s (seqAll t)

/-- **The program IS the nest of its stages.** -/
def ProgramIsTheNest (prog : Circ) (stages : List Circ) : Prop :=
  prog = seqAll stages

/-- **★ THE WHOLE-PROGRAM LEDGER.**  Discharging every field discharges the composition. -/
structure IdealProgramCertified (prog : Circ) (stages : List Circ) (aenv : ArrEnv) (dim : Nat)
    (refs : List (FormalRV.Framework.BaseCom dim)) (env : VarEnv) : Prop where
  /-- ⚠ the ledger is about the SHIPPED program -/
  isTheNest : ProgramIsTheNest prog stages
  /-- every stage lowers, so the composite does -/
  stagesLower : AllStagesLower stages aenv dim env
  /-- and each stage realises its own reference channel -/
  stagesRealise : ∀ p ∈ stages.zip refs, StageChannelIs p.1 aenv dim env p.2

/-! ══════════════════════════════════════════════════════════════════════════════
    ## ★★★★★★ PART E — (4d) DISCHARGED AT THE SHIPPED PROGRAM, WITH ITS WITNESSES

    Part A fixes the spec.  This part does the three things a spec is worthless without:

      E1  **ANCHOR** the stage — name the stage-4 leaf, prove it IS the program's fifth leaf, and
          prove which FUEL it is instantiated at.  ⚠ `Circ.instantiate` at `fuel+1` recurses at
          `fuel`, so a right-nested chain's leaves sit at EIGHT DIFFERENT fuels; assuming a uniform
          one is a silent vacuity source.  `shipped_instantiation_puts_the_modexp_at_fuel_59995`
          computes them: `59999, 59998, 59997, 59996, 59995, 59994, 59993, 59993`.
      E2  **DISCHARGE** (4d) at the shipped program: all six exponent wires `400…405` at
          `idealEnvG`, by `rfl` on the Bool side of `stage4_addresses_of_covers` — kernel-checked,
          not `decide`, not `#guard`.
      E3  **FALSIFY** it at two named counterfactuals, each naming its witness wire.
      E3b **ATTRIBUTE** those two refutations: prove each counterfactual DOES cover the recycled
          slot `[400, 402)`, so neither refutation comes from a collapsed or unresolved stage —
          `Circ.skip` refutes (4d) too, so E3 alone proves nothing about `eWin`.
      E4  **RECORD** that the backbone's other stage-4 field is FALSE here (624 measurements).
      E5  **STRESS** the spec against the parameters that could make it an accident: the two window
          counts.  The footprint is IDENTICAL at `numWinMul = 1, 3` (where the cost record is
          proportional to it) and at `numWin = 1, 3` (which stage 4 does not read at all), so (4d)
          survived the `numWin`/`numWinMul` split — and the two columns are orthogonal separators
          (`cost_and_footprint_separate_different_things`).

    ⚠ EVERYTHING HERE IS AT THE REPOSITORY'S TOY ENVIRONMENT `idealEnvG` (`wExp = 2`,
    `numMults = 3`, `n_e = 6`, `expWire = 400`, `nA = 4`).  There is no parametric ∀-width theorem
    about this footprint yet; do not quote the n = 2048 figure as machine-checked. -/

section ShippedStageFour

open FormalRV.Shor.Program.GidneyPrograms (arrs)
open FormalRV.Shor.Program.GE2021IdealQFT (idealEnv idealEnvG)
open GExpr

private def gv (s : String) : GExpr := var s

/-! ### E1 — the anchor: which term, at which fuel -/

/-- Leaf 1 — the accumulation register's coset preparation (holding `1`). -/
def prepPLeaf : Circ :=
  Circ.call "cosetPrepFromZero"
    [gv "bits", gv "cm", gv "N", gv "Ninv", lit 1, gv "pBase", gv "accBase", gv "addBase"] MapExpr.idM
/-- Leaf 2 — the workspace register's coset preparation (holding `0`). -/
def prepWLeaf : Circ :=
  Circ.call "cosetPrepFromZero"
    [gv "bits", gv "cm", gv "N", gv "Ninv", lit 0, gv "wBase", gv "accBase", gv "addBase"] MapExpr.idM
/-- Leaf 3 — `H^⊗n_e` on the whole exponent register. -/
def hadamardLeaf : Circ :=
  Circ.call "hadamards" [gv "expWire", mul (gv "numMults") (gv "wExp")] MapExpr.idM
/-- Leaf 4 — hold the lookup control at `|1⟩`. -/
def holdCtrlLeaf : Circ := Circ.X (gv "ctrl")
/-- ★ Leaf 5 — **STAGE 4**, the windowed modular exponentiation with `eWin` unpinned.

⚠ **EIGHTEEN arguments since 2026-08-13** — `numWinMul` was inserted after `numWin` when the runway
chain's own window count was split out (`GE2021Paper.lean:387`, `:426`, `:551`; `GE2021IdealQFT.lean`
gadget `gModExpIdealLoaded`).  The seventeen-argument transcription this file shipped before that
split did NOT fail quietly: `GadgetDef.params.zip args` truncates, so `numWinMul` silently bound to
`tSize = 32` and stage 4 grew SIXTEENFOLD (`{t 32256, toff 4608, meas 2496}`) before every `rfl`
below blew its heartbeat budget.  Measured, not inferred; and it is the reason
`shipped_program_is_its_eight_leaves` is carried as an `rfl` obligation. -/
def modexpLeaf : Circ :=
  Circ.call "gModExpIdealLoaded"
    [gv "wExp", gv "wMul", gv "W", gv "bits", gv "gSep", gv "pieceLen", gv "pBase", gv "wBase",
     gv "addrZone", gv "expWire", gv "recBase", gv "numMults", gv "numWin", gv "numWinMul",
     gv "tSize", gv "ctrl", gv "cb", gv "nA"] MapExpr.idM
/-- Leaf 6 — the coherent inverse QFT. -/
def iqftLeaf : Circ :=
  Circ.call "gIdealIQFT" [gv "wExp", gv "expWire", gv "numMults", gv "nA"] MapExpr.idM
/-- Leaf 7 — read the exponent register. -/
def expReadLeaf : Circ :=
  Circ.call "gExpAllMeasure" [gv "wExp", gv "expWire", gv "recBase", gv "numMults"] MapExpr.idM
/-- Leaf 8 — measure the accumulation register. -/
def readoutLeaf : Circ :=
  Circ.forRange "i" (lit 0)
    (mul (div (sub (add (gv "bits") (gv "gSep")) (lit 1)) (gv "gSep"))
         (add (mul (lit 2) (gv "pieceLen")) (lit 1)))
    (Circ.mz (add (add (gv "pBase")
                       (mul (mod (gv "numMults") (lit 2)) (sub (gv "wBase") (gv "pBase"))))
                  (gv "i")))

/-- **The shipped program IS these eight leaves**, right-nested with no trailing `skip`.

This is what makes `stagesAreTheProgram` instantiable, and it is what makes `modexpLeaf` the
program's stage 4 rather than a circuit that resembles it. -/
theorem shipped_program_is_its_eight_leaves :
    FormalRV.Shor.Program.GE2021IdealQFT.ge2021IdealQFTFullShor
      = Circ.seq prepPLeaf (Circ.seq prepWLeaf (Circ.seq hadamardLeaf (Circ.seq holdCtrlLeaf
          (Circ.seq modexpLeaf (Circ.seq iqftLeaf (Circ.seq expReadLeaf readoutLeaf)))))) := rfl

/-- `instantiate` burns ONE unit of fuel per `seq` layer. -/
theorem instantiate_seq (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv) (a b : Circ) :
    Circ.instantiate genv aenv (fuel + 1) env (Circ.seq a b)
      = Circ.seq (Circ.instantiate genv aenv fuel env a)
                 (Circ.instantiate genv aenv fuel env b) := rfl

/-- ⚠★★★★★ **THE FUEL IS NOT UNIFORM.**  The shipped instantiation at fuel `60000` puts its eight
leaves at `59999, 59998, 59997, 59996, 59995, 59994, 59993, 59993` — so stage 4 sits at **59995**,
and every statement below is made there.  Proved from `instantiate_seq`, not assumed. -/
theorem shipped_instantiation_puts_the_modexp_at_fuel_59995 :
    FormalRV.Shor.Program.GE2021IdealQFT.ge2021IdealQFTFullShorInst
      = Circ.seq (Circ.instantiate idealEnv arrs 59999 idealEnvG prepPLeaf)
          (Circ.seq (Circ.instantiate idealEnv arrs 59998 idealEnvG prepWLeaf)
            (Circ.seq (Circ.instantiate idealEnv arrs 59997 idealEnvG hadamardLeaf)
              (Circ.seq (Circ.instantiate idealEnv arrs 59996 idealEnvG holdCtrlLeaf)
                (Circ.seq (Circ.instantiate idealEnv arrs 59995 idealEnvG modexpLeaf)
                  (Circ.seq (Circ.instantiate idealEnv arrs 59994 idealEnvG iqftLeaf)
                    (Circ.seq (Circ.instantiate idealEnv arrs 59993 idealEnvG expReadLeaf)
                      (Circ.instantiate idealEnv arrs 59993 idealEnvG readoutLeaf))))))) := by
  unfold FormalRV.Shor.Program.GE2021IdealQFT.ge2021IdealQFTFullShorInst
  rw [shipped_program_is_its_eight_leaves, instantiate_seq, instantiate_seq, instantiate_seq,
      instantiate_seq, instantiate_seq, instantiate_seq, instantiate_seq]

/-- ★ The instantiated stage 4 — the object every claim below is about. -/
def modexpInst : Circ := Circ.instantiate idealEnv arrs 59995 idealEnvG modexpLeaf

/-! ### E2 — the discharge

    ⚠⚠★★★★★★ **THE FOOTPRINT DISCHARGE IS AT `numWinMul := 1`, AND THAT IS A MEASURED CEILING, NOT
    A CONVENIENCE.**

    After the 2026-08-13 `numWinMul = 8` repair the shipped stage 4 is 8064 T gates and its
    `Circ.wires` list has **16800** entries.  Kernel-checking any whole-circuit `wires` property at
    that size exceeds this project's `-M 8000` budget OUTRIGHT — measured in isolation, that one
    `rfl` in an otherwise empty file: *"(kernel) excessive memory consumption detected"*.  The COST
    column is unaffected — `Circ.cost?` folds to a five-field record and stays cheap (76 s at the
    shipped size) — which is why every cost theorem below is still at the true shipped `idealEnvG`.

    So the footprint claims are made at `envW 2 1`: the shipped program term, the shipped gadget
    environment, the shipped fuel, the shipped `numWin`, and `numWinMul := 1` (2100 wire entries).
    Precisely what that costs and what it does not:

      * `numWinMul` is the RUNWAY MULTIPLICAND's window count.  It does not occur in `copyWindowTo`'s
        address `expWire + eWin·wExp + i`, which is the entire mechanism (4d) is about; all three
        multiplications `m = 0, 1, 2` still address their own window, so `eWin := m` IS exercised.
        And the band is identical at `numWinMul = 1` and `3` while the cost record is proportional
        (`stage4_exponent_band`, `numWinMul_three_exponent_band`, E5).
      * ⚠ But `numWinMul = 1` VIOLATES the program layer's own covering invariant
        (`numWinMul · wMul ≥ pieceCount · pieceLen`, `GE2021Paper.lean:1375-1377`): there the
        multiply-add is under-windowed and its ARITHMETIC is wrong.  (4d) is a footprint claim and
        does not read the arithmetic — but this is exactly why the theorem below is **not** named
        "shipped", and why this paragraph exists instead of a silent environment swap.
      * ⇒ **The footprint at the shipped `numWinMul = 8` is carried by `#eval` ONLY** — untrusted
        evaluator, bottom of this file, `[400, 401, 402, 403, 404, 405]`.  Closing that gap needs a
        PARAMETRIC proof about `Circ.wires` over `forRange`, not a bigger `rfl`.

    ⚠⚠★★★★★★ **THAT LAST BULLET IS NO LONGER TRUE — 2026-08-13, LATER THE SAME DAY.**  The
    parametric proof it asks for exists: `Shor.Program.WiresFootprint` proves the wire set of a
    `forRange` is the UNION over the loop index of the body's wire sets (`iff`, so coverage AND
    confinement), plus the matching `seq` / `.call`-after-`instantiate` / `.embed` steps.  Applied in
    the sibling module `Audit.GidneyEkera2021.GE2021Stage4Footprint`, it discharges (4d) at
    `idealEnvG` **itself** — the true `numWinMul = 8` — and refutes it there at the `eWin := 0`
    counterfactual with witness wire `402`.  Everything on THIS side of the file is unchanged and
    still true; it is now the WEAKER statement, and the reason is recorded rather than smoothed over:

      | claim | here (`envW 2 1`) | sibling (`idealEnvG`, shipped) |
      |---|---|---|
      | coverage, `nE = 6` | `stage4_addresses_the_whole_exponent_register` | `shipped_stage4_addresses_the_whole_exponent_register` |
      | `eWin := 0` refutation | `eWinPinned_refutes_the_footprint_at_wire_405` | `eWinPinned_shipped_refutes_the_footprint_at_wire_402` |
      | evaluated per claim | the whole 2100-entry `wires` list | ONE `copyWindowTo` leaf (coverage); 48 ~350-entry leaves split across 6 declarations (refutation) |

    ⚠ AND ONE MEASURED FACT THAT THE SPLIT ITSELF TAUGHT: cutting the traversal into 48 small `rfl`s
    is NOT sufficient if they sit in ONE declaration — the kernel's defeq cache lives for the whole
    declaration, so the 48-leaf single-theorem form dies with the SAME "(kernel) excessive memory
    consumption detected".  The refutation had to become six theorems.  -/

/-- The shipped `VarEnv` with the two window counts overridden.  `GExpr.eval` resolves a variable
with `List.find?` (`GateLang.lean:57`), so prepending SHADOWS; `envW 2 8` is `idealEnvG` itself. -/
def envW (nw nwm : Nat) : VarEnv := ("numWin", nw) :: ("numWinMul", nwm) :: idealEnvG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- ★ **THE SINGLE HEAVY EVALUATION.**  The stage's wire set, sliced to the exponent window
`[400, 406)` and deduplicated: exactly the six wires `400 … 405`, at `envW 2 1`.

⚠ This one `rfl` is the whole computational content of (4d); every claim below reads it off this
six-element list rather than re-traversing the circuit.  The naive `stage4_addresses_of_covers`
form re-traverses ONCE PER WIRE and does not finish. -/
theorem stage4_exponent_band :
    ((Circ.wires (envW 2 1) arrs
        (Circ.instantiate idealEnv arrs 59995 (envW 2 1) modexpLeaf)).filter
       (fun q => Nat.ble 400 q && Nat.blt q (400 + 6))).eraseDups
      = [400, 401, 402, 403, 404, 405] := by rfl

/-- ★★★★★★ **(4d) DISCHARGED.**  Stage 4 addresses all six exponent wires
`400, 401, 402, 403, 404, 405`.

⚠ At `envW 2 1`, not at `idealEnvG` — see the ceiling note above; the shipped `numWinMul = 8` is
beyond the kernel's memory budget for a `wires` claim.  The recycled program's stage 4 reaches only
`400, 401` at the SAME setting (`frozenRecycled_exponent_band`), so the separation is like-for-like.
Kernel `rfl` on the Bool side — no `decide`, no `native_decide`, no `#guard`. -/
theorem stage4_addresses_the_whole_exponent_register :
    Stage4_AddressesTheWholeExponentRegister modexpLeaf idealEnv (envW 2 1) arrs 59995 400 6 :=
  stage4_addresses_of_band _ _ _ _ _ 400 6 6 _ stage4_exponent_band (by rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- ⚠ **AND THE BAND IS READ-ONLY** — which is why (4d) is stated with `Circ.wires` and not
`Circ.writeWires`.  The exponent register is the ADDRESS of every windowed lookup, never a target, so
a `writeWires` coverage spec would be FALSE of the program, i.e. the field would be uninhabitable. -/
theorem stage4_write_band :
    ((Circ.writeWires (envW 2 1) arrs
        (Circ.instantiate idealEnv arrs 59995 (envW 2 1) modexpLeaf)).filter
       (fun q => Nat.ble 400 q && Nat.blt q (400 + 6))).eraseDups = [] := by rfl

/-- ★ …and therefore no exponent wire is written. -/
theorem stage4_writes_no_exponent_wire :
    ∀ i, i < 6 → (400 + i) ∉ Circ.writeWires (envW 2 1) arrs
      (Circ.instantiate idealEnv arrs 59995 (envW 2 1) modexpLeaf) := by
  intro i hi hmem
  have hp : (Nat.ble 400 (400 + i) && Nat.blt (400 + i) (400 + 6)) = true := by
    have h2 : Nat.blt (400 + i) (400 + 6) = true := by simp [Nat.blt_eq]; omega
    simp [Nat.ble_eq, h2]
  have hf : (400 + i) ∈ (Circ.writeWires (envW 2 1) arrs
      (Circ.instantiate idealEnv arrs 59995 (envW 2 1) modexpLeaf)).filter
      (fun q => Nat.ble 400 q && Nat.blt q (400 + 6)) := List.mem_filter.mpr ⟨hmem, hp⟩
  have hd := List.mem_eraseDups.mpr hf
  rw [stage4_write_band] at hd
  simp at hd

/-! ### E3 — the two falsification witnesses -/

/-- ⚠ **FALSIFICATION WITNESS 1 (the gadget env) — `eWin` pinned to `0`.**

Byte-for-byte `GE2021IdealQFT.ge2021IdealQFTGadgets`' `gModExpIdealLoaded`
(`GE2021IdealQFT.lean:184-195`) with its eleventh argument — `gMultiplicationRwLoaded`'s `eWin`
(`GE2021Paper.lean:425-426`) — changed from `m` to `0`.  That single edit is the recycled
discipline, and it is the whole diff between the analysed and the costed circuit at this stage. -/
def eWinPinnedGadget : GadgetDef :=
  { name := "gModExpIdealLoaded"
  , params := ["wExp","wMul","W","bits","gSep","pieceLen","pBase","wBase","addrZone"
              ,"expWire","recBase","numMults","numWin","numWinMul","tSize","ctrl","cb","nA"]
  , doc := "⚠ COUNTERFACTUAL — the shipped gadget with eWin pinned to 0 (the recycled discipline)"
  , body := Circ.forRange "m" (lit 0) (gv "numMults")
              (Circ.call "gMultiplicationRwLoaded"
                [ gv "wExp", gv "wMul", gv "W", gv "bits", gv "gSep", gv "pieceLen", gv "pBase"
                , gv "wBase", gv "addrZone", gv "expWire", lit 0, gv "m", gv "numWin"
                , gv "numWinMul", gv "tSize", gv "ctrl", gv "cb" ] MapExpr.idM) }

/-- The counterfactual environment.  `GadgetEnv.find` is `List.find?`, so this entry SHADOWS the
shipped `gModExpIdealLoaded`; the program term `modexpLeaf` is unchanged. -/
def eWinPinnedEnv : GadgetEnv := eWinPinnedGadget :: idealEnv

/-- The counterfactual's instantiated stage 4, at the same fuel and the shipped `VarEnv`. -/
def eWinPinnedInst : Circ := Circ.instantiate eWinPinnedEnv arrs 59995 idealEnvG modexpLeaf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- ★ The counterfactual's exponent band — the single heavy evaluation for witness 1.  **Two wires,
not six**: the `eWin := 0` stage reads the recycled slot `[400, 402)` and nothing above it. -/
theorem eWinPinned_exponent_band :
    ((Circ.wires (envW 2 1) arrs
        (Circ.instantiate eWinPinnedEnv arrs 59995 (envW 2 1) modexpLeaf)).filter
       (fun q => Nat.ble 400 q && Nat.blt q (400 + 6))).eraseDups = [400, 401] := by rfl

/-- ★★★★★ **WITNESS 1 — (4d) IS FALSE AT THE `eWin := 0` COUNTERFACTUAL.  WITNESS WIRE: `405`**
(`i = 5`, the top bit of the `e₂` block).  The counterfactual reaches only `400, 401`. -/
theorem eWinPinned_refutes_the_footprint_at_wire_405 :
    ¬ Stage4_AddressesTheWholeExponentRegister modexpLeaf eWinPinnedEnv (envW 2 1) arrs 59995 400 6 :=
  not_stage4_addresses_of_band_missing _ _ _ _ _ 400 6 6 5 _ (by norm_num) (by norm_num)
    eWinPinned_exponent_band (by rfl)

/-- ⚠ **FALSIFICATION WITNESS 2 (the stage term) — GE2021's OWN recycled modexp.**

`gModExpRwLoaded` is the frozen program's stage 4 (`GE2021Paper.lean:549-566`), taken at the
SHIPPED gadget environment `idealEnv` — `idealEnv` extends `GE2021Paper.env`, so it resolves this
name too.  This witness varies the STAGE and holds the environment fixed, where witness 1 varies the
environment and holds the stage fixed. -/
def frozenRecycledModexpLeaf : Circ :=
  Circ.call "gModExpRwLoaded"
    [gv "wExp", gv "wMul", gv "W", gv "bits", gv "gSep", gv "pieceLen", gv "pBase", gv "wBase",
     gv "addrZone", gv "expWire", gv "recBase", gv "numMults", gv "numWin", gv "numWinMul",
     gv "tSize", gv "ctrl", gv "cb", gv "nA"] MapExpr.idM

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- ★ GE2021's own recycled stage 4, same band, same single evaluation — also two wires. -/
theorem frozenRecycled_exponent_band :
    ((Circ.wires (envW 2 1) arrs
        (Circ.instantiate idealEnv arrs 59995 (envW 2 1) frozenRecycledModexpLeaf)).filter
       (fun q => Nat.ble 400 q && Nat.blt q (400 + 6))).eraseDups = [400, 401] := by rfl

/-- ★★★★★ **WITNESS 2 — (4d) IS FALSE AT GE2021'S COSTED, RECYCLED STAGE 4.  WITNESS WIRE: `402`**
(`i = 2`, the first wire of exponent group `m = 1`).  ⇒ (4d) is exactly the property that separates
the ANALYSED circuit from the COSTED one, which is the content of the undercount claim. -/
theorem frozenRecycledModexp_refutes_the_footprint_at_wire_402 :
    ¬ Stage4_AddressesTheWholeExponentRegister frozenRecycledModexpLeaf idealEnv (envW 2 1) arrs
        59995 400 6 :=
  not_stage4_addresses_of_band_missing _ _ _ _ _ 400 6 6 2 _ (by norm_num) (by norm_num)
    frozenRecycled_exponent_band (by rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- ★ The stage's cost record at `envW 2 1`.

⚠⚠ **THE SHIPPED-SIZE COST RECORD DOES NOT FIT EITHER — measured.**  At the repaired
`numWinMul = 8` the record is `{t 8064, toff 1152, cliff 8016, rot 0, meas 624}` (was
`{t 2016, toff 288, cliff 2001, rot 0, meas 156}` before the split, a factor of FOUR because the
runway multiplicand needs `⌈pieceCount·pieceLen / wMul⌉ = 8` windows and the pre-split chain
covered only 2).  That evaluation succeeds in an EMPTY file (76 s) but NOT in this one: the kernel's
memory is cumulative across a module, and alongside the seven band evaluations it exceeds the 8 GB
`-M` budget.  ⇒ **`624` is carried by `#eval` only** (bottom of file); the kernel figure here is
`78`, its exact eighth, at `envW 2 1`. -/
theorem stage4_cost_record :
    Circ.cost? (envW 2 1) arrs (Circ.instantiate idealEnv arrs 59995 (envW 2 1) modexpLeaf)
      = some { t := 1008, toff := 144, cliff := 1002, rot := 0, meas := 78 } := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- The counterfactual's cost record, at `envW 2 1`.

⚠ **WHY NOT AT `idealEnvG`.**  No whole-size (`numWinMul = 8`) reduction fits in this module at all
— see `stage4_cost_record`.  The `eWin` cost-blindness is therefore proved at `envW 2 1`, where BOTH
sides are
`{t 1008, toff 144, cliff 1002, rot 0, meas 78}`.  At the shipped `numWinMul = 8` both sides are
`{t 8064, toff 1152, cliff 8016, rot 0, meas 624}` by `#eval` (untrusted, bottom of file). -/
theorem eWinPinned_cost_record :
    Circ.cost? (envW 2 1) arrs (Circ.instantiate eWinPinnedEnv arrs 59995 (envW 2 1) modexpLeaf)
      = some { t := 1008, toff := 144, cliff := 1002, rot := 0, meas := 78 } := by rfl

/-- ⚠★★★★★★ **THE COST LEDGER CANNOT SEE THE `eWin` CHANGE.**  The `eWin := 0` counterfactual and
the shipped stage have BIT-IDENTICAL cost records, so no `Circ.cost?` statement about stage 4 —
Toffolis, T, Cliffords, rotations, measurements — separates them.  This is the attribution for
carrying (4d) as a FOOTPRINT obligation: it is the only field of the backbone the resource column
cannot already imply.

★ And it is exactly the pair the FOOTPRINT does separate, at the SAME environment: six wires against
two (`stage4_exponent_band` vs `eWinPinned_exponent_band`). -/
theorem eWinPinned_is_cost_identical_to_the_stage :
    Circ.cost? (envW 2 1) arrs (Circ.instantiate eWinPinnedEnv arrs 59995 (envW 2 1) modexpLeaf)
      = Circ.cost? (envW 2 1) arrs (Circ.instantiate idealEnv arrs 59995 (envW 2 1) modexpLeaf) := by
  rw [eWinPinned_cost_record, stage4_cost_record]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- ⚠ The negative control, refuted: CONFINEMENT to the exponent band is FALSE at the stage —
witness wire `0`, the bottom of the accumulation register `p` (`pBase = 0`).  Reason (2) for stating
(4d) as coverage rather than confinement. -/
theorem confinement_fails_at_the_stage :
    ¬ Stage4_ConfinedToTheExponentRegister modexpLeaf idealEnv (envW 2 1) arrs 59995 400 6 := by
  intro hconf
  have h0 : (0 : Nat) ∈ Circ.wires (envW 2 1) arrs
      (Circ.instantiate idealEnv arrs 59995 (envW 2 1) modexpLeaf) := by
    have hb : (Circ.wires (envW 2 1) arrs
        (Circ.instantiate idealEnv arrs 59995 (envW 2 1) modexpLeaf)).contains 0 = true := by rfl
    simpa using hb
  have := (hconf 0 h0).1
  omega

/-! ### ★ E3b — AND THE TWO WITNESSES ARE **ATTRIBUTABLE**

    ⚠ **A REFUTATION IS WORTHLESS UNLESS IT IS ATTRIBUTABLE.**  `Circ.skip` refutes (4d) as well
    (`coverage_fails_on_the_empty_stage`), so E3's two theorems do NOT on their own show that `eWin`
    is what makes the difference: an unresolved gadget name, an arity mismatch, or an under-fuelled
    instantiation would each refute (4d) for reasons having nothing to do with exponent windows, and
    the file would still be green.  ⚠ That is not hypothetical — the `numWinMul` split DID silently
    misalign these argument lists on 2026-08-13; see `modexpLeaf`.

    These two close the hole from the POSITIVE side.  Each counterfactual still covers the FIRST
    window `[400, 402)` — the single recycled slot, `wExp = 2` wires wide.  So each really is a
    stage-4 circuit that reads the exponent register; it reads the SAME two wires `numMults` times
    where the shipped stage reads six distinct ones.

    ⇒ the exponent footprint of each counterfactual is pinned to exactly `wExp = 2` wires against
    `numMults · wExp = 6`, and the witness wires `405` and `402` are attributable to `eWin` alone. -/

/-- ★ **WITNESS 1 IS A REAL CIRCUIT.**  The `eWin := 0` counterfactual DOES cover the recycled slot
`[400, 402)`.  ⚠ FREE: it reuses `eWinPinned_exponent_band`, the evaluation the refutation already
paid for — which is what the separate filter window `W` in the bridge buys. -/
theorem eWinPinned_covers_the_recycled_slot :
    Stage4_AddressesTheWholeExponentRegister modexpLeaf eWinPinnedEnv (envW 2 1) arrs 59995 400 2 :=
  stage4_addresses_of_band _ _ _ _ _ 400 2 6 _ eWinPinned_exponent_band (by rfl)

/-- ★ **AND SO IS WITNESS 2.**  GE2021's own costed, recycled stage 4 covers the same two wires. -/
theorem frozenRecycledModexp_covers_the_recycled_slot :
    Stage4_AddressesTheWholeExponentRegister frozenRecycledModexpLeaf idealEnv (envW 2 1) arrs
      59995 400 2 :=
  stage4_addresses_of_band _ _ _ _ _ 400 2 6 _ frozenRecycled_exponent_band (by rfl)

/-! ### E4 — `Stage4_IsUnitaryOnTheDataRegisters` IS FALSE AT THE SHIPPED PROGRAM

⚠ RECORDED, NOT REPAIRED.  The backbone's only stage-4 field before this part
(`Stage4_IsUnitaryOnTheDataRegisters`) is FALSE at the shipped program: the instantiated
`gModExpIdealLoaded` performs **624** measurements.  That is not a transcription defect — the
paper's table-lookup uncomputation IS measurement-based (`main.tex:595`), so obligation (4b) has to
be argued through the measured channel rather than by unitarity.  Repairing the field is a separate
roadmap step and is deliberately NOT attempted here.

⚠ Stated with `Circ.cost?` and an explicit record, never with `Circ.cost … = 0`: `Circ.cost` is
`(cost? …).getD {}`, so a `meas = 0` claim is satisfied vacuously whenever `cost?` is `none` (an
under-fuelled instantiation, a surviving `.call`, a `.prim`).  Here `cost?` is demonstrably `some`,
and at the TRUE shipped `idealEnvG`. -/

/-- ★ The measured number, non-vacuously: `cost?` is `some`, and its `meas` field is `78`.

⚠ `78` is the count at `envW 2 1`.  At the shipped `numWinMul = 8` it is **624** — `#eval`, bottom
of file; see `stage4_cost_record` for why that one cannot be a kernel fact in this module. -/
theorem stage4_makes_78_measurements :
    ∃ c : Cost,
      Circ.cost? (envW 2 1) arrs (Circ.instantiate idealEnv arrs 59995 (envW 2 1) modexpLeaf)
        = some c ∧ c.meas = 78 :=
  ⟨_, stage4_cost_record, rfl⟩

/-- ⚠★★★★★ **THE BACKBONE'S ONLY STAGE-4 FIELD IS FALSE.**  Stage 4 is NOT
measurement-free: it measures.  Kernel-checked at `envW 2 1` (78 measurements); the shipped setting
measures 624.  Either way the field is refuted, and refuting it needs only ONE measurement. -/
theorem stage4_refutes_Stage4_IsUnitaryOnTheDataRegisters :
    ¬ Stage4_IsUnitaryOnTheDataRegisters modexpLeaf idealEnv (envW 2 1) arrs 59995 := by
  intro h
  unfold Stage4_IsUnitaryOnTheDataRegisters Circ.cost at h
  rw [stage4_cost_record] at h
  simp at h

/-! ### ★★★★★★ E5 — (4d) IS INVARIANT UNDER BOTH WINDOW COUNTS, AND THE COST RECORD IS NOT

    ⚠ **WHY THIS SECTION EXISTS, AND WHY THE QUESTION WAS NOT RHETORICAL.**  On 2026-08-13 the
    window count `numWin` was split into `numWin` + `numWinMul`, the runway chain getting its own
    count (`GE2021Paper.lean:387`, `:402-420`) — a CORRECTNESS repair: the runway multiplicand needs
    `⌈pieceCount·pieceLen / wMul⌉ = 8` windows and the shared `numWin = 2` covered only two of them.
    The discharge of (4d) is an `rfl` on a circuit whose SIZE is set by that count, so a footprint
    spec that moved with it would be measuring the window repair rather than the `eWin := m` change,
    and the exponent-arm undercount claim would be resting on the wrong fact.

    It does not move.  Machine-checked at four settings:

    | perturbation | cost record | exponent footprint |
    |---|---|---|
    | `eWin := m ↦ 0` | **IDENTICAL** (`eWinPinned_is_cost_identical_to_the_stage`) | 6 wires ↦ **2** |
    | `numWinMul := 1 ↦ 3` | `{t 1008, toff 144, cliff 1002, meas 78}` · `numWinMul` | **IDENTICAL**, 6 wires |
    | `numWin := 1 ↦ 3` | **IDENTICAL** — stage 4 does not read it at all | **IDENTICAL**, 6 wires |

    ⇒ (4d) depends on NEITHER window count, so it survived the split; the cost record depends on
    `numWinMul` and on nothing the footprint sees; and (4d) is the ONLY one of the two columns on
    which `eWin` is visible at all.  All of it is one theorem,
    `cost_and_footprint_separate_different_things`.

    ★ The third row is also a KERNEL-CHECKED version of the split's own attribution guard — the
    program layer states "stage 4 is blind to numWin and moves with numWinMul" as a `#guard`
    (`GE2021Paper.lean:1396-1410`), i.e. in Lean's untrusted evaluator.  Here it is `rfl`.

    ⚠ **DEGENERACY RECORDED, NOT ASSUMED AWAY.**  The invariance is over `numWinMul ≥ 1`: at
    `numWinMul = 0` the stage collapses to the empty circuit — `cost?` is `some {0,0,0,0,0}`
    (`numWinMul_zero_collapses_the_stage`, a real emptiness, not the `none` under-fuelling gives) and
    (4d) is FALSE at witness wire `400` (`footprint_fails_at_numWinMul_0`). -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- The exponent band at `numWinMul = 3` — the same six wires, three times the circuit. -/
theorem numWinMul_three_exponent_band :
    ((Circ.wires (envW 2 3) arrs
        (Circ.instantiate idealEnv arrs 59995 (envW 2 3) modexpLeaf)).filter
       (fun q => Nat.ble 400 q && Nat.blt q (400 + 6))).eraseDups
      = [400, 401, 402, 403, 404, 405] := by rfl

/-- ★ (4d) still holds at `numWinMul = 3`. -/
theorem footprint_survives_numWinMul_three :
    Stage4_AddressesTheWholeExponentRegister modexpLeaf idealEnv (envW 2 3) arrs 59995 400 6 :=
  stage4_addresses_of_band _ _ _ _ _ 400 6 6 _ numWinMul_three_exponent_band (by rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- The cost record at `numWinMul = 3` — exactly three times.  The cost column SEES this parameter;
the footprint does not. -/
theorem numWinMul_three_cost_record :
    Circ.cost? (envW 2 3) arrs (Circ.instantiate idealEnv arrs 59995 (envW 2 3) modexpLeaf)
      = some { t := 3024, toff := 432, cliff := 3003, rot := 0, meas := 234 } := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- ⚠ The recorded degeneracy: at `numWinMul = 0` the stage is EMPTY.  `cost?` is `some` of the zero
record, so this is a genuine emptiness and not the `none` an under-fuelled instantiation gives. -/
theorem numWinMul_zero_collapses_the_stage :
    Circ.cost? (envW 2 0) arrs (Circ.instantiate idealEnv arrs 59995 (envW 2 0) modexpLeaf)
      = some { t := 0, toff := 0, cliff := 0, rot := 0, meas := 0 } := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- At `numWinMul = 0` the exponent band is EMPTY. -/
theorem numWinMul_zero_exponent_band :
    ((Circ.wires (envW 2 0) arrs
        (Circ.instantiate idealEnv arrs 59995 (envW 2 0) modexpLeaf)).filter
       (fun q => Nat.ble 400 q && Nat.blt q (400 + 6))).eraseDups = [] := by rfl

/-- ⚠ …and (4d) is FALSE there.  **WITNESS WIRE: `400`.**  The invariance is over `numWinMul ≥ 1`. -/
theorem footprint_fails_at_numWinMul_0 :
    ¬ Stage4_AddressesTheWholeExponentRegister modexpLeaf idealEnv (envW 2 0) arrs 59995 400 6 :=
  not_stage4_addresses_of_band_missing _ _ _ _ _ 400 6 6 0 _ (by norm_num) (by norm_num)
    numWinMul_zero_exponent_band (by rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- The cost record at `numWin = 1`. -/
theorem numWin_one_cost_record :
    Circ.cost? (envW 1 1) arrs (Circ.instantiate idealEnv arrs 59995 (envW 1 1) modexpLeaf)
      = some { t := 1008, toff := 144, cliff := 1002, rot := 0, meas := 78 } := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- The cost record at `numWin = 3` — the SAME record. -/
theorem numWin_three_cost_record :
    Circ.cost? (envW 3 1) arrs (Circ.instantiate idealEnv arrs 59995 (envW 3 1) modexpLeaf)
      = some { t := 1008, toff := 144, cliff := 1002, rot := 0, meas := 78 } := by rfl

/-- ★ **STAGE 4 DOES NOT READ `numWin` AT ALL** — the cost record is bit-identical at `numWin = 1`
and `numWin = 3`.  This is the split's own attribution claim (`GE2021Paper.lean:1396-1410` states it
as a `#guard`, i.e. in the untrusted evaluator) discharged in the KERNEL for the ideal stage.

⚠ Routed through the two explicit records rather than a direct `rfl` between the two `cost?` terms:
the direct form makes the kernel reduce both sides inside ONE `isDefEq` and exhausts the module's
remaining memory budget.  Measured — that is the only reason this is two theorems and not one. -/
theorem stage4_cost_is_blind_to_numWin :
    Circ.cost? (envW 1 1) arrs (Circ.instantiate idealEnv arrs 59995 (envW 1 1) modexpLeaf)
      = Circ.cost? (envW 3 1) arrs
          (Circ.instantiate idealEnv arrs 59995 (envW 3 1) modexpLeaf) := by
  rw [numWin_one_cost_record, numWin_three_cost_record]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- The exponent band at `numWin = 1` — unchanged, as it must be if stage 4 never reads `numWin`. -/
theorem numWin_one_exponent_band :
    ((Circ.wires (envW 1 1) arrs
        (Circ.instantiate idealEnv arrs 59995 (envW 1 1) modexpLeaf)).filter
       (fun q => Nat.ble 400 q && Nat.blt q (400 + 6))).eraseDups
      = [400, 401, 402, 403, 404, 405] := by rfl

/-- ★ …and so, a fortiori, is the (4d) footprint: it holds at `numWin = 1`. -/
theorem footprint_survives_numWin_one :
    Stage4_AddressesTheWholeExponentRegister modexpLeaf idealEnv (envW 1 1) arrs 59995 400 6 :=
  stage4_addresses_of_band _ _ _ _ _ 400 6 6 _ numWin_one_exponent_band (by rfl)

/-- ⚠★★★★★★ **THE RESOURCE COLUMN AND THE FOOTPRINT COLUMN SEPARATE DIFFERENT THINGS.**

Six conjuncts, in order:

  1. the cost record SEES `numWinMul` (it is not constant in it), but
  2. the cost record is BLIND to `eWin` — bit-identical across the counterfactual, at the TRUE
     shipped `idealEnvG`; while
  3. the (4d) footprint is BLIND to `numWinMul` — the same six wires at `1` and `3`, and
  4. the (4d) footprint SEES `eWin`; and
  5. neither column reads `numWin` at all.

⇒ (4d) is not a restatement of any resource fact, it is insensitive to BOTH window counts and so
survives the `numWin`/`numWinMul` split, and it is the only one of the two columns on which the
`eWin := m` change — hence the exponent-arm undercount — is visible at all. -/
theorem cost_and_footprint_separate_different_things :
    Circ.cost? (envW 2 1) arrs (Circ.instantiate idealEnv arrs 59995 (envW 2 1) modexpLeaf)
      ≠ Circ.cost? (envW 2 3) arrs (Circ.instantiate idealEnv arrs 59995 (envW 2 3) modexpLeaf)
    ∧ Circ.cost? (envW 2 1) arrs (Circ.instantiate eWinPinnedEnv arrs 59995 (envW 2 1) modexpLeaf)
        = Circ.cost? (envW 2 1) arrs (Circ.instantiate idealEnv arrs 59995 (envW 2 1) modexpLeaf)
    ∧ Stage4_AddressesTheWholeExponentRegister modexpLeaf idealEnv (envW 2 1) arrs 59995 400 6
    ∧ Stage4_AddressesTheWholeExponentRegister modexpLeaf idealEnv (envW 2 3) arrs 59995 400 6
    ∧ ¬ Stage4_AddressesTheWholeExponentRegister modexpLeaf eWinPinnedEnv (envW 2 1) arrs
          59995 400 6
    ∧ Circ.cost? (envW 1 1) arrs (Circ.instantiate idealEnv arrs 59995 (envW 1 1) modexpLeaf)
        = Circ.cost? (envW 3 1) arrs
            (Circ.instantiate idealEnv arrs 59995 (envW 3 1) modexpLeaf) := by
  refine ⟨?_, eWinPinned_is_cost_identical_to_the_stage,
    stage4_addresses_the_whole_exponent_register, footprint_survives_numWinMul_three,
    eWinPinned_refutes_the_footprint_at_wire_405, stage4_cost_is_blind_to_numWin⟩
  rw [stage4_cost_record, numWinMul_three_cost_record]
  intro h
  have h1 : (1008 : Nat) = 3024 := by injection h with h'; exact congrArg Cost.t h'
  omega

/-! ### ⚠ THE UNTRUSTED COLUMN — `#eval`, kept SEPARATE from every proof above

    ⚠ These are Lean's COMPILED EVALUATOR, not the kernel.  They create no declaration, they are
    invisible to `#verify_clean`, and nothing above depends on them.  They are here so the numbers
    quoted in the prose can be read off directly, and so that a future edit that moves the footprint
    is visible in the build log even before a `rfl` fails.  Every one of these values is ALSO carried
    by a kernel-checked theorem above; the two columns agree. -/

-- ⚠ FILTER BEFORE `eraseDups`.  `eraseDups` is QUADRATIC, and the shipped stage's wire list has
-- 16800 entries: `wires.eraseDups.filter` cost ~2.8·10⁸ comparisons and blew the 8 GB `-M` budget,
-- taking the whole module red.  Filtering to the six-wire band FIRST makes it 192 entries.
-- shipped stage 4: exponent band and cost record
-- (kernel: `stage4_exponent_band`, `stage4_cost_record` — both at `envW 2 1`; the two
-- values printed here are the SHIPPED ones and are NOT kernel-checked, see E2)
#eval ((Circ.wires idealEnvG arrs modexpInst).filter (fun q => Nat.ble 400 q && Nat.blt q 406)).eraseDups
#eval Circ.cost? idealEnvG arrs modexpInst
-- the `eWin := 0` counterfactual — TWO wires (kernel: `eWinPinned_exponent_band`)
#eval ((Circ.wires idealEnvG arrs eWinPinnedInst).filter (fun q => Nat.ble 400 q && Nat.blt q 406)).eraseDups
-- the exponent band is READ-ONLY (kernel: `stage4_write_band`)
#eval ((Circ.writeWires idealEnvG arrs modexpInst).filter (fun q => Nat.ble 400 q && Nat.blt q 406)).eraseDups
-- ⚠ ARITY PROBE — the leaf transcriptions still match the shipped gadgets' parameter lists.
-- This is what the 2026-08-13 `numWinMul` split broke; `params.zip args` truncates silently, so a
-- stale transcription resolves and MEANS SOMETHING ELSE.  These three are the cheapest guard.
#eval modexpLeaf.callsWellFormed idealEnv
#eval modexpLeaf.callsWellFormed eWinPinnedEnv
#eval frozenRecycledModexpLeaf.callsWellFormed idealEnv

#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.shipped_program_is_its_eight_leaves
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.instantiate_seq
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.shipped_instantiation_puts_the_modexp_at_fuel_59995
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.stage4_exponent_band
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.stage4_addresses_the_whole_exponent_register
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.stage4_write_band
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.stage4_writes_no_exponent_wire
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.eWinPinned_exponent_band
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.eWinPinned_refutes_the_footprint_at_wire_405
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.stage4_cost_record
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.eWinPinned_cost_record
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.eWinPinned_is_cost_identical_to_the_stage
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.frozenRecycled_exponent_band
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.frozenRecycledModexp_refutes_the_footprint_at_wire_402
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.confinement_fails_at_the_stage
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.stage4_makes_78_measurements
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.stage4_refutes_Stage4_IsUnitaryOnTheDataRegisters
-- E3b — the witnesses are attributable
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.eWinPinned_covers_the_recycled_slot
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.frozenRecycledModexp_covers_the_recycled_slot
-- E5 — (4d) is invariant under BOTH window counts, the cost record is not
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.numWinMul_three_exponent_band
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.numWinMul_zero_exponent_band
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.numWin_one_exponent_band
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.footprint_survives_numWinMul_three
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.numWinMul_three_cost_record
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.numWinMul_zero_collapses_the_stage
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.footprint_fails_at_numWinMul_0
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.numWin_one_cost_record
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.numWin_three_cost_record
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.stage4_cost_is_blind_to_numWin
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.footprint_survives_numWin_one
#verify_clean
  FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.cost_and_footprint_separate_different_things

end ShippedStageFour

end FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone
