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
  | 1 | two `cosetPrepFromZero` | `GE2021IdealQFT:210-215` | `Stage1_IsUnitaryPreparation` ×2 (`prepP`, `prepW` — see the association note on `stagesAreTheProgram`) | open |
  | 2 | `hadamards` — H^⊗n_e | `:220` | `Stage2_FootprintIsTheExponentRegister`, `Stage2_IsUnitary` | open |
  | 3 | `Circ.X ctrl` | `:223` | `Stage3_SetsOnlyTheControlWire` | open |
  | 4 | `gModExpIdealLoaded` | `:225-227` | `Stage4_IsUnitaryOnTheDataRegisters` (+ 4a/4b/4c in prose) | open |
  | 5 | `gIdealIQFT` | `:229` | `Stage5_ReadCertified` (5 fields) | ★ **DISCHARGED** — `BlockComposition.shipped_idealRead_certified` |
  | 6 | `gExpAllMeasure` | `:231` | `Stage6_ActuallyMeasures` | open |
  | 7 | accumulator `mz` fold | `:233-238` | `Stage7_ActuallyMeasures` | open |

  Part B — the 5 parameter-level side conditions.  Part D — the whole-program ledger
  (`IdealProgramCertified`), which is how the per-stage obligations compose into a statement about
  the SHIPPED program.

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
  (`main.tex:528-530`) but ANALYSES an ideal one (`main.tex:533`: *"when we analyze the success
  probabilities … we assume the use of an ideal QFT"*), and the space undercount follows from
  formalising the analysed one: an ideal QFT cannot act on measured-and-reused qubits, so the
  exponent register cannot be excluded from the `3n + 0.002 n lg n` figure.  `n_e = 3m = 1.5n + O(1)`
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

    **WHAT.**  `cosetPrepFromZero` twice (`GE2021IdealQFT.lean:210-215`): the accumulation register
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
def Stage1_IsUnitaryPreparation (cosetPrep : Circ) (env : VarEnv) (aenv : ArrEnv) : Prop :=
  (Circ.cost env aenv cosetPrep).meas = 0

/-! ══════════════════════════════════════════════════════════════════════════════
    ## STAGE 2 — THE IDEAL QFT, PART ONE:  H^⊗n_e  ON THE WHOLE EXPONENT REGISTER

    ★ **This is the parallel-Hadamard example, verbatim.**

    **WHAT.**  `gc "hadamards" [expWire, numMults · wExp]` (`GE2021IdealQFT.lean:220`) — the library
    gadget `hadamards` (`GidneyPrograms.lean:73-75`), a `for` loop applying `H` to each of the
    `n_e = numMults · wExp` exponent wires.

    **WHY (paper, `main.tex:482` and `:1011-1012`).**  Ekerå–Håstad period-finding runs against
    `f(e₁,e₂) = g^{e₁} y^{-e₂}` with two exponents of `2m` and `m` qubits, `n_e = 3m = 1.5n + O(1)`
    total.  To evaluate `f` at every exponent in one run, the exponent register must first be an
    equal superposition over all `2^{n_e}` exponents.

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
    (hadamardStage : Circ) (env : VarEnv) (aenv : ArrEnv) (expWire nE : Nat) : Prop :=
  (Circ.wires env aenv hadamardStage).eraseDups = (List.range nE).map (fun i => expWire + i)

/-- **Stage 2 is measurement-free** — it creates the superposition; measuring here destroys it. -/
def Stage2_IsUnitary (hadamardStage : Circ) (env : VarEnv) (aenv : ArrEnv) : Prop :=
  (Circ.cost env aenv hadamardStage).meas = 0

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
    (holdCtrl : Circ) (env : VarEnv) (aenv : ArrEnv) (ctrl : Nat) : Prop :=
  (Circ.wires env aenv holdCtrl).eraseDups = [ctrl]

/-! ══════════════════════════════════════════════════════════════════════════════
    ## STAGE 4 — THE WINDOWED MODULAR EXPONENTIATION

    **WHAT.**  `gc "gModExpIdealLoaded"` (`GE2021IdealQFT.lean:225-227`): `numMults` modular
    multiplications, the `m`-th addressed from exponent window `m` of the LIVE register
    (`eWin := m`, not the recycled slot `0`).

    **WHY (paper, `main.tex:1011-1017`, `:590-596`).**  *"The bulk of the execution time is then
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

⚠ The paper's uncomputation is *measurement-based* (`main.tex:596`), so if the shipped gadget
realises that literally this spec is FALSE and (4b) must instead be argued through the measured
channel.  Stated so the discrepancy is forced into the open rather than assumed away. -/
def Stage4_IsUnitaryOnTheDataRegisters (modexp : Circ) (env : VarEnv) (aenv : ArrEnv) : Prop :=
  (Circ.cost env aenv modexp).meas = 0

/-! ══════════════════════════════════════════════════════════════════════════════
    ## STAGE 5 — THE IDEAL QFT, PART TWO:  THE COHERENT INVERSE QFT

    **WHAT.**  `gc "gIdealIQFT" [wExp, expWire, numMults, nA]` (`GE2021IdealQFT.lean:229`) — one
    coherent inverse QFT over the full exponent register.

    **WHY (paper, `main.tex:533`).**  *"when we analyze the success probabilities of Shor's
    algorithms … we assume the use of an ideal QFT."*  The inverse QFT is what converts the periodic
    structure that stage 4 wrote into the exponent register's phases into a PEAKED distribution over
    exponent values, so that measuring gives an `e` close to a multiple of `2^{n_e}/r`.

    **SPEC.**  The stage's unitary is the two-block inverse QFT `IQFT_{e₁} ⊗ IQFT_{e₂}` on
    `[expWire, expWire+n_e)` — **two blocks, not one**, because Ekerå–Håstad has two exponents split
    at `nA` (`main.tex:477-480`), and the ladder is clamped to the `nA` block.

    ⚠⚠ **DO NOT state this as `IQFT_(a+b)`.**  `GadgetSpecLedger` records that exact spec
    (`IQFTStageRealisesInverseQFT`) as REFUTED at the shipped stage, for two independent reasons: the
    two-block clamping above, and the absence of the bit-reversal (`Circ` has no swap constructor, so
    the stage realises the IQFT *up to bit reversal on each block*).  Any correct spec here must
    carry the bit-reversal explicitly. -/

/-- **Stage 5 is measurement-free** — it is the *coherent* QFT.  This single field is what
distinguishes the analysed circuit from the costed one: the semi-classical stage measures. -/
def Stage5_IsCoherent (iqftStage : Circ) (env : VarEnv) (aenv : ArrEnv) : Prop :=
  (Circ.cost env aenv iqftStage).meas = 0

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
    (`GE2021IdealQFT.lean:231`): measure all `n_e` exponent wires and record the outcomes.

    **WHY.**  These outcomes ARE the algorithm's output — the `e` values Ekerå–Håstad
    post-processing turns into the order/factors.  In the recycled program this happened per window,
    interleaved with the multiplications; here it happens once, at the end, because the register was
    never reused.

    **SPEC.**  The outcome distribution on the record band is the Born distribution of stage 5's
    output on `[expWire, expWire+n_e)`, and the good outcomes carry mass ≥ 1/8 − ε.

    ⚠ This is the ONLY stage whose spec is a probability statement rather than a state statement, and
    it is where the analytic column attaches (`ehFibreGoodMass_ge_eighth`, already proved). -/

/-- **Stage 6 measures** — a read that is measurement-free has not read anything. -/
def Stage6_ActuallyMeasures (readStage : Circ) (env : VarEnv) (aenv : ArrEnv) : Prop :=
  0 < (Circ.cost env aenv readStage).meas

/-! ══════════════════════════════════════════════════════════════════════════════
    ## STAGE 7 — MEASURE THE ACCUMULATION REGISTER

    **WHAT.**  `forRange … Circ.mz` over the accumulator (`GE2021IdealQFT.lean:233-238`); which of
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
def Stage7_ActuallyMeasures (readoutStage : Circ) (env : VarEnv) (aenv : ArrEnv) : Prop :=
  0 < (Circ.cost env aenv readoutStage).meas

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
    (env : VarEnv) (aenv : ArrEnv) (expWire nE ctrl : Nat) : Prop where
  /-- ⚠ FIELD 1 — the ledger is about the SHIPPED program. -/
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
  stage1p : Stage1_IsUnitaryPreparation prepP env aenv
  /-- stage 1, on the workspace register (prepared holding `0`) -/
  stage1w : Stage1_IsUnitaryPreparation prepW env aenv
  stage2Footprint : Stage2_FootprintIsTheExponentRegister hadamardStage env aenv expWire nE
  stage2Unitary : Stage2_IsUnitary hadamardStage env aenv
  stage3 : Stage3_SetsOnlyTheControlWire holdCtrl env aenv ctrl
  stage4 : Stage4_IsUnitaryOnTheDataRegisters modexp env aenv
  stage5 : Stage5_IsCoherent iqftStage env aenv
  stage6 : Stage6_ActuallyMeasures readStage env aenv
  stage7 : Stage7_ActuallyMeasures readoutStage env aenv

/-- ⚠★★★★★★ **THE BINDING FIELD IS LOAD-BEARING — the aggregate is NOT satisfiable by arbitrary
stages.**

Given both binding fields, the stage circuits are determined: `stagesAreTheProgram` rewritten by
`isTheShippedProgram` is an equation whose left side is a fixed closed term.  So no instance can
pair the shipped program with unrelated stage circuits.

Stated as the implication actually used, so the dependence is attributable to this file. -/
theorem stages_are_determined_by_the_two_binding_fields
    (prog prepP prepW hadamardStage holdCtrl modexp iqftStage readStage readoutStage : Circ)
    (env : VarEnv) (aenv : ArrEnv) (expWire nE ctrl : Nat)
    (h : GE2021StructurallyCertified prog prepP prepW hadamardStage holdCtrl modexp iqftStage
      readStage readoutStage env aenv expWire nE ctrl) :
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

end FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone
