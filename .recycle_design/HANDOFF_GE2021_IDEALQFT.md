# HANDOFF — close the end-to-end semantic correctness proof of the fixed parametric
# Gidney–Ekerå 2021 program (COHERENT QFT, everything else paper-faithful)

> Written at the end of a long session. **Everything below is a CLAIM SET, not established fact.**
> Re-check anything you rely on. The single most expensive failure mode in this repo — committed by
> agents and by me, repeatedly, this session — is to search for the shape of *your own* statement,
> fail to find it, and declare a gap while the finished result exists under another name.

---

## 0. THE GOAL

`FormalRV/Shor/Program/GE2021IdealQFT.lean:209` defines `ge2021IdealQFTFullShor` — GE2021's
algorithm with the **coherent** (ideal) QFT substituted for the semi-classical one, everything else
transcribed from the paper. Prove it **semantically correct end to end**.

**The mathematics is already done.** Two finished, kernel-clean headline theorems exist:

* `Audit/GidneyEkera2021/Capstone/GE2021FromZeroEndToEnd.lean:118` `ge2021_from_zero_end_to_end`
  — five conjuncts about `P_phys` (mass floor, positivity, E[shots], EH lattice recovery, RSA
  factor extraction).
* `Audit/GidneyEkera2021/Oracle/Measured/EHMeasuredUnaryMultiRun.lean:360`
  `ehMul_measuredUnary_from_zero_factors_end_to_end_FULL` — **the same five conjuncts on a MEASURED
  CHANNEL object**, welded to the first by `P_meas_eq_P_phys` (:299; PROVED, no `EHNoWrap`, no
  residual ancilla-cleanliness).

**Your job is TRANSPORT, not analysis.** Do not re-derive the probability theory.

---

## 1. THE THREE PRINCIPLES (non-negotiable)

### P1. SPEC-DRIVEN. Fix the spec separately, THEN prove.
Specs live in **proof-free modules** (`GadgetSpecs.lean`, `GadgetSpecLedger.lean`,
`IQFTStageSpec.lean` — all TIER 0, zero theorems; `scripts/check_layering.py` enforces the tiers).
Proofs go elsewhere.

**The proof must be NON-VACUOUS on the ACTUAL SYNTACTIC CIRCUIT.** This is not a slogan — this
repo has shipped, and this session found, all of the following:

* specs that are **`x ≥ x`** (`RelocUsesHighScratch`);
* specs that are **`∀ f, f = f`** (`MaskedPhaseFlipsNeedsPhaseClause`);
* specs that **restate their own helper's definition** (`MulAccUsesShiftedConstant`,
  `RunwayPiecesAdjacent`);
* anti-vacuity clauses that **never mention the circuit**, so they hold of `Circ.skip`
  (`CuccaroChainRulesOutIdentity`, `RelocChainRulesOutIdentity`);
* an obligation whose `∀ U : BaseUCom W` was **unsatisfiable** (unconstrained wire indices +
  `pad_u dim n M = 0`);
* a `dim` window where **both sides are the ZERO channel**, so the identity read `0 = 0`;
* a whole ledger structure (`ProgramIsTheNest`) that was **unsatisfiable at the shipped program**
  because `seqAll`'s spine always ended `… ⨾ skip`.

⚠ **A `fun _ => rfl`-closability test is only a SYNTACTIC PROXY for content-free.** The spec ledger
built one and then wrote **three content-free specs that escaped it** (they need a witness, so they
are not `rfl`-closable, yet they are still true of everything). Before shipping any spec, ask:
*name a circuit that FAILS this.* If you cannot, it is not a spec.

⚠ Beware the **existentially-quantified escape**: `∃ tbit f, …` lets the prover pick the table, so
a gadget whose lookup returns 0 everywhere cannot falsify it. Quantify over the SHIPPED object.

### P2. REUSE. Aggressively.
There is already an end-to-end proof; most of what you need exists. Before writing ANY definition,
search **≥3 plausible names AND by SHAPE** (type / conclusion / role) in both
`FormalRV/Audit/GidneyEkera2021/` and `FormalRV/Shor/ProgramAdapters/`.

Reuse misses that actually happened this session: an agent declared
`EHMulConcreteSideConditions` un-inhabited while `Capstone/GE2021MeasuredWitness.lean:61` already
proved it; `ReadCellLowering.CZ_toBaseCom` sat unused in the same directory for weeks while
`LoopLeafSemantics` said the identification "is NOT done here".

**Also reuse ABSTRACTION PATTERNS across gadgets** — the per-gadget proofs share structure
(fold-over-loop, conjugation-by-prep, measured-release). `ArithSemanticDischarge.applyNat_instantiate_leaf`
is explicitly the paper-agnostic reusable half; `SignedLoopGen.lowersToUnitary_forRange_of_body`
and `UnlookupChannel.sweep_clears_ordered` are the loop/sweep abstractions.

### P3. NUMERICS BEFORE PROOF, when blocked.
`.recycle_design/validate_*.py`, plain Python. Numerics redirected this work **six times** — they
refuted the read-stage reference unitary, pinned the two-sided bit-reversal correction, found the
table stub, found the wire-map obstruction, found a slice-blind fixup, and caught a false witness
of mine.

⚠ **Every check needs an ATTRIBUTABLE NEGATIVE CONTROL that actually FIRES.** Perturb the thing
under test; assert the check BREAKS. A run where nothing fires is INVALID.
⚠ **Name each control by what its FIRING means.** Three labels shipped this session read "the
CORRECT table also FAILS…" while firing exactly when it PASSED — the label asserted the opposite of
the evidence.
⚠ A control comparing **two empty sets cannot fire**. That shipped too.

---

## 2. ★ THE EXPORT HARNESS — test the SHIPPED object, never a transcription

This is the session's most reusable artefact. It pulls the **instantiated** gadget out of Lean:

```lean
import FormalRV.Shor.Program.GE2021IdealQFT
import FormalRV.Shor.Program.GidneyWeld
open FormalRV.Shor.Program FormalRV.Shor.Program.GateLang

private def emitG (env : VarEnv) (fuel : Nat) (c : Circ) : String :=
  let l := GidneyWeld.flatC GidneyPrograms.arrs env
             (Circ.instantiate GE2021IdealQFT.idealEnv GidneyPrograms.arrs fuel env c)
  String.intercalate ";" (l.map (fun i => match i with
    | .X q => s!"X {q}" | .CX a b => s!"CX {a} {b}" | .CCX a b c => s!"CCX {a} {b} {c}"
    | .mz q => s!"MZ {q}" | .meas q => s!"MEAS {q}" | .cifOn c => s!"CIF {c}"
    | .ctrlOn c => s!"CTRL {c}" | .H q => s!"H {q}" | .Rz q k => s!"RZ {q} {k}"))

#eval emitG [("a",0),("b",1),("c",2)] 8 (Circ.call "cuccaroMAJ" [.var "a",.var "b",.var "c"])
-- "CX 2 1;CX 2 0;CCX 0 1 2"   (= majBody, exactly)
```

Run via `mcp__lean-lsp__lean_run_code` (NOT `lake build`).

⚠ **`flatC`'s flat list LOSES `cif`/`ctrl` SCOPE** — `cifOn`/`ctrlOn` are markers with no closing
bracket. For anything with nesting, use a **structure-preserving S-expression serializer** over the
instantiated `Circ` instead (two agents independently built one; see
`validate_gadgets_channel.py` and `validate_gadgets_qft_modexp.py`).
⚠ `flatC` emits `[]` for un-inlined `.call`/`.prim`. **Always check the export is non-empty.**
⚠ `Circ.instantiate genv aenv 0 env c = c` — the IDENTITY. Under-fuelling is **silent**.
Measured: `cuccaroAdder(3,0)` needs **fuel ≥ 5**; at 0–4 the export is empty.

---

## 3. WHAT IS BUILT AND GREEN

Build: `lake build FormalRV.Shor.ProgramAdapters` → **0 errors, 0 REJECTS, ~7000 verifier ACCEPTS**.
`check_layering.py`, `check_closure.py`, `check_claims.py` all exit 0. Everything staged, **nothing
committed**.

**~24 new modules, ~830 theorems** this session. The ones you will actually use:

| module | what it gives you |
|---|---|
| `IdealQFT/GadgetSpecLedger.lean` | **all 33 gadgets, one uniform entry each**, TIER 0. Class split 20 unitary / 6 channel-direct / 7 channel-via-callees, **recomputed in Lean** from `idealEnv`. Coverage as DATA: action discharged 25 / stated-only 3 / **absent 5**. §6 `badSpecs` lists 11 known-bad specs. ⚠ see §5 for its own defects |
| `IdealQFT/ReadCellLowering.lean` | **`Circ.cphase` IS `SQIRPort.controlled_Rz`** (`rfl`, any params) — the bridge to all proved controlled-phase theory |
| `IdealQFT/ReadIsTwoRegQFT.lean` | `idealReadBody_lowersTo_readStageU`; **`readStageU_is_mirrored_countdown`** — the shipped ladder IS `countdown` with reversed wires |
| `IdealQFT/MirrorConjugation.lean` | `mirror_is_bitReversal_conjugation`, **proved ∀ dim gb W** — makes the two `_of_R1` theorems unconditional |
| `IdealQFT/MeasuredOracleTarget.lean` | `RealisesPhys`, `fullDimM`, `physMarginalOf`, `realisesPhys_congr_channel`, **`realising_phys_does_not_force_measurement_freedom`** |
| `IdealQFT/ChannelIdentification.lean` | `ProgramMarginalMatchesMeasuredOracle` (**the repaired residue**), `programLowering_realises_phys_of_marginal_matches` |
| `IdealQFT/EHTable.lean` | **the real EH table, parametrically** — `ehTableGE`, 8 theorems. ⚠ see §5 |
| `IdealQFT/WireMap.lean` | `fit_is_exactly_the_settings_bits`, `fit_forces_the_offset`, `wireMap_is_not_injective` |
| `IdealQFT/PhysLayoutEnv.lean` | `idealPhysEnvG` (bits=63, N=55) with **proved** guards; `forking_Tbar_is_necessary` |
| `IdealQFT/StageNest.lean` | `ideal_program_is_the_nest` (rfl, 8 stages) — after repairing `seqAll` with a `\| [s] => s` arm |
| `ProgramAdapters/SignedLoopGen.lean` | `lowersToUnitary_seq`, `lowersToUnitary_forRange_of_body` (+H/Down), `crz_foldl_comm_reverse` |
| `IdealQFT/UnlookupChannel.lean` | `sweep_clears_ordered` — order-sensitive clearing law for a `listProd` of `measBitUncompute` cells |
| `IdealQFT/BandIsAProbability.lean` | `GenuineState` (PSD + trace 1 as FIELDS), trace/positivity |

**Numeric validators** (`.recycle_design/`): `validate_idealqft_reference_unitary.py` (38 checks,
10 firing controls), `validate_wiremap.py` (61/9), `validate_qft_widths.py` (29 controls),
`validate_eh_table_construction.py`, `validate_modexp_schedule.py`, `validate_packed_env.py`,
and the four gadget validators `validate_gadgets_{reversible,arithmetic,channel,qft_modexp}.py`.

---

## 4. ⚠ THE RETRACTION — read this before trusting older notes

**I claimed for several turns that a whole-program `realizes` against `P_phys` is FALSE. THAT IS
WRONG**, and it is now refuted in Lean.

The error: I aimed at `P_phys`'s **`Gate`-valued oracle slot** and reasoned that a program whose
modexp is a feed-forward channel could never match a reversible `Gate`. But the finished proof also
exists on a **channel** object, and the repo already welds them (`P_meas_eq_P_phys`).
`Circ.toBaseCom` produces a `BaseCom`; the finished proof HAS a `BaseCom` form.

`MeasuredOracleTarget.lean` proves, firing at the repo's real witness `N = 3599 = 59·61`:
* `realising_phys_does_not_force_measurement_freedom`
* `realising_phys_does_not_force_gate_expressibility`

`PhysFactorScope`'s "not a `Gate` channel" theorems are **still true**; the **inference between
them was the defect**. ⇒ **The seam is OPEN.** Older memory entries saying otherwise are superseded
by `ge2021-seam-is-open-via-measured-channel.md`.

---

## 5. THE DEFECT REGISTER — what is actually broken

### 5a. ★ THE ROOT CAUSE: contiguous readers vs the interleaved runway layout
**Found independently by two validators.** This is the most important finding of the session.

* `copyWindowTo w yBase j addrBase` reads its source **CONTIGUOUSLY**
  (`GidneyPrograms.lean:67-71`), and `gLaRwAtLoaded` calls it with `srcBase`
  (`GE2021Paper.lean:366`), which `gMultiplyAddRwLoaded` binds to `pBase`/`wBase` (:386).
* But those are **Cuccaro runway registers**: value bit *j* of piece *p* sits at
  `base + 9p + 2j + 1` (`GidneyPrograms.lean:593-598`).
* ⇒ MEASURED: all 72 address-loading `CX` in the exported program draw the address's high bit from
  wires `{0,1,20,21}` only; both windows land on the piece-0 **carry-in** and value bit 0. The
  chain's target takes **exactly 2 values over all 256 states** of the source register.
* Independently: `cosetPrepFromZero(regBase=b)` writes **contiguously** at `b+0…b+bits-1` while
  `gRunwayAdd(q=b)` treats `b+0` as a carry-in. After the prep, an **all-zero addend** moves the
  runway-decoded register from 0 to 1.
* A third instance: `cosetPrepFromZero` opens with `hadamards regBase cm` — also a contiguous
  sweep on a runway register.

⚠ **NO table content repairs this.** Proved with an oracle table built to the program's OWN
conventions: still off by exactly a factor 2, and the source register never returns to 0.

### 5b. ★ A SECOND, INDEPENDENT OBSTRUCTION (found by the re-audit — do not omit it)
At `fullEnvG`: `numWin = 2`, `wMul = 1`, `bits = 6`. The window budget covers **2 of 6**
multiplicand bits. **Even with the wire map fully repaired**, the target could take at most
`2^(numWin·wMul) = 4` values, never `2^6 = 64`. The environment is **under-windowed**
independently. (The wire map costs one of the two windows, which is why the measured number is 2.)

### 5c. The lookup table is a TEST VECTOR
`arrs "T" = tSrc a = (5a+3+9(a/16)) % 16` — synthetic, mentions neither `N`, `g` nor `y_inv`. Every
real EH table is **zero at address 0**; `tSrc` is not, at all 12 shipped slices. The comment above
`arrs` says why: it was chosen non-periodic to exercise **address threading**.
**The real table is now built parametrically** in `EHTable.lean`.

### 5d. `ge2021Unlookup`'s deferred-phase fixup is SLICE-BLIND
Its parameter list has **no table-slice argument**; the fixup reads `Tbar = tbarGE tSrc 1 2`, whose
zeta transform reads `T` only at addresses 0..7 = **slice 0**. MEASURED: slice 0 coherent; slices
1,2,3,4,6,7,9,10 **incoherent** (both 0 and π occur). Over the chain at a fixed coin sequence the
residual phase splits the exponents — an exponent-dependent RELATIVE phase, exactly what the ideal
QFT downstream reads as noise. Attribution proved: a slice-constant table makes all 12 coherent.

### 5e. Other measured defects
* `gLaRunwayAt` at **w=3** leaves dirty ancillas while computing the right sum (w=2 is clean).
* `fullEnvG` has `W=5 < bits=6`: table entries ≥ 32 silently lose their top bit
  (128/384 `ehTableGE` entries). **Not** the binding reason — widening changes nothing.
* `gModExpIdealLoaded` declares 17 parameters, reads 15. `recBase` (pos 10) and `nA` (pos 16) are
  **dead** — proved by `rfl`. Any spec naming them can be neither discharged nor refuted.
  ⚠ `nA` is the Ekerå–Håstad block boundary the ideal read's cross-block repair is stated in terms of.

### 5f. ⚠ DEFECTS IN THIS SESSION'S OWN DELIVERABLES — fix before building on them
* **`GadgetSpecLedger`'s three NEW specs are themselves content-free.** All three proved
  unconditionally true in the kernel. The ledger's own detector missed them because it tests
  `fun _ => rfl`-closability, a **syntactic proxy**. Its §2a docstring claims
  `MaskedPhaseFlipsPhaseFires` "is FALSE of a gadget whose lookup returns 0 everywhere" — false,
  `tbit` is existentially quantified.
* **§6's exhaustiveness claim is false.** Five more content-free obligations in the very file it
  indexes: `RunwayPiecesAdjacent`, `RelocHighScratchIsOutsideTheAddend`,
  `RelocHighScratchRulesOutInsideTheBand`, `RunwayHasAPiece`, `CuccaroTriplesOverlap`.
* **Spec drift in a `discharged` frame clause**: `e_gRunwayAdd.frame` claims consecutive pieces
  "SHARE ONE WIRE"; the cited Prop only gives the stride, not the span.
* **`EHTable.ehTableGE` does not match the program it is meant to feed** — slice decomposition
  (program is *k*-fastest, `ehTableGE` *pass*-fastest; **6 of 12 slices decode wrong**) and address
  convention (program puts the exponent window in the LOW bits, so entries are linear where they
  must be exponential). Third mismatch: window weight `2^(w·k)` vs program stride `wMul`.
* **`NCM-3`'s label is false of the shipped program** — the "dead half of the address space" is
  only dead from a clean-runway input; wire 0 = 1 makes it live, and stage (1) of the shipped
  program *prepares* that superposition. 60/96 reachable cells → **84/96** once carry wires sweep.
* `PhysInstance.lean` **is on disk but NOT in the build graph** — the kernel **overflows** on it
  (`Lean exited with code 3221226505`). Do not import it until instantiation is tractable.

---

## 6. THE REMAINING GAPS, with exact residues

**The chain**: `Circ --instantiate--> Circ --toBaseCom--> BaseCom --c_eval--> marginal` ⟶ **[GAP]** ⟶
`P_meas` ═`P_meas_eq_P_phys`═ `P_phys` ⟶ five conjuncts (DONE).
Everything above and below the gap is closed.

| # | Gap | State |
|---|---|---|
| **G1** | wire map | `wireMap` **non-injective** (two coset regs → one y reg). Fit is `off + expWire = S.bits` with **`off` FORCED**. Unsatisfiable at `matchedS`. **But (Q)∧(W)∧(C) ARE jointly satisfiable: 17,384 tuples, minimal `S.bits = 750`** — that setting must be CONSTRUCTED. ⚠ `bits = 749` clears `WireMap`'s floor yet admits no solution (the floor is a relaxation). |
| **G2** | modexp | **Genuinely different**, three independent causes: §5a wire map, §5b under-windowing, §5c table. The reindexing IS known — `(m + nY) mod (nY+nX)` — but applying it **flips the `(m+pass)%2` register alternation**, so fixing one mismatch breaks another. |
| **G3** | QFT widths | **SOLVED.** `matchedS` (ℓ=2,m=2) gives exactly the program's (4,2), and `(a,b)=(4,2) ⟹ (ℓ,m)=(2,2)` uniquely. |
| **G4** | init factor | 1 of 3 pipeline factors identified (`hadamard_stage_…_at_witnessS`). Arities differ 3 vs 4 — no factor-by-factor bijection. ⚠ its `dim` bound is too weak: at `dim ∈ {415..419}` both sides are the ZERO channel; correct bound is `expTopIdxVMul 1 1 136 6 = 420 ≤ dim`. |
| **G5/G7** | wide instantiation | **Kernel overflow.** Hard engineering limit, not a proof gap. |
| **G6** | runway gadgets | `gLaRunwayAt → gLaRwAtLoaded → gMultiplyAddRwLoaded → gMultiplicationRwLoaded` — all blocked on `ge2021Unlookup`; `sweep_clears_ordered` moved the blocker but the chain is unfinished. |

**5 gadgets have NO action spec at all** (shape claims only): `ge2021Unlookup`, `gLaRunwayAt`,
`gLaRwAtLoaded`, `gMultiplyAddRwLoaded`, `gMultiplicationRwLoaded`.

---

## 7. NUMERIC CONFIDENCE ACHIEVED

| group | result |
|---|---|
| 11 reversible gadgets | **ALL CORRECT.** 162 checks, 27 controls fired. Exhaustive over full state space (up to 2048 states at n=4), each against **two independent readings**. Every one of 15 single-gate perturbations detected. |
| 7 arithmetic gadgets | **ALL CORRECT** against their own specs. 32/32 controls fired. **1 composition finding** (§5a). |
| 9 channel gadgets | mostly correct; **2 real defects** (§5d, §5e). 2 controls did not fire and were **correctly discounted**. |
| QFT + modexp | **QFT CONFIRMED** against a closed-form DFT at 6 shapes, block-respecting, on the shipped object. **modexp NOT modular exponentiation** (§5a/5b/5c). 45 checks, 12 controls fired. |

⚠ All four validators had their **provenance independently re-verified** by auditors who
re-exported from Lean with their own serializers and diffed byte-for-byte.

---

## 8. WHERE TO START

1. **Repair the specs first (P1).** Fix §5f's content-free specs, including the ones this session
   wrote. Replace the `rfl`-closability detector with a **semantic** test: for each spec, exhibit a
   circuit that FAILS it. Add the five missed instances to `badSpecs`.
2. **Adjudicate §5a** — it is one root cause behind at least three symptoms. Decide: does
   `copyWindowTo` get a runway-aware variant, or do the coset registers become contiguous? This is
   an **object-level** decision, not a proof.
3. **Then §5b** (widen `numWin·wMul` to cover `bits`), **then §5c** (bind `ehTableGE` — after
   fixing its slice/address conventions), **then §5d** (give `ge2021Unlookup` a slice argument).
4. **Numerics gate each repair (P3):** re-run the four gadget validators; they already encode the
   properties and the controls.
5. Only then return to the transport (G1/G2). The machinery is built and waiting.

⚠ **Do not chase the end-to-end theorem before §5a–§5d.** The program does not currently compute
modular exponentiation at the shipped environment; a seam proved against it would be a true theorem
about the wrong computation.
