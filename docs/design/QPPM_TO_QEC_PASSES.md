# `.qppm` → `.qec` as a chain of verified passes

Status: design adopted 2026-09-26. The OCaml pass chain is being built additively beside the
production compiler and validated byte-for-byte against it. §8 proposes the stage split that
finishes R1, and where each optimization inside R1 goes (approved 2026-09-28; steps 1–3 done, §8.9; step 4 design §8.10). The Lean rulebook is under
`FormalRV/Compile/Passes/`. Scope: the back end `Rules1` (`compiler/lib/qppm_to_qec/rules1.ml`).
The front end `.prog → .qppm` has its own chain ([PROG_TO_QPPM_PASSES.md](PROG_TO_QPPM_PASSES.md)).
`.qec → .sysprog` (`Rules2`) is out of scope.

## 1. Why

A `.qec` artifact should be trusted as a fault-tolerant implementation of its `.qppm` source
under a declared stabilizer code. Three facts prevent that today.

1. **One fused walk does six jobs.** `Rules1.lower_step` (≈1,900 lines, one mutable `ctx`)
   does all of the following at once:
   - desugaring (`meas`, `forRangeH`, placed calls);
   - operand mapping (flat wire → `LogicData[block][logical]`);
   - protocol selection (the lattice-surgery template);
   - data flow (last-writer resolution of `c`/`m` records and `anc` ports, through loops,
     guards and calls);
   - register allocation (four cursors, loop pitches, call frames);
   - gadget ordering (a retry fixpoint).

   It also keeps five process-global tables. Every certificate in `FormalRV/Compile` (837
   modules) must therefore reason about all six concerns at once.
2. **The `.qec` language has no per-statement meaning.** The Lean target semantics
   (`Compile/TargetExecution.lean`) recognises the compiler's exact eight-statement output
   shape (`readPrefix`) and interprets the whole block as a unit. It rejects a standalone
   `extract`, `split` or `decode`. A `.qec` program means something only if it looks like
   what R1 prints. So "the block implements a logical measurement" is partly true *by
   definition*, not by theorem.
3. **No fixed rule set.** The Lean side has 5–7 overlapping partial `Lowered` relations
   (`HierarchicalLowering`, `RecordContextLowering`, `ScopedProgramLowering`, …). None of them
   has a call rule, and the public endpoint uses none of them. It checks resources and
   structural correspondence per artifact (`NativeFamilyArtifact.Certificate`), not semantics.

The remedy is the same as for the front end:

- Split the lowering into passes with one responsibility each.
- Specify each pass as a fixed set of inference rules.
- Prove each rule sound once.
- Check actual artifacts against the rules.

## 2. The pass chain

```
.qppm ─L0─► QPPM ─L1─► QPPM✓ ─L2─► order ─L3─► Core ─L4─► VQEC ─L5─► QEC ─L6─► .qec
```

| Pass | Responsibility | OCaml | Contract |
|---|---|---|---|
| L0 parse | text → AST | `Qppm_parse` | none (syntax) |
| L1 admit | names, scope, hygiene, effects, code selection | `Qppm_admission` (exists) | preserves the program |
| L2 order | call graph, dependency order, self-recursion admission | `Lower_order` (new) | every callee precedes its caller; cycles refused |
| L3 desugar | `meas`, `forRangeH`, placed call, literal `ite` | `Lower_desugar` (new) | `Instrument.eval` equality |
| L4 select | leaf → protocol request; data operands → `family[block][logical]` | `Lower_select` (new) | **quantum**: one template theorem per leaf rule |
| L5 layout | records/ports → definitions (data flow); bands in four namespaces (allocation); template expansion | `Lower_layout` (new) | **naming**: injective renaming + def-use preservation |
| L6 assemble | declarations, headers, merged-code declarations, totals, admission gates, print | `Lower_passes.assemble` (new) | headers = computed totals |

The split between L4 and L5 is the central design decision. It separates the two kinds of
correctness:

- **Quantum and fault-tolerant content lives only in L4 and its template library**
  (`Local_plan`). A template is a fixed function of the code and its logical operands. It
  names no concrete resource. Its semantic theorem is proved once against the code in the
  stabilizer formalism.
- **L5 is classical compiler correctness.** It resolves names and assigns disjoint, fresh
  storage. Its proof is independent of quantum mechanics: every leaf semantics is invariant
  under injective renaming of ancillas, syndrome bits and records.

### 2.1 VQEC — the intermediate language

VQEC has the control skeleton of the target (sequence, ascending and descending loops,
parameter branch, runtime guard, call). Its leaves are *protocol requests*. Operands and
classical sites still use **source names**. Allocation does not exist yet.

```
operand ::= Data ℓ                  ℓ = family[block][logical], already mapped (L4)
          | Port anc[e] κ           a source ancilla slot, resolved in L5
leaf    ::= Measure  ō → r          surgery template; outcome to source slot r = c[e] | m[e]
          | Prepare  σ → anc[e]     σ ∈ {T, CCZ, Y+}
          | Rotate   (±, e, ō, μ, A, C)
          | Frame    ō
          | CondFrame r ō
          | Parity   v n r_src π r_dst
v       ::= skip | leaf | v;v | for x∈[a,b) v | fordown x<b v | if π v v | when r v
          | call g(ē; δ)            δ = data base, the folded `embed` offset
```

## 3. The rules

`⟦e⟧` evaluates a symbolic index at the ambient parameter point. *Obligation* marks a
side condition that the compiler does not decide. It is emitted and must be discharged by
a later proof.

### 3.1 L3 — desugar  `s ⟶ s'`

```
meas q c                 ⟶  measP [Z q[q]] → c[c]                          [D-Meas]
forH x∈[a,b) s           ⟶  for x∈[a,b) s                                 [D-ForH]
call g(ē) @ shift(e)     ⟶  embed e (call g(ē) @ id)                      [D-Place]
if π s₁ s₂               ⟶  s₁   if fold π = 1;   s₂   if fold π = 0       [D-IfLit]
```

The remaining constructors are congruences. **Contract:** for every leaf algebra, gadget
environment, fuel, context and state, `Instrument.eval` agrees on `s` and `s'`.

### 3.2 L4 — instruction selection  `Σ ⊢ s ⇒ v`

`Σ = (code C, data map, wire offset δ, loop binders)`. The operand map `⟦P⟧_Σ` sends
`Z q[e]` to `Data Z LogicData[(δ+e) / k][(δ+e) mod k]`, or through the layout for
multi-code files, and sends `X anc[e]` to `Port anc[e] X`.

```
factorwise commutation of P (aliasing ↦ refusal; symbolic ↦ commuting=required)
────────────────────────────────────────────────────────────────────── [S-Meas]
Σ ⊢ measP P → r  ⇒  Measure ⟦P⟧_Σ → r

Σ ⊢ prep σ → anc[e]  ⇒  Prepare σ → anc[e]                             [S-Prep]
Σ ⊢ frame P  ⇒  Frame ⟦P⟧_Σ                                            [S-Frame]
Σ ⊢ when r (frame P)  ⇒  CondFrame r ⟦P⟧_Σ                             [S-CondFrame]
Σ ⊢ ppmrot(±,e,P,μ,A,C)  ⇒  Rotate(±,e,⟦P⟧_Σ,μ,A,C)                    [S-Rot]

Σ[δ ↦ δ+e] ⊢ s ⇒ v            multi-code layout ⇒ δ = 0 at every call
─────────────────── [S-Embed]  ───────────────────────────────────────── [S-Call]
Σ ⊢ embed e s ⇒ v             Σ ⊢ call g(ē) @ id  ⇒  call g(ē; δ)
```

`frameC`, `gate` and `rot` have no rule (R1.15/R1.16): they are refused. Sequence, loops,
`if` and `when` are congruences.

**Template library.** L5 expands each leaf with one fixed template. For `Measure ō → r` over
code `C = [[n,k,d]]` with stabilizers `S`, and `p` distinct parent blocks:

```
alloc ancilla[h];  prepare |+> -> ancilla[h]           helper qubit a
alloc ancilla[K]                                        2d check ancillas
merge_{|ō|} M = merge ō with ancilla[h] checks ancilla[K] -> c[O]     P̄⊗X_a and X_a, d rounds
extract M rounds=d using ancilla[A] -> syndrome[Y]      every S of every parent block, d rounds
decode rounds=d syndrome[Y];  decode rounds=d c[O]
ō = split M                                             Z_a, discard a
                          outcome(r) := parity c[O.hi−2, O.hi)
```

Here `|O| = 2d` and `|Y| = |A| = p·|S|·d`.

**Template theorem (the FT duty, proved once).** Assume the code passes `checkCode`, the
state lies in the codespace of every parent block, and the helper is fresh. Then the
ideal per-statement semantics of the expansion is the projective measurement of `P̄`, where
`P̄` is the product of the code's logical representatives for `ō`. The source outcome
is the parity of the final check pair. Every `merge` in an output file occurs inside such an
instance: rule induction shows that no other rule emits one. The existing ideal lemmas
`CanonicalSurgery.runRepeatedThenParentRounds_eq_source` and
`SignedPauliMatrix.checked_code_measurement` supply the matrix algebra. What is new is
deriving them from a per-statement semantics (§4).

`Prepare` expands to `alloc LogicalAncilla[p]; magic |T>/|CCZ> -> LogicalAncilla[p]`, or
`prepare |Y+>`. Its contract is the encoded-state delivery of the factory, which is an
explicit assumption. `Rotate` is retained as a symbolic `ppmrot`; its synthesis is an
explicit service contract.

### 3.3 L5 — layout  `Γ ⊢ v ⇝ q ⊣ Γ'`

`Γ = (κ, R, A, depth)` has three parts:

- `κ = ⟨σ, φ, λ, ρ⟩`: the next free syndrome bit, physical ancilla, logical-ancilla block and
  record bit. These are four separate namespaces.
- `R`: source record slot ↦ selector band, last writer first.
- `A`: source ancilla slot ↦ logical port.

```
W = widths(C, ō')   ō' = resolveA(ō)   bands = κ ⊕ W
─────────────────────────────────────────────────────────────────────── [A-Measure]
Γ ⊢ Measure ō → r ⇝ expand(C, ō', bands) ⊣ Γ[κ += W, R[r ↦ bands.O[2d−2,2d)]]

R ⊢ r ↦ sel      Γ ⊢ v ⇝ q ⊣ Γ'
──────────────────────────────────────────── [A-When]    writes in v become uncertain in Γ''
Γ ⊢ when r v ⇝ guard sel q ⊣ Γ''

x ∉ fv(Γ)    Γ|κ:=0,depth+1 ⊢ v ⇝ q ⊣ Γ₁    W = bound_{x∈[a,b)} κ₁ (binder-free; obligation ∀x. κ₁ ≤ W)
────────────────────────────────────────────────────────────────────────────── [A-For]
Γ ⊢ for x∈[a,b) v ⇝ for x∈[a,b) shift(κ + (x−a)·W, q) ⊣ Γ[κ += (b−a)·W, R ⊎ lift_x(R₁)]

summary(g) = (W_g, exports_g)
──────────────────────────────────────────────────────────────────────── [A-Call]
Γ ⊢ call g(ē; δ) ⇝ call g(ē, δ, κ) ⊣ Γ[κ += W_g[ē], R ⊎ exports_g[ē, κ.ρ]]
```

`A-Prepare`, `A-Frame`, `A-CondFrame`, `A-Rotate`, `A-Parity`, `A-If` and `A-ForDown` follow
the same pattern. `A-If` produces two one-trip loops `for g<⟦π⟧` and `for e<1−⟦π⟧`, with
disjoint reservations for both arms. `A-ForDown` produces an ascending counter `k<b` with a
one-trip loop binding `x = b−1−k`.

The Lean rulebook (`LayoutRules.lean`) states the control rules in a form a checker can match
against R1's output modulo the normaliser:

- **Bodies at shifted cursors.** The body is laid out once, directly at `κ + (x−a)·W` (at
  `κ + k·W` for `A-ForDown`). R1 lays it out at zero and shifts it; the two agree after
  normalisation.
- **Barriers.** A trip starts with every slot the body may write as a barrier. After a loop,
  a guard or a symbolic branch, those slots stay barriers. A barrier with a symbolic index
  hides its whole register. `lift_x(R₁)` — reading a loop's records after the loop — is not
  in the rules yet.
- **Reserved names.** The branch and counter binders are `rv_` names. The emitted program runs
  in an environment that agrees with the VQEC one on every other name. Each copied expression
  must be free of reserved names.

**Contract (the layout theorem).** For every parameter point, in the ground unfolding:

1. every band written by the output is fresh and pairwise disjoint within its namespace;
2. every selector read resolves to the band written by the reaching definition of its
   source slot;
3. every port operand resolves to the block its reaching preparation allocated.

(1) is the allocation theorem. Its only non-syntactic premise is the pitch bound of `A-For`,
which `Gexpr.bound_over` decides today and a verified checker must re-establish. (2) and
(3) are the data-flow theorem. Together they make L5 an injective renaming. The QEC
semantics commutes with injective renaming (§4).

### 3.4 L2 and L6

- **L2** orders gadgets by the call graph. The same order is currently produced by
  iterating `lower_pass` to a fixpoint in declaration order. L2 computes that stratified
  order directly, so every gadget is lowered exactly once. A self-call is admitted only
  through `Recursive_contract` (a decreasing rank and stationary costs). Any other cycle is
  refused.
- **L6** derives every declaration from the pass outputs:
  - gadget formals from `Call_summary`;
  - `merged_k` declarations from the templates actually used;
  - headers from the final cursors.

  It then runs the existing admission gates (`Qec_data_capacity`, `Qec_global_capacity`,
  `Qec_scalar_scope`).

## 4. Semantics that make the rules provable

- **Source.** `QParamPPM.Instrument.eval`: branching, density-matrix instrument with `c`/`m`
  records per branch, parametric in the leaf algebra. It exists.
- **Target: per-statement ideal semantics of `QParamQEC.Syntax.Prog` (new).** The state is:
  - the data and logical-ancilla blocks (a density matrix);
  - at most one open seam, which adds the helper qubit;
  - the `c` and `syndrome` registers per branch.

  The statements act as follows:
  - `merge` tensors the prepared helper and measures `P̄⊗X_a` and `X_a`.
  - `extract` measures each parent stabilizer.
  - `split` measures `Z_a` and discards the helper.
  - `decode` is classical.
  - `frame` conjugates by `P̄`.
  - `magic` and `prepare |Y+>` replace a logical-ancilla block by the encoded state.

  Loops, guards and calls are structural. Branches are compared
  as classical–quantum mixtures (sum over branches with equal observed records), so extra
  internal outcomes are marginalised by the observation map rather than hidden in a
  recognizer.
- **Statement of correctness.** For every admitted file, every parameter point satisfying
  the declared `requires`, and every logical input state `ψ`:
  `mix(⟦q⟧(Enc ψ)) = obs_*(mix(⟦s⟧ ψ))`. Here `Enc` encodes each block with the certified
  encoder (`CertifiedCodeBlock`), and `obs` maps each source record to the parity of its
  resolved band.

## 5. Trusting the artifact

As for the front end, the OCaml chain is the producer and Lean validates:

- L3 is checked by recomputing it (it is a total function).
- L4 is checked by recomputing it: it is syntax-directed and needs no search.
- L5 is checked by a checker that is given, or re-derives, the band of every template
  instance and the def-use table. It checks freshness, disjointness, pitch bounds and
  reaching definitions.
- L6 is checked by recomputing declarations and headers from the checked body.

The trusted base is the rule definitions, their soundness proofs and the Lean parsers.

## 6. Status (2026-09-27)

### OCaml

The pass chain is implemented additively, beside the unchanged production path.

- New modules:
  - `compiler/lib/qppm_to_qec/lower_ir.ml` (VQEC);
  - `lower_desugar.ml` (L3);
  - `lower_select.ml` (L4);
  - `lower_ssa.ml` (VQECᴿ), `lower_resolve.ml` and `lower_alloc.ml` (L5, split on 2026-09-28
    into resolution S6 and allocation S7, §8.9);
  - `lower_passes.ml` (L2 order, L6 assembly, and the `compile` entry point).
- L5 calls R1's own resolution and placement helpers (`Rules1.loop_entry`, `lift_exports`,
  `of_csite_with_guard`, `anc_lookup`, `slot_width`, `Call_summary`, `Resource_frame`,
  `Local_plan`). There is one implementation of each; the chain only reorders who calls them.
- L2 replaces the retry-until-fixpoint gadget loop with a stratified order over live call
  edges. Each gadget is lowered once, and never before its callees.
- L4 never raises. A refused factor, leaf or structural node becomes VQEC data, and L5 raises
  it at the position where R1's walk would. So refusal messages match as well as outputs.

Oracle: `compiler/tools/r1_corpus_oracle.exe DIR [--chain] [--against DIR] [--out DIR]`.

| Corpus | Result |
|---|---|
| `FormalRV/Examples` | 28/28 artifacts identical (with `FiveQubitCall`, `FiveQubitPrep`); with `--chain`, 37/37 sources agree with R1 (outputs and refusal messages) |
| `compiler/test` | with `--chain`, 77/77 sources agree with R1 |
| `compiler/examples` | with `--chain`, 32/32 sources agree with R1 |
| `GE2021`, `CainXu2026`, `Gidney2025` | identical to the frozen R1 baseline; Gidney2025's refusal message is identical |

The test and example directories contain some stale sibling `.qec` files that R1 itself no
longer reproduces. The chain agrees with R1 on those sources too.

### Lean (`FormalRV/Compile/Passes/`, index in its `README.md`)

All proofs are complete. They use only `propext`, `Classical.choice` and `Quot.sound`.

**Headline.** `EndToEnd.compile_sound` composes the three proved passes. For a source program
whose VQEC image (body and gadgets) the L5 rules currently cover:

- the emitted `.qec` program runs under the per-statement semantics with the declared code on
  `V R V† ⊗ |0⟩`, for a state `R` of the extended logical register (the data wires, then every
  logical-ancilla block);
- the source runs under `Instrument.eval` on the view of `R` before any preparation: the data
  wires, with every source ancilla port `|0⟩` (with no ports, `R` itself);
- at every call budget covering the program's rank ceiling at the parameter point
  (`programFuel`), both runs succeed;
- the QEC branches have the mixture of branches related one-to-one, in outcome order, to the
  source branches.

In each related pair, the physical state encodes an extended state whose view, through the
branch's wiring of source ports to logical-ancilla blocks, is the source state; the seam is
idle; and every live source record equals the parity of its band.

Two obligations remain at the parameter point, both decidable (`Certify`): the source
operands and ports fit the register (`LeavesOK`), and the printed program's targets are
represented and its deliveries provided by the model (`QOK`, on the `.qec` file).

**Ports and preparations.** The `.qec` program is in SSA form for ancilla qubits as it is for
classical records. Each preparation of a source ancilla port defines a fresh logical-ancilla
block, and no block is defined twice. Preparing and reusing physical ancillas is the VM's job,
below this layer. A retired block is a dead value, which may still be entangled with the data.
So the relation is not an equation between the physical state and an encoding of the source
state. `WireView` relates the source register to the extended register by a *wiring*: which
source wire each extended wire currently carries, the live values. The *view* traces out the
dead extended wires, reads live ones at their source wires, and puts `|0⟩` on unprepared
ports.

A port operand resolves only to its port's latest block, and the relation shows that block
is live. So every emitted operand addresses a live value, which is what the VM needs to reclaim
dead blocks.

- Pauli words on live wires pass through the view (`lifts_product`). So measurements and
  frames on ports transport exactly as on data.
- A preparation rebinds the port's source wires to the fresh blocks and kills their old
  carriers. Preparing the extended blocks and viewing through the new wiring is the source
  preparation of the old view (`view_prep`). The proof has one entrywise fact:
  resetting a source wire is viewing without its carrier (`reset0_view`).
- The source's canonical preparation channel is the same bit-level channel (`carrier_channel`,
  through the existing chart of its port partition).

The wiring is per branch and existential in the relation, so a port barrier only forgets what
the rules know. The invariant that every live logical-ancilla wire lies below the cursor makes
preparations fresh; it turns the loop pitch into a semantic premise (the loop invariant is
indexed by trips, `simKR_runRange`).

**Rotations.** A source `ppmrot(θ) P with m magic states anc[a,b) c[e,f)` lays out as one
`ppmrot` statement on the represented target, its ancilla and record reservations offset by
the cursors, which then advance past them. In the ideal semantics both sides conjugate by
`cos θ · 1 − i sin θ · P`; the source rotation transports through the encoding because the
logical operator intertwines with the encoder (`RotationPrimitive.intertwines`) and through
the wiring because the view lifts linear combinations of lifted words (`lifts_rotOf`). The
reservations bound physical resources only.

**Loop pitch over a growing trip.** A rotation's reservation may grow with the loop binder
(`anc[0, i+2)`). R1 then lays every trip at the pitch of the widest one, an upper bound of the
width over the range found by a polarity walk (`Gexpr.extremes`). `LayoutPitch` mirrors the
walk and proves it sound (`extremes_sound`): at every binder value in the range, the pair
brackets the width. The loop rules already asked only that every trip fits within the pitch
(`Cursors.Within`), so no rule changed; `derive` now checks the trip's exact width against
the body's layout and takes the bound as the pitch (`within_of_bound`).

`EncodingInstance.multiBlock` shows the encoding hypothesis holds for every code with a
`CertifiedCodeBlock.Certificate`, for any number of data blocks and logical-ancilla blocks in
the compiler's register layout. Physical block `B` sits on wires `[n·B, n·(B+1))` and logical
wires `[k·B, k·(B+1))`; logical-ancilla block `b` is physical block `cd + b`. Its delivery
model prepares the resource state through the encoder (`encDeliver`). The instance reuses the
tensor-power certificate `BlockRegister.certificate` and `declared_intertwines`. The existing
receipt certifies the non-CSS [[5,1,3]] code, so the theorem is not vacuous. The Surface
[[9,1,3]] code declared by the example artifacts has no receipt yet.

| Pass | Modules | Results |
|---|---|---|
| L3 | `Desugar` | Rules ⇔ function (`desugars_iff`); a Boolean checker; `eval_sound` at every call budget, for every leaf algebra reading `meas` as singleton `Z` (both canonical algebras do) |
| L4 | `Select`, `SelectSound`, `FrontPasses`, `SelectLayout`, `EndToEndPassesM` | Rules ⇔ function (`select_iff`); the VQEC semantics; `soundL`: the VQEC semantics over a layout equals the source semantics at every call budget; `front_soundPL` composes L3, L4 and the optional passes |
| target | `QecSemantics`, `QecMixture` | Per-statement semantics; branch mixtures and the congruence lemma |
| template | `SurgeryTemplate`, `CodeModel` | `surgeryBlock_measures(_code)`: the eight printed statements are exactly the projective logical measurement, with the laws derived from the code's signed stabilizer certificate |
| ports | `WireView` | Wirings and their view; `lifts_product`, `view_prep`, `reset0_view`, `carrier_channel` |
| L5 | `LayoutRules`, `LayoutRulesM`, `LayoutSim`, `LayoutSimM`, `LayoutKernels`, `CallScope`, `CallScopeM`, `LayoutSound`, `LayoutSoundM`, `LayoutCall`, `LayoutCallM`, `LayoutMainM`, `LayoutPitch` | Rules for sequence, measurement, frame, conditional frame, rotation, guard, parameter branch (symbolic and constant), ascending and descending loops, calls and preparations, with data and port operands; rotations by the intertwining of the logical rotation with the encoder (`simK_rotate`); loop pitches bounded over the binder's range (`extremes_sound`); `lookup` and `plookup` soundness; loops by a trip-indexed invariant (`simKR_runRange`); preparations by rebinding the wiring (`simK_prepare`, `portsOK_prep`); calls by rank (`callsOKs_fuel`), with dynamic and static scope reconciled (`called_static`); `lays_simK`, `run_sound`, all over a family table; `ofGPred_bracket` |
| conversion | `LayoutConv` | `conv_sound`: a program that agrees with the rules' output after canonicalising expressions (R1's Iverson conditionals, R1's folding of literals and guard clamps, then the verified normaliser) and flattening sequences has the same successful runs |
| L5 function | `LayoutDerive` | `derive` lays out a VQEC program with R1's choices and checks every side condition; `derive_sound`: every result is a derivation |
| L2 | `Hygiene` | R1's renaming ported (`normalize`); the α-variant check `hygieneOK`; `eval_hygiene`: a checked renaming runs exactly as the original under the dynamically scoped source semantics |
| all | `EndToEnd`, `Validate`, `Certify`, `EncodingInstance` | `compile_sound` (the family-table `compile_soundMP` at one family), `compile_sound_conv`, `compile_sound_derive`, `compile_sound_validate` (from the decidable `validateBody`); `compile_sound_program` (from the decidable `validateProgram`, gadgets included); `compile_sound_certified` (source obligations decided by `operandsB`, the printed program's by `qokB`, certified code blocks); non-vacuity at every count of data and logical-ancilla blocks, with delivery (`multiBlock`) |

Three findings the rulebook makes explicit, which R1 leaves implicit:

- **Capture.** A loop inside an `embed` may not rebind a variable of the data base `δ`. `δ` is
  symbolic in the output but evaluated once in the source. R1 relies on hygiene renaming; the
  L4 loop rules carry the premise `v ∉ fv(δ)`.
- **Reserved names.** The source must not mention `rv_database`. Admission enforces this;
  `reservedFree` states it.
- **Reads after a guard.** A read after a guard of a slot the guard's body may write is
  refused: the slot is a barrier. This is R1's `maybe_written` rule, and it is sound only in
  the barrier form. Simply dropping the body's bindings would expose stale older bindings.
- **Calls cross two scoping disciplines.** The source semantics scopes a callee dynamically
  (the caller's environment stays visible under the formals); the `.qec` semantics statically
  (formals, then globals). They agree only when gadget bodies read nothing but their formals,
  the data base and globals no formal or loop binder shadows. `validateProgram` checks this
  (`Closed`, the binder conditions). `AutomaticRenaming/nested.qppm` fails it: its loop binder
  `i` shadows the global `i`, which R1's hygiene renames.
- **Ancilla SSA is a partial trace.** Each preparation defines a fresh block (SSA; the VM
  reuses physical ancillas). The source resets its port in place. The two agree exactly when
  dead blocks are traced out (`WireView`), not as an equation of states.
- **The pitch is semantic once ports move.** Records alone never needed trip disjointness.
  But a trip's preparations must lie below the next trip's cursor, or the next trip's
  "fresh" blocks could be live. The loop rule's pitch premise now carries that.
- **A pitch is a bound, not a width.** When a trip's width grows with the binder, R1 pads every
  trip to the widest. The loop rule's premise is an inequality (`Cursors.Within`), so the
  padded layout is a derivation; its pitch is sound by `extremes_sound`.
- **R1 prints brackets folded.** `if i = 0 … else …` loops the else arm over
  `1 − [i = 0]`, which R1 folds to `1 − (1 − i)`: literal arithmetic, `0 − x = 0`, and one
  guard clamp `1 − (1 − ·)` absorbing another. The verified normaliser keeps monus terms as
  atoms, so the unfolded spelling normalises to a different nest of clamps. Conversion now
  applies R1's folding first (`rfold`, each rule a proved identity); seven corpus programs
  that differed only in this spelling now validate.

**Reach.** `r1_corpus_oracle.exe DIR --census [--calls]` classifies every program body R1 accepts. It
checks the VQEC constructors against the rules, and replays the rules' record discipline
(last-writer lookup, barriers). On 2026-09-26:

| Corpus | In the rules | First blocker elsewhere |
|---|---|---|
| `FormalRV` (39 sources: 32 bodies R1 accepts, 3 refused, 4 without a body) | 28 (26 before rotations, 18 before preparations, 11 before calls) | recursive gadget 4 |
| `compiler/test` (77 sources: 63 accepted, 14 refused) | 57 (49 before rotations, 22 before preparations, 13 before calls) | recursive gadget 6 |

"In the rules" is a syntactic census. A body is certified only once R1's actual output is
matched against a derivation.

**Translation validation.** `validateBody` decides, for a source body and a printed body:
Lean selection (L3, L4), then `derive`, then `conv`. `compile_sound_validate` turns an accepted
pair into the end-to-end theorem.

On 2026-09-26 every one of the 85 programs in the census was rendered by R1 and validated by
evaluation (`validateHygienic`, gadgets included): **72 validate**, among them `DJ`, `Grover`,
`MeasAdder` and `Shor`, and 13 are refused by `derive`. With recursion (below), on 2026-09-27,
**81 of the 96 programs R1 renders validate**: the same 72, `GE2021`, both `Lookup`
programs, five of the six recursive fixtures, and `FiveQubitRotation`. `CainXu2026`
(`cxPhaseFixup`) and `RecursivePortPreservation` (a port read across a call) join the call
effects row below. The four remaining sources (`Cuccaro`, `Gidney`, `ModMult`, `primer`)
are gadget libraries without a program body. The readers now accept a file without one, and
`validateLibraryHygienic` validates all four (78 gadgets, three libraries renamed by R1):
`compile_sound_library_hygienic` states that every printed gadget implements its renamed
source gadget at every call budget, and that a client program capturing none of the library's
globals runs the same against the renamed gadgets. With loop exports (below), **86 of the 96
programs validate**: the five fixtures that read a loop's records after it join. With call
effects for records (below), **88 validate**, among them `CainXu2026`: both papers R1 compiles
now validate end to end (`GE2021` as committed; on 2026-09-27 its working copy was being
rewritten, and R1 refused that version for lacking a code declaration). With call effects
for ports and precise guard masks (below), **93 validate: every program R1 now renders**.

The three programs left (`IncomingRecord`, `ScalarRecordWriters`,
`ScalarNestedRecordWriters`) had a gadget read a record its caller bound (`when c[r]` in
`consume(r)`). R1 printed `frame on c[r, r+1)`: the record bits at offset `r` of the gadget's
own record frame, which no statement writes (in `IncomingRecord`, bit 56; the caller's
`c[50]` outcome is in bits 4–5), so the printed program dropped the correction whenever the
measurement returned 1; R1's own classical-SSA check reported the read as unwritten. By the
encapsulation rule a callee never reads its caller's state and a caller never supplies it
implicitly, so R1 no longer prints such a read. It reads the *source record register*
instead (2026-09-27): one mutable cell per source record index, which every write of that
register stores (`.qec`: `source c[i] <- c[lo,hi)` after the measurement; the read is
`source c[i]`). The gadget names the cell by the source index its own formals give, so no
source syntax was needed and nothing is passed implicitly. R1 turns the register on only when
a read needs it: the three programs change and every other R1 output is byte-identical
(`r1_corpus_oracle --chain`, which also shows the OCaml pass chain agreeing). By the owner's
decision the register also serves a read whose newer writer may alias it or whose latest
writer a runtime guard may have skipped (R1 used to refuse both): six more fixtures compile,
every other output is again byte-identical, and so are `GE2021` and `CainXu2026`, while
`Gidney2025` now compiles through R1. The refusal controls these flipped are now checks that
the read names the register cell, and `record_selection` compares 106,656 source and target
traces, register reads included. R2 lowers a
store to a one-trip `parity` into `source c[i]`, and both VMs accept the register; the three
programs compile through the system layer and pass native and literal VM admission.

Lean has the register too (2026-09-28). `QParamQEC.Syntax` gains the selector `CSel.src` and
the statement `Stmt.storeSrc`; the artifact reader and printer, and every module matching the
shared syntax, have their arms. The target state carries the register (`State.source`), and
the top theorems start it at the source's input records. The rules gain `measureStore`,
`condFrameSrc` and `guardSrc`. The layout state names the kept registers (`LState.mirror`, set
by `Protocol.mirror`, which `keptRegs` reads off the printed file), and no rule changes it. The
simulation relation gains `Rel.mirror` (every kept register's cells equal the source's records),
and between a surgery block and its store, `RelAt` exempts the one cell the store writes. A call
requires its callee's summary to keep the caller's set, so a gadget is still laid out once, on
its own. R1 and `derive` make the same choice by construction: once a register is kept, every
conditional frame and runtime guard reading it reads the cell (`Rules1.read_record`), whatever
either lookup finds. A parity family keeps its bands. This changed no R1 output. Two fixtures,
`CallLoopGuard` and `ReadOnlyLoopGuard`, needed it: R1 hides every earlier binding of a register
at a loop that writes that register anywhere, while the Lean lookup bars only the slots the
loop writes. All ten programs that keep a register validate, and
`PassesSourceRegisterCertified` certifies `FiveQubitSourceRegister` end to end.

Four changes took the count from 60 to 72, none of them to a layout rule:

- **The kernel readers were behind R1's printer.** R1 prints a merge whose factors it cannot
  prove commute as `commuting=required`, and so does the Lean printer (`ArtifactSurface`); the
  reader accepted only `unchecked`. The source reader failed on a `define` continued over
  indented lines, and on the controlled twins `!ctl!g` the front end generates. All four large
  examples now read, and so do `GE2021`, `CainXu2026` and `Lookup`.
- **Record slots got the port slots' arithmetic**: `m[6·i]` is read past a binding of
  `m[6·i+1]`, and a slot spelled `48+1` matches a read of `m[49]`.
- **The `commuting` annotation is not ideal semantics.** It is R1's claim for the next layer
  (`required` asks it to check). The rules emitted `proved` everywhere; conversion now erases
  the annotation.
- **Hygiene** (below): `Shor`, `nested`, `Captured` and both `Normalization` fixtures.

**Hygiene.** R1 renames source names before lowering (`Qppm_hygiene.normalize`): a gadget formal
that shadows an ambient name which some call binds to another value becomes `qecParam⟨k⟩`,
and a loop binder already in scope becomes `qecLoop⟨k⟩`. The `.qec` semantics scopes calls
statically, the source semantics dynamically: a callee sees its caller's bindings under its own
formals. Renaming is therefore invisible to the source only where no gadget a call reaches reads
the renamed name as a global. `Hygiene` splits the pass the translation-validation way:
`normalize` ports R1's algorithm (including OCaml's right-to-left evaluation of constructor
arguments, which fixes the counter order) and reproduces R1's names on the whole corpus;
`hygieneOK` checks the α-variant (binders kept or fresh, formals renamed injectively, no free
name captured, and the global condition where the renamed scope calls a gadget); and
`eval_hygiene` proves a checked renaming runs exactly as the original, for every leaf algebra
that reads its context through expression values (`sourceLeaf_respects`).
`compile_sound_certified_hygienic` composes it with the rest.

Three fixes on the way to these numbers changed no rule. The pitch is bounded over the range
(above). Conversion applies R1's folding (below). And `derive` lays a loop body out from the
loop's entry cursors instead of from zero: from zero, a port bound before the loop and the
trip's fresh port both sat at block `0`, so the trip's parent count differed from every real
trip's (`ScopedLoopParents`, `NestedPortBounds`). R1 separates the two by the ports' loop
depths (`separate_logical_scopes`); from the entry cursors the normaliser proves the blocks
distinct. Port lookup also gained R1's slot arithmetic: bindings at `i` and `i + 1` are
distinct (`LocalSequence`).

**Loop exports.** R1 lifts a loop's records out of it (`lift_exports`): after
`for i … -> c[2*i+1]`, a read of `c[2*j+1]` in a later loop takes trip `j`'s band. The rules
now have the same entry: a family `c[f(x)] ↦ band(x)` for `x ∈ [lo, hi)`, placed newest after
the loop. `exportOK` admits it: `f` strictly increasing in the trip (a normalised positive
difference), the trip ending with `f(v)` bound to `band(v)`, and no other entry the trip adds
in that register (so no later trip overwrites an earlier trip's slot). The simulation keeps
the invariant in the trip's own record map: during trip `j`, the family covers `[lo, v)`, read
with `v` bound to `lo + j`, so the derivation of the body carries it and every rule preserves
it without a new frame argument. At the trip's end, `export_fold` extends it to the trip's own
slot, from the band `lookup` finds. A read resolves against a family by solving the index for
the trip (the read's variables, or the affine solution at a constant) and placing the solution
in the range by the facts: a loop binder whose range lies inside, or constants in order. The
five lifted-export fixtures validate, and `PassesExportsCertified` certifies
`FiveQubitExports.qec` in the kernel.

**Call effects.** A call used to bar every record slot below the callee's bindings. It now
keeps the caller's bindings, hidden only where the callee's own entries hide them, and a loop or
guard around a call bars only what the callee's bindings cover (`callSlots`; a callee family
covers its register). The proof needs no frame property of the semantics. The caller's
bindings are frozen in the caller's environment into entries that name nothing (`Entry.frozen`:
a register and cells `(slot, lo, hi)` of absolute records), appended below the callee's empty
record map. By `lays_addRecs` the callee's derivation remains a derivation over them, since
every rule prepends and every read a derivation makes is answered above them. The callee's own
simulation then keeps them, and `rel_afterCall` unfreezes them in the caller. `RecordSelection`
validates, and so does `CainXu2026`: `cxPhaseFixup` reads a loop's family across two calls and
inside a loop that calls. `PassesCallEffectsCertified` certifies
`FiveQubitCallEffects.qec` in the kernel. Ports still take a barrier after every call; the
same construction applies to them.

**Allocation.** The ideal semantics cannot see a forgotten ancilla: every check measurement
uses an ancilla the semantics creates and releases. A second semantics of the same printed
program, the allocation ledger (`Allocation`), sees only allocations. It walks the program,
entering calls in the callee's frame and walking a guard's body with its bands leaving scope
after it, and fails on:

- a band allocated twice, in absolute indices: `alloc`, an extraction's `using ancilla`
  workspace, a rotation's workspace, `alloc LogicalAncilla`;
- a helper, check ancilla or logical-ancilla block named by `prepare`, `merge`, a
  delivery or an operand before it is allocated or after its scope ends;
- a helper that is not one qubit, a merge whose check ancillas are not one per check
  measurement (two per round), an extraction whose workspace is not one qubit per stabilizer
  measurement of its parent blocks per round.

`ledger_sound` proves the walk succeeds for every derivation of the rules, at every
parameter point and every budget above the rank ceiling, and ends with every band below the
final cursors. The invariant `Good` states that every band lies below the cursors and every
bound port names a block in scope. Each rule preserves it: the surgery block allocates its
helper, check ancillas and workspace at the physical cursor and advances past them
(`alloc_surgery`); a loop trip starts within its pitch (`alloc_trips`); a branch's arm runs
once or not at all; a call's callee starts at the caller's cursors, and its finish is the
caller's cursor after the call (`allocCallsOK_fuel`). Conversion keeps the walk
(`allocBody_conv`). `totalsB` checks, by normal forms, that the header's totals cover the
final cursors, and `ledger_sound_program` concludes `withinTotals` for a validated program.
By evaluation, `totalsB` accepts every validated corpus program but `ConditionalIndices` and
`ConditionalRotation`, whose headers count only the arm a parameter branch takes; the walk
itself (`allocRun`) succeeds on 104 of the 105 rendered artifacts at their witness points
(`Shor` exceeds the harness's time limit, since the walk unrolls every loop).
Qubits are virtual (SSA); reusing them is the machine layer's job. Surgery geometry is out of
scope by design: qubits are fully connected, and the machine layer routes a pair before each
two-qubit gate.

**Call effects for ports.** A call used to bar every port slot. It now keeps the caller's
port bindings below the callee's instantiated ones, by the construction used for records:
the caller's port entries are frozen into entries naming an evaluated slot and an absolute
logical-ancilla block (`PEntry.frozen`), appended below the callee's empty port list; the
callee's derivation stays one over them (`lays_addPorts`: a port a derivation resolves is
resolved above them), its simulation keeps each except where the callee prepares, and
`rel_afterCall` unfreezes them (`pholds_freeze`). A loop or guard around a call bars the slots
the callee's final port entries cover (`pcallSlots`), not every slot. A recursive gadget's
self-call bars the recurrence's port slots `pbar` (`RecInfo.pbar`): empty when the finish binds
no port, `*` otherwise; `pbarOK` checks that `pbar` covers every port entry of the finish at
any actuals, and `rel_selfWeaken` uses it. `CallReturn`, `EffectLoop` and
`RecursivePortPreservation` validate, and `PassesPortCallCertified` certifies
`FiveQubitPortCall.qec` in the kernel: a `|T⟩` port prepared before a call and read after
it, and a port the callee prepared.

**Guard masks.** After a guard or parameter branch, a slot its body prepares at a source slot
is masked, not barred: `PEntry.mask s` hides exactly the slot `s` denotes in the guard's
environment, and a read passes it when the slots differ by a positive constant. A loop's or a
call's slots stay barriers (a loop's name its binder, a call's its callee). `lays_pmasks`
shows the body's new entries are masked at every parameter point, and `rel_exitM` carries the
relation out of the guard, or out of a branch arm run under its reserved binder (masks name
only source names, `pmasks_free`). `PortOverwrite` and `NestedRuntimeGuards` validate.

**Recursion.** A self-recursive gadget is laid out against its own recurrence, as R1 does
(`Recursive_contract`). The validator finds the rank formal `r`, the one every self-call
passes as `r - 1`, and counts the self-calls one level makes (a call in a loop of literal
trip count once per trip). It then lays the body out twice:

1. with every self-call reserving nothing, which gives one level's cost `L`;
2. with every self-call reserving `[r ≠ 0] · S(args)`, where `S = levels · L` is the solved
   recurrence. Its finish `F` is the gadget's summary.

Two pieces of the rules make this sound:

- **Facts.** A judgement `Lays C F Γ v q Γ'` carries the facts `F` that hold wherever `v` runs:
  loop ranges, and the brackets of the enclosing branch arms. A self-call is laid out only
  where the facts show `r ≠ 0` (`rankNZ`); that is why the reservation's guard is 1 there.
- **Rank ceilings.** The ceiling `C` is an expression: a gadget's position plus its depth,
  which is `r` for a recursive gadget, and for any other gadget the sum of its callees'
  depths at their actuals. Every call's rank must lie below the caller's ceiling under the
  facts. A self-call's rank, `position + (r - 1)`, is below `position + r` because the facts
  show `r ≠ 0` (`selfRankOK_sound`). The call-budget induction then runs unchanged.

The certificate `recOK` is decided by normal forms. Each self-call descends, `L` is the same
at every self-call's actuals, and `F` equals `L` plus the reservations. `recOK_sound`
concludes `F = S` at every parameter point, the identity R1's
`RecursiveResourceCheck.checkLayout` states. It needs only `levels(r) = 1 + c·[r ≠ 0]·levels(r − 1)`.
A self-call is then the ordinary call of the summary, weakened to barriers
(`selfCallsOK_of_callsOK`). None of this trusts the probe: any `L`, rank formal or call count
that passes `recOK` is sound.

**Programs with gadgets.** `validateProgram` extends this to whole files. It lays out every
gadget from zero cursors in call order, records the finish state as the gadget's summary with
its position as rank (`summaries`, unverified), then checks each summary (`checkGadgets`):
the printed gadget has the calling convention's formals, its body converts from the rules'
layout, callees have lower ranks, and names respect the globals. `compile_sound_program`
turns an accepted file into the end-to-end theorem. `Certify.operandsB` decides the remaining
operand hypothesis at a parameter point, through the calls, and `compile_sound_certified`
states the result for any certified code block.

**Kernel-checked artifacts.** `Examples/CompilerExport/PassesLayoutValidation` proves
`validateBody` accepts all eleven such bodies whose `.qec` is on disk, each file read by the
kernel-checked reader (about 20 s of kernel time each). These include symbolically aliased
multi-block merges (`ZZmerge`), loops and conditional frames. `PassesGeneralCode.certified`
completes one of them semantically: R1's `ArtifactGeneralCode.qec`, run against its own
declared [[5,1,3]] code on the encoded input, simulates its source at every call budget. The
others need a receipt for their code (Surface [[9,1,3]]). `PassesCallValidation` proves
`validateProgram` accepts the three R1 artifacts with calls whose `.qec` is on disk
(`PauliCall`, `GadgetLoop`, `parallel_frames`, about 69 s in total).
`PassesCallCertified.certified` is the first certified artifact with calls:
`Examples/FiveQubitCall/FiveQubitCall.qec`, a measuring gadget called on two [[5,1,3]]
blocks. Every hypothesis is a kernel computation (`valid`, `rank`, `operands`,
`obligations`) except the code block certificate. `ArtifactRead.lean` needed two missing
constructor cases after the one-carrier refactor; `ArtifactReflection`'s stale object file was
rebuilt.

With ports, `PassesLayoutValidation` covers fifteen bodies. The four new ones prepare on source
ancilla ports: repeatedly (`ArtifactRepeatPreparation`), under runtime guards
(`ArtifactGuardedPreparation`, `ArtifactGuardedOverwrite`), and a three-port `|CCZ⟩` on a
code with two logical qubits per block (`MultiLogical`). `PassesPrepCertified.certified` is
the first certified artifact with a magic-state preparation:
`Examples/FiveQubitPrep/FiveQubitPrep.qec` prepares `|T⟩` on a logical-ancilla block of the
[[5,1,3]] code, measures across the data block and that block, and reads the port out. Its
delivery is the encoded preparation. `PassesRotationCertified.certified` is the first certified
artifact with rotations: `Examples/FiveQubitRotation/FiveQubitRotation.qec` at `n = 2`,
`e = 3`, a gadget whose loop prepares `|CCZ⟩`, measures across the data block and a port
block, and rotates by `π/2^e` with a reservation growing with the binder (R1's padded pitch),
then a rotation about `X̄`. `PassesHygieneCertified` validates `AutomaticRenaming/nested.qec`
through hygiene and certifies `Examples/FiveQubitHygiene/FiveQubitHygiene.qec`, laid out
from a source in which R1 renamed a shadowing formal and a shadowing loop binder; the theorem
is about the source as written. `PassesRecursionCertified` certifies
`Examples/FiveQubitRecursion/FiveQubitRecursion.qec`: a gadget `walk(r)` that measures and
corrects the data qubit and calls itself twice at `r - 1`, at `n = 2` and call budget 4 (the
program's rank ceiling there). The larger programs (`GE2021`, `Lookup`, `MeasAdder`, `Shor`,
`DJ`, `Grover`) validate by evaluation. Their kernel checks are not written yet.

### Migration

**Production switched on 2026-09-30** (the owner's decision). `Qec_lowering`
(`compiler/lib/qppm_to_qec/qec_lowering.ml`) chooses the lowering of each program:

- the pass chain (`Lower_passes.compile`) for a single-code program whose optional passes the
  chain implements;
- R1 (`Rules1.compile`) for a multi-code layout (`--layout`) or any of `ccz-twist`, `autoccz`,
  `batch`, `parallel-toffoli`, `reset-read`, `fuse-fanout` and `pipeline-carry`, which are not
  in the chain yet. (Since then the chain lowers layouts, `fuse-fanout`, from 2026-10-12
  `reset-read` and from 2026-11-03 `record-fanout`; `Qec_lowering.r1_only` is the list in force.)

`prepare_qec` prints the lowering it used and why (`Lowering with …`), and `--r1` forces R1.
`main.exe` lowers through the same choice. On the default options the chain and R1 print
byte-identical programs for every source (the oracle, 160 of 160), and the chain's fusion
counters replace R1's in `prepare_qec`'s report.

With optional passes two differences are known, and in both the chain's output is the one
to keep:

- `fuse-h`: R1 writes a conjunction (AND) selector for a frame the chain writes as two
  frames, one per record. The correction is their parity, so R1's frame is wrong on 15 of the
  16 outcome branches of the four records involved.
- `fuse-cx` with `fuse-cx-pair` and `fuse-toffoli`: R1 also fuses a `CX` with the trailing
  negative quarter of a Toffoli pattern. The chain leaves that quarter unfused, so its
  output has more merges.

A third difference is closed (2026-11-16). With `fuse-cx-pair` R1 fuses a `CX` whose `Z_c` quarter
comes first, `R(Z_c) R(Z_c X_t) R(X_t)`, as the Toffoli fusion leaves the first of two CNOTs from one
control; the chain matched the order `R(Z_c X_t) R(Z_c) R(X_t)` only and left that CNOT as three
rotations, one of them a product of a Z and an X on the data. `Lower_fuse.match_fused` now has R1's
second arm under the same option. The leaf is the `Fused` leaf of the first arm: the three rotations
commute, so the pattern's operator is the same; the Lean matcher of the overlay has the first order
only. Control: `test/fuse_cx_order.ml` (the chain prints R1's file on both orders, with and without
the option).

R1's walk (`Rules1.lower_step`, `lower_pass`, `lower_to_fix` and the `compile_analyzed` body)
stays until the options above are in the chain; then it is deleted, and the helpers it
shares with L5 move into `Lower_layout`.

## 7. Next steps, in order

§8.7 orders this work together with the L5 split and the optimization passes.

1. **Every program R1 renders validates.** Done 2026-09-28 (§8.9, step 8): every program R1
   renders in `compiler/test` (69), `FormalRV/Examples` (42 and the 4 libraries),
   `compiler/examples` (30; the two multicode files are excluded, §8.8 Q6) and the three papers
   validates, under `derive` and under the split, by default and with `dead-port-read`.
   The header-totals check (`totalsB`) now compares canonical forms (`ce`), as `pitchOK`
   does, and accepts `ConditionalIndices` and `ConditionalRotation` too. Their raw final cursors
   and headers normalised differently on clamp atoms (`1 - (1 - x)`), though the canonical forms
   are equal.
2. **Large programs in the kernel.** `GE2021`, `Lookup`, `DJ`, `Grover`, `MeasAdder`, `Shor`
   and the four libraries validate by evaluation. **Done 2026-10-01 for all of them,
   `Gidney2025` included** (see the end of this item).
   A whole check in one `decide +kernel` fails for all but `DJ`: Lean reports
   "(kernel) excessive memory consumption" as "did not reduce". The kernel keeps every
   intermediate term of a declaration, and its memory also carries over from one declaration
   to the next within a process. So `Examples/CompilerExport/PassesKernelSupport` splits the
   check into parts, each its own declaration, with theorems that assemble them without
   evaluating anything (`validateHygienicFile_of_parts`, `validateLibraryFile_of_parts`):
   hygiene, the gadget count, one part per summarised gadget, the rest. A gadget whose
   conversion is too costly is split again, into everything but the conversion
   (`partGadgetCore`) and the conversion chunk by chunk, over the pre-order nodes of the
   normal form (`lin`, injective; `partGadget_of_parts`, `coversB`). `gen_kernel_examples.py`
   writes each example as a chain of modules, one heavy part per module, each importing the
   last, so a build checks them in separate processes one after another. The syntax trees are
   the compiled readers' parses (`qec_tree_def`, `source_tree_def`, `gadgets_tree_def`): at this
   size reading the text in the kernel exceeds its memory, so text-to-tree is the examples'
   trust boundary, as their docstrings say. `DJ` and `Grover` are kernel-checked. `Lookup` is
   not reachable this way: single nodes of its recursive gadget carry derived cursor
   expressions of about 1.5 million characters (the `2^(r-1)` reservations), and normalising
   one exceeds the kernel's memory on its own. Keeping `derive`'s cursors in normal form as it
   goes would fix this; `GE2021` is expected to need the same.

   **2026-09-29.** Compact cursors (`Lays.conv`) removed the 1.5-million-character nodes, and
   a diagnosis of the remaining failures (`Lookup`, `Grover` and `Shor` parts; the papers'
   tree modules) found three causes, each now fixed in the overlay:
   - *Derived `DecidableEq` in kernel-evaluated checks.* A derived instance transports the
     answer for the later fields along the proof for the first (`h ▸ …`). Reducing that in the
     kernel compares the unevaluated field terms (a derivation's output against the printed
     literal) by definitional unfolding instead of by value, and single `Stmt` nodes then cost
     700M–1G heartbeats. `Passes/KernelEq` gives structural Boolean equalities that combine the
     fields with `&&` (`KEq.nexpr`, `stmt`, `prog`, `lstate`, each with `_iff : f a b = true ↔
     a = b`). `Conv.conv`, `convChunk` and the finish-state checks of `checkGadget` and the
     split validator use them; the same node then costs the base 119M.
   - *`certify` recomputed in every part.* Each part recomputed the summaries of all gadgets
     (184M heartbeats for `Lookup`; `Shor`'s alone exceeded 8 GB). `Validate` §4b/§6a state
     the checks against summaries given as data (`certWith`, `validateProgramWith`,
     `validateHygienicWith`, `validateLibraryWith` and the hygienic library form), with
     `compile_sound_programWith`, `compile_sound_hygienicWith` and
     `compile_sound_library(_hygienic)With` concluding what the computed forms conclude. The
     summaries are untrusted: every one is checked. `PassesKernelSupport` reads them from a
     literal (`cert_tree_def`, computed by the compiled evaluator while elaborating) in
     `partGadgetW`, `partRestW`, `partLibRestW` and the chunked forms, assembled by
     `validateHygienicFileWith_of_parts` and `validateLibraryFileWith_of_parts`. The same parts
     take the file's optional passes (`FileOpts`: the readout width, `dead-port-read`, the
     fusions), so fused outputs are kernel-checked the same way.
   - *The renaming recomputed and checked in one declaration.* For `GE2021` and `Gidney2025`
     the hygiene part alone (R1's renaming `Hygiene.normalize`, the read map and the α-check
     of every gadget) exceeded the memory bound. `Passes/ValidateRenamed` states validation
     through a renamed program and read map given as data (`hygieneOKWith`,
     `eval_hygieneWith`, `validateRenamedWith`, `compile_sound_renamedWith`, and the library
     forms): `Hygiene.eval_alpha` holds for any read map closed over the source gadgets, so
     neither the renaming function nor `readsOf` is trusted. The kernel chains read both as
     literals (`renamed_tree_def`, `reads_tree_def`) and check the renaming gadget by gadget
     (`partHygGadget`, assembled by `hygieneOKWith_of_parts`).
   - *The program body in one declaration, and normalising equal nodes.* The papers' bodies
     are a few calls whose cursor arguments print at up to 220,000 characters, already in
     canonical form on both sides. A body is now checked as its layout
     (`validateBodyCore`, `partRestCoreR`) and its conversion node by node
     (`partRestConvChunk`, assembled by `validateBody_of_core` and `partRestR_of_parts`).
     A chunk compares the flattened nodes as they stand and canonicalises only the nodes that
     differ (`nodeAgree`); `linN_eq` (the normal form's nodes are the flattened nodes, each
     canonicalised: `items_cProg`, `lin_cProg`) makes that sound.

   What remains costly is the derived cursor arguments themselves. `derive` keeps its cursors
   canonical (`cCursors`), and after the papers' largest calls a cursor is a polynomial that
   prints at 150,000–185,000 characters. Deciding that the derivation succeeds forces none of
   them (20M heartbeats for `Gidney2025`'s body), but comparing one such call node with its
   printed form forces its canonical cursors, even when the two sides are syntactically equal:
   for `Gidney2025`'s node 126, 776M heartbeats and more than 16 GB. The cost grows faster
   than the size of a declaration, so such a node is checked argument by argument
   (`partRestCallHead`, `partRestCallArg`, assembled by `partRestConvChunk_of_args`): each of
   `Gidney2025`'s 150,000-character arguments then takes about 15 s of kernel time. Parts
   that still exceed the default bound run with a larger one (`resume_chain.sh`). The normaliser is the cost: canonicalising one printed
   161,670-character argument of that node, a literal, takes the kernel 42 s and 141M
   heartbeats, and the node has four such arguments on each side. `Poly.insertTermPos` and
   `insertAtom` branch on `m = m'` and `a = b` with derived `DecidableEq`, the transport the
   kernel reduces by unfolding unevaluated terms, and `Poly.add` inserts term by term. Structural
   Boolean tests there (a change to the shared `Core/Symbolic/Poly.lean`, or an overlay copy of
   the normaliser proved equal to `norm`) and balanced merges would lower it.

   **2026-09-30, the shared normaliser changed** (the owner's decision). `Core/Symbolic/Poly`
   now tests equality structurally (`NExpr.eqB`, `Mono.eqB`, `Poly.eqB`, each with `_iff`) in
   `insertAtom`, `insertTermPos`, `take` and `Poly.ifLt`. `Poly.add` merges the second sum
   into the first (`mergeTerm`) instead of inserting term by term; `Poly.add_eval` is
   reproved. The normal forms are the same: on 206,058 expressions from the corpus the old
   and new `norm` print identically, and `Canon`, `Pins`, `Tactics` and `TacticPins` build
   unchanged. The kernel canonicalises the 161,670-character argument above 11 times faster.
   After the install, `Gidney2025`'s whole chain was rerun against the new normaliser on a
   snapshot of the shared cache built from the final tree (2026-10-01, `chain_k5g.sh`). All
   135 modules pass at `-M 16000` with no larger bound needed, including the parts for gadgets
   51 and 52, which had exceeded 38 GB before. `PassesKernelGidney2025.valid` is accepted with the
   standard axioms only. **All 15 large programs are now kernel-checked.**

   Kernel-checked (`#verify_clean valid`, standard axioms), each chain's parts on one snapshot of
   the overlay: at the default `-M 8000`, `DJ`, `Grover`, `MeasAdder`, `Lookup`, `Shor` (1161
   merges), the libraries `Cuccaro`, `Gidney`, `ModMult` and `Primer`, and the optimised
   renders `GroverToffoli`, `ShorToffoli` (`--opt fuse-toffoli`) and `CuccaroReadout`
   (`--opt dead-port-read`); with a larger bound for some parts, the papers `GE2021`
   (`-M 16000` for some gadgets) and `CainXu2026` (`-M 16000`, `-M 32000` for one body node of
   446,000 characters). `Gidney2025` passes 126 of its 133 parts (the renaming, all 130 body
   nodes with the argument split, 51 of its 53 gadgets, gadget 36 at `-M 32000`); its gadgets
   51 and 52 each lay out one call of 358,000 and 400,000 characters, and deciding that layout
   took more than 38 GB before it was stopped. They wait for the faster normaliser above.
   - *Interpreter stack while reading the papers.* The readers scan a line with a
     continuation per character; the papers' longest lines (14,327 characters in `CainXu2026`)
     overflow the default stack. The kernel chains build with `--tstack=65536`
     (`build_k_ts.sh`).
3. **Complete the certificates.** `operandsB` decides the operand hypothesis at one parameter
   point; a general proof for single-factor and distinct-block products of a certified code
   would remove the per-point computation. **Done 2026-09-29 in the overlay**
   (`Passes/Certify/CertifyDistinctM`, over a family table). `distinctBM` reads only the target,
   `k` and the block counts: every factor's logical index is below `k` and its block in range,
   and any two factors are on different physical blocks or the same address, and commute by kind
   (same kind, or another logical qubit). `codeLogicalB_of_layoutM`: for any table of codes with
   `checkCode`, a valid layout of pairwise commuting factors is represented (phases ±1, checks
   commuting with the selected logicals, the symplectic table, all from `checkCode`);
   `distinctBM_sound` specialises it to the segment placement; `qokB_mono` moves the model
   obligation to the cheaper test; and `compile_sound_certified_distinctM(_hygienicM)` state the
   end-to-end theorem with `qokB (distinctBM …)`. On the corpus (226 readable files, two parameter
   points each) the test accepts every target `codeLogicalB` accepts, except at four points outside the
   programs' `requires`, where the printed operand addresses a block outside the register:
   `codeLogicalB` accepts those only because `ambient` drops wires beyond the register width.
   The per-point loop over the printed body remains; only the Pauli computation is gone.
4. **A receipt for the Surface [[9,1,3]] code** (`CertifiedCodeBlock.fromSeeds`), so that
   `multiBlock` instantiates at the artifacts' own code. **Done 2026-09-28 in the overlay.**
   The dense checks are out of reach at `2^9` (projector about 45 min, stabilizers about 7 h,
   logical action about 6.5 h, extrapolated from the five-qubit code), so
   `FastCertifiedCodeBlock` checks the same laws on the sparse columns `projected` produces,
   with one soundness theorem per law (`gramCheck_sound`, `stabilizerCheck_sound`,
   `completeCheck_sound`, `logicalCheck_sound`) and completeness split into column chunks.
   `Examples/CompilerExport/SurfaceCodeReceipt` reads the code from an artifact with the
   kernel-checked reader (`artifact_declares`), builds `receipt : Certificate code` (seeds `|0⟩`
   and `X̄|0⟩`, norm `2^12`), and instantiates `multiBlock receipt cd ca "LogicData"`. Standard
   axioms only.
5. **OCaml.** Split L5 into a pure def-use pass and an allocator, once 1–4 fix the interfaces.
6. **Owner decisions.** Approved 2026-09-30. Production runs the chain wherever it
   applies (§6, Migration). The overlay was installed into the tree on 2026-09-30 at 12:16
   (by a scratch install script: 65 files, 69 imports added to
   `FormalRV.lean`), and the shared build ran from 12:58. The install needed three repairs:
   - **Two shared proofs broken by the new constructor `PrepState.plus`.**
     - `Compile/FramedTargetAtoms.preparation`'s `prepState` case now does case analysis on the
       state.
     - `Compile/NativePlanCoverage.preparationShape` matches `.prepState state dst` and tests
       `state == PrepState.yPlus` in the arm. With the constructor in the pattern, Lean could no
       longer generate the match's equation lemmas, which `NativeResourceComposition` unfolds.
   - **`Passes/CczChain` over the lakefile's `-M 8000`.** `cczPlan_sim` peaked at 9.8 GB. It
     proved the same three record inequalities with `omega` 21 times inside the stage terms. It
     now proves each once (`h6₇`, `h6₈`, `h6₉`) and peaks at 3.9 GB.

   Before the install, a scratch mirror rebuilt all 1,159 modules the install recompiles, at the
   build's memory cap (`precheck.py`). Every remaining failure was pre-existing: the module also
   fails in the build before the install, or it imports such a module.
7. **Record parity in the layout rules (open).** The `.qppm` record-parity statement
   (`parityC`, formalrv-d5) passes through the front passes, which are proved for it. The L5
   rules (`Lays`, `Resolves`) have no rule for its target, `ParityRec`, so a `.qec` that contains
   one does not validate yet. The OCaml allocator lowers it as R1 does (`Lower_alloc`, A-Parity).
   On 2026-10-01 it gained R1's second case: a family the unit never writes is the caller's
   records, read from the kept source register (`SelSrc`). GE2021's record-parity unlookup then
   lowers byte-identically to R1.

## 8. Stage design for finishing R1 (approved 2026-09-28)

This section fixes the stages R1 is to be restructured into, the IR each stage reads and
writes, what verifying each stage means, and where each optimization now inside R1 goes.
The owner approved it on 2026-09-28; §8.8 records the answers.

### 8.1 What every stage provides

For every stage `S`:

1. its input IR and its output IR;
2. its judgement `⊢_S`, a fixed inductive rule set;
3. its function `f_S`: in OCaml one function, one match arm per rule; in Lean the same
   function, used for validation;
4. `f_S x = some y ↔ ⊢_S x ⇒ y`, or `f_S x = some y → ⊢_S x ⇒ y` where the rules leave a
   choice that the function fixes (the pitch, the fresh names);
5. one soundness lemma per rule, against the semantics of the two IRs;
6. how the printed artifact is validated: which Lean computation re-establishes the stage's
   output from its input.

A required stage preserves ideal semantics exactly, or relates the two programs by a stated
simulation. An optional pass (§8.5) has the same six items plus a regression fixture and a
measured benefit. Every stage runs on its own. A callee never reads its caller's state, no
stage supplies it, and no stage expands a gadget at a call site.

### 8.2 The stages

```
.qppm ─S0─► QPPM ─S1─► QPPM✓ ─[O-src]─► QPPM✓ ─S2─► QPPMα ─S3─► Core ─S4─► VQEC ─S5─► VQEC, ranked
      ─S6─► VQECᴿ ─[O-ssa]─► VQECᴿ ─S7─► QEC ─[O-qec]─► QEC ─S8─► .qec
```

`[O-…]` are the optional passes (§8.5), each selected separately, off by default.

| Stage | Its one goal | In → out | Rules, function, `↔` | Soundness per rule | Validation | State |
|---|---|---|---|---|---|---|
| S0 parse | text to syntax | text → QPPM | `Qppm_parse`; Lean `ArtifactRead` | trusted base | readers are Lean code | exists |
| S1 admit | names, scope, reserved names, effects, code selection | QPPM → QPPM✓, the identity or a refusal | `Qppm_admission`; Lean `Closed`, `reservedFree`, binder checks | none needed: the identity on what it accepts | recomputed in `validateProgram` | exists |
| S2 hygiene | α-rename shadowing formals and loop binders | QPPM✓ → QPPMα | `Hygiene.normalize` (unverified), checker `hygieneOK` | `eval_hygiene` | `validateHygienic` recomputes and checks | exists |
| S3 desugar | `meas`, `forH`, placed call | QPPMα → Core | `Desugars`, `desugar`, `desugars_iff` | `eval_sound` | recomputed | exists |
| S4 select | operand map; leaf to protocol request | Core → VQEC | `Selects`, `select`, `select_iff` | `SelectLayout.soundL` | recomputed | exists |
| S5 order | rank gadgets over live call edges; admit a self-call only through its recurrence | VQEC → VQEC with ranks | OCaml `Lower_passes.order`, `Recursive_contract`; Lean `summaries`, `checkGadgets`, `recOK` | `checkGadgets_sound`, `recOK_sound`, `callsOKs_fuel` | recomputed | exists; judgement `Stratified` to be stated |
| S6 resolve | def-use: every record read and port operand names its reaching definition; decides the kept registers | VQEC → VQECᴿ | new: `Resolves`, `resolve`, `resolve_iff` | §8.4 | recomputed | new, split from L5 |
| S7 allocate | fresh bands in four namespaces, loop pitch, call frames, template expansion | VQECᴿ → QEC | new: `Allocates`, `allocate`, `allocate_sound` (the pitch and fresh names are the function's choice); `LayoutPitch`; `conv` | §8.4; `ledger_sound` | recomputed, compared with R1's output modulo `conv` | new, split from L5 |
| S8 assemble | declarations, headers, merged types, totals; admission gates, which only refuse | QEC → `.qec` | `Lower_passes.assemble`; Lean `checkGadget` (formals), `keptRegs`, `totalsB` | `ledger_sound_program`; gates: none needed | recomputed | exists |

### 8.3 VQECᴿ, the one new IR

VQECᴿ is VQEC (§2.1) in SSA form. It names no source record slot and no cursor. Leaves carry
labels `ℓ` and calls carry labels `κ`, numbered in pre-order within their unit.

```
def    ::= ℓ⟨σ⟩             the value leaf ℓ of this unit wrote; σ binds the loop binders
                            around ℓ (a read of a loop export is ℓ⟨x ↦ e⟩, e the solved trip)
         | κ·def            a value written inside the call at site κ
pdef   ::= ℓ⟨σ⟩.i | κ·pdef  logical-ancilla block i of preparation ℓ
read   ::= def | src r[e]   src: the cell of a kept register (§6, source record register)
operand ::= Data λ | Port pdef P
leaf   ::= Measure@ℓ ō [store]  |  Prepare@ℓ σ  |  Rotate …  |  Frame ō
         | CondFrame read ō     |  Parity@ℓ v n (x ↦ def) π
v      ::= skip | leaf | v;v | for | fordown | if π v v | when read v | call@κ g(ē; δ)
unit   ::= (kept ⊆ {c, m}, body)
```

A write in VQEC binds a source slot; in VQECᴿ it defines `ℓ`, and every use of it is explicit.
So "is this value ever read?" is a syntactic question, which is what the optimization passes
need.

### 8.4 Splitting L5 into S6 (resolve) and S7 (allocate)

**Why the split is possible.** Neither R1 nor `Lays` makes a def-use decision from a cursor.
`lookup` and `plookup` inspect slots, never bands. R1's `match_export`, `lift_exports`,
`of_csite_with_guard`, `anc_lookup` and `loop_entry` read `esrc`, `ebnd`, the guard flags
and the effects, never `eband`. The band is payload that the lookup carries. So resolution is
a function of the program alone, and allocation is a function of the program and the
resolution.

**S6, `Δ ⊢_F v ⇒ r ⊣ Δ'`.** `Δ` holds the record entries (slot ↦ def, barriers, families),
the port entries (slot ↦ pdef, barriers, masks) and the kept registers; `F` holds the facts.
These are the entries of today's `LState`, with a definition where `LState` has a band.

```
R-Measure    Δ ⊢ Measure ō → s  ⇒  Measure@ℓ ō' [store if s.reg ∈ kept]   ⊣ Δ[s ↦ ℓ⟨id⟩]
R-Read       s.reg ∉ kept,  lookup_F s Δ.R = d   ⟹   CondFrame s ō ⇒ CondFrame d ō'
R-ReadSrc    s.reg ∈ kept   ⟹   CondFrame s ō ⇒ CondFrame (src s) ō'
R-When       as R-Read / R-ReadSrc on the guard; afterwards R := barriers(written b) ++ Δ.R,
             P := masks(b) ++ Δ.P
R-For        the trip under Δ.trip (barriers, the families of admitted exports); after the
             loop, afterLoopX
R-If         both arms from Δ; afterwards the barriers of both
R-Call       afterwards inst_κ(summary_g) ++ Δ, every definition prefixed by κ
R-Prepare    Δ[slot + i ↦ ℓ⟨id⟩.i]
```

where `ō'` resolves each port operand by `plookup`. The kept registers are decided by
running S6 twice: once with `kept = ∅`, collecting the registers whose reads find no
definition, then with those registers kept. This is R1's `with_source_register` loop, which
now reruns one stage instead of the whole compiler.

**S7, `Γ ⊢ r ⇝ q ⊣ Γ'`.** `Γ` holds the cursors, the merged-block counter and the map
`D : def ↦ band, pdef ↦ block`.

```
A-Measure    Measure@ℓ ō' ⇝ surgeryBlock(target_D ō', at the cursors) [; storeSrc]
             ⊣ cursors advanced, D[ℓ ↦ selector]
A-Read       CondFrame d ō' ⇝ condFrame [bits D(d)] target_D ō'
A-For        the trip at cursors + (v − lo)·W, W bounded over the range (LayoutPitch);
             D gains ℓ ↦ band(ℓ), with v free in the band
A-Call       call g(actuals, cursors); D[κ·d ↦ cr + D_g(d)[formals ↦ actuals]]
A-Prepare    alloc and delivery at the logical cursor; D[ℓ.i ↦ block]
```

R1's loop-depth tags on selectors (`edepth`, `bound_depth`) become internal to S7.

**Contracts.** S6: in every run, each read of `r` reads the value its source slot's latest
write produced in the source run (or that slot's cell), and each port operand names the block
of that slot's latest preparation. This is the record, port and mirror half of today's
simulation relation `Rel`. S7: `D` sends definitions live at the same time to disjoint fresh
bands and blocks, every read goes through `D`, and each template instance implements its
request. This is the template, encoding and ledger half.

**Proof route (owner's decision, Q1).**

- **A, bridge.** Make `Entry` and `PEntry` generic in their payload (`Entry α`, today
  `α = Band`). Prove `lookup_map`: the lookup commutes with mapping the payloads, because it
  reads only slots. Then prove, one case per rule, `Resolves Δ v r Δ' → Allocates Γ r q Γ' →
  Lays (Γ ⊗ D∘Δ) v q (Γ' ⊗ D'∘Δ')`. Every existing result (`LayoutSim`, `LayoutSound`,
  `LayoutCall`, `AllocationSound`, about 7,000 lines) is used unchanged, and `derive` becomes
  `allocate ∘ resolve`. The stages then exist as rules and functions, but only their
  composition carries a semantic theorem. VQECᴿ has no semantics of its own.
- **B, native.** Give VQECᴿ a logical-level semantics: the extended logical register (data
  wires and SSA blocks, no encoding) and an SSA record store. Prove S6 against VQEC (the
  dataflow and wiring half of `LayoutSim`) and S7 against QEC (encoding, templates, injective
  renaming). `Lays` becomes a derived rule set. This moves about 5,500 lines of `LayoutSim`,
  `LayoutSound` and `LayoutCall` into two halves.

Recommended: A now, so the OCaml split lands with every result intact. Then B's VQECᴿ
semantics and the S7 half, when the first SSA-level optimization needs them (§8.5).

**OCaml.** `lower_layout.ml` becomes `lower_resolve.ml` (R1's resolution helpers over
definitions) and `lower_alloc.ml` (`Local_plan`, `Resource_frame`, `slot_width`,
`Call_summary`). `r1_corpus_oracle --chain` keeps requiring byte identity with R1.

### 8.5 The tricks inside R1: inventory and placement

**Wires per block (opt-in).** `prepare_qec --wires-per-block N` lays a data block out on `N` of its code's
labels, `0 .. N - 1` (`Rules1.wires_per_block`, `data_per_block`): wire `w` is label `w % N` of block `w / N`,
and the program's block count is `ceil(dim / N)`. `N` is at most the code's `k`; unset, it is `k`. It is for a
code whose last labels are not to hold a wire: the residual pairs of a lifted-product code, which a surgery
window on a column or row also measures ([canonical lifted-product codes](CANONICAL_LP_SURGERY.md)). The window
pass uses the same number for its blocks, and without `lp-windows` refuses a layout narrower than `k`.

**Closed-program input projection (opt-in).** `prepare_qec --closed-program`
compiles only the program entry and its conservative transitive call closure.
This explicitly gives up exporting the other gadgets; without the option,
whole-program and library compilation keep their existing behavior. A library
with no program body is refused in this mode. An explicit program header with
an empty body is still an entry and can have an empty gadget closure.

`Data_footprint.closed_program` checks the original parsed names and scope, then
uses the shared `Qppm_call_scope.reachable` closure and `callees` traversal.
Both conditional arms, runtime guards, zero-trip loop bodies, embeds and
recursive calls count as edges. Missing reachable callees and ambiguous program
specification names are refused. Placement's `reachable_contexts` reuses the
same closure with its existing event edges; those more selective events are
not used for source pruning.

The driver applies this projection before entry-contract wrapping,
specialization and synthesis. `Program_source.blocks/head_kind` removes only
unreachable gadget blocks and their matching named specs, preserving surviving
text and order, the program contract and all other declarations. Reparsing must
match the original AST with exactly those gadgets removed. The original input
bytes remain the provenance and unchanged-input guard; the source stage is not
rewritten. All subsequent admission and lowering checks still run. This is an
OCaml compiler option, with controls in `test/program_completeness.ml`, not a
new source-language construct or a claimed compiler-correctness theorem.

**The cat form selected again (`cat-cells`, opt-in).** A `.qppm` compiled with the standard Toffoli form
(`prepare_mapped_qppm --accx-open`: every Toffoli window one `|AutoCCZ⟩` consumption) measures the Toffoli's
target through `X_t Z_anc`, a product a cat qubit's operations do not measure. `Cat_cells` reaches the cat form
(`TofAndOpen`, [the selection note](CCZ_SELECTION_PASS.md) §8.17) from that `.qppm`, with the front end's own
passes ([the pass chain](PROG_TO_QPPM_PASSES.md)), on every gadget body and on the program body:

1. *Templates.* P6 is inverted. Under the control skeleton (`Pass_ir`: a measurement, a call, `when`, a record
   parity and its guard, a loop, a choice) every statement starts an instance of a template: a frame, a `|Y+⟩`
   quarter rotation, a `|T⟩` injection, a synthesised rotation, a Toffoli through `|AutoCCZ⟩` or through a plain
   `|CCZ⟩`, a CCZ through `|CCZ⟩`. An instance is recognised by regeneration: its operands, its ancilla site
   and its record base are read off its first statements, `Pass_alloc.instantiate` writes the candidate there,
   and the statements found must be the statements written. The whole body must then be `Pass_alloc.run` of
   the templates read, line for line. A body that is not is refused with its name, the line and both texts; a
   body already in the cat form is refused at its first `X`-coupled quarter or AND cell. A loop whose pitch
   the allocator bounds otherwise from the printed bounds than it did from the source's is refused the same
   way: the interval bound follows the spelling, and the canonical spelling can simplify a bound
   (`Pinnacle.prog`'s `pnReverseStep`: the source's `2^(2·w3 − (2·w3)/2 − 1 − i)` prints as `2^(w3 − (i+1))`,
   whose bound over `i` is `2^(w3 − 1)` where the source's is `2^(2·w3 − 1)`).
2. *Rotations.* P5 is inverted on each block. A frame is its Pauli, a quarter rotation or an injection its
   rotation, and a Toffoli template the dictionary's Toffoli as P4 leaves it: the closed window
   `Q(Z_t) Q(X_t) Z_t ccz(a,b,t) Q(X_t) Q(Z_t)`, with the distinctness of its three wires. After an open window
   the standard form wrote the quarter `Q(−Z_t)` it gave back to the run, and that template is read as that
   rotation.
3. *`M-CxPCx`.* The cat form conjugates a Pauli between two equal CNOTs before the merge, and a `.qppm` holds
   merged rotations. Where the rotations at a CNOT's first quarter are `merge(CX(c,t) P CX(c,t))`, for `P` the
   dictionary's `Z` on `t` or `X` on `c`, they become `conjugate_cx(CX(c,t) P CX(c,t))`. Both sides are
   computed by the front end's functions (`Ppmc.merge_cliffords`, `Pass_merge.conjugate_cx`) and both are the
   product `CX P CX`. A Pauli the CNOT does not move leaves frames and no measurement; they stay as the merge
   wrote them, where the direct compile writes one frame.
4. *Selection and allocation.* `Pass_select.run` under `TofAndOpen` (`S-AND`, `S-AND-OPEN`, `S-HX` with the
   measurement that follows the block, `S-CXCX`), then `Pass_alloc.run`. A body whose statements do not change
   is kept as it was read.

A `.qppm` prints its indices as the allocator wrote them or through the verified normaliser (`Canon_emit`, as
`prepare_mapped_qppm` does). The pass reads the first spelling, then the second (`Canon_service`, which needs
`nexpr_canon`), and writes its bodies in the spelling it read, as the reader reads the front end's text.

The driver runs it first, on the parsed source: after the closed-program projection and the entry-contract
wrapping, before `--specialize` and before every other pass. It reads a body as the allocator's output, which
specialisation, root inlining, the copies of `split-residues` and the other rewrites do not keep; the passes
after it then see the source that `prepare_mapped_qppm --and-open` writes. Its line lists the bodies selected
again and counts the Toffoli windows, the Hadamards, the CNOT pairs and the conjugated Paulis.

The result is the direct compile's body (`--and-open`) wherever the standard merge and the cat form's merge
leave the same rotations, and what a `.qppm` does not print cannot change a match: the sign and exponent of a
Pauli, a rotation by a multiple of 2π, a positive quarter rotation followed by its own Pauli, which prints as
the negative one, and in the canonical spelling the source's spelling of a wire (`S-HX` compares the
Hadamard's wire with the measured one as they are written). A `|T⟩` injection is never taken into a window,
since the standard form did not take it. Where the two differ, the pass's body is another selection of the
same rotation product. On `AliceBob.prog` (53 bodies) the two forms write ten bodies differently, and the pass
gives the direct compile's statements for each of them; one is `gidneyCompare`, whose phase is a `Z` between
two equal CNOTs. On the audit root's `AliceBob.qppm`, with the options of the audit's standard point,
`prepare_qec --opt cat-cells` writes the `.qec` installed at that point.

Premise, not checked: the AND cell is the window's Toffoli only on a target that is `|0⟩` (`Ppmc.and_tel`), as
for the form itself. The pass has no Lean pass; `prepare_qec` prints `Cat_cells.status` with the lowering and
with the output's notes, as it prints the status of `reset-read`.

Tests: `test/cat_cells.ml`. The pass on the standard compile gives the direct compile, body by body, on small
sources (a Toffoli, an open window, a Hadamard that is not read out next and one that is, two CNOTs from one
control, a `Z` on the target and an `X` on the control between two equal CNOTs, a loop and a nest with a Toffoli
inside, a Toffoli through a plain `|CCZ⟩`, a CCZ window), on the measured adder and on `AliceBob.prog`, in both
spellings; a Toffoli written as seven injections keeps them; a body in the cat form, a rotation statement, an
instance with another record and an instance at another site are refused; `prepare_qec --opt cat-cells` on the
measured adder's standard compile writes the `.qec` of its direct compile and prints the line and the status,
and on the installed `AliceBob.qppm` the installed `.qec` of the standard point.

**After the copies.** A pass that copies gadgets (`split-residues`, `clone-by-value`, `window-copies`) sends
the calls it can to the copies; a gadget whose every call went to a copy is then reached by no call. With
`--closed-program` the driver closes the program again after that pass (`Split_residues.close_after`): a gadget
the program's calls reached before the copies, or a copy, that no call reaches afterwards is left out. A gadget
no call statement named before the copies stays: the items of the rotation synthesis are called by the
rotations. On the Cain–Xu program with window copies, 78 of 327 gadgets go this way; among them is the
exponentiation gadget in its general form, whose loop unrolled by two with a symbolic count the staged
compiler's span check does not prove. Control: `test/split_residues.ml`.

**A choice whose condition is a number (`literal-choices`, opt-in).** A loop whose trips choose a call by
their index, `for 0 <= i < n: if i != 0: interior(i) else: first()`, is unrolled by `clone-by-value` when its
variable reaches an address. Each trip then holds a choice with a literal condition, and the pass made a copy
for both arms: `interior__i_v0` for the call no trip makes. That copy need not be a gadget the lowering accepts
(an adder's interior cell at `i = 0` names one wire in two letters). With `literal-choices` a choice whose
condition is a number after the substitution is the arm taken, as `pair-levels` already decides the choices it
writes; nothing else changes, and without the option the output is the bytes it was. Control:
`test/split_residues.ml` (the copy at 0 with and without the option, the same trace as the source).

**Families without the data base (`literal-families`, opt-in).** A gadget names its data wires from
`rv_database`, the wire its caller embeds it at. In a program whose calls all pass it through from the
program's 0 (`Surgery_windows_pass.db_zero`, which the window pass already relies on for its own blocks), the
members of a family merge and the block range of its extraction are written without it
(`Surgery_windows_pass.literal_families`): `X[LogicData[(c - j)/36][(c - j)%36]]` where it was
`X[LogicData[(rv_database + c - j)/36][..]]`. In a copy with literal formals every member is then a literal
block and label, which the staged compiler's `cat-labels` needs. The driver runs it with or without windows, so
a windowed stage and its serial stage name the same members. Test: `test/cat_labels.ml`.

**Level loops written out (`unroll-levels`, with `surgery-windows`, opt-in).** A level loop of a copy tree or
of a power product has operands at `2^j`: no statement in it is affine in `j`, so the window pass left the whole
nest serial (`operand LogicData[12 + 2^j - 1] is not affine in j`). A layer loop of a phase grid runs, of its
rows, the ones its number selects: the row loop's body is a loop of at most one trip whose bound names both
indices. Before the pass plans a unit (`Surgery_windows_pass.unroll_levels`):
- a loop of at most 64 literal trips (`FORMALRV_UNROLL_LEVELS_MAX`) whose index stands in an exponent of a
  factor's block or label, or in a bound of a loop inside it, is written out trip by trip;
- a loop whose body is a sequence of such one-trip loops, each taken exactly on an interval of the trips and
  the intervals one after another in the order of the bodies, becomes the loops over those intervals, one
  after another. Every trip runs the statements it ran, in the order it ran them; intervals in another order
  would reorder trips, and that loop is written out trip by trip instead.

The loops left are loops over their own index, and their products become windows as any loop's. A body with a
statement the pass cannot substitute keeps its loop. With it the pass knows one more statement, a record parity
over source cells (`parity c[..] <- ⊕ i < W . (source c[..] ∧ mask)`): it writes its band and reads no record,
and stays a statement of its trip. `Qec_window_trace` reads such a parity as an operation of its own on its
record band; over a literal range each cell it reads is a read, and over a symbolic one (a word width left a
formal) its range and selectors are part of its name and a unit that also stores into the source register is
refused. Tests: `test/lp_windows.ml`.

**A loop whose trips share an operand (`commuting-groups`, with `surgery-windows`, opt-in).** The window pass
cuts a loop into one loop per group only when its trips are independent: no operand named by two trips. The
writing of a table is not: for each address `l` it measures `Z Z` of the address's line with a fresh ancilla,
one product of X on that ancilla and on the set bits of the word, and Z of the ancilla, and every trip's product
is on the same word. With the option such a loop is cut between two groups wherever the cut keeps the program
(`Surgery_windows_pass.commuting_segments`). Written as the loops of its segments, the only pairs of statements
that change order are a statement of an earlier segment at a later trip and one of a later segment at an
earlier trip. A cut is made when every group before it commutes with every group after it at any other trip:

- every band is its trip's own, one pitch a register, and every `LogicalAncilla` block is its trip's, as for
  independent trips (`group_touches`); nothing stores into a source register;
- on a data wire, each group acts by a Pauli letter (a measured product, a frame; a preparation or a readout
  is no letter) on its trip's wire `a v + b`, or on wires of an interval at any trip (the members of a family
  over a literal range, a frame in a loop of its own); two such touches clash when they may meet at two
  different trips and are not one and the same letter (`touches_clash`). Two X products on a word commute, and
  so does an X frame behind an X product.

A segment that is one product group whose own trips are independent is then planned as any loop's: the table
write's `Z Z` measurements become one window per block of lines. The other segments are loops in their order
(the products one address after another; the `Z` readouts, each on its own ancilla, which the staged compiler
schedules together). A frame in a loop over the word's bits reads its trip's outcome through that loop, and is
cut at the windows' ends like any reader (`read_ok` takes the loop that indexes the band). On the lookup cut
of the study (8 words of 80 bits) the write goes from 814.5 ms to 340.6 ms: an address is 33.7 ms where it was
101.8 ms. `Qec_window_trace` compares such a stage with its serial stage by runs of one Pauli letter
([the note](CANONICAL_LP_SURGERY.md#the-windowed-stage-against-the-serial-stage)), and now reads a family
merge. Tests: `test/lp_windows.ml` (a table write cut and compared; a cut refused between an X and a Z touch
of a word, with a preparation, with a store; the third measurements placed before the products refused by the
comparison).

**A fix-up's ancillas in lanes (`port-lanes`, with `surgery-windows`, opt-in).** The pass moves the port
blocks a trip allocates into a band of the unit's tail, a trip's blocks side by side:
`T + w (v - lo) + [0, w)`. A fix-up of a Toffoli allocates two ancillas a trip, one in `|+>` and one in `|0>`,
and measures one with one register and the other with another; side by side, the blocks of the two windows
alternate, and a scheduler that reads the blocks of a loop as a range runs the two windows, the two
preparations and the two readouts one after the other. With the option an allocation whose blocks the loop
names only one at a time (`blockwise`: every band of it in a preparation, a magic state or an allocation is one
block) is laid out lane by lane, block `j` of trip `v` at `T + (j - l) n + (v - lo)` (`relocate_lanes`). A CCZ
state is a band of three blocks and keeps its trips side by side. It is a renaming of fresh blocks.

**A trip's measurements on its own ancillas as one loop (`trip-bodies`, with `surgery-windows`, opt-in).**
After the cut, every group that is no window is a loop of its own: the X readouts of a Toffoli's three ports
are three loops, each over all the Toffolis, and the staged compiler schedules the loops one after the other
(their bands alternate trip by trip). With the option the longest run of consecutive groups that are no
window, name no data wire (`off_data`) and have independent trips stays the body of one loop: the trips still
run together, and in a trip the three readouts are on three blocks and run together. A group with a frame on a
data wire is left out, since the trips of a loop that holds one follow one another on that block. On a layer
of 36 Toffolis on three blocks, with both options: 783.8 ms where it was 1,083.3 ms (the two windows of a
fix-up together, its two preparations, its two readouts, the three port readouts). Tests:
`test/lp_windows.ml` (the lanes of two blocks a trip; a magic state on both keeps them side by side; which
statements name no data wire); the study's Toffoli-layer cut is the run through the chain.

**The order of a trip's groups (`data-first`, with `surgery-windows`, opt-in).** A trip of a Toffoli layer is
written one fix-up after another: the three legs, the readouts of the three ports and their frame updates, then
for each fix-up its two fresh blocks, its two products with the data, the measurements between its two blocks,
and its frame updates. Cut into loops in that order, the windows of the second fix-up follow the frame updates
of the first, which wait for the first's measurements off the data (three logical cycles). In a Toffoli layer
nothing asks for that order: every product and every frame update acts on a control by Z and on the target by
X. With the option the groups of a trip are put in the order (`Surgery_windows_pass.data_first`):

1. the groups that act on a data wire and are no frame update (class 1), each after the earlier groups it
   keeps its order with, which are placed just before it when they are not placed yet. The next is the first
   that waits for nothing but the allocation, delivery or preparation of fresh blocks: a fresh block is
   prepared right before the first product that names it, and a product that waits for a readout (its outcome
   guards it) does not hold back the products after it. When every one waits, what the first waits for is
   placed;
2. the groups on fresh blocks and bands alone (class 2: readouts of ports, measurements between a fix-up's
   two blocks);
3. the frame updates (class 3).

Two groups of a trip keep their order (`ordered_in_trip`) when one writes a band the other writes or reads, or
when they act on one wire, or on one label of one block, other than with one Pauli letter each
(`group_effects`: a band `P v + [l, h)` by its pitch and offsets, an act by its family, its affine wire or
block, its label and its letter; a preparation, a delivery, an allocation and a logical readout have no letter,
and a block named as a band is all its labels). A group with a statement the pass does not read (a store, a
record parity, a family merge, a loop, a call) keeps its order with every group. Every pair that keeps its order
has it in the result, so the result is the body with neighbours that commute exchanged: each trip does the same
operations, and the trips follow one another as before. Whether the loop is then cut into the loops of its
groups is decided on the result, by the independence of its trips or by `commuting-groups`, as without the
option. With `trip-bodies` the groups of class 2, now consecutive, are one loop; a magic state's delivery stays
a loop of its own.

On the layer of 36 Toffolis: the six windows of the three fix-ups follow the legs without a gap, the nine
measurements off the data of a trip are one loop of 67 ms after the last window, and the frame updates end the
layer. 526.2 ms where it was 783.8 ms; with the staged compiler's `frame-widths` and `call-windows`
([QEC to System passes](QEC_TO_SYS_PASSES.md)) 486.0 ms. The cost is in qubits: the blocks of the three
fix-ups are live together, 639,072 qubits against 411,120 (490,077 with the two System options).
`Qec_window_trace` takes the stage as its serial stage's
operations, since the comparison is by runs of one Pauli letter. Tests: `test/lp_windows.ml` (two products of
one wire in a trip with a frame update between them: the second window moves before the update when both are
Z and stays after it when it is X, where the stage with the two exchanged by hand is refused by the
comparison; the order on statements written in the test: a product on another wire, a product guarded by a
readout, a product that writes a band a readout writes, a statement the pass does not read).

**A loop that stores an outcome in a source cell (`source-stores`, with `commuting-groups`, opt-in).** A register
that a gadget reads without being able to name its writer is kept as a source register: every measurement into
it stores its outcome in the cell of its index, and every guard or frame update on it reads the cell. In a
program with one such read, the release of a product of address bits stores too: each trip measures a wire of
its own into its own cell, and fixes up, under that cell, a phase between another wire of its own and the
level's address bit, which every trip shares. `commuting-groups` refused a loop with a store, since the cells
of a source register may be read through a family's mask. With the option the store is taken
(`group_touches`) when
- its cell is its trip's own: one index a register, affine in the trip with a slope that is not zero, as for
  independent trips;
- every read of that register in the loop, by a guard, a frame update or the store's own selector, is of that
  same cell;
- no family of the loop reads source cells.

A trip then writes and reads a cell that no other trip names, so its store and the statements under its cell
commute with every other trip, and the loop is cut where its data touches allow. In the release the four
products of a trip's own wires and the measurement that is stored become windows over the trips; the product
with the shared address bit stays one trip after another. `Qec_window_trace` holds the order of a store and
the reads of its cell (a source cell is a resource of its own). Tests: `test/lp_windows.ml` (trips that share
a wire and store into their own cells, cut and compared; a frame update under another trip's cell, placed by
hand, refused by the comparison; a loop whose trips read the cell the next trip stores, a cell that does not
move with the trip and two cells a trip are not cut).

**Every statement without the data base (`literal-base`, opt-in).** `literal-families` writes a family merge's
members without `rv_database`; every other statement kept it. A frame update on wire w of a gadget names
`Z[LogicData[(rv_database + w)/36][(rv_database + w)%36]]`, and with the base a formal the staged compiler
cannot tell which blocks a gadget's frame updates touch: it takes the whole register, and a call on other
blocks waits for them. Two levels of a carry tree on different registers ran one after the other for that
reason alone, about 250 ms apart, where only the wait for their states overlapped. Under the same condition as
`literal-families` (`db_zero`: every call passes the base through from the program's 0) the option writes every
statement of a gadget without it and every call with 0 (`Surgery_windows_pass.literal_base`): a statement on a
wire of literal position names its block, and one on a wire that moves with a loop a quotient of the loop
index, which the scheduler bounds. A statement the substitution does not know is left as it is. The driver
runs it with or without windows. Measured on an in-place addition of 144 bits (`[[468, 36, 20]]`, the study's
machine with lifted bandwidths, VM `0a2ebfcc`, `RESOURCE_VALIDATED`): 13.13 s where it was 15.47 s; with
`interleave-carry` 10.27 s where that option alone gives 13.76 s. More calls are then in flight at once, and
the VM's bound on the qubits, the sum of their peaks, rises from 2.10 to 8.21 million (6.69 million with the
paired levels and the late requests below). Tests: `test/lp_windows.ml` (a frame's wire before and after, the
stages compared, a program that passes another base left as it is).

**A layer of more Toffolis than the machine has factories (`magic-chunks`, with `surgery-windows`, opt-in).**
A loop whose trips each request a magic state is one layer of windows whatever its length, and the fresh
blocks of every trip (its state's three blocks, its fix-ups' six ancillas) are held from the layer's start
though the factories deliver only so many states in one of their periods. With the option a loop of literal
bounds that requests more than `FORMALRV_MAGIC_CHUNK_SIZE` states (the machine's factories, which this stage
does not read: the caller states it) is cut into consecutive loops of at most that many requests
(`Surgery_windows_pass.magic_chunks`): the same trips in the same order, each loop with windows of its own and
a binder of its own (the unit's plans are found by their loops' binders: with one binder for the three loops
the last plan was written three times, which the comparison with the serial stage refused). It changes the
qubits only with the staged compiler's `late-prep`, `late-holders` and `prompt-releases`: without them every
patch of a gadget is requested at its start and released at its end. Measured on a layer of 36 Toffolis on a
machine of 12 factories (VM `0a2ebfcc`, `RESOURCE_VALIDATED`): whole, 1,186,014,000 ns on 490,077 qubits (the
layer waits three factory periods for its last states, then runs its windows); in loops of 12 with the three
options, 924,014,000 ns on 215,964 qubits (the first loop's windows run while the later states are made).
Tests: `test/lp_windows.ml` (a loop of four requests cut at two, admitted, compared, compiled; a loop that
fits left whole).

**The carry tree's paired levels with the window recipe (`interleave-carry`).** `interleave-carry` writes the
four sweeps of a carry tree as two interleaved ones and leaves the four sweep gadgets without a caller.
`prepare_qec --closed-program` kept a gadget no call names (the items of the rotation synthesis are called by
the rotations) but removed the level gadgets under them once every other call of a level went to a copy, and
the lowering refused (`qclaPRounds: call qclaPLevel: UNDECLARED gadget`). `Split_residues.close_after` now
keeps what such a gadget calls (`test/split_residues.ml`). The two levels of a trip act on different registers
and mostly on different blocks; they run together only with `literal-base`.

**The two levels of a trip as one gadget (`pair-levels`, with `interleave-carry`, opt-in).** In a trip that has
both levels, `Interleave_carry` writes one call of a gadget `ilvPairK` for the two level gadgets: the first
level's body, then the second's with its ancillas and scratch records moved past the first's (`shift`,
`extents`: every `anc` and `m` site of the first body is affine in its trip, and the second's sites start after
the greatest of them). One gadget serves the pair wherever a tree has it, so the forward sweep of a tree and the
back sweep of its inverse call the same one. The conditions of a trip (does it have a first level, a second)
stay with the caller, as a choice among the pair, the first level alone and the second alone;
`Split_residues` decides such a choice where the copy of the tree for one size makes its condition a literal, so
that no copy is made for a call no trip makes. A level whose body is not one loop of measurements,
preparations and frames keeps its call. Alone the option changes the names of the units and nothing of the
schedule; it is what `joint-windows` needs: the two loops as statements of one unit. A copy of a pair that
keeps a formal in an operand (the general form of the tree, beside its literal copies) gets no window, on
either loop: the window pass leaves a unit with an operand that is no literal as it is, since the comparison
with the serial stage cannot read one (`Surgery_windows_pass.formal_operand`, test `test/lp_windows.ml`). Tests:
`test/interleave_carry.ml` (the trees on state vectors, before and after; every trip one call; the two bodies of
a pair name different ancillas and records).

**Two loops of a unit side by side (`joint-windows`, with `surgery-windows` and `lp-windows`, opt-in).** Two
consecutive windowed loops of a unit whose trips are independent and that share no data wire, no fresh block
and no band (`loop_touches`, `apart`) are the same program in any order that keeps each loop's own order. The
pass writes their pieces (a window group, or a run of groups that are no window) side by side, both
allocations first (`twin_order`). Two window groups at the heads of the two loops that each have a window on
one data block, written alone in both, are placed together, and the two windows are one (`joint_one`,
`joint_shape`): it lists the products of both, each with its port, logically disjoint since the loops share no
wire, and a member's trip has the bit after the products of the members before it. Letters may differ: one
loop's X products with the other's Z products on other labels of the block. A window in a run of blocks is
not joined (its statement is one loop over the run), nor is a window whose shape also measures residual rows;
with `magic-chunks` two loops that together request more states than the factories are left one after the
other. The carry tree's paired levels are such loops: the regions of two levels of the propagates meet inside
a block, as do the carry register's end and the propagates' start, so both levels have windows on that block
and one followed the other. Measured (VM `0a2ebfcc`, `RESOURCE_VALIDATED`, unthickened windows): an addition of
32 bits 6,398,437,000 ns on 1,362,358 qubits for 7,386,169,000 ns on 1,314,476 with the levels as calls (the
pair gadgets without joint windows: 7,455,115,000 ns); of 144 bits 9,671,487,000 ns on 6,502,695 qubits for
10,265,318,000 ns on 6,694,599. A pair then spans what its longer level does (509.6 ms for the pair of a level
of 15 Toffolis and one of 6, which take 509 ms and 458 ms alone). Tests: `test/lp_windows.ml` (two loops on
wires of one block: two windows for four, each listing a Z group of one loop and an X group of the other;
admitted, compared with the serial stage, compiled; another label or letter in a joint window refused; two
loops that share a wire left one after the other).

**A fix-up under the outcome that selects it (`masked-fixups`, with `surgery-windows` and `lp-windows`,
without `uniform-fixups`, opt-in).** Without `uniform-fixups` R1 lowers a fix-up of a Toffoli as the paper
describes it (Cain and Xu: layers of ZZ and ZX measurements on up to 3P ancilla logical qubits): under the
outcome m that selects it, a fresh block x in |+>, M(P1 Z_x), M(X_x P2), M(Z_x) and frames. A window measures
a fixed set of products, so such a loop kept its merges one trip after another. With the option the guard is
spread (`spread_guard`): the block and its preparation outside the condition, the two products with the data
with each factor under m as a record selector (`Z[..]^c[..]`: measured when the record is 1, the identity when
it is 0, [selective measurement](SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md)), the readout of x outside the
condition and the frames under it. When m is 0 the block is prepared and read out and nothing else is acted
on. The products of the trips on a data block are then one window of the same system as an unselected one,
with every factor under its trip's selector: the window's bit of the outcome m where a window measures it. A
unit in which a selected product stays outside every window is rewritten with its guards as they were (the
staged compiler measures a selected product in a window only). What a selected product needs of its system
is checked by the surgery certificate (A-T7: its switch rows, the new checks at the information vertices of its
labels, are among no other product's checks and hold its bridge qubits alone), and the stage comparison takes
a product under one selector as that product under a condition, a fresh block created under a guard when
every operation on it is under the guard, and a measurement on fresh qubits alone as under the conditions of
the other operations on them (`Qec_window_trace`). In the staged compiler a row under a record is its check
qubit's preparation under the record ([QEC to System passes](QEC_TO_SYS_PASSES.md)). A fix-up now needs one
ancilla and waits for the outcome that selects it, where `uniform-fixups` needs two and none: a layer of 36
Toffolis is 591,687,000 ns on 273,492 qubits for 484,942,000 ns on 435,378 (VM `0a2ebfcc`,
`RESOURCE_VALIDATED`). Tests: `test/lp_windows.ml` (a teleport with a fused CX under its outcome: three windows
for one; admitted; the same operations as the serial stage; a product with one factor under the selector
refused by the certificate; the products measured whatever the outcome refused by the comparison; compiled).

Three cases of the same option, found on the unlookup:

- *Some guards of a unit only.* When spreading every guard of a unit leaves a selected product outside every
  window, or a selector that is not one record bit (`Unselectable`: the parity of several outcomes), the pass
  spreads each guard alone, keeps those whose unit is then written, and spreads that set together
  (`masked_fixups ~only`, `unit_rewrite`); the other guards stay as R1 wrote them. `FORMALRV_WINDOW_LOG=1` names
  the guards that stay and why; `FORMALRV_WINDOW_DEBUG=1` prints the unit as an attempt that failed wrote it.
- *A product on one wire at every trip (a window a trip).* A level of the unlookup measures one address bit
  with a port of each trip: the trips are not independent, so the group had no window and its trips were
  merges one after another. Such a product, with its data wire the same at every trip and a port block that
  advances with the trip, is written as a loop of windows of that one product, a trip a window, when the trips
  are independent once that wire is set apart (`one_wire`, `a_trip`); under a selector the loop is cut where
  the selector's form changes. Its port keeps a block of its own.
- *A guard on a source cell.* The release of the power products does its CZ under a cell of the source register
  that an earlier measurement of the same trip stored (`when source c[..]:`). `spread_guard` spreads that
  guard the same way; the factors are then under the cell (`Z[..]^source c[i]`), and the staged compiler puts
  the selected rows' preparations under the cell. All selectors of one window are record bits, or all are cells
  of one source register.

Tests: `test/lp_windows.ml` (a product on a wire that every trip measures: a loop of windows, a trip a window;
a fused CX under a source cell: two windows with every factor under the cell; both admitted, compared with the
serial stage, compiled, and refused when a label or a selector is changed); `test/qec_text_input_tests.ml` (a
product of factors under source cells is read back as it is printed).

**The ancillas of a layer's fix-ups as labels of shared blocks (`shared-ports`, with `surgery-windows` and
`lp-windows`, opt-in).** A fresh block that each trip allocates alone, that one statement prepares, that is the
port of windowed products and that is otherwise named only by its own readouts used one logical qubit of a
block of 36. With the option it is a label of a block that the trips of an interval share (`hoist_ports`). The
trips are cut where the data wire of one of those products passes into another block: the products of an
interval's trips are on the same data blocks, so a window of one of those blocks holds the interval's whole
block and no other window of its group touches it. The blocks are allocated together and prepared one by one
before the loops; the window of a data block lists its trips' products, each with its port's block and label
(`shared_one`; the system by `Lp_surgery.build_ports`, a port block with the factors of several products); the
readouts of a block's labels are one window on that block, their outcome bits side by side in trip order
(`shared_readout`). With `window-runs` the windows of a run of blocks whose intervals repeat are one loop
over periods of up to eight copies (`shared_run`, `shared_periods`), and the readout windows of repeating
blocks one loop. The stage comparison takes a block prepared in a product state as its labels prepared one by
one. With `masked-fixups` a layer of 36 Toffolis is 621,410,000 ns on 172,296 qubits: 5 ancilla blocks for the
108 of its fix-ups. Tests: `test/lp_windows.ml` (14 trips whose target passes into a second block: two shared
blocks, the control's window with both as ports, a readout window a block; admitted, compared, compiled; a
product on another label refused); `test/lp_surgery.ml` (`build_ports`).

**A group's outcome bits in trip order (`trip-outcomes`, with `surgery-windows` and `lp-windows`, opt-in).** A
window's outcome bits were a band of its own, so a loop that reads a group's outcomes was cut at the ends of
its windows, and a selector on another group's outcome was one form only inside one window. With the option
the outcome bits of the windows of one product group are one band, trip r at bit r - lo, when every trip of
the group is in a window, no window lists another product (a completing one, a residual row) and none is
joined with a window of another loop. A reader's bit and a selector are then affine over the whole loop: no
reader is cut, and the products under selectors of a run of blocks are one loop. Tests: `test/lp_windows.ml`.

**Descending loops (`window-copies`).** A loop of at most 16 literal trips whose variable reaches a window's
address is unrolled completely so that each call gets its literal copy. `Split_residues` did that for an
ascending loop only; a loop `for v descending from hi` (the carry tree's levels on the way down) kept one copy
with the level a variable, which gets no window. It is unrolled the same way now, in its own order.

Every trick becomes an optional pass on exactly one IR. It is:

- selected by a command-line option (`prepare_qec --opt NAME`), not an environment variable;
- applicable to every program;
- decided by analysis of that IR, never by gadget or paper names;
- logged: why each candidate was taken or kept.

Its soundness lemma is exact (`⟦O v⟧ = ⟦v⟧` on everything observable), except for rotation
synthesis, whose error is stated (`||⟦O v⟧ − ⟦v⟧||_⋄ <= E_synth`).

**Why most tricks belong on VQECᴿ.** A resynthesis rule replaces a pattern of leaves whose
records and ports it does not reproduce. R1 handles this by binding none of them, so a later
reader in the same unit is refused. That leaves three gaps:

1. A later reader, in the same unit or in a caller after the call, is refused only if no
   older binding of the slot exists. Otherwise it finds that older binding, which is a
   misread relative to the source. ppmc's output never reads a scratch slot across patterns,
   so the corpus does not hit this.
2. A kept register's cell keeps a stale value, because the fused path emits no store.
3. The end-to-end theorem silently stops covering those slots.

On VQECᴿ, the side condition is exact and syntactic: the pattern's definitions have no use
outside the pattern. A store into a kept register counts as a use, and so does a caller's
use of an export. S6 runs over the whole program first, so every use is known. The program
body's exit uses the latest definition of every `c` slot, and no `m` definition. The rewrite
then needs no killed slots at all. The end-to-end theorem then speaks of `c` at exit, and of
`m` only through its reads; today it relates every live slot.

Static census (a scratch script): one flag at a time, surface
`d = 3`, counts of printed statements. Each loop body and gadget is counted once, and calls
are not expanded. Merges are listed as `base → flag`, with magic where it changes.

| Flag (now) | Pass | IR | Rewrite | Why it is sound (ideal) | Target gap (§8.6) | Static benefit |
|---|---|---|---|---|---|---|
| `FUSE_CX` | `fuse-cx` | VQECᴿ | three quarter rotations (17 leaves) → lattice-surgery CNOT: `\|+⟩_x`, `M(Z_c Z_x)`, `M(X_x X_t)`, readout `Z_x`, frames | both equal `CX` on the data, with the pattern's ports dead | `\|+⟩` prep, readout | Cuccaro 174→150, DJ 143→107, GE2021 321→265 |
| `FUSE_CZ` | `fuse-cz` | VQECᴿ | the CZ pattern → the same with target `Z` | as above | as above | MeasAdder 240→224, Grover 199→191 |
| `FUSE_CX_PAIR` | `fuse-cx-pair` | VQECᴿ | `CX(c,t) CX(c,u)` with merged `Z_c` frame → one CNOT with product target `X_t X_u` | the five factors commute; two `−π/4` `Z_c` quarters are `Z_c` | as above | MeasAdder 240→222, DJ 143→137 |
| `FUSE_HCXH` | `fuse-hcxh` | VQECᴿ | `H_t CX(c,t) H_t` → surgery CZ | `H X H = Z` | as above | Lookup 85→69, GE2021 321→305 |
| `FUSE_H` | `fuse-h` | VQECᴿ | `R(Z) R(X) R(Z)` → H through one `\|+⟩` block | each is `H` up to phase — **R1's frames are wrong** (two-selector `CondFrame` is a conjunction; §8.11 item 7) | as above | DJ 143→125, GE2021 321→300 (measured on the defective output) |
| `FUSE_FANOUT` | `fuse-fanout` | VQECᴿ | `for v: if P(v): CX(c, t(v))` → one fan-out CNOT, product over the family | CNOTs sharing a control commute; induction over the trips | fan family, readout | Lookup 85→81 (loops 5→4), Shor 1161→1153 |
| `FUSE_CCZ` | `fuse-ccz` | VQECᴿ | seven `π/8` injections → CCZ-state teleportation, guarded CZ fixups | 64-branch identity | readout | Shor 1161→536, magic 175→25; Grover 199→99 |
| `FUSE_TOFFOLI` | `fuse-toffoli` | VQECᴿ | `Q(X_t) Z_t CCZ Q(X_t)` → CCX with the target coupled in `X` | conjugation of the CCZ protocol by `H_t` | readout | Shor 1161→376, magic 175→25; GE2021 321→193; CainXu2026 627→268, magic 77→11 |
| `CCZ_TWIST` | variant of `fuse-ccz` | VQECᴿ | fixups absorbed into record-selected readouts | 64-branch identity | record-selected factor | with Toffoli fusion: Shor 376→301, Cuccaro 83→74, GE2021 193→181; VM −22.7 % (Cuccaro, d = 3) |
| `AUTOCCZ` | `autoccz`, variant of `fuse-ccz` and `fuse-toffoli` | VQECᴿ | consumes `\|AutoCCZ⟩` (nine blocks), fixups by delayed-choice readout bases: a runtime if/else of readouts (`when m` / `when ¬m`) and frames, no new statement | delivery contract of the factory, plus the identity; `test/fused_cx.exe` samples CCZ, CCX, MAJ and UMA through it (2026-09-29) | `\|AutoCCZ⟩`, readout, runtime else | GE2021 one-zone: 8 AutoCCZ states, merges 163→115, guards 44→188 |
| `RESET_READ` | `reset-read` | VQECᴿ | `H`, readout `Z`, `when c: [body; X]` → transversal `X` read, reset `\|0⟩`, `when c: body` | `H` then `Z` readout is an `X` readout; the flip resets | `\|0⟩` on data, readout; the read's outcome is stored in a retained source record register (`source c[i] <- ...`), as every other measurement's is (R1 and the chain alike) | MeasAdder 240→212, Lookup 85→78. The store was opt-in (`reset-read-source-store`, 9b5ad387) from the merge of 2026-10-26 to 4 November 2026. Without it, a guard on the read's outcome reads a cell that nothing writes, so neither the System scheduler nor the VM orders it after the read: at GidneyEkera2021's small point the lookup's uncomputation fix-up ran up to 0.83 ms before its measurement (issue #37). Owner's decision (4 November 2026): always store, and the option is retired. The installed stages of GE2021, GE2021Fixed, Zhou2025, Jacinto2026 and CainXu2026 lacked 2 to 14 such stores |
| `RESET_READ_LINEAR` | `reset-read-linear`, with `reset-read` | VQECᴿ (R1 `match_reset_read`) | the same rewrite when the quarter rotations' records differ only by literals after their indices are expanded (`m[6·i]` … `m[6·i+5]`, as the canonical `.qppm` writes a loop's H): R1 tells two records apart by a nonzero constant difference of their index polynomials (`Rules1.const_diff`, as its CX fusions and the chain's `Lower_fuse.separated` do), not only by a folded positive difference (finding J9) | the records are distinct at every point: the difference is a nonzero constant | as `reset-read` | GE2021's `ge2021UnlookPhaseup` (2,048 trips of three `\|Y+⟩` quarter rotations each) becomes X reads: at GidneyEkera2021Fixed's d = 31 point the unlookup 132 → 28.5 ms, the lookup-addition 479 → 375 ms (`FormalRV/Audit/GidneyEkera2021Fixed`); off by default because it changes R1's output wherever the rule then applies (GE2021, Gidney2025, Zhou2025, Beverland2022); test `compiler/test/reset_read_linear.ml` |
| `RESET_READ_TRANSPORTED` | `reset-read-transported`, with `reset-read` | VQECᴿ (chain `Lower_fuse.match_reset`, R1 `match_reset_read`) | the same rewrite also for the Clifford-transported orientation `measure X q; when c: [body; Z q]; H q`, and for a guard written as a conditional frame (as the PSSPC stages and a source-register retry print it) | an `X` readout followed by the `H` sequence is the same instrument as `H` then a `Z` readout, conjugated; the correction resets | `\|0⟩` on data, readout | the Beverland2022 PSSPC stage (9b5ad387). Opt-in since the merge of 2026-10-26: by default the rule is main's, and Gidney2025Fixed's `.qec` keeps its four applications |
| `SITE_BOUNDS` | `site-bounds` | layout analysis (`Site_facts`) | no rewrite: a gadget's call-site facts are also proposed from the bounded endpoints of its loop wires, the bounded part of an unknown footprint and the ranges callers pass for scaled or passed-on formals, are proved with the finite interval prover and at proved-empty sites, and are iterated while they change (at most nine rounds) | every candidate is still proved at every reachable call site, as every site fact is | layout facts (`requires` conjuncts) | Pinnacle's and Beverland2022's call-site placement (700d81af to b55ce66d). Opt-in since the merge of 2026-10-26: by default the facts are main's. The merge keeps main's `Nat_inequality`, without the branch's finite prover, so these candidates are proved with main's engine and the scaled-formal and proved-empty-site candidates rarely hold; Pinnacle's and Beverland's QEC stages were compiled with the branch's prover and are kept as generated |
| `MERGE_PHASE` | `merge-phase` | QEC, under a layout (`Local_plan.measurement_protocol_for_families`) | a merge with a block of a code that declares check phases extracts, of that block, only its phase of period one (`extract ... phase=NAME`); a parent of an unphased code is extracted in full; the ancilla and syndrome bands count those checks | the code's own declaration: its other phases run at their periods whether the block idles or is merged (the maintenance service charges them), and a merge's extraction is rounds of its parents' checks, so it measures every check the declaration schedules every round. The paper has the streaming "interleaved with the required yoke checks" (Gidney 2025 l.1178–1179); YOKED_COLD_STORAGE_PROPOSAL.md P4 and section 6. No Lean statement | a phased merge extraction (`Code.parent_phase`) | Gidney2025 (layout, yoked [[34969,194,44]] and d = 25): the 13 merges with a cold block extract 34,680 checks a round, not 34,775; a round 11,775 → 2,425 ns; a prime 33,680,292,233 → 32,619,908,537 ns; VM-validated at 8.19 d against 8.46 d (2026-10-12, `Counterfactual_q1048k_merge_phase`) |
| `GADGET_READ` | `gadget-read` | layout rule (R1 `lower_fused`, `rv_readout`; chain `Lower_alloc.readout_block`) | under a family layout, the block `x` that a fused CX, CZ, H or fan-out CNOT prepares for itself is read out transversally; without the option the layout case measures `Z_x` by a one-body surgery | the Lean rule's own readout (`LayoutRules.fusedBlock`: `readoutBlock` of `Z_x`); without a layout this is what both lowerings always did; `x` is a `LogicalAncilla` block of the ancilla code, as a port is | readout | Gidney2025 (layout, d = 25): 36 one-body surgeries on logical-ancilla blocks become readouts; a prime 58,470,463,800 → 52,714,126,733 ns (−9.8%) on the same machine, compile only (2026-10-12); with `reset-read` the VM-validated point `Counterfactual_q1048k_reset_read` |
| `TRANSVERSAL_CX` | `transversal-cx` | layout rule of the chain (`Lower_alloc.transversal_cx` in A-Fused) | R1's rule of `transversal-gates` for a CX, which the chain did not have (R1 does not lower a layout of two codes): a fused CX whose control and targets are logical 0 of data blocks of one code with one logical qubit and a certified transversal CX is `transversal CX`, then the rounds of the two blocks (one per physical layer) and their decodes; no fresh block, no product, no record | the transversal gate is certified by `Sysc_transversal.realise`; on a source of one code the chain prints R1's file with `transversal-gates` (`test/transversal_cx_chain.ml`) | none | AliceBob on the LDPC-cat block: 151 CNOTs between repetition blocks, a run 14.59 d → 11.02 d |
| `COVER_FANOUT` | `cover-fanout` (with `cover-gates`) | VQECᴿ matcher and layout rule (`Lower_fuse.apply ~cover_ok`, the loop `fuse-fanout` matches; `Lower_alloc.fan_cover`, `cover_fan` in A-Fan) | `for v: if mask(v): CX(c, t(v))` with the targets logical X rows of one block, the bounds, the block and every row numbers in the unit, becomes one covering chain over the union of the rows: `transversal CX COVER PROD v from lo to hi if mask . X[..]`, then as the fused CX of `cover-gates`: the product `Z_cover Z_c`, the block's rounds, the chain's X readout, the frame `X_t(v)` on the product's outcome for every selected `v` and `Z_c` on the readout's parity. A family on blocks of the ancilla code, or with a row that is not a number, is left to `fuse-fanout` or to the loop | the CX from the cover onto a product of rows is the product of the CXs onto each; a pair two selected rows share cancels. Checked on the stabilizer simulator at every selection of the toy block's rows and on the audit block's 31-row register (`test/cover_gates.ml`), and at the logical level at every value of a table word (`test/cover_lowering.ml`) | the family form of `transversal` | AliceBob on the LDPC-cat block: a lookup's word in one step ([COVER_ACCESS_PROPOSAL](COVER_ACCESS_PROPOSAL.md), section 11) |
| `COVER_GATES` | `cover-gates` | layout rule (chain `Lower_alloc`: `cover_measure`, `cover_fused`, the reset read of A-Readout; `Lower_fuse.apply` lets `reset-read` fire on a block with several logical qubits) | a logical X row that is a product of X alone is reached through a block laid over its support ([COVER_ACCESS_PROPOSAL](COVER_ACCESS_PROPOSAL.md)). A measurement of such a row, or of a product of rows named by numbers: a fresh chain in `\|+⟩`, `transversal CX` from it onto the rows, the rounds of the chain and of the block, the chain's X readout. A fused CX or CX pair onto such rows: the same chain joined to the control by one Z product, then the block's rounds, the readout and two frames. With `reset-read`, the X readout of a qubit of a block with several logical qubits: that measurement, a Z measurement and an X frame. The chain is a `LogicalAncilla` block when the file's code has its width, else a block of `LogicalAncilla@Chain<m>Z[d<d>]`, a chain the lowering declares | a CNOT from a qubit in `\|+⟩` onto a row copies the row's X value onto it; the frames are those of a CNOT through a `\|+⟩` ancilla; checked at the logical level with every logical qubit in a Bell pair with a reference (`compiler/test/cover_lowering.ml`) and on the physical qubits (`compiler/test/cover_gates.ml`) | `transversal CX` with rows as an operand, blocks of `LogicalAncilla@CODE`, a direct extraction of an encoded ancilla block | an X readout of a toy block's qubit: the three `\|Y+⟩` rotations and six merges of its Hadamard become one covering block and one Z measurement. Not covered, lowered as before: two rows of which one is not a number, a fan-out over a family, a Hadamard that no readout follows |
| `DEAD_PORT_READ` (+ `PORT_READ_ANY_K`) | `dead-port-read` | VQECᴿ | a single-factor `X`/`Z` measurement of a port with no later use → transversal readout of its block | readout of a uniform positive representative = projective logical measurement, then the block is dead | readout | Shor 1161→581, Cuccaro 174→87; after Toffoli fusion, Shor 376→301. `ANY_K` changes nothing at `k = 1` and is sound at every `k`: a port uses logical 0 of its own fresh block. The flag goes |
| `QEC_BATCH` | `batch` | QEC | consecutive commuting surgery blocks → one `mergebatch` | commuting projective measurements | `mergebatch` semantics | with Toffoli fusion and the twist: Shor 301→226 (25 batches), Cuccaro 74→65, GE2021 181→169; VM −29.5 % (Cuccaro, d = 3) |
| `PARALLEL_TOFFOLI` | none: moves to R2 | QEC | wraps independent members in one-trip loops | a one-trip loop is its body | — | merges unchanged (Shor loops 38→538): a scheduling hint for R2, which can derive independence from the operands |
| `PIPELINE_CARRY` | `pipeline-carry` | QEC (R1/R2 boundary) | loop trips carrying one block → teleported trips (`spacelike_pass.ml`) | two teleportation identities (`Spacelike`) | — | fails the whole compile on Cuccaro, ModMult, Shor and the GE2021 and CainXu2026 working copies instead of leaving the loop alone (defect); R1 hook `loop_record_need` to be removed |
| `SYNTH_ROTATIONS` | `synth-rotations` | QPPM | `ppmrot` → certified Clifford+T block gadget (`Rotation_synthesis`) | approximate: `SynthCert`, `ctPolicy`, `E_synth` | — | R1's private-environment arm moves into the pass: private bands become explicit actuals |
| `--specialize` | `specialize` | QPPM | fix declared parameters; propagate constant formals | substitution; a constant formal is β-reduction | — | a parameter slice |
| `--select-record-writers` | retired 2026-09-28 | S6 | ambiguous read → cascade of equality-guarded frames | — | — | subsumed by the source record register, which needs no 32-candidate bound |
| `--zero-on-skip` | retired 2026-09-28 | S6 | a command-line claim that skipped outputs are zero | unchecked assumption | — | subsumed by the source record register |

`reset-read` is in the chain since 2026-10-12 (`Lower_fuse.match_reset`; the readout leaf's
`reset` flag; `Lower_alloc`'s A-Readout lays the X readout, `prepare |0>` and the decode in R1's
order), and under a family layout it reads the qubit's own family's code (R1 had the rule off under
a layout, and R1 cannot lower mapped gadget calls there, so no layout program could use it). The
chain prints R1's bytes with the option on `FormalRV/Examples` 48, `compiler/test` 77 and
`compiler/examples` 32, alone and with `fuse-cx`, `fuse-cz` and `dead-port-read`
(`r1_corpus_oracle --chain --opt reset-read --against`). No Lean pass covers it yet: `prepare_qec`
prints `Qec_lowering.reset_read_status` and writes it into the output's notes. On Gidney2025 with
`gadget-read`: four gadgets take it (the two measured adder cells, the power product's release and
the comparison), a prime goes to 42,212,978,158 ns, and the VM of record validates the listing at 10.60 d against 14.68 d on the same 1,048,000 qubits with the same peak (`Counterfactual_q1048k_reset_read`, the current point until `Counterfactual_q1048k_heavy_route` the same day).

`record-fanout` is in the chain since 2026-11-03 (#30). `Lower_fuse.match_row` takes R1's predicate (`Rules1.record_row`) on the loop's source body. It matches the gate's selected factors as `fuse-fanout` does, and under a layout the target's family must have the ancilla code. The leaf `RowFan` carries one of two kinds of parities:

- the loop of the row's own parity;
- the record a guard reads, copied one bit a trip.

`Lower_resolve` (R-RowFan) resolves the parities first, then the operands. `Lower_alloc` (A-RowFan) lays the parities from the record cursor, checks that they take one record a trip, and lays `fan_block ~select` (`mask=record`, each member's frames under its bit).

- **Agreement with R1:** the chain prints R1's bytes with the option on `FormalRV/Examples` 49, `compiler/test` 80 and `compiler/examples` 31, alone and with `fuse-cx` and `fuse-cz` (`r1_corpus_oracle --chain --opt record-fanout --against`). It also prints R1's bytes for the rows of `test/record_fanout.ml`, the gradient load's copied rows among them.
- **Under a multi-family layout:** the chain lowers the option where R1 refuses the program's shifted calls (Gidney2025's `gLoop1`). The option is therefore no longer R1-only.
- **Lean:** no pass covers it yet. `prepare_qec` prints `Qec_lowering.record_fanout_status` and writes it into the output's notes.

**The side condition of `reset-read` is proved, not read off the names (2026-10-13, review).** The
rewrite is the same program only if the guarded body does not act on the read qubit: in the source
the body runs with q in |1⟩, after the rewrite with q in |0⟩. The rule asks that the body does not
*name* q (`same_qubit`: equal index expressions). A qubit named by another expression is another
qubit only if the two expressions differ wherever the gadget runs, and nothing asked that: with
`q[i]` read and `q[j]` in the body the rule fires, and at i = j the rewrite is wrong.
- **The check** (`Reset_read_check`, run by `prepare_qec` after the lowering; it changes nothing
  of the output). The pass records each application (`Lower_fuse.reset_reads`: the unit, the read
  qubit, the data qubits the body names, the loops around). For each, every such qubit must be of
  another family, or have a block or logical index that differs from q's at every valuation,
  proved from the lowered gadget's carried `requires` (`--requires`: the spec's, and the layout's,
  among them that each block index lies in its family, without which `w − 1280` is not linear), the
  loops' ranges, `k^e ≥ 1`, and the specialized constants; the prover is the staged compiler's
  (`Sysc_lin`, `Sysc_prove`). An application that is not proved refuses the output.
  On a family of `k > 1` logical qubits a block the layout writes wire `w` as block `w / k`, logical
  `w mod k`, and neither index of `w + 12` is proved to differ from that of `w + 14`. The map is
  injective, so two operands of one family written this way with one `k` are two qubits when their
  wires are proved to differ (`Reset_read_check.placed_wire`).
- **Gidney2025.** Four applications, four proved: the two measured adder cells and the comparison
  by a literal offset on one base (`3i + 2` against `3i`, `3i + 1`), the power product's release by
  `2^e ≥ 1` and the gadget's precondition `addrBase + k ≤ ppBase`. The `.qec` is the same bytes.
- **Test** `compiler/test/reset_read_check.ml`: a body qubit at `i + 1` is proved; one at a second
  formal j is reported with no precondition and with `j < 8`, and proved with `i < j`.
- The rule itself is unchanged, in the chain and in R1: without `prepare_qec` (a library caller,
  the corpus oracle) nothing checks it.

**`placed-requires` (2026-10-13, owner decision; with `--requires`; off unless named).** A spec is
stated for every placement: `∀ base < dim . requires base + 3*n ≤ cb`, its registers at
`q[base + …]`. The gadget has no such formal: a call `g(…) @ shift(e)` is the spec at base = e
(D-Place), and the lowered gadget receives e as its data base `rv_database`. `Qec_requires.attach`
renames a spec's *formals*; the placement variable kept its name, which names nothing in the
`.qec`. Such a conjunct was established by no call and evaluated by no checker, and was still a
fact for the staged compiler's provers (`base + 3n ≤ c` gives `3n ≤ c`).
- **The option.** `Requires.placement_binders` reads the names a spec's header quantifies below
  `dim`. One that is no formal of the source gadget is carried as `rv_database` when the lowered
  gadget has a data base. Nothing else of the `.qec` changes.
- **Not covered.** A header's other variables (`∀ i < P`, the prime index of a loop gadget): at a
  call they hold for *some* i; the clause language has no such form, and they stay under the
  spec's name.
- **Gidney2025.** Twelve `requires` lines change (cold `.qec` `8e295c70` → `a6fb7ae5`), no other
  byte. `check_qec_requires` at the RSA-2048 instance: 1,016 conjuncts hold, none fails, 41 are
  not decided (1,009 and 48 without the option).
- **Test** `compiler/test/placed_requires.ml`.

**`specialize-requires` (2026-10-23, formalrv-e1; with `--requires` and `--specialize`; off unless
named).** A spec's `requires` may read a program parameter (`params M`), which no gadget has as a
formal. `--specialize M=40` binds it, and the lowered program no longer declares `M`. Carried by name,
the conjunct named nothing the staged compiler's facts could use. With the option, `Qec_requires.attach`
reads every parameter `--specialize` fixed as its value in each carried conjunct, except where a
gadget formal of the same name shadows it. Nothing else of the `.qec` changes. Used by the
`Gidney2025Fixed` lanes: `gRestL` requires `K ≤ P`, and `gL1Core` reads `expBase`, `m` and `top`.
- **Test** `compiler/test/specialize_requires.ml`.

The fusion rules keep R1's priority (Toffoli, CCZ, H·CX·H, reset-read, CX pair, CX/CZ, H,
fan-out), so the passes reproduce R1's flagged output byte for byte. The oracle compares
R1 with the environment flag against the chain with the option. An unresolved symbolic
operand separation stays the same obligation the unfused merge carries (`LeavesOK`, decided
per point by `operandsB`).

Findings from the census:

- `CCZ_TWIST`, `QEC_BATCH` and `PARALLEL_TOFFOLI` change nothing on their own. They modify
  the CCZ lowering and act only with `FUSE_CCZ` or `FUSE_TOFFOLI`.
- `AUTOCCZ` (owner-approved 2026-09-29, "use general syntax") is selectable: the CCZ and
  Toffoli fusions call `lower_autoccz` when the code has positive uniform logical X and Z
  representatives at k = 1, and keep the plain CCZ state otherwise. Its fixups use only
  existing statements (a runtime if/else of readouts through negated selectors, conditional
  frames). `test/fused_cx.exe` passes, AutoCCZ checks included. Until 2026-09-29 R1 never
  called the lowering and the test failed with "the CCZ core did not consume an AutoCCZ
  state".
- `PIPELINE_CARRY` fails the whole compile of Cuccaro, ModMult, Shor and the GE2021 and
  CainXu2026 working copies. Alone, it finds no transversal readout to clone; with the paper
  set, it finds a loop or call inside a segment. Its own header says an unsupported loop is
  left unchanged.
- The paper pipelines' R1 flag set (`DEAD_PORT_READ`, `FUSE_{CX,CZ,H,FANOUT,CCZ,TOFFOLI}`,
  `PARALLEL_TOFFOLI`, `PIPELINE_CARRY`, `PORT_READ_ANY_K`, `RESET_READ`) cuts MeasAdder
  240→62, Grover 199→50, Lookup 85→23 and Gidney 332→87 merges. It refuses every program
  where `PIPELINE_CARRY` refuses.

**Plan capture** (`?plans`, `export_plan`, the native-plan certificate route) is
instrumentation, not a trick. It stays with R1 until that route is retired; the chain does
not support it.

### 8.6 The target language behind R1's printer

The Lean `.qec` syntax and semantics (`QParamQEC.Syntax`, `QecSemantics`) cover R1's default
output only. With any trick on, R1 prints constructs Lean cannot read, or reads without a
meaning:

| Construct | Printed by | Lean syntax | Lean semantics |
|---|---|---|---|
| `prepare \|+> -> LogicalAncilla[..]`, `prepare \|0> -> LogicData[..][..]` | fusions, `reset-read` | `PrepState` has `yPlus` only | — |
| `measure X[LogicalAncilla[b][0]] -> c[..]` (transversal readout) | `dead-port-read`, fusions | `measLogical` exists | "statement outside the R1 fragment" |
| record-selected factor `Z[..]^c[..]` | `CCZ_TWIST` | `LFactor` has no selector | — |
| `* PROD v from lo to hi if g . X[..]` (fan family) | `fuse-fanout` | `MergedBlock` has no family | — |
| `mergebatch` | `batch` | exists | unsupported |
| `magic \|AutoCCZ>` | `AUTOCCZ`; the chain's S-ACCX `prepare \|AutoCCZ>` | `MagicKind.autoCczState` (2026-10-08) | generic `M.deliver`; no model delivers it yet (`EncodingInstance.speciesOf` is `none`) |
| `when ¬c[..]:`, `frame on ¬c[..]` (negated selector) | R1 and the chain, for `when !m` | `CSel` has no negation; the readers refuse `¬` | — |

Each construct needs four things:

1. an additive change to the shared `QParamQEC.Syntax` (a structure field with a default
   where possible; a new constructor through `lean_shared.py`, as for the source record
   register);
2. reader and printer arms;
3. a per-statement semantics;
4. a template theorem, e.g. a transversal readout of a uniform positive representative is the
   projective logical measurement, after which the block is dead.

### 8.7 Order of work

1. This design, approved (§8.8).
2. The L5 split, route A:
   - Lean `Entry α`, `lookup_map`, `Resolves`, `Allocates`, the bridge;
   - `derive = allocate ∘ resolve`;
   - OCaml `lower_resolve.ml`, `lower_alloc.ml`;
   - acceptance: the oracle byte-identical, every validation number unchanged.
3. Options: `--opt NAME` in `prepare_qec`. R1 accepts the same options while it remains the
   production compiler.
4. `dead-port-read`, the smallest trick. It brings in the readout's syntax, semantics and
   template theorem, the VQECᴿ semantics (route B for S7) and the dead-definition check.
5. `fuse-cx`, `fuse-cz`, which bring in `|+⟩`; then `fuse-cx-pair`, `fuse-hcxh`, `fuse-h`,
   `reset-read` (`|0⟩`), `fuse-fanout` (the family), `fuse-ccz`, `fuse-toffoli`, and the
   twist and AutoCCZ variants.
6. `pipeline-carry`: fix the refusals, remove the R1 hook. Settle `batch` and the move of
   `PARALLEL_TOFFOLI` with the R2 work.
7. `specialize` and `synth-rotations` in Lean.
8. §7 items 1–4 (coverage, kernel checks of the large programs, the operand hypothesis, the
   Surface [[9,1,3]] receipt). These are independent and may interleave.
9. The production switch (the owner's decision). Done 2026-09-30 for every program the chain
   covers (§6, Migration). R1's walk is deleted once the remaining options (step 6, and
   `reset-read`, `fuse-fanout`, the twist and AutoCCZ variants from step 5) are in the chain.

### 8.8 Decisions (answered by the owner, 2026-09-28)

- Q1: bridge now, VQECᴿ semantics when the first optimization needs it.
- Q2: resynthesis on VQECᴿ, with additive `.qec` syntax in Lean; no `.qppm` change.
- Q3: retire `--select-record-writers` and `--zero-on-skip`.
- Q6: multi-code layouts are excluded from the Lean chain for now (an owner-approved
  exclusion; the two `compiler/examples` layout programs are not counted as failures).
- Q4, Q5: the recommended defaults stand.

The questions as asked:

- **Q1, proof route of the L5 split.** A (bridge) now, then B's VQECᴿ semantics when the first
  optimization needs it (recommended); or B from the start; or A only.
- **Q2, where resynthesis lives.** On VQECᴿ, with internal leaves for `|+⟩`, `|0⟩`, readout,
  fan family and `|AutoCCZ⟩`, and the matching additive `.qec` syntax in Lean
  (recommended). The alternative, adding `prepare |+>` and `reset` to `.qppm`, is a language
  change, whose default answer is no.
- **Q3.** Retire `--select-record-writers` and `--zero-on-skip`, both subsumed by the source
  record register (recommended); or keep them as S6 strategies with their own rules.
- **Q4.** `PARALLEL_TOFFOLI` and `QEC_BATCH` go to the R2 side as QEC-level scheduling, and
  `PIPELINE_CARRY` stays a QEC→QEC pass at the boundary (recommended); or verify all three
  here.
- **Q5.** Environment flags become `--opt NAME`, default off (recommended).
- **Q6.** Multi-code layouts (`--layout`) in Lean: in scope, or excluded (today the Lean chain
  assumes one code per file; two `compiler/examples` programs use layouts).

### 8.9 Progress

**Q3 done (2026-09-28).** `--select-record-writers` and `--zero-on-skip` are retired:

- `prepare_qec` refuses both with an explanation.
- R1 and the chain lost the code only they reached: `frame_record_choices`, the parameter and
  outer-binder export fields, `Qppm_record_footprint`, and the zero-on-skip guard plumbing.
  Every read now returns a selector without an entry guard (`Rules1.of_csite`, `read_record`).
- The chain's guard rule now reads through `read_record`, as R1's does. It used to call the
  static lookup directly, which could differ from R1 once a register was kept.

Evidence:

- `r1_corpus_oracle` against a baseline taken before the change: every default output is
  byte-identical, R1 and chain alike. That is `FormalRV/Examples` 46, `compiler/test` 69,
  `compiler/examples` 32 and the three papers.
- `Gidney2025` compiles byte-identically with and without its old
  `--zero-on-skip gLoop4Step:mxDescending` contract.
- `dune test --force` passes. The selection test's independent trace oracle survives as
  `test/record_traces.ml` (70,432 source/target traces on the default path).
- `ftq_vm/test_borrowed_maintenance.py` was edited minimally: its selection subtests now use the
  default path. Four of its subtests fail with `RECORD_NOT_READY` (R2's schedule reads a
  register cell before its store completes). They fail identically with binaries built from the
  sources before the change, so the defect predates it and lies in R2 or the VM.
- `test/fused_cx.ml` is built as an executable, not a test, so `dune test` does not run it; run
  by hand, it fails on `AUTOCCZ` (§8.5).

**Step 2, OCaml half, done (2026-09-28).** `lower_layout.ml` is gone. L5 is now two stages:

- **`lower_resolve.ml` (S6).** Def-use only, producing VQECᴿ (`lower_ssa.ml`):
  - every record read names a definition;
  - every port operand names a preparation's block;
  - every defining leaf, loop and call has a label.

  Resolution raises nothing. A refusal, and a read that needs a register not yet kept, are data
  at their position.
- **`lower_alloc.ml` (S7).** Storage only: cursors, loop pitch, call frames, templates. Each
  definition becomes a band by replaying, on bands, the operations R1 applies to it: a loop's
  base, a trip substitution, a binder renaming, a call's record base and actuals. Allocation
  raises a stored refusal when its walk reaches it, and requests a register there, exactly where
  R1's walk would.
- **`lower_passes.ml`.** Resolves each gadget once. It then allocates the gadget: a
  self-recursive gadget first against a zero-width stub of itself, then against its solved
  recurrence.

Two things differ from R1, and neither is visible in the output:

- **Binder renaming.** Resolution renames a loop export's binder at every call, to a globally
  fresh `rv_export<n>`. R1 renames only when a caller expression mentions the binder, which needs
  the caller's cursor. A renamed binder is always substituted away before printing, and `fold`
  is structural, so the output is the same.
- **Record selectors.** VQEC operands now carry the source factor's record selector
  (`P^c[e]`), which the chain used to drop. R1 resolves it; no corpus program uses it.

Evidence:

- `r1_corpus_oracle --chain` agrees with R1 on every source, outputs and refusal messages:
  `FormalRV/Examples` 48, `compiler/test` 77, `compiler/examples` 32, and the three papers.
- `Call_summary.parameters` was added to read a callee's source formals.

**Step 2, Lean rules and bridge, done (2026-09-28).** Three new leaf modules; no existing module
changed. All three are compiled in a scratch olean mirror, since another session's lake build
held `.lake`.

- **`Resolved.lean` (S6).** VQECᴿ:
  - definitions `Def` (`leaf`, `subst`, `call`) and `PDef` (`prep`, `call`);
  - bindings over definitions (`DEntry`, `DPEntry`);
  - `dlookup` and `dplookup`, which are `lookup` and `plookup` case for case;
  - the resolution state and its operations;
  - `RExport` and `exportOK` without its band conditions;
  - the rules `Resolves`, one per `Lays` rule. A loop or branch records its live bindings, and
    resolution chooses every fresh name and records it.
- **`Allocated.lean` (S7).** The interpretation `Interp` of a unit's labels: leaf ↦ band,
  preparation ↦ logical cursor, call site ↦ record and logical cursors and the callee's own
  interpretation. Then `bandOf` and `blockOf`, and the rules `Allocates`, one per `Lays` rule.
  Allocation is judged against one fixed interpretation: each rule checks it agrees with the
  cursors where its label occurs.
- **`LayoutBridge.lean`.**
  - The merge `toLState`, and `combine` of the two summaries under `SumsAgree`.
  - The commuting squares: `lookup_map`, `plookup_map`, `portTarget_map`; the barrier, mask and
    call-slot sets under agreeing summaries; `trip_eq`, `tripX_eq`, `afterLoop(X)_eq`,
    `afterCall_eq` (with the capture condition on the caller's record cursor),
    `afterSelfCall_eq`, `afterPrep_eq`; and `exportOK_of`.
  - **`lays_of_resolves`: `Resolves F Δ v r Δ' → Allocates I Γ r q Γ' → Lays F (toLState I Γ Δ)
    v q (toLState I Γ' Δ')`.** Proved by induction on the resolution, one case per rule. It uses
    the standard axioms only.

**Step 2, functions and validator, done (2026-09-28).** Two more leaf modules, compiled in the
same mirror:

- **`LayoutSplit.lean`.** The functions:
  - `resolve`, which makes `derive`'s def-use choices;
  - `collect`, an unchecked layout that records each label's cursors. It serves the pitch
    probes and yields a unit's interpretation;
  - `alloc`, a checked layout against that interpretation.

  `resolve_sound` and `alloc_sound`: every result is a derivation of the rules.
- **`LayoutSplitValidate.lean`.** Translation validation through S6 then S7:
  - summaries from both stages, recursive gadgets included (`summariesSplit`), checked to
    agree (`agreeB`, hence `SumsAgree`), and the gadgets checked (`checkGadgetsSplit`);
  - `validateProgramSplit`, `validateLibrarySplit` and their hygienic forms;
  - `layUnit_sound` (resolve, collect, alloc, then `lays_of_resolves`), `checkGadgetsSplit_sound`,
    and the end-to-end theorems `compile_sound_program_split` and
    `compile_sound_library_split`. They conclude what `compile_sound_program` and
    `compile_sound_library` conclude, and use the standard axioms only.

Evidence: both validators on R1's output for every corpus source (scratch Lean `#eval`
harnesses).

| Corpus | Programs | Both accept | Both reject | Differ |
|---|---|---|---|---|
| `compiler/test` | 69 | 69 | 0 | 0 |
| `FormalRV/Examples` | 42 programs, 4 libraries | 46 | 0 | 0 |
| `compiler/examples` | 30 | 22 | 8 | 0 |
| `FormalRV/Audit` | 3 | 0 | 3 | 0 |

`compiler/examples/multicode` (2) is excluded (§8.8, Q6). The 11 rejections are the same under
both validators:

- `compiler/examples` 22–25, 27–29 and 31, which read records through recursive, guarded,
  choice and embedded contexts;
- the three papers, `GE2021`, `Gidney2025` and `CainXu2026`.

Neither validator accepts them yet. They are the coverage work of §7 and step 8, not a
consequence of the split.

Registration in `FormalRV.lean` and the official `lake build` of the five modules are pending.
They wait for the shared cache, and registration is the owner's decision (§8.8).

**Step 3 done (2026-09-28).** Every optional pass is selected by name, `prepare_qec --opt NAME`
(repeatable; `r1_corpus_oracle` takes the same option), and is off by default.

- **`compiler/lib/qppm_to_qec/optional_passes.ml`** is the one registry: 17 passes, each with its option
  name, IR, rewrite and former environment variable. R1's flag cells, `Rotation_synthesis.enabled`
  and `Spacelike_pass.enabled` read its cells, not the environment.
- **The former variables** still select their passes. About forty scratch scripts of other
  sessions set them. `prepare_qec` reports each one set as deprecated.
- **`autoccz`** is selectable (2026-09-29); see §8.5.
- **R2 still reads variables.** `Rules2` reads `FORMALRV_RESET_READ` and
  `FORMALRV_PORT_READ_ANY_K`, and `qec_sys` reads `FORMALRV_PIPELINE_CARRY`. They are left to the
  R2 work, where they should become readings of the `.qec` syntax.

Evidence:

- `test/optional_passes.ml`: names and variables are distinct; R1's cells are the registry's
  cells; selection sets exactly one cell; unknown and unselectable names are refused.
- A scratch script (`identity.py`) compiles 10 fixtures × 20 configurations
  (none, each pass, the paper sets, Toffoli with twist and batch), once with the variables and once
  with `--opt`. All 200 agree: `.qec` bytes, exit code and stderr (deprecation lines aside),
  refusals included.

**Step 4, `dead-port-read`, proved, validated and installed (2026-09-28).** The Lean work was
done in a scratch overlay, compiled in its olean
mirror, and installed at 15:45: 23 modules of `FormalRV/Compile/Passes`, including the new
`ReadoutPass` and `ReadoutTemplate`, and the 12 pass-chain examples. `ArtifactRead`'s new arm
stays in the overlay: core `Compile` modules import it, so changing it would rebuild much of the
tree for other sessions. It goes in with a coordinated lake build. It follows §8.10.

- **Semantics.** `QecSemantics.stmt` gains `measLogical`: the projective measurement of the
  factor's logical, with the band written canonically (`readoutRecords`). `ArtifactRead` reads
  `measure P[..] -> c[lo,hi)`.
- **The pass.** VQEC has a new leaf, `readout e kind dst`, whose source meaning is the
  measurement of its port factor (`SelectSound.vLeaf`). `ReadoutPass.readoutPass` rewrites every
  eligible measurement, and `vevalL_readoutPass` shows it is exact at every call budget.
  `frontGadget` and `frontBody` apply the pass for `π.eligible`, and `front_soundPL` absorbs it.
  Every validator and end-to-end theorem is unchanged in form. With the default protocol nothing
  is eligible.
- **Rules.**
  - `Lays.readout` and `Lays.readoutStore`, with `Protocol.readout` giving the width. The port
    gets a `mask`, so a later use fails the lookup, as R1 refuses it; `pwritten` and `pmasks`
    carry the mask through loops, guards and calls.
  - `simK_readout` and `simK_readoutStore` prove the rules sound. The readout's allocation
    (`allocSim_readout`), S6 and S7 rules and the bridge case are proved too, as are `derive`,
    `resolve`, `collect` and `alloc`.
- **Template (`ReadoutTemplate.lean`).**
  - `sum_readoutBranches`: `Σ_{par s = b} Π_s = projHalf P̄ b`, where the `Π_s` are the per-qubit
    projectors of the strings of parity `b`.
  - `readout_observes`: for commuting involutive factors and every `A` commuting with each
    factor, `Σ_{par s = b} tr(A Π_s ρ Π_s) = tr(A Π̄_b ρ Π̄_b)`.
- **Axioms.** All of these, and the updated `compile_sound_program`,
  `compile_sound_certified_hygienic` and `compile_sound_program_split`, use the standard axioms
  only.
- **OCaml.** The VQEC leaf `Readout`, the pass `lower_readout.ml` (R1's eligibility test), R-Readout
  in `lower_resolve.ml` (it consumes the port with R1's message), and A-Readout in
  `lower_alloc.ml`.
- **R1 defect fixed (§8.5, gap 2).** `dead_port_readout` returned before `store_after`, so a
  readout into a register kept in the source record register left its cell stale. It now
  stores, as every other write does. Only programs that combine the option with a kept register
  change: `compiler/test/fixtures/translation/CallLoopGuard` and `Gidney2025`.

Evidence:

- **Chain against R1** under `--opt dead-port-read` (`r1_corpus_oracle --chain --opt
  dead-port-read --against`): every source agrees, outputs and refusal messages. That is
  `compiler/test` 77, `FormalRV/Examples` 48, `compiler/examples` 32 and the three papers.
- **Default path**, without the option: chain and R1 agree on all 160 sources. Against the
  pre-change baseline, the only differences are `GE2021` and `CainXu2026`, whose sources
  other sessions edited at 11:56.
- **Lean validators on R1's `--opt dead-port-read` renders** (`eval/EvalReadout_*`, derive and
  split both):

  | Corpus | Validated |
  |---|---|
  | `compiler/test` | 66 of 66 |
  | `FormalRV/Examples` | 43 of 43 (Shor: 580 readouts; the 4 libraries) |
  | `compiler/examples` | 21 of 29, the same 8 record-context gaps as without the option (all closed later, step 8) |

  The two validators agree on every file.

Open in step 4:

- `ArtifactRead`'s readout arm, and the official lake build of the installed modules. Both
  wait for a slot on the shared cache. The 13 examples compile in the mirror against the new
  chain;
- a kernel-checked readout example;
- the chain's fallback to the surgery form where a later use would be refused. R1's policy
  refuses such programs. A fallback needs a per-leaf selection that the Lean validator can
  reconstruct.

**Step 8, the papers (2026-09-28).** Diagnosed with `eval/DiagPapers.lean`, which reports each
conjunct of `validateHygienic`, the first gadget the summaries cannot lay out, and `deriveFor`'s
steps on a refused loop.

- **Loop pitch (fixed).** `GE2021`'s `gMultiplyAddRwLoaded` and `Gidney2025`'s `gQftMeasure` loops
  were refused by `pitchOK`. The trip laid out, and its width equals the probe's. But the trip's
  raw stop cursors and the canonical pitch normalise differently on clamp atoms (`1 - (1 - x)`).
  - `pitchOK` now compares normal forms of canonical forms on both sides (`sameValue`), which is
    sound by `eval_ce`.
  - Result: **`GE2021` validates end to end**, derive and split, default and with
    `dead-port-read`. So does **`CainXu2026`**. Every gadget is summarised and checked, and
    the body validates.
- **Scoping (fixed): `Gidney2025`.** Its layout passed, but two scope checks refused it:
  - Gadget formals named like globals that other gadgets read (`addrBase`, `ppBase`, `cl`,
    `dlogBase`, …) fail `checkGadget`'s condition that formals are not globals. They also fail
    `Hygiene.gadgetOK` for R1's renaming, in 15 and 12 gadgets respectively.
  - The source semantics scopes calls dynamically: a callee reading a global sees a caller's
    formal of that name. The `.qec` semantics, like R1, scopes statically. Both conditions exist
    so that the two agree.
  - `eval/DiagScope.lean` checks the weaker condition that suffices. In `Gidney2025`, 158 such
    formals are pass-throughs (the call passes the global itself). The other 18 have no gadget
    reachable from the callee that reads the global. So the two scopings agree on this program.
  - The checks now use that condition. A read map `R` names, for each gadget, the globals its
    call cone reads free: `Validate.readsOf` on VQEC and `Hygiene.readsOf` on the source, each
    a fixpoint over the call graph. A formal or binder may shadow a name only when no gadget
    below it reads that name (`vbelow R`, `below R`).
    - VQEC: `CallScopeM.called_static` runs a callee's body in the static context when the
      caller's context shows the program's globals at the names the callee's cone reads
      (`Visible (R g)`). `Simulates` carries `Visible (vbelow R v)`. `VClosed R` is decided by
      `vclosedB`, and `readsB` checks that the map is closed under calls.
    - Source: `Hygiene.binderOK`, `gadgetOK` and `alphaB` take `R`, and `eval_alpha` needs
      `readsClosedB R gs`.
  - Result: **`Gidney2025` validates end to end**, derive and split. All three papers now
    validate (`eval/EvalSplit_audit`, 5 minutes).

**Record contexts in `compiler/examples` (fixed, 2026-09-28).** The eight programs `22`–`25`,
`27`–`29` and `31` now validate, derive and split, and agree with R1. `eval/DiagWhy.lean`
reports the innermost construct `derive` refuses. Three rule changes close them, each proved:

- **`inRange` by polynomial order** (`22`). A loop-export read at trip `e` is placed when
  `lo ≤ e` and `e + 1 ≤ hi` hold as polynomials (`Poly.le?`), e.g. trip `0` of a loop over
  `[0, n + 1)`.
- **A barrier hides the slots its index can denote** (`23`, `24`, `25`, `29`).
  - `covers w r i` used to be "every slot of `r`, unless `w` is a literal". It is now
    `r = w.reg ∧ ∃ env, i = env.eval w.idx`, which still does not depend on the environment.
  - A constant read passes a barrier when every value of the barrier's index lies above or
    below it (`sepConst`), e.g. `c[0]` past `c[2·i + 1]`.
  - A family falls through when no trip's slot can be the read (`famApart`).
  - An export's coverage now names the write site the family instantiates.
- **Last-trip exports, R1's `lift_exports` final iteration** (`27`, `28`, `31`).
  - A loop that runs at least once at every point (`atLeastOnce`: `lo + 1 ≤ hi` as
    polynomials) carries out the bindings its last trip added, read at `v = hi − 1`. A
    descending loop reads them at `v = 0` and counter `hi − 1`.
  - The definitions are `Entry.last`, `lastOf` and a flag `last` on
    `Lays.forRange`/`forDown` and `Resolves.forRange`/`forDown`. After the loop, the families
    come first, then these bindings, then the barriers.
  - The loop invariant carries what the previous trip's new bindings assert (`LoopInvL`,
    `LoopInvD`). At the exit they are read at the last trip (`holds_last`, `fresh_last`) and
    inserted below the families (`rel_insert`).
  - `pdistinct` also separates two slots when one lies above the other as polynomials
    (`sepPoly`). So a last-trip binding at `c[2·(hi − 1) + 1]` passes a read of `c[0]`.

The theorems use the standard axioms only (`eval/Axioms3.lean`). Validation on R1's renders,
derive and split:

| Corpus | Default | `--opt dead-port-read` |
|---|---|---|
| `compiler/test` | 69 of 69 | 66 of 66 |
| `FormalRV/Examples` | 42 of 42, and the 4 libraries | 43 of 43 |
| `compiler/examples` | 30 of 30 | 29 of 29 |
| papers | 3 of 3 | 3 of 3 |

**R1 defect fixed: `dead-port-read` inside a loop.** In `compiler/examples/24`, a port is
prepared before a loop and measured in every trip. R1 read it out destructively on every trip,
so the second trip read a consumed block, and the Lean layout rightly refused the result.
- R1 now reads a port out only when its preparation is at the measurement's loop depth
  (`dead_port_readout`).
- The chain (`Lower_readout.apply_in`) and the Lean pass (`Readout.readoutIn`) thread the slots
  prepared earlier in the trip; a loop body starts from none. `vevalL_readoutPass` still holds.
- Chain and R1 agree on every source under the option (test 77, examples 48, `compiler/examples`
  32, papers 3). The only render that changes is `24`.

### 8.10 Step 4 design: the destructive readout (`dead-port-read`)

**What R1 does.** With the option on, R1 lowers `measure P[port] -> c[i]` with a single `X` or `Z`
factor on a source ancilla port to

```
measure P[LogicalAncilla[b][0]] -> c[lo,lo+w)
decode rounds=1 c[lo,lo+w)
```

when the code has no layout file, and its logical-0 representative of `P` is uniform (every
non-identity factor is `P`) and positive, and `k = 1` (or `port-read-any-k`). Here `w` is that
representative's support size. The slot is bound to the whole band `[lo,lo+w)`, the record cursor
moves by `w`, and the port is marked consumed, so a later reference is refused.

**Semantics (`QecSemantics.stmt`, new arm).** The ideal destructive readout of a single logical
factor: the projective measurement of the model's logical `P̄`, one branch per outcome `b`. The band
is written canonically: `c[lo] = b` and the rest of the band `0`, so its parity is `b`.

Physically the block is destroyed, which the logical model cannot represent. Two things close the
gap:

- **The rule.** The layout rule puts a barrier on the port, as R1's consumed mark does. Every later
  port operand goes through `plookup`, so no validated program addresses the block again. That is
  the dead-definition check, and it is local, so this step needs no VQECᴿ semantics (route B waits
  for the first fusion, which removes several definitions at once).
- **The template theorem (`CodeModel`).** For a uniform positive representative
  `P̄ = σ_{q₁} ⋯ σ_{q_w}`:
  - the per-qubit readout's projectors `Π_s` over the strings of parity `b` sum to the logical
    projector: `Σ_{par s = b} Π_s = (1 + (-1)^b P̄)/2`;
  - for every observable `A` that commutes with each `σ_q`, including every operator on the other
    blocks, the grouped per-qubit readout and the projective measurement agree:
    `Σ_{par s = b} tr(A Π_s ρ Π_s) = tr(A Π̄_b ρ Π̄_b)`.

  The canonical band has the parity of every physical string of its branch. A validated program
  reads a readout band only through a binding, so only as the parity of the whole band.

**Rules.**

- **`Lays.readout`.** Premises:
  - the operand is one port `P[e]` with `P ∈ {X, Z}`, and `plookup e = some b`;
  - `π.readout P = some w`;
  - the register is not kept.

  It emits the two statements above at the record cursor. After it: the slot is bound to the band,
  the record cursor has moved by `w`, the port has a barrier, and `blk` is unchanged.
- **`Lays.readoutStore`.** The same, then `source c[i] <- c[lo,lo+w)`, for a kept register. R1
  omits this store (§8.5, gap 2), so the chain differs from R1 exactly where R1's cell is stale.
- **`Protocol.readout : PKind → Option Nat`.** The width, when the code's representative is
  uniform and positive. `Certify` checks it against the declared code (`readoutB`), so it is not
  trusted.
- **Summaries.** `pwritten` includes a read-out port, so a caller puts a barrier on it after the
  call.

**Proof.** `simK_readout` follows `simK_measureAt`. The quantum part is `measure_encoded` and
`request`, the records part is a band of parity `b`, and the port barrier keeps `PortsOK`. Each
function (`derive`, `resolve`, `alloc`) takes the selection explicitly: the set of measure labels
the pass read out. The rules decide soundness; the selection only decides which printed program
converts.

**OCaml.**

- **VQECᴿ.** A `Readout` leaf.
- **`Dead_port_read` (S6 pass).** It selects a measure leaf when:
  - it has one `X`/`Z` port operand;
  - the port's definition has no later use in the unit and is not exported;
  - the code allows the readout;
  - no layout file is in use.
- **S7.** The two-statement template.
- **Oracle.** `--opt dead-port-read`, R1 against the chain. Where R1 refuses a program because it
  uses a consumed port later, the chain keeps the surgery form instead and accepts the program; the
  oracle reports that separately, and it is not a mismatch.

### 8.11 Step 5 design: the fusions, starting with `fuse-cx`

**What R1 does.** With `--opt fuse-cx`, R1 replaces ppmc's seventeen-statement CX pattern (three
`|Y+⟩` quarter rotations: `R(Z_c X_t)`, `R(Z_c)`, `R(X_t)`, each a port, two measurements and two
conditional frames) with the lattice-surgery CNOT:

```
alloc LogicalAncilla[b,b+1)
prepare |+> -> LogicalAncilla[b,b+1)
merged2 ... = merge Z[c] Z[LogicalAncilla[b][0]] ...   -> m1
merged2 ... = merge X[LogicalAncilla[b][0]] X[t] ...   -> m2
measure Z[LogicalAncilla[b][0]] -> m3                   (destructive readout)
frame on m2 Z[c];  frame on m1 X[t];  frame on m3 X[t]
```

`fuse-cz` is the same with target `Z`. The pattern's six records and three ports are bound to
nothing, so a later reader is refused (or, where an older binding exists, misread: §8.5 gap 1).

**Placement: a template, not a leaf rewrite.** On VQEC the fused form cannot be a rewrite that
is exact on records: the pattern writes six records and the fused block three different ones.
So the fusion is a layout template for the pattern's seventeen leaves, like the readout
template of step 4:

- a rule `Lays.fuseCX` lays the pattern out as the block above;
- a selection (the pass, on VQECᴿ) says which patterns use it; the rules are sound for every
  selection, as for `dead-port-read`;
- afterwards the pattern's six record slots and three port slots carry barriers, so no validated
  program reads them again. That is §8.5's dead-definition condition, checked by the layout
  instead of a separate def-use pass.

**Soundness: one simulation lemma per template.** `simK_fuseCX` runs the source pattern
(64 branches) against the block (8 branches). `SimR` compares target branch lists only up to
their mixture, so each target branch splits into eight copies of weight 1/8 and pairs with the
source branches of the same data state. Two identities carry it:

- the pattern, with its frames, is `CX` on the data on every branch (three `|Y+⟩` injections are
  `exp(±iπ/4 P)`, and their product is `CX` up to phase);
- the block, with its frames, is `CX` on every branch: with `|+⟩_x`, `M(Z_c Z_x) = a`,
  `M(X_x X_t) = b`, `M(Z_x) = c`, the branch operator is `Z_c^b X_t^(a⊕c) CX` up to a scalar.

Both are Pauli-algebra identities on three wires, proved from the projectors `(1 ± P)/2`, not
by expanding matrices.

**The one new piece of infrastructure: dead wires.** After the pattern, the source's three
port wires hold `|±⟩` states. The target never creates them, so `Rel.quantum`
(`s.quantum = ω.view R`) cannot hold. The relation must compare the states after tracing out
dead source wires:

- `Rel.quantum` becomes `Tr_D s.quantum = Tr_D (ω.view R)`, where `D` is the set of source
  wires whose ports carry a barrier. A later preparation of the slot replaces the wire
  (`PreparationExecution.replace`), so it leaves `D` again;
- every simulation lemma keeps the relation because its operators act as the identity on `D`:
  the port lookup never reaches a barred port;
- the existing pieces are `PreparationExecution.partialTrace` and `replace`, `WireView`, and
  the helper-discard lemmas (`CanonicalHelperDiscard`, `DisjointHelperObservation`).

Every simulation lemma in `LayoutSim`/`LayoutSound` touches `Rel.quantum`, so this is the long
pole. With `D = ∅` the new relation is the old one, so existing results keep their statements.

**Syntax (shared; coordinated).** `PrepState.plus` in `QParamQEC.Syntax` for
`prepare |+> -> LogicalAncilla[..]`, through `lean_shared.py` like the source record register:
reader and printer arms, the `QecSemantics` arm (the encoded `|+⟩` delivery, as for `yPlus`),
and the `CodeModel` template. The readout's reader arm (step 4, still in the overlay) goes in
the same change. Both rebuild most of the tree, so they need a slot on the shared cache agreed
with the other sessions.

**Order of work.**

1. Dead wires in `Rel`. **Done 2026-09-28, installed, official build green (3925 jobs).**
   `Rel.quantum` is now `ω.clean s.quantum = ω.view R`: `Wiring.clean` resets every source wire
   the wiring does not carry. The simulation lemmas keep it because their operators act only on
   carried wires (`request` returns `OffWire`) and a preparation replaces the wires it prepares
   (`clean_rebind`). Today's rules never drop a carrier, so the relation says what it said
   before; a fusion template will. The lemmas are in `WireView` §12 (`wireOp_comm`, `OffWire`,
   `reset0_comm`, `reset0_idem`, `prepW_reset0_mem`, `clean_view`, `clean_conj`,
   `clean_prepW`). Standard axioms only.
2. The two `CX` identities and the injection lemma. **Done 2026-09-28 in the overlay**
   (`Passes/FusionAlgebra`, no `2^n` matrix is expanded). `J y P A B` acts as `A` on wire `y`
   where `P = +1` and as `B` where `P = -1`; products go componentwise. `inject_op`: a `|Y+⟩`
   injection on any Pauli-product axis is `injAmp a b · (Π₊ + injPhase u · Π₋)` on the data, the
   port left in `|±⟩`; `inject_density`: with the dead port reset, `¼ · Q ρ Q†` on every branch.
   `injections_cx`: the three injections on `Z_c X_t`, `Z_c`, `X_t` compose to
   `Π₊(Z_c) + Π₋(Z_c) X_t` exactly; `three_injections`: on densities, their ports reset, every
   branch is `1/64 · CX ρ' CX†`. `surgery_expand`, `surgery_cx`: the lattice-surgery block with
   its frames `Z_c^b X_t^(a ⊕ e)` is `± ½ CX`, the ancilla left in `|e⟩`. `clean_killSrcs`,
   `clean_resets_view`: killing the ports' carriers is resetting them. On the source side
   (`Passes/FuseSource`): the seventeen leaves run to sixty-four branches (`runBase_three`),
   each related to `1/64 · CX (view R) CX†` (`cxBranches_view`, and `czBranches_view` through
   `three_injections_cz`), every other record cell unchanged (`injBranches_records`).
   OCaml: `Lower_fuse` (VQEC, R1's `spine_take`/`match_fused` node by node), `Fused` leaves in
   VQEC and VQECᴿ, resolve and allocate arms (R1's `lower_fused`). The chain with `--opt fuse-cx`
   or `--opt fuse-cz` renders byte for byte what R1 renders with the same option on all 160
   corpus programs (compiler/test 77, Examples 48, compiler/examples 32, papers 3; 15 and 7 of
   them fuse).
3. `Lays.fuseCX`/`fuseCZ`, `simK_fuseCX`, and the S6/S7 rules and bridge case. **Done
   2026-09-29 in the overlay.** One leaf and one rule serve both gates: `VLeaf.fused g c t a₀ a₁
   a₂ r₀ … r₅` (`FusedGate.cx`, `.cz`) means its seventeen leaves (`fusedLeaves`, run by
   `runBase`), and `Lays.fused` lays it out as `fusedBlock`: `|+⟩` on a fresh logical-ancilla
   block, the surgeries of `Z_c Z_x` and `X_x P_t`, the readout of `Z_x`, and the frames `Z_c^b`,
   `P_t^a`, `P_t^e`; afterwards the six record slots carry barriers and the three ports masks.
   `simK_fused` (`LayoutSound` §6b) proves it: the source runs to sixty-four branches, each
   `1/64 · CX (view R) CX†` on the view once the ports are dead (`FuseSource`); the target to
   eight outcome branches, each `1/8 · CX (|e⟩⟨e|_x ⊗ R) CX†` (`gate_density`, from
   `surgery_density` and `frames_surgery`), whose view is `1/8 · CX (view R) CX†` because no
   source wire is carried by the ancilla (`view_dead_col`); eight equal parts of every target
   branch pair with the source branches (`mix_split`, `forall₂_of_all`). Standard axioms
   only; the end-to-end theorems through `compile_sound_certified_distinctM` build with it. The
   S6/S7 side: `Resolves.fused`, `Allocates.fused`, the bridge case, the `LayoutSplit` arms, and
   `allocSim_fused` (two surgeries through `alloc_surgery`).
4. The shared syntax change, in an agreed slot.
5. The selection in `derive`, `resolve` and `alloc`; the OCaml pass on VQECᴿ (R1's
   `match_fused` conditions); the oracle `--opt fuse-cx` against R1; the Lean harnesses.
   **Lean side done 2026-09-29 in the overlay.** `FusePass` mirrors `Lower_fuse`; `fusable`
   takes `matchFused`'s proposal only after checking the items against the proposed leaf's own
   seventeen leaves (`itemsEquivB`), so the soundness proof (`FusePassSoundL`) never inspects the
   pattern: `FuseL.fusePass_sound` and `FuseL.veval_fusePass` (the gadget table fused alike).
   Taking the pattern off the spine reassociates sequences, which keeps every successful run but
   may report a different error first, so the pass is sound on successful runs (`SameOk`) and
   `front_soundPL` says that; `compile_sound` needs nothing more. The option is
   `Protocol.fuse` (none by default); `π.eligible` is now a `FrontOpts` carrying it with the
   readout kinds, and the front passes fuse before reading out, as R1 does.
   The pattern's records are separated by `sdistinct` (distinct at every parameter point, as R1's
   `separated`), not by the barrier test. The harness (`gen_fuse_harness.py`, one Lean process per
   check) validates OCaml's fused outputs: `fuse-cx` 12 of 12 and `fuse-cz` 4 of 4 VALID. The Shor
   checks first exhausted the interpreter's stack in `ArtifactSurface.splitLines` (a `List.rec`
   over the whole 0.9 MB text, kept so the kernel can reduce it; the unfused check failed alike);
   `splitLines_eq_fold` (`@[csimp]`, proved) makes compiled code run it as a right fold, which
   `List.foldr_eq_foldrTR` makes tail-recursive, and the kernel still reduces the `List.rec`.
6. `fuse-hcxh` (R1's `match_hcxh`). **Done 2026-09-29 in the overlay.** `VLeaf.fusedH c t h₁ p
   h₂` (`Trio`: three ports, six records) means forty-seven leaves: ppmc's `H` on the target
   (three same-sign quarters on `Z_t`, `X_t`, `Z_t`), the `CX` pattern on `(c, X_t)`, the `H`
   again (`fusedHLeaves`). `Lays.fusedH` lays it out as the lattice-surgery `CZ` on `c t` (the same
   `fusedBlock`), hiding nine ports and eighteen records; `Resolves.fusedH` resolves it to the
   `CZ` gate. Soundness: `FusionAlgebra.injections_h` (the quarters are `(1+i)/2 · √2 H`) and
   `h_cx_h` (`√2H · CX · √2H = 2 CZ`) give `hcxh_conj`; `FuseSource.runBase_fusedH` runs the
   leaves into `64³` branches and `hcxhBranches_view` cleans each to `1/64³ · CZ (view R) CZ†`.
   The target side of `simK_fused` is now `simK_fusedCore`, parameterised by the number `m` of
   equal parts per target branch and a source obligation; `simK_fused` (`m = 8`) and
   `simK_fusedH` (`m = 32768`) are its two uses. The selection (`FuseKind.hcxh`, tried first when
   selected) checks the forty-seven items against `fusedHLeaves` like the other fusions. Standard
   axioms only. OCaml: `Lower_fuse.match_hcxh`; the chain with `--opt fuse-hcxh` agrees with R1 on
   all 160 programs, and the Lean harness validates both fused Lookup outputs.
7. The other fusions, each a template with its own identity: `fuse-cx-pair`,
   `fuse-h`, `reset-read` (`|0⟩`), `fuse-fanout` (the family), `fuse-ccz`, `fuse-toffoli`, the twist
   and AutoCCZ variants.
   **Defect found in R1's `fuse-h` (2026-09-29).** `Rules1.lower_h` ends with
   `CondFrame ([m1; m4], [X_q])` and `CondFrame ([m2; m3], [Z_q])` for the corrections
   `X_q^(m1 ⊕ m4)` and `Z_q^(m2 ⊕ m3)`. A selector list is a conjunction in every layer
   (`QecSemantics.selectors`; the `Guard` note in `qec_ast.ml`; `sysc_ir.ml`'s `Frame`), so the
   frames fire only when both outcomes are `1`. With parity corrections the block is exactly
   `±¼ · (√2 H ⊗ |e⟩)` on each of its sixteen branches; as emitted it is wrong on fifteen of them.
   The census gains of `FUSE_H` below were measured on that program. The verified pass emits
   each parity as two frames (`X_q^m1 X_q^m4`), which needs no new syntax and differs from R1
   only there. The `CondFrame` comment in `qec_ast.ml` ("the XOR-parity of earlier outcome
   slots") contradicts the conjunction semantics and should be corrected.
8. `fuse-h` (R1's `fusable_h`, with the corrected frames). **Done 2026-09-29 in the overlay.**
   `VLeaf.hadamard q xFirst h` means ppmc's `H`: three same-sign quarters on `Z_q X_q Z_q`, or
   `X_q Z_q X_q` (`hadLeaves`); `Lays.hadamard` lays it out as `hadBlock` (`|+⟩_x`, the surgeries of
   `X_q Z_x`, `Z_q`, the frame `X_q^m₂`, the surgery of `X_x X_q`, the readout of `Z_x`, the frames
   `X_q^m₁ X_q^m₄ Z_q^m₂ Z_q^m₃`), `Resolves.hadamard` to `RLeaf.had q`. Soundness: the gadget is a
   two-wire identity (`HadamardGadget`: `wire2`, `hgadget4` on all sixteen branches, `had_op`),
   on densities `had_gate_density` (`1/32 · √2H (|e⟩⟨e|_x ⊗ reset ρ) √2H†`); ppmc's quarters are
   `(1+i)/2 · √2H` either way (`injections_h`, `injections_hX`), so every source branch cleans to
   `1/128 · √2H (view R) √2H†` (`hadBranches_view`); `simK_had` pairs four parts of each of the
   gadget's sixteen branches with the sixty-four source branches. Standard axioms only. OCaml:
   `Lower_fuse.match_h`/`quarter`, the `Had` leaf, `A-Had` with split frames; the chain with
   `--opt fuse-h` differs from R1 exactly in the seventy two-selector frames of the examples, split.
   The Lean harness validates all eleven fused outputs of the examples (Shor included); R1's own
   outputs do not even read, since the reader has no two-selector frame. The later constructs of §8.6 (record-selected factor, fan family,
   `mergebatch`, `|AutoCCZ⟩`) each need their own shared syntax change.
9. `fuse-cx-pair` (R1's `match_fused_pair`). **Done 2026-09-29 in the overlay.**
   `VLeaf.fusedPair c t u p a₃ r₆ r₇` means ppmc's `CX(c,t) CX(c,u)` with its two `Z_c` quarters
   merged into one `Z_c` frame: twenty-three leaves (`pairLeaves`: `R(Z_c X_t)`, the frame `Z_c`,
   `R(X_t)` and `X_t`, `R(Z_c X_u)`, `R(X_u)` and `X_u`). `Lays.fusedPair` lays it out as the
   lattice-surgery CNOT onto the product `X_t X_u` (`fusedBlock` now takes a target list), hiding
   four ports and eight records; `Resolves.fusedPair` resolves it to `fused .cx c [t, u]`.
   Soundness: `FuseSteps` runs a pattern of injections and frames generically (`PStep`;
   `steps_run`, `stepsBranches_length`: `4^n` branches, `stepsBranches_view`: each cleans to
   `4⁻ⁿ · Q (view R) Q†` with `Q` the steps' operator, `stepsBranches_records`), and `pair_op`
   shows the pair's `Q` is `Π₊(Z_c) + Π₋(Z_c) X_t X_u`. `simK_fusedCore` takes the product target
   (`B = product tws`), and `simK_fusedPair` uses it with `m = 32`. Standard axioms only. OCaml:
   `Lower_fuse.match_fused_pair` (R1 skips a trailing `Nop` on the spine when the pair is
   selected), the `FusedPair` leaf, `Fused` with a target list. The chain with `--opt fuse-cx-pair`
   agrees with R1 on all 160 programs. The Lean harness validates all nine fused outputs of the
   examples (Cuccaro, DJ, Gidney, MeasAdder ×2, ModMult, Primer, Shor ×2).

### 8.12 Step 5b design: `fuse-ccz` and `fuse-toffoli`

Both need no new syntax: the target's `magic |CCZ>` delivery (`Encoding.deliver` at `cczState`,
three ancilla wires), `guard` and the fused `CZ` block exist.

**What R1 does** (`Rules1.match_ccz`, `lower_ccz`). ppmc writes `CCZ(a,b,c)` as seven `π/8`
injections on `Z_a`, `Z_b`, `Z_c`, `Z_a Z_b`, `Z_a Z_c`, `Z_b Z_c` (negative) and `Z_a Z_b Z_c`.
Each is a `|T⟩` port, `M(P Z_port)` into `m₀`, `M(X_port)` into `m₁`, the frame `P` on `m₁`, and,
guarded by `m₀`, a `|Y+⟩` quarter on `P`; a negative one is followed by a quarter with its
unconditional frame. R1 replaces the pattern by the teleportation of one `|CCZ⟩` on three
logical-ancilla blocks `x y z`: `M(Z_a Z_x)`, `M(Z_b Z_y)`, `M(Z_c Z_z)` into `ma mb mc`, readouts
of `X_x X_y X_z` into `sx sy sz`, the frames `Z_a^sx Z_b^sy Z_c^sz`, the fixups `CZ_bc` when `ma`,
`CZ_ac` when `mb`, `CZ_ab` when `mc` (each a fused `CZ` block under a guard), and the frames
`Z_c` when `ma ∧ mb`, `Z_b` when `ma ∧ mc`, `Z_a` when `mb ∧ mc`. `fuse-toffoli` is the same
protocol conjugated by `H_t` on the target, with ppmc's neighbouring `X_t` quarters absorbed.

**Why it is sound** (ideal). Source: every branch of a `|T⟩` injection is `T_P` on the data
(`tinject_density`: the head leaves `¼ · T_P` when `m₀ = 0`, `¼ · T_P†` when `m₀ = 1`, and the
quarter turns `T_P†` into `T_P`: `quarter_tdag`), and the seven rotations compose to `CCZ`
exactly (`tRots_ccz`, on the eight joint eigenprojectors of `Z_a Z_b Z_c`: `diag3`). So each
source branch cleans to `w · CCZ (view R) CCZ†` with `w = 4⁻⁷` times `¼` per fired correction.
Target: `|CCZ⟩ = CCZ_xyz |+++⟩`; on the range of `M(Z_a Z_x) = ma`, `Z_x` acts as `(−1)^ma Z_a`,
so `CCZ_xyz` becomes `CCZ` on the data with shifted signs; each ancilla's `X` readout after the
copy is `½ (−1)^(s·m) Z_a^s` (`copy_readout`), which the frame cancels; the fixups turn the
shifted `CCZ` back into `CCZ` (a pointwise identity on eight points). Each target branch is
`2⁻⁶ · 8^(−k) · CCZ (view R) CCZ†`, `k` the fired fixups.

**The new piece: unequal weights.** The fusions so far paired equal branches (`mix_split`). Here
source branches weigh `4⁻⁷` or less, target branches `2⁻⁶ · 8⁻ᵏ`. `SimR` lets the target be any
list with the same mixture, so each source branch is paired with a scaled copy of a target
branch, chosen from its records: `ma mb mc sx sy sz` are the first three injections' `m₀ m₁`, and
a fired fixup's three outcomes are that injection's quarter outcomes and the `m₁` of injection
`4`, `5` or `6`. The scales of one target branch sum to one because the sum over the source's
branches factorises over its injections (each injection's `m₁` is a fair bit).

**Status (2026-09-29, scratch overlay).** `fuse-ccz` is proved:
`simK_ccz` (`Passes/Ccz/CczSound`) and `allocSim_ccz` (`Passes/Allocation/AllocationSound`) carry no `sorry`.
The proof is split into the algebra (`CczAlgebra`), the source (`CczSource`: the seven units run to
their outcome tuples, each branch `w · T R T†` and the product of the units' operators `CCZ`), the
target (`CczTarget`: the stages as kernels on encoded branches, the fused fix-up's eight
branches, the views; `CczChain`: the seventeen statements as one kernel over the branch indices
`cczJ`, each branch `2⁻⁶ · 8⁻ᵏ · CCZ (view R) CCZ†`), and the pairing (`CczPair`: `cczPhi`,
`cczPart`, `ccz_fibre`). The allocation proof needs the surgery and fused-block walks "between
earlier bands" (`alloc_surgery'`, `alloc_fused'`): R1 prints the fix-ups `bc`, `ac`, `ab` in the
reverse of their addresses. The split route (S6 `Resolves.ccz`, S7 `Allocates.ccz`, the bridge
and `resolveLeaf`/`alloc`) is extended alike.

`fuse-toffoli` is proved as well. ppmc's `CCX(a, b, t)` reaches VQEC as
`[Q(Z_t)] Q(X_t) Z_t CCZ(a, b, t) Q(X_t) [Q(Z_t)]`, a bracket absent when a neighbouring gate
absorbed it; the fused leaf `VLeaf.toffoli` means those items (`toffGItems`). Its layout is the
program `toffV`: a negative quarter on `Z_t` for each absent bracket (on the consumed `Q(X_t)`'s
port and records, R1's `negative_quarter`) and the teleported `CCZ` with the factor `X_t`
(R1's `lower_ccz ~toffoli`). `Lays.toffoli` takes a derivation of `toffV`, and afterwards the
pattern's records are barriers and its ports masks, as a guard's body. The proof has three parts.
The teleported `CCZ` with an `X` factor is the `Z` case conjugated by `H` on the target wire
(`CczKind`, `view_tele_kW`), so `Lays.ccz` and `simK_ccz` accept a third factor `Z` or `X`. The
algebra (`ToffoliAlgebra`): every operator is `A` on the target where both controls read `-1`
and `B` elsewhere (`mix2`), so `Q(X_t) Z_t CCZ Q(X_t) = i · Q(Z_t)⁻¹ CCX Q(Z_t)⁻¹` is two
`2 × 2` identities (`quarter_ccz`). The source (`ToffoliSource`, `ToffoliSound`): the pattern and
the program run to explicit branch lists; reset on the pattern's ports, each pattern branch is
`(1/16)^(present brackets)` times the program branch it is paired with (`resets_compare`,
`toff_ops`), and the
parts of every program branch sum to one (`toff_fibre`), so the program's simulation is the
pattern's (`simR_transfer`, `simK_toffoli`). The split route resolves `toffV` inside
`Resolves.toffoli`, and `derive` and `resolve` lay out `toffV` by folding the leaf rules
(`deriveLeaves`, `resolveLeaves`).

Two choices differ from R1 at edges ppmc does not produce. The pattern's records must be pairwise
separated (`sdistinctAll`), as for `fuse-ccz`; a trailing bracket that breaks that is left to the
rest of the spine. The OCaml chain decides separation as `pdistinct` does, on polynomials with
opaque monus atoms (`Lower_fuse.separated_p`), so `42·(j-1) + 1` and `42·(j-1)` are apart. R1 lowers a trailing negative quarter together with the rest of the spine, so a
fusion that starts at that quarter and reaches into the rest (a `CZ` with the target) is R1's
alone; the chain lays the quarter out inside the fused leaf. With `--opt fuse-toffoli` the OCaml
chain agrees with R1 on all 160 programs of the four corpora. The Lean harness (`eval/EvalFuseSplitToffoli_*`)
validates all thirteen fused example outputs (the nine programs and the four libraries, Shor
included) under `derive` and under the split.

**`fuse-toffoli` with `dead-port-read` (fixed 2026-09-30).** The `X` measurement of a negative
quarter's port is a port measured once in its trip, so R1 and the OCaml chain read it out
destructively under `dead-port-read`. The Lean readout pass never saw it, because the quarter
exists only inside the fused leaf. So the layout expected a `measure` there, and the chain's
output with every pass on failed to validate for the seven example sources with Toffolis
(`Cuccaro`, `Gidney`, `ModMult`, both `MeasAdder` and both `Shor`). Now:
- `Lays.toffoli` and `Resolves.toffoli` take the kinds read out (`rd`) and lay out
  `Readout.toffVR rd …`, the readout pass on `toffV`'s leaves (`readoutLeaves`).
- `derive` and the split (`layUnit`) pass the protocol's `π.eligible.readout`; without
  `dead-port-read` that is `toffV` unchanged.
- `vevalBodyL_toffVR` (the pass is exact), `toffVR_written`, `toffVR_pmasks` (a readout writes the
  measurement's record and masks only a port of the pattern) and `leavesOK_toffVR` carry
  `simK_toffoli`, `allocSim_toff` and the split route over. Standard axioms only.

The production harness `eval/EvalProdAll_*` checks the chain's output for all 43 example sources
with every chain pass on. It validates 43 of 43 under `derive` and under the split. The Cuccaro
subsets (`eval/EvalCuSubsets2`, each fusion with `dead-port-read`) validate 6 of 6, and the
fused Toffoli outputs (`eval/EvalFuseToffoli`) 13 of 13.
