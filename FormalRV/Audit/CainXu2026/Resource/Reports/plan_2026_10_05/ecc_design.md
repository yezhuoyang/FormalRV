# Item 3b: ECC-256 (title point) design

## 0. Verdict

**An audited ECC `.prog` faithful to Babbush 2026 cannot be written. The circuit is withheld on purpose.**

- arXiv:2603.28846 (Babbush, Zalcman, Gidney, Broughton, Khattar, Neven, Bergamaschi, Drake, Boneh, "Securing
  Elliptic Curve Cryptocurrencies against Quantum Vulnerabilities") was fetched from arxiv.org abs and html on
  2026-10-05. It is not in `Library/`.
- The paper releases no circuit. It gives a zero-knowledge proof (SP1 zkVM, Rust checker and proof on Zenodo,
  ref [24]) that the authors "possess a classical reversible circuit of a specified size which on most inputs
  correctly computes point addition on the elliptic curve secp256k1", tested on "nine thousand random inputs".
- The paper says the proof leaks only two facts: (i) a classical reversible circuit is used for point addition,
  and (ii) windowed arithmetic is used. I found no statement that the circuit will be released.
- Public numbers: at most 1,200 logical qubits and 9.0e7 Toffolis, or at most 1,450 logical qubits and 7.0e7
  Toffolis. These already sit in `FormalRV/Framework/PaperClaims.lean:462-468`.

AGENTS.md says missing implementations must stay explicit, and that we must not substitute a different code or a
guessed full program. So **no `FormalRV/Audit/Babbush2026/*.prog` will be created.**

- The repo has no ECC arithmetic at all: no point addition, no modular inversion, no elliptic-curve program
  (grep over `FormalRV/` and `compiler/`).
- `FormalRV/Audit/Babbush2026` holds only READMEs and `PreviousOverview.md`.

## 1. What Cain–Xu's ECC number actually rests on (main.tex:733-747)

Cain–Xu do not compile the Babbush circuit either. They take its Toffoli count (9.0e7) and assume a Toffoli mix
from five *older* compilations (Proos 2003, Roetteler 2017, Häner 2020, Litinski 2023, Gouzien 2023):

- 40 % are 256-bit adders at 25 τ_s per Toffoli;
- 50 % are 256-bit controlled adders at 15 τ_s per Toffoli;
- 10 % are lookups with q_a = 16 and q_w = 256:
  - space-efficient: 15·q_w/(k_p−3) ≈ 549 τ_s per Toffoli;
  - balanced: 5·q_w/(k_p−2q_a) = 11 τ_s per Toffoli.

| Architecture | τ_Toff | Time at 13.33 cycles per τ_s, 1 ms cycle | At τ_s = 12 (bb18, d ≤ 18) | At τ_s = 15 (simulated) |
|---|---|---|---|---|
| space-efficient, lp20 + bb18 | 72.4 τ_s | 1,005 d (ECC(1)), 781 d (ECC(2)) | 904 d | 1,131 d |
| balanced, lp20 + lp(3,5) | 18.6 τ_s | 258 d (ECC(1)) | 233 d | 291 d |

These come from `ecc_calc.py` / `ecc_calc.out` in this folder.

- On the space-efficient machine each 2^16-address lookup is repeated ceil(256/7) = 37 times. That gives 4.6 CCZ
  states per counted Toffoli.
- The paper is internally inconsistent: l.697 uses k_p−1, while l.691 and l.699 use k_p−3.

**The only compilable content behind the title point is therefore the three components the paper itself
names.** These are the Gidney-2018 measurement-uncompute adder, its controlled variant, and the Babbush-2018 unary
lookup, at the paper's sizes, run on the paper's small machines. The mix and the 9.0e7 count stay as named paper
inputs.

## 2. Plan

### T0: record the gap (0.5–1 d, no compile, lane: this audit lane / orchestrator)

1. `Library/2603.28846/`: put the arXiv e-print here, plus the Zenodo Rust checker if the owner allows the
   download. The Rust checker is the only formal statement of what the secret circuit does. Also add
   `1709.06648` (Gidney, halving addition) and `1805.03662` (Babbush 2018, unary iteration), which T1 needs.
2. `FormalRV/Audit/Babbush2026/Semantic/README.md` and `Resource/README.md`:
   - status "source circuit withheld (ZK proof); no program stage is possible; 0/1 by construction";
   - quote the leaked facts, and the secp256k1 / "most inputs" scope.
3. CainXu gap report §9 and §10.11: add four paper-side findings.
   - **(a) Unconstructable title point.** The ECC title point rests on a circuit that nobody outside the
     authors can construct.
   - **(b) Assumed Toffoli mix.** The τ_Toff mix is assumed from five other circuits, not from Babbush 2026.
     Babbush discloses only "windowed arithmetic". This is already in `critic_notes.md:128` and is now confirmed
     from the source.
   - **(c) Curve mismatch.**
     - The ZK statement is for secp256k1 (a = 0). Cain–Xu's abstract says P-256 (a = −3).
     - The transfer of the cost between the two curves is an unstated assumption.
   - **(d) Correct only "on most inputs".** The circuit is checked to be correct only "on most inputs" (9,000
     samples). That bounds the failure fraction statistically, not absolutely.
     - The Shor success bound must charge it as a named hypothesis.
     - Neither paper does so.
4. Lean (optional, owner decision): a named hypothesis `Babbush2026.zk_point_add` holding these three things:
   - the stated counts;
   - point addition on secp256k1;
   - a failure fraction ε_in, kept symbolic.

   It sits beside `PaperClaims.babbush_*`, the same pattern as Gidney Assumption 2. There is no language change,
   and nothing existing breaks.

### T1: compile the paper's own ECC derivation as components (5–8 d after 3a lands)

**Sources.** Use the paper's own components, not an ECC program. Put them in `FormalRV/Examples/SmallMachineArith/`
as stage folders. They are not under a paper name, because a component result is not a full-paper result
(AGENTS.md).

- **`addN`**
  - reuses `FormalRV/Examples/MeasAdder/MeasAdder.prog` `gidneyAddMeasured(n, ·)`, which has a spec and Lean
    proofs in that folder;
  - is instantiated at n = 256: 768 qubits, 256 Toffolis, 256 measurements.
- **`ctrlAddN`**
  - is a NEW gadget `gidneyCtrlAddMeasured`, following the controlled adder of Gidney 2018 (1709.06648) exactly;
  - the paper says it costs "an additional q_A Toffolis and q_A mid-circuit measurements on the upwards pass";
  - no quantum-quantum controlled Gidney adder exists in the repo today: grep finds only `ctrlAddConst`,
    `cAddModN` and `ccCtrlModAddConst`;
  - needs its own spec and a Lean proof from callee specs.
- **`lookupN`**
  - reuses `FormalRV/Examples/Lookup/Lookup.prog` `unaryQROMCoh(d, W, ...)`: 2^d−1 Toffolis, 2^d−1
    measurements, verified;
  - is instantiated at d = 16, W = 256.
- **Word chunking (main.tex:686-699).** On a small processor the paper splits the word into ceil(q_w/c) chunks,
  repeating the address Toffolis for each chunk. This *adds* work, so it is a program change that must be proved
  equivalent. Do it as an authored wrapper `lookupChunked` in the component source:
  - **Wrapper.** It loops over j and calls `unaryQROMCoh` on the disjoint word slice
    `posBase + c·j·posStride`.
  - **Tables.** It reads a pre-sliced classical table
    `Tc[j·2^d + k] = (T[k] >> (c·j)) % 2^c`. That relation is stated in `requires`, as
    `∀ k < 2^d . T[k] < 2^W` is today.
  - **Proof.** The wrapper's spec is proved from the callee spec only (encapsulation), using
    `xorLow` over disjoint chunks: XORs on disjoint word positions commute, and each call restores the address
    and ancilla registers.
  - **Language risk.**
    - Check that a second input array plus a `requires` relation between the two arrays parses in `.prog`.
      If it does not, that is a language change and needs the owner's approval.
    - Fallback: declare the chunk tables as separate input arrays with the same relation.
- **Size of the chunk.** c is the word-chunk width, set per machine:
  - 7 for bb18 (k_p − 3);
  - 116 for lpproc (k_p − 2q_a).

  The value is a source parameter, the paper's own choice.

**Machines.** Both come from item 3a.

- space-efficient: lp20 memory + bb18 processor + bb18 factory;
- balanced: lp20 memory + lpproc processor + bb18 factory.

ECC-specific needs beyond 3a:

- **LP20 extraction component.** `FormalRV/Audit/Resource/PaperInputs/components/CainXu2026Codes/` has `LP24/`
  and `BB18/` only. Add `LP20/{extraction.qec, AUDIT.json, input.machine}` in the same way (0.5 d).
  - `compiler/lib/inputs/code.ml:663` already registers `lp20` [[4350,1224,≤20]] and `lpproc`.
  - `code_lp.ml:36` says bb18 is not in the OCaml registry, but `FormalRV/QEC/Codes/BB18.qec` exists and the
    BB18 component compiles from it. 3a must settle which source is canonical.
- **Working set below 2q_a.** On the space-efficient machine the working set (3 address qubits + 7 word qubits)
  is smaller than 2q_a = 32. 3a's transfer-insertion pass must therefore work at the granularity of single
  Toffolis and CNOTs, holding at most k_p qubits. Computation units of whole gadgets are too coarse. This is the
  general "residency" form of 3a's pass, not an ECC-specific pass.

**Compile and measure.** Run R0 → R1 → R2 on whole `.qppm` files, with no pruning.

- There are 3 components × 2 machines = 6 compiles.
- The 2^16 trips stay symbolic, using declared loop clocks (no unrolling).
- For each compile, read three numbers off the listing:
  - the declared span;
  - the CCZ count;
  - surgery rounds divided by Toffolis = τ per Toffoli in τ_s.
- The listings are small, so a VM replay is affordable, unlike the 362.7 MB CainXu listing.

**Combine as MODEL.** Compute τ_Toff(ECC) = 0.4·τ_add + 0.5·τ_cadd + 0.1·τ_lookup. Report it with three
explicit labels:

- the mix is a PAPER ASSUMPTION;
- 9.0e7 is a PAPER INPUT (ZK-certified only);
- the components are COMPILED.

Write the report to `FormalRV/Audit/CainXu2026/Resource/Reports/CAINXU_ECC_COMPONENTS_<date>.md`. It checks the
paper's own 72 / 19 τ_s and 25 / 15 / 549 / 11 figures, not the Babbush circuit.

### Optional T2 options for the owner, not recommended without a decision

- **(a) Wait for a circuit release.** If the circuit is released, audit it under `Audit/Babbush2026` as its own
  program.
- **(b) Audit a published ECC circuit as its own paper.** Candidates: Roetteler 2017, Häner 2020, Litinski 2023.
  - It goes under its own name, never "Babbush2026", and it is not the title point.
  - Its logical-qubit counts may exceed lp20's 1,224.
- **(c) Run the SP1 verifier.** This means running the verifier on the Zenodo proof as external evidence for the
  counts. It does not feed the compile chain.

## 3. Soundness

- **T0** changes no code.
- **T1 removes or changes no work.**
  - The only program change is the lookup chunking.
  - It is an authored composition whose spec is proved in Lean from the callee spec (`unaryQROMCoh`'s existing
    spec). That is the "Lean lemma" form of verification.
- **The new controlled adder** gets a Lean spec proof in the same style as `MeasAdder/Proof.lean`.
- **Listings** are guarded by the existing staged checkers:
  - L1–L3, K and C in `sysc_listing.ml` and `sysc_keep.ml`;
  - native resource admission;
  - ftq_vm replay;
  - for the memory–processor transfers, the multicode encoded-channel statevector oracle
    (`compiler/examples/multicode`, 9 checks + 4 mutants), which 3a extends.

## 4. Effect

**On CainXu's 6.41e7-day RSA figure: none.** This item does not touch the RSA program.

**What it delivers:**

- the first compiled evidence on the title-point machines, for the paper's ECC derivation:
  - targets 72.4 τ_s / 1,005 d (space-efficient);
  - targets 18.6 τ_s / 258 d (balanced);
- a recorded, explicit gap for the circuit itself.

The section 9 line "Small-machine or ECC benchmarks: 0 of 2 started" becomes: "ECC: circuit unavailable
(explicit); paper's component derivation compiled".

## 5. Effort

| Step | Days |
|---|---|
| T0 | 0.5–1 |
| T1 controlled adder gadget, spec and Lean proof | 2–3 |
| Lookup wrapper and Lean proof | 1 |
| LP20 component | 0.5 |
| 6 compiles and replays (~1 h each, serial) | 1 |
| Report | 0.5 |
| **Total T1** | **5–6** |

T1 also waits on 3a's transfer-insertion pass. Total: 5.5–8 d.

## 6. Owners

- Audit docs, Library, Babbush2026 READMEs, CainXu report: the orchestrator / audit lane. All commits read
  "John ye"; lanes are by session.
- `FormalRV/Examples/SmallMachineArith` and Lean proofs: a new lane.
- Small-machine lowering, transfer insertion, residency: item 3a's lane.
  - `sysc_*` belongs to formalrv-45.
  - The machine and layout inputs belong to the 3a lane.
- `compiler/lib/inputs/code*.ml` (lp20 / bb18 registry): last touched by 77733f0f (refactor, 2026-10-05). Its
  owner is the 3a lane.

## 7. Risks

- **3a dependency.** The transfer-insertion and residency pass does not exist yet. `MULTICODE_LAYOUT.md`
  says "automatic placement and transfer insertion remain compiler work".
- **Language check.** A second input array related to the first in `requires` must parse. If it does not,
  owner approval is needed.
- **Unknown controlled-adder construction.** The construction is not in `Library/`; T0 must add Gidney 2018
  before T1 starts.
- **Over-reading the result.** The result is a component rate times a paper-assumed mix. It is a MODEL at
  program level and must never be reported as an ECC-256 runtime.
- **Memory near capacity.** ECC(1) fills 1,200 of lp20's 1,224 logical qubits. A real program compile with SSA
  ancilla blocks would likely exceed that. This does not affect the components.

## 8. Smallest test

The paper's own Fig. 7b example: a lookup with q_a = 3 address qubits and q_w = 6 word qubits.

1. Run it through `lookupChunked` with c = 7 on space-efficient (one chunk) and with c = 2 (three chunks).
2. Add `gidneyAddMeasured(4)`.
3. Compile on a small-machine layout (lp20 memory + bb18 processor).
4. Pass L1–L3 / K / C and native admission.
5. Get ftq_vm RESOURCE_VALIDATED.
6. Run the multicode encoded-channel oracle on the transfers.
7. Run one mutant that drops a chunk; it must be refused by the wrapper's Lean spec, or must fail the oracle.
