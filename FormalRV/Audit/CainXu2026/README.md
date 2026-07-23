# Audit · cain-xu-2026 — RSA-2048 on a lifted-product qLDPC stack (arXiv:2603.28627)

**Headline claim:** RSA-2048 in ~10,000 physical qubits, in ~1 week (with parallelisation).

Per-paper audit folder, uniform structure (Hardware · SystemZones · L1_Algorithm · L2_Arithmetic ·
L3_PPM · L4_Code · Verifier · Codegen), all in ONE flat namespace `FormalRV.Audit.CainXu2026`.
This folder follows the framework **rigorously** — semantic correctness first, resource next —
and the [`Verifier.lean`](Verifier.lean) gate runs `#verify_clean` on every theorem marked ✅, so a
`sorry`/native axiom would **fail the build**. Nothing here is "a counted number claimed as a proof":
the ➗ rows are explicitly arithmetic-only, and the open problems are named under GAP.

## Settings a reader should check match the paper
- LP memory `lp_20^{3,7} = [[4350,1224,20]]` (k DERIVED from the parity matrices), bb18 `[[248,10,18]]`
- per-Toffoli τ_s: adder 25, ctl-adder 15, lookup 71; operation-zone ancilla `N_𝒜 = 894`; factory ≈ 2565
- hardware: physical error 1e-3, cycle 1 µs (neutral-atom baseline)

## Per-layer ledger  (✅ verify-clean semantic · ➗ arithmetic-only `decide`/`native_decide` · ⬜ GAP)

| Layer | File | Status |
|---|---|---|
| Hardware | [`Hardware.lean`](Hardware.lean) | recorded (1e-3, 1 µs) |
| System zones | [`SystemZones.lean`](SystemZones.lean) | ✅ SysLayer invariants and parametric schedule facts; no exact paper circuit/compiler linkage |
| L1 algorithm | [`L1_Algorithm.lean`](L1_Algorithm.lean) | ✅ shared N-parametric success bound `≥ κ/(log₂N)⁴` |
| L2 arithmetic | [`L2_Arithmetic.lean`](L2_Arithmetic.lean) · [`L2_ArithmeticFaithful.lean`](L2_ArithmeticFaithful.lean) | ✅ E3/E4 exact identities; ✅ FAITHFUL E3 (adder n) / E4 (ctrl 2n) / E9 (lookup 2^q−1, now bundling ancilla-restoration) on value-correct MEASURED gadgets (now IN the build + verify-clean gate) |
| **End-to-end QPE surrogate** | [`EndToEndQPE.lean`](EndToEndQPE.lean) | ✅ vanilla-QPE reversible-family success plus measured-`EGate` surrogate counts, connected semantically but not the same circuit; neither paper-selected circuit is reconstructed |
| **Resource check** | [`ResourceCheck.lean`](ResourceCheck.lean) | ✅ verified-count checks of the paper's equations: adder = q_A and ctrl-adder = 2·q_A MATCH; unary lookup 2^q_a OVERCOUNTS by exactly 1 (merged-AND root); the STATED RSA ≈50/50 lookup/adder split is **SUPPORTED** by the COMPLETE eight-row Gidney schedule (`cainxu_50_50_supported_by_full_schedule`, rides `Gidney2025.ToffoliReproduction`, startup-aware) in three forms: per-prime NORMALIZED (\|P\| divided out, loop1 +1 dropped) addition 13138 vs lookup 13140 = 50.0038%, **and** the full schedule 50.0043% at BOTH the symbolic \|P\|=20806 and the ACTUAL generated \|P\|=21640 — so 13138/13140 is the normalized figure, not the exact full-\|P\| percentage. With the (repository floor-sqrt PROXY) phaseup leg included, lookup/addition/phaseup are ≈49.68/49.67/0.65% of the three-leg total. The `~65/35` figure is a LOCAL single-window surrogate artifact (a lone plain add, or a lone two-full-lookup `mulNWindow`), **NOT** the paper's schedule and **NOT** a refutation — Gidney uncomputes lookups by measurement (main.tex:1305), so the schedule charges one lookup per read-site. NOTE: this is a paper-cost audit, NOT an executable-circuit weld — the semantic/resource capstone still uses the `mulNWindow` surrogate |
| L3 PPM | [`L3_PPM.lean`](L3_PPM.lean) | ✅ stabilizer preservation for supplied PPM lists restricted by `halpha` or `hlog`; these lists are not compiler outputs |
| **PPM per-iterate surrogate** | [`PPMEndToEnd.lean`](PPMEndToEnd.lean) | ✅ `cainxu_modexp_ppm_realized` compiles one vanilla modular multiply through `compileArithmeticGateToMagicPPM`, under `teleportCCXRel`/`TFactoryContract`; it is not the paper's four-PPM subcircuit protocol or full QPE |
| L4 code | [`L4_Code.lean`](L4_Code.lean) | ✅ structurally-verified LP-code surgery gadget; ➗ k=10/1224 DERIVED from matrices (`native_decide`) |
| Verifier | [`Verifier.lean`](Verifier.lean) | ✅ gates separate supplied-list preservation, schedule inequalities, surrogate capstones, and resource arithmetic; no exact paper-circuit resource bound |
| Codegen | [`Codegen.lean`](Codegen.lean) | emits framework exemplars through general emitters; it does not emit an exact paper-selected circuit |

## Our approach
Semantic core: supplied logical-Z PPM lists satisfying `halpha`/`hlog` preserve stabilizers of the
small BB-code model by induction; a surgery gadget implements a logical measurement.  No theorem
links those lists to `compileArithmeticGateToMagicPPM`, so the separately recorded billion-PPM/time
literal is not a proved resource upper bound for the verified QPE surrogate or the paper circuit.

## GAP we determined / STILL UNSOLVED
- the current vanilla-QPE/windowed-mod-N objects are surrogates, not the Gidney-2025 serial CFS
  residue circuit or the Gidney-2019 coset/runway time-efficient basis selected by the paper;
- no semantic equivalence connects the repository PPM compiler output to the `halpha`/`hlog` lists
  used by the LP-code preservation theorems, nor to Cain–Xu's four-PPM subcircuit protocol;
- the ~4,961-qubit gap = **factory-sharing / multi-block packing** (claimed, NOT constructed);
- the ~1000× time gap = the **parallelisation trick** (only the naive sequential schedule is proven);
- the LP **distance d** is an input (not derived from the lifted-product formula);
- the full RSA-scale GB/LP **parity matrices** are externally sourced; k at 1620/4350 columns uses the
  homological formula (out of brute-rank reach);
- **magic-state distillation** correctness/yield is assumed (supply ≥ demand is checked, distillation isn't);
- the **decoder algorithm** is unspecified (only its reaction-time budget is checked).
