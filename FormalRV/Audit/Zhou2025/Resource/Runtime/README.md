# Zhou2025: layer runtimes as longest paths

Each stage has two written files:

- `<stage>.services`: the layer's assumptions, a tick and the exact duration of every primitive in ns, each with the paper line it comes from (`OURS` when the paper states none). No caps, factories or batches: those are System assumptions.
- `<stage>.runtime`: the stage, its input file, the written bound in ns, and how the stage is planned: its paper, its source program (for the Toffoli census), the timed macros run as one unit (at the prog layer, with the service their Toffolis take). How to set these up for a paper: [docs/design/HIERARCHICAL_RUNTIME.md](../../../../../docs/design/HIERARCHICAL_RUNTIME.md).

The bound means: the longest path of the stage's dependency graph at the input, every primitive priced by the services, is at most the bound (`FormalRV.Resource.Runtime.longestPath`; [Resource/Runtime](../../../../Resource/Runtime/)). At each layer the primitives are assumptions, priced by that layer's services; the layer below implements them, and its row replaces those prices with its own longest path. `HierarchicalRuntime.lean` reads the files and pins the assumptions, the bounds and the table's exact gaps. Whether the complete stage meets its bound is checked by `compiler/analysis/system_sensitivity/hierarchical_runtime` on a certificate of the exact stage; that program coverage is checked by OCaml, not by the Lean kernel. Reports: [`../Reports/HierarchicalRuntime/`](../Reports/HierarchicalRuntime/).

Reproduce from the repository root (OCaml 5.3 on PATH):

```text
dune build --root compiler analysis/system_sensitivity/export_hierarchy.exe
compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --hrs both <this folder>/<stage>.runtime . FormalRV/Audit/Zhou2025/Resource/Reports/HierarchicalRuntime/<stage>.json <certificate>
compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --hrs pin <this folder>/<stage>.runtime . FormalRV/Audit/Zhou2025/Resource/Reports/HierarchicalRuntime/<stage>.json <certificate>
compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --expected-attempts . <out.json> FormalRV/Audit/Zhou2025/Resource/Runtime/Zhou2025
```

`both` plans the stage once, generates the earliest-start certificate, then checks the stored certificate over the same plan with a fresh checker, and writes one report. `pin` writes the checked runtime as the stage's bound and settles the report. **The planner of 17 November 2026.** The three reports were regenerated on 3 December 2026 with `--hrs both` and `--hrs pin` after the planner fix of 17 November 2026 ([docs/design/HIERARCHICAL_RUNTIME.md](../../../../../docs/design/HIERARCHICAL_RUNTIME.md), "Known limits": a cut of the stage into units could drop a dependency), by `export_hierarchy` built from a clean archive of 66e31ef6f: the program row as archived (268 CPU-s), the PPM row with `source_events.ml` of 41e82881b, which keeps a unit's cell needs in a hash set (1,640 CPU-s), and the QEC row with that of 42b7740e8 and `layer_runtime.ml` of fa051afe1, which keeps one memo entry, not two, for a run that moves (3,091 CPU-s, a 5.5 GB footprint; the run before it was stopped at our memory cap); certificates byte-identical across these builds. All three rows are unchanged. Each report records the binary's MD5 and the revision it was run at. The System row is the listing's written deadline `D_sys`, admitted by the VM in `--require-specs` mode ([`Zhou2025.system.json`](../Reports/HierarchicalRuntime/Zhou2025.system.json)).

The stages are the installed ones at Table II's point ([`../Inputs/paper.inputs`](../Inputs/paper.inputs)). Every Toffoli takes one auto-corrected CCZ state, as the paper's MAJ and UMA do (`main.tex:555-559`); none is a seven-T body.

| Stage | Bound (ns) | Days | Gap | Report |
|---|---:|---:|---:|---|
| Paper (1.07·10⁶ × (0.17 + 0.28) s) | 481,500,000,000,000 | 5.573 | | `main.tex:729-731` |
| `.prog` | 470,445,788,000,000 | 5.445 | ×0.977 | `Zhou2025.prog.json` (6,902,206,416 Toffolis) |
| `.qppm` | 580,605,470,433,000,000 | 6,719.97 | ×1,234 | `Zhou2025.qppm.json` (`walk marks`) |
| `.qec` | 35,590,912,855,000,000 | 411.932 | ×0.0613 | `Zhou2025.qec.json` |
| System `D_sys` | 779,219,265,470,382,416 | 9,018.741 | ×21.9 | `Zhou2025.system.json` (VM `0a2ebfcc`, `--require-specs`, the machine of the seven-audit standard) |

Each gap is the ratio to the preceding row.

## Why each row is what it is

- **Paper, 5.57 days.** 1.07·10⁶ lookup-additions, each a 0.17 s lookup and a 0.28 s addition (`main.tex:729-731`). The 0.28 s is one reaction-limited runway piece, 277 Toffolis at 1 ms; the 0.17 s exceeds the lookup's 127 Toffolis by 43 ms that the paper does not derive (finding Z3).
- **Program, 5.445 days, ×0.977.** Every Toffoli takes the 1 ms reaction time and nothing else takes time. The path is 0.4281 s per lookup-addition: the lookup's 127 Toffolis, one runway piece's 278 (the 22 pieces run together) and the phase unlookup's 15, 0.420 s, with 8,916 s of the path outside the lookup-additions' Toffoli chains. Against the paper, the program has 1,098,880 lookup-additions (+2.7%), charges the unlookup's 15 Toffolis the paper omits, and has no 43 ms the paper adds to each lookup. The 6.90·10⁹ Toffolis are 79.9 days of Toffoli time, 14.7 in flight on average (`--hrs busy`: the busiest wire, an address-zone qubit, is busy 1.22 days).
- **PPM, 6,720 days, ×1,234.** Table-controlled writes and fan-outs, free in the program, become joint measurements, and every table bit of a lookup and of the unlookup's phase lookup is written by its own joint measurement on the lookup's control qubit. One wire, that control, is busy 99.3% of the path (`--hrs busy`): about 525,000 measurements of 1 ms per lookup-addition, one after another. GE2021's PPM row is the same mechanism (×3,209 there, with 1,024-entry lookups).
- **QEC, 411.9 days, ×0.061 (×75.7 the program row).** The lowering fuses each table write into one multi-target merge, so the control qubit's chain disappears; in exchange every Toffoli pays for its state and its surgery: in `cuccaroMAJ` the `|AutoCCZ>` production (34 ms) runs beside the two transversal CX and their rounds, then the state's three couplings are 27-round merges, run together, then their decode and the readouts of the state's ports and routing blocks: about 65 ms against the program row's 1 ms. The lookup's table writes are multi-target merges of 27 rounds on the shared control. Per lookup-addition the path is 32.4 s. The row was 388.2 days (30.5 s per lookup-addition) on the stage before, `.qec` md5 `8ab177b8`: the stage re-lowered at `f0391c323` stores the outcome of three reset reads (in `powerProductRelease`, `unaryQROMSegCoh` and `zhRecycled`) as the source records their guards read (#37), so those guards wait for their measurement; the report's binary also moved from `9d5089c0` to `706c3a69d`, and the +6.1% is not split between the two. On the stage before, the 10,342 data blocks were busy 250 at a time on average (`--hrs busy`: 97,032 days of block time), and the busiest only 68 of the 388 days, so most of the path runs through work on no data block: magic-state production, the states' own blocks, merges' ancilla rounds and decodes.
- **System, 9,018.7 days, ×21.9.** On the machine of the seven-audit standard ([Inputs/Standard](../Inputs/Standard/README.md): qubits raised to the program's peak, the listing compiled with `classical-headroom=440000`). On the machine before the standard the listing took 4,359.1 days (×10.6); the standard machine doubles it: each 27-round merge decode waits 19.7 ms for its input (each decoder takes the board's 1 bit/µs; the compiler's streamed decode is off in this recipe), and the check round takes 1.201 ms against the paper's 1 ms (two 100 µs resets on its critical path). The listing of record since 9 November 2026 lowers every merge by seam-strip lattice surgery at full distance; the listing before measured products by ladders and cats and took 4,376.5 days. That listing before is attributed per gadget in [RUNTIME_ATTRIBUTION](../Reports/RUNTIME_ATTRIBUTION.md): a lookup-addition takes 340 s against the 30.5 s of the QEC row on the stage before. It adds what the QEC program does not price: a 500 µs route on the path of every two-block gate (1,287 of the 4,376 days, the fast-route counterfactual), a 34 ms request for each `|Y+>` the readout uses (free at the QEC layer, as at the PPM layer), the unlookup's readout of 2,048 wires scheduled one wire at a time (135.9 s a lookup-addition), and the phase leaves' 729 routes issued one after another (56.6 s). A Toffoli takes 117 ms there, against about 65 ms on the QEC path.

## Success probability, row by row

The shot count is proved at the `.qppm` layer ([StochasticSuccess](../../Semantic/Compilation/StochasticSuccess.lean)):
`E[N] <= 1/(exp(-Λ)·b)`, `Λ` summed over the `.qppm`'s fault locations at the paper's published
rates (`10⁻¹⁵` per block-round at `d = 27`, a logical measurement `d` rounds of it, `1.6·10⁻¹¹` per
CCZ-type or T state). The layers below are assumed to realise these rates; they supply only the time
of an attempt, which fixes the idle locations: every logical block, one location per 1 ms round.
Each row changes one assumption of the row above, so each gap names its cause; a gap is to the row
above it that is established. The table is `export_hierarchy.exe --expected-attempts`; the paper's
own model is [`Zhou2025.success`](Zhou2025.success).

| Row | Λ | Success | Expected attempts | Gap | Expected time |
|---|---:|---:|---:|---:|---:|
| Paper's estimate | | | | | not stated by the paper |
| Paper's formula, recomputed from its inputs | | | | | not stated by the paper |
| Paper's inputs as a stochastic-fault bound | 0.048 | 0.9531 | 1.05 |  | 5.8 d |
| + proved source success | 0.048 | 0.9417 | 1.06 | ×1.01 | 5.9 d |
| + synthesis (approximation) error | 0.048 | 0.9416 | 1.06 | ×1 | 5.9 d |
| + the `.qppm`'s logical measurements and states | 0.1875 | 0.819 | 1.22 | ×1.15 | 6.8 d |
| + idle over the full program's longest path | 0.1924 | 0.815 | 1.23 | ×1 | 6.7 d |
| + idle over the PPM program's longest path | 693 | 1.08·10^-301 | 9.27·10^300 | ×10^301 | 1.71·10^302 yr |
| + idle over the QEC program's longest path | 0.5557 | 0.5667 | 1.76 | ×10^-301 | 726.8 d |
| + idle over the System deadline (VM) | 8.248 | 2.59·10^-4 | 3,866 | ×2,191 | 95,457 yr |

- **The paper states no success probability.** Zhou et al. choose the per-CCZ error 1.6·10⁻¹¹ so
  that 3·10⁹ CCZ gates stay within a 5% budget (`main.tex:531`), and target about 10⁻¹² per logical
  CNOT (`main.tex:428`) without a count of CNOTs. That budget is the first row: 3·10⁹ × 1.6·10⁻¹¹ =
  0.048, success 0.953 per attempt of the paper's 5.57 days.
- **Proved source success, ×1.01.** `1 − ehTail − 2^−7 ≥ 0.988` at Table II (`ehB = 7`, the largest
  the coset-index floor admits). **Synthesis error, ×1.00:** `E ≤ 10⁻⁴` over the readout's 3,029
  rotations.
- **The `.qppm`'s logical errors, ×1.15.** 6.90·10⁹ CCZ-type states, the source's Toffoli count,
  2.3 times the paper's 3·10⁹ (finding Z1): Λ 0.110 where the paper budgets 0.048. And 2.85·10¹²
  logical measurements and `|Y+>` preparations (the table writes and fan-outs are joint
  measurements, 413 per Toffoli), each 27 rounds at 10⁻¹⁵: Λ 0.077.
- **Idle, layer by layer.** Every row charges the program's 10,344 blocks for that row's runtime, one
  location per 1 ms round. The program's 5.445 days add 0.005, and the expected time is 6.7 days. The
  PPM program's 6,720 days give 693, almost all of it the fresh PPM qubits' lifetimes (6.9·10²³
  qubit-ns, the qubits waiting on the control's serial chain): 9.3·10³⁰⁰ attempts. The QEC lowering
  fuses those writes; the QEC program's 412 days add 0.368: 0.567, 1.76 attempts, 727 days. The System deadline, 9,019 days,
  adds 8.06: success 2.6·10⁻⁴, 3,866 attempts, 95,457 years. The success probability falls with the length
  of the schedule, and the System row's 3,866 attempts follow from the compiled listing's length on this
  machine, not from a choice in the paper's design. The Lean bound for the listing of record, `StochasticSuccess.success_at_point`
  (≥ 0.0010), uses the VM's own location counts (its 1,201,000 ns rounds and the allocated qubit-time)
  in place of every block for every 1 ms round of the deadline; both rest on the paper's rates.
- **What the rows do not charge.** Rounds that carry a transversal gate are charged at the memory
  rate. At the paper's per-CNOT rate (Eq. (4), 1.73·10⁻¹⁴ at one CNOT per round) every block-round
  of the listing would give Λ ≈ 61 and no useful bound; the paper's rate per transversal gate is the
  input this hierarchy is most sensitive to.

## The PPM walk

Without `walk marks` the PPM stage's walk reuses no unit: the key of a unit holds the register's
Pauli-frame records, and in the runway preparation (`cPrepMasked`, `relocAdder`) every unit writes the
frame of every register wire, so the frame records' marks run ahead of the wires by a distance that
grows each unit (1.13·10⁹ ticks at unit 200, 5.58·10⁹ at unit 1,000; a trace of an instrumented
copy). The first run reused none of 8,832 units and was stopped at a 25 GB heap. The walk option
`marks` (`hierarchical_runtime/longest_path.ml`, on the integration branch) makes a unit's record
marks join its wires as the reference of the lagging-wire rule; the keys then recur (1,127,947 memo
hits, 214 certificates) and the walk takes 3,461 s at 12 GB. Raising a wire only delays, so the row is
a checked upper bound. The ordering it keeps is still stricter than the program needs: Pauli-frame
updates commute, so two updates of one wire's frame need no order between them, only before a read.
