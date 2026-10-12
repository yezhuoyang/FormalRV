# Yoked cold storage: what the existing languages cannot express, and a general proposal

Status: **approved by the owner 2026-10-02 (P1–P4); implementation staged, see §5.** Proposed
2026-10-01. Until the extension is installed, Gidney2025's cold storage is reported as an explicit gap.

Paper: Gidney 2025, `Library/2505.15917/source/main.tex` l.1135–1220.

## 1. What the paper's QEC layer needs

| Idea | Paper | Expressible today? |
|---|---|---|
| Hot storage and compute: d = 25 surface patches, 1352 qubits each | l.1161–1162 | **Yes.** `prepare_qec --code surface --distance 25` gives `Surface [[625,1,25]]`; the machine charges 2(d+1)² per patch. |
| Magic states: cultivation to 10⁻⁷, then 8T→CCZ, under 10⁻¹² per CCZ, 150 rounds, six factories of 3 × 4 patches | l.1166, 1181–1190 | **Yes, as contracts.** `.machine` `spec factory_ccz` (latency 150 µs, workspace 16,224 qubits, output 3 blocks) and `spec factory` (one cultivation patch, 23 rounds). The `.qec` consumes `magic \|CCZ>` after `fuse-toffoli`. The factory interior is not compiled. That is the agreed system-call model, the same as for GE2021 and CainXu. |
| Cold storage: surface codes yoked by a 2D parity-check code, 430 qubits per logical, for the m = 1280 exponent qubits | l.1135–1149, 1163 | **No.** |
| Streaming: Z-split copies of cold exponent qubits to hot lookup addresses during loop 1, interleaved with yoke checks | l.1176–1180 (left to future work by the paper) | **Logically yes, physically no.** `Ppm_transfer.split_z` and `erase_z_branch` compose it from existing PPM (MULTICODE_LAYOUT.md). The geometric split, the interleaving with yoke checks and its timing cannot be expressed. |

## 2. What was tried with the existing language

1. **One code family (the current artifact).** `Gidney2025.qec` is `Surface [[625,1,25]]` for
   every logical qubit. This is faithful for hot storage and compute. It is not faithful for the
   exponent register: 1280 qubits at 1352 physical each, instead of 430.
2. **`--layout` (fixed multiple code families).** `prepare_qec … --layout` with any mapping is
   refused: `layout: program logical width must equal the fixed mapping's complete wire range`.
   The Gidney program's width is the symbolic parameter `top`, and `--layout` needs a literal
   width. It also refuses shifted call placements, which Gidney2025 uses 14 times. It runs only
   in R1, outside the verified chain (MULTICODE_LAYOUT.md). Even at a literal width (`--specialize`)
   it could only assign an *existing* code family. The registry (surface, steane, lp*, fivequbit)
   has no yoked code. Assigning, say, a smaller-distance surface patch to the exponent register
   would be a flattering substitute, which the audit rules forbid.
3. **Flattening the yoked code into one `CodeBlock`.** A finite concatenated stabilizer code can be
   written as one flat block if its checks and logicals are supplied. But the yoke's point is two
   check sets on the same data, run at different rates: the inner surface checks every round, the
   outer parity checks rarely, with their own decoder context. A flat block extracts all its checks
   every round. That misstates both the qubit count (430 per logical relies on a large group of
   n·m patches sharing workspace) and the maintenance load.
4. **Compiled maintenance gadgets from existing PPM** (QEC_STORAGE_SURGERY_CAPABILITIES.md §4).
   This means inner patches as ordinary blocks, and outer checks as generated multi-patch Pauli
   product measurements in loops. It is expressible, but:
   - the existing `.qec` maintenance is implicit (`--maintenance background`: the VM's service
     charges every live block every round). A block cannot opt out of per-round full-check
     maintenance, so the outer cadence and the lower per-round cost of yoked storage cannot be
     stated;
   - the outer checks' timing would be the PPM's, not the paper's yoke schedule;
   - the 430-qubit footprint comes from smaller inner patches (inner distance below 25) protected by
     the outer code. A block of inner distance < 25 is today simply a weaker block, and the
     resource layer has no way to know an outer code protects it.

**Conclusion.** The existing languages cannot state a code block whose protection comes from two
check sets maintained at different cadences, and the VM cannot charge it. Everything else in the
paper's QEC layer is expressible.

## 3. Proposal (general, not paper-specific)

The extension is general: concatenated and yoked storage appears in other papers as well (block
codes in memory, outer codes over patches).

### P1. `.qec`: check phases on a code declaration

Let a `codes:` entry declare named check sets and a cadence for each:

```text
code YokedSurface2D(d_in, n, m):
  inner  = Surface(d_in) on each of n·m patches        every 1 round
  outer  = ParityCheck2D(n, m) on the patches' logicals every r rounds
```

`r` is a parameter the program states, not a constant of the language. Extraction statements gain
an optional phase selector (`extract B phase=outer …`). With one phase, a declaration means what it
means today. The Lean mirror (`QParamQEC.Syntax`) gets the same field. The verified `.qppm→.qec`
chain is unchanged: a phase is a property of a code, not of a PPM.

### P2. Layout: symbolic family ranges in the verified chain

Let `--layout` take ranges given by expressions over the program's parameters (`[expBase,
expBase+m)`), checked by the existing interval analysis, and admit shifted placements whose range
stays inside one family. This removes the literal-width restriction and the R1-only status. It is a
verified-pass change, so it needs a simulation lemma like the other chain passes.

### P3. Sys layer and VM: per-phase maintenance

`spec maintenance` gains one load per phase: rounds per period, measure qubits, syndrome bits, and
decoder context. A block of a phased code is charged its inner phase every round and its outer
phase every `r` rounds. This is a VM change.

### P4. Streaming as a general pass

A pass that turns "read a cold logical as a control" into `split_z`, the hot use, then
`erase_z_branch`, interleaved with the outer phase's schedule. The logical part already exists
(`Ppm_transfer`). The pass adds only placement and timing.

### Not proposed

- No `cold_storage` statement and no Gidney-specific syntax.
- No fault-tolerance claim for the yoked code. The 430-qubit figure and its 10⁻¹⁵ rate stay the
  paper's fitted numbers (fig. `yoked-costs`). The location-noise bound takes them as stated
  hypotheses with break-even values, never as facts.

## 4. Until the owner decides

- The exponent register is compiled hot. Reports give two figures:
  - the paper board (1,000,000 qubits), where a qubit-capacity refusal is charged to this
    language gap, not to the paper;
  - a hot-equivalent machine for runtime.
- The faithfulness ledger (`FormalRV/Audit/Gidney2025/Resource/Reports/FAITHFULNESS_LEDGER.md`)
  records cold storage as gap **G-cold** (ours: language), and streaming as the paper's own open
  item (l.1176–1180).

## 5. Approved 2026-10-02: the paper's parameters and the staging

### The code the paper uses (no parameter is guessed)

| Item | Value | Source |
|---|---|---|
| Inner code | surface code, d = 11 | Gidney 2025 fig. `yoked-costs` (asset `footprint_cold_yoked_uniform_two_sig_figs.pdf`): the dimension = 2 curve at 10⁻¹⁵ per logical-qubit round is labelled `d=11,m=1,n=256` (≈ 430 qubits per logical) |
| Patches per instance | n = 256, a 16 × 16 array | same label; caption: "the number of used surface code patches per yoked code instance (n)" |
| Instances sharing workspace | m = 1 | same label |
| Outer code | 2D quantum parity-check code [[w², w² − 4w + 2, 4]], w = 16: [[256, 194, 4]] | Gidney et al., *Yoked surface codes*, arXiv 2312.04522, `Library/2312.04522/source/main.tex` l.215–251 and `squareberg-table.tex` |
| Outer checks | X col (w), X row (w), Z bi-col (w), Z bi-row (w) on the patch logicals; Z supports permuted (`e_i ⊗ f_j ↦ e_i ⊗ f_jᵀ`) so they commute with X; two checks redundant | same, l.222–243 |
| Outer cycle | 25·d·w + 4d rounds = 4444 rounds at d = 11, w = 16; outer checks measured sequentially by "an extra row and column of workspace surface code patches" | 2312.04522 l.355–371 (fig. `2d_full_cycle`) |
| Concatenated distance | d_in · d_out = 11 · 4 = 44 | product of distances of a concatenated CSS code |

The 430 qubits per logical is the paper's fitted figure. The audit derives its own footprint from the
declared block (data, inner measure qubits, outer workspace) and the compiled phase helpers. It
compares that footprint with 430 and never takes 430 as an input. The yoked logical error rate of
10⁻¹⁵ stays a hypothesis of the location-noise bound, with a break-even value.

### Staging (from the implementation survey of 2026-10-02)

1. **P1, OCaml:** add `phases` to `Code.block` and `ephase` to extract sites. When neither is used,
   the printed output is unchanged.
2. **P3 for single-code phased programs:**
   - the staged compiler emits `spec maintenance.<phase>`;
   - the VM charges each phase at its period;
   - this lands after the bounded-table trip change (docs/design/VM_BOUNDED_TABLE_TRIPS_PROPOSAL.md), on the same file.
3. **P1, Lean:** `CodeBlock.phases` (default `[]`), the reader and printer, and one `rfl` pin
   (`codeModel` ignores phases). This step needs a full rebuild slot on the shared cache.
4. **P2, OCaml, plus the L4 Lean proof:** symbolic family ranges, family-monomorphic shifted calls,
   and layouts routed through the verified chain.
5. **P2-sys:** multi-code staged compiler and per-code maintenance specs.
6. **P2 L5:** multi-family `Lays`/`Encoding`. This is the long pole. Until it lands, multi-family
   output is "L4-verified, L5 single-code only" and is never called verified end to end.
   **P4:** the `stream-z` QPPM pass and its `stream_sound` proof.

Every step leaves the existing corpus byte-identical (`r1_corpus_oracle --chain --against BASE`,
`check_staged_corpus.py`, VM JSON snapshots), and all fixtures live in `compiler/test` or
`compiler/examples`.

## 6. 2026-10-12: a merge's extraction may select a phase (owner decision)

Until this date a merge's extraction measured every check of every parent block in each of its
rounds, by rule ("a phase belongs to one declared code block, not to a merged one"): every round of
a copy between a yoked block and a hot patch ran the block's outer checks too, which the block's own
declaration schedules once in 4,444 rounds. The paper has the streaming "interleaved with the
required yoke checks" (Gidney 2025 l.1178–1179), and P4 above has a streamed copy run beside the outer
phase's schedule. The owner's decision: take what is consistent with the paper.

- **The rule** (`Code.parent_phase`). `extract MERGE[0][0] phase=NAME rounds=R ...`: a parent whose
  code declares check phases is extracted in the phase NAME, a parent whose code declares none in
  full. A phased code that does not declare NAME is an error, and so is a phase on a merge none of
  whose parents' codes declares phases.
- **The lowering** (`prepare_qec --opt merge-phase`, off unless named). Under a layout, a merge whose
  phased parents agree on their phase of period one (`Code.round_phase`) extracts it; its ancilla and
  syndrome bands count that phase's checks.
- **What runs the other phases.** The maintenance service, at their periods, as for an idle block
  (P3); a merge does not suspend it.
- **Not stated in Lean.** The Lean `.qec` syntax has a code block's phases and no phase selector on
  an extraction.
- **Gidney2025.** The 13 merges with a cold block run 44 rounds of 34,680 inner checks (2,425 ns a
  round) instead of all 34,775 (11,775 ns with `heavy-route`); the VM of record validates the listing
  at 8.19 d against 8.46 d.
