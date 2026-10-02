# Selective measurement and joint surgery: two language additions for every Shor paper

Status 2026-09-28: approved by the owner (§5) and implemented as general compiler passes. There is no new
machine service. The passes are in the main compiler (`compiler/lib`, applied 2026-09-28, uncommitted), all opt-in;
default output is byte-identical to before (`compiler/_scratch/cx_tree/PORTING.md` §7). Lean: one additive
leaf module (§2.6). No existing Lean declaration is changed.

## 0. What is proposed

| # | Addition | Layers touched | New semantics? |
|---|---|---|---|
| A | **Record-selected Pauli factors**: `Z q[e]^m[k]` inside `measure` and `frame` | `.qppm`, `.qec` (one optional field each); R1, R2 | No. It is the ground PPM layer's existing `measureSel` / `measureSel2` / `correct` |
| B | **Joint measurement batch**: `.qec` `mergebatch` with descriptors; several commuting products measured in one set of rounds | `.qec` (revived statement); R1, R2 | No. Each product is an ordinary canonical surgery; R2 lowers the batch constructively, VM-valid today |

Nothing is added to `.prog`. Both additions are consumed by general compiler passes; no pass is specific to a
paper.

**Prior art in this repository.** Both constructs existed before, without descriptors, and are refused today.
- `.qec` `CondMerge` was Litinski's selective destruction: a selector chooses between two targets.
  - A selected factor generalises it: `CondMerge(s, T, E)` with T = E·Q is `E Q^s`.
- `.qec` `MergeBatch` was high-rate surgery. The Lean resource projection still has it, with obligations
  C11/C11′ (support and logical disjointness), C12 (GF(2) rank = t) and `obMergedK`
  (`FormalRV/QParamQEC/File.lean`, `QEC/Semantics/BatchSem.lean`).
- R2 refuses both (`rules2.ml`) because they carry no ancilla, check or outcome descriptor. The additions
  here bring them back with full descriptors.
- `FORMALRV_AUTOCCZ` (`compiler/_scratch/ge_perf_tree2`, owner-approved 2026-09-26; being ported) also removes
  the CCZ fix-ups from the data. It uses an AutoCCZ state (Gidney & Fowler 2019): 9 magic blocks, each fix-up a
  destructive single-block readout in a record-chosen basis. The twist of §2.3 uses 3 blocks and record-selected
  readouts. The two trade factory output against readout surgeries; porting notes in `compiler/_scratch/cx_tree/PORTING.md`.

## 1. Why these two

### 1.1 Outcome-dependent Cliffords are executed as surgeries on data, in every Shor program

Static count of `when` blocks whose body is a |Y+⟩ quarter-rotation Clifford:

| Program | Conditional Clifford blocks | Main kinds |
|---|---|---|
| `CainXu2026.qppm` | 80 | S-type corrections of π/8 injections (Z, ZZ, ZZZ axes); CZ; CX |
| `Gidney2025.qppm` | 35 (+8 guarded calls of diagonal fix-up gadgets) | S corrections; CZ; CX |
| `GE2021.qppm` | 30 | S corrections (Cuccaro MAJ/UMA); CZ |
| `Shor.qppm` | 175 | S corrections; CZ |

In addition, R1's CCZ fusion (`FORMALRV_FUSE_CCZ`) emits every CCZ's three CZ corrections as record-guarded
surgeries on the data (`rules1.ml` `lower_ccz`). That is three extra surgery layers in every lookup node of
every paper.

Every one of these is a Clifford chosen by a measurement outcome. `.qppm` can only express it by executing it:
a conditional |Y+⟩ gadget, which is a surgery on the data, charged unconditionally. The papers' cost models
instead use Litinski's *selective destruction*. The correction is absorbed into the basis of a later
measurement of an ancilla, so the data takes part in one surgery per π/8 rotation or CCZ.

The repository's verified ground PPM language already has this primitive, and our `.qppm` layer lost it:
- `PPMStmt.measureSel` and `measureSel2` (`FormalRV/PPM/Syntax/Program.lean:83-99`, semantics
  `PPM/Semantics/ProgramSemantics.lean:91-125`).
- `TBlock.lean` proves the auto-corrected π/8 block on all four branches.

### 1.2 Parallel PPM layers on multi-logical blocks cannot pass the VM

A qLDPC paper (Cain–Xu 2026: 1,160 parallel Toffolis on LP codes with 1,480 logicals per block; also Xu 2024,
Pinnacle) measures many logical PPMs of one block at once. The paper assumes "high-rate surgery" for this
(`Library/2603.28627/source/main.tex:766`). Our lowering emits one independent surgery per PPM, so parallel
trips touch the same data qubits at the same time, and the VM correctly refuses (`LOOP_BORROW_OVERLAP`).

With LP24's own representatives, a layer of 1,160 logical measurements puts up to 602 checks on one data
qubit. The capability is real, but it is an assumption, and no construction is given for these codes. Under
the owner's ruling (§5) it is not modelled as a machine service. The compile keeps the paper's parallel trips
as written (period 0), which grants the assumption; the VM refuses exactly this, and the ledger reports it as
the author's hidden condition H4 with its sensitivity. Serialising the trips is not a fair alternative:
LP24 trips address blocks through `/1480`, so full serialisation would charge far more than the per-qubit
load does. The opt-in R2 pass `FORMALRV_PAR_SERIAL_SHARED` runs trips that may share a block in sequence. On the
CainXu kernel this gives the no-high-rate-surgery upper bound: 6,792 s per lookup-addition against 462.3 s
with the assumption granted (ledger §5).

## 2. Addition A: record-selected Pauli factors

### 2.1 Syntax (`.qppm`)

```
factor  ::= letter reg '[' expr ']' [ '^' record ]      letter ::= X | Y | Z     reg ::= q | anc
record  ::= m '[' expr ']' | c '[' expr ']'
measure factor+ -> record
frame   factor+
```

- The exponent is one record bit.
- An XOR of several records is first written to a slot with the existing `parity` step.
- AND monomials are nested `when` blocks.
- Exponents are allowed in `measure` and `frame` only. In a `ppmrot` axis they are refused, because a
  record-selected rotation axis is a different object. In `prepare` they are refused.

Examples:
```
measure X anc[2] Z anc[2]^m[4] -> m[5]                 # read the magic qubit in X, or in Y when m[4] = 1
measure X anc[0] Z anc[1]^m[2] Z anc[2]^m[1] -> m[3]   # an X readout twisted by two CZ corrections
```

### 2.2 Semantics

Fix a record valuation ρ. A factor is **present** if it has no exponent, or if ρ(record) = 1.

On each qubit u, the present factors combine by XOR of their symplectic bits, with X = (1,0), Z = (0,1) and
Y = (1,1). The result (x_u, z_u) names a letter: I, X, Z or Y. The selected observable is

  σ(ρ) = ⊗_u letter(x_u, z_u), with sign +1.

- `measure Π -> r` measures σ(ρ) and writes its outcome bit to r. If σ(ρ) = I, it writes 0 and leaves the
  state unchanged.
- `frame Π` applies σ(ρ).

Well-formedness:
- every exponent record is written earlier in program order, and is not the destination;
- in `.qec`/`.sysprog`, an exponent record must be decoded before the operation starts (§2.5).

Relation to the ground layer. With selector records r₁ … r_k:
- k = 1: `measure Π -> d` is `measureSel [r₁] d σ(r₁=1) σ(r₁=0)`;
- k = 2: it is `measureSel2 [r₁] [r₂] d σ₀₀ σ₀₁ σ₁₀ σ₁₁`;
- a selected `frame` is `correct [r] σ(1) σ(0)`.

k > 2 needs the obvious n-way generalisation of `measureSel2`; it does not occur in the rules below.

**Counts.** It counts as one measurement (or one frame), exactly as its unconditional form does. Its resource
footprint is the union of all its factors.

### 2.3 The two identities that use it

**(T) Auto-corrected π/8 injection.** Proved in `FormalRV/PauliRotation/Compiler/ToPPM/TBlock.lean` and
re-checked here by translation validation:
```
prepare |T> -> anc[a]
measure P Z anc[a] -> m[r0]
measure X anc[a] Z anc[a]^m[r0] -> m[r1]
when m[r1]: frame P
```
This is exp(−iπ/8·P) on every branch. It replaces ppmc's form, `when m[r0]: <|Y+> quarter on P>`, which is a
second surgery on the data.

**(CCZ) CCZ-state teleportation with twisted readouts.** This is the CZ-conjugated basis of `measureSel2`.
It is verified here on all 64 branches: `scratchpad/ccztwist.py`, reproduced in
`compiler/_scratch/qopt/tests`.
```
M(Z_a Z_x) -> ma;  M(Z_b Z_y) -> mb;  M(Z_c Z_z) -> mc
measure X x Z y^mc Z z^mb -> sx
measure X y Z x^mc Z z^ma -> sy
measure X z Z x^mb Z y^ma -> sz
frames:  Z_a^(sx ⊕ mb·mc)  Z_b^(sy ⊕ ma·mc)  Z_c^(sz ⊕ ma·mb)
```
This is CCZ(a,b,c) on every branch. The three corrections CZ_bc^ma, CZ_ac^mb and CZ_ab^mc no longer touch the
data. The three twisted readouts commute, act on the magic block only, and run off the data's critical path.
The same bases serve the Toffoli fusion, whose corrections are CX_bt^ma and CX_at^mb.

### 2.4 General passes that emit it

| Pass | Where | Rule | Check |
|---|---|---|---|
| `autocorrect` | `.qppm → .qppm` (`qopt`, rule `autocorrect`) | Every π/8 injection whose correction is the conditional quarter on the same axis becomes (T). Injections in a seven-member CCZ phase polynomial are left for R1's fusion. | Every site is translation-validated; mutants are caught |
| `ccz_twist` | R1 (`rules1.ml` `lower_ccz`, flag `FORMALRV_CCZ_TWIST`) | The fused CCZ/Toffoli emits (CCZ) instead of three guarded fix-up surgeries. | 64-branch identity; compiled output simulated |
| deferral, level 1 | `.qppm → .qppm` (later) | A record-conditioned *diagonal* Clifford is carried forward. It is absorbed into a later non-commuting measurement as selected factors, or into a Z-measurement of its support as a Pauli frame. It passes Z-type operations and calls that commute on its support, and is applied (flushed) anywhere else. | translation validation |

Level 2 (a pending Clifford crossing a call as an explicit call-site argument, e.g. a Z-observable parameter)
is a separate proposal, not part of this one. Under the owner's rule that a callee never reads caller state
implicitly, it needs its own syntax and approval.

### 2.5 Lowering

**R1 (`.qppm → .qec`).** A logical factor gets an optional selector: `lsel : csel option`, printed
`Z[F[b][l]]^c[lo,hi)`. The selector is the parity of the band, the same `csel` that `.qec` guards use.

```
Σ ⊢ measP Π → r  ⇒  Measure ⟦Π⟧_Σ → r,     ⟦L q[e]^s⟧_Σ = ⟦L q[e]⟧_Σ ^ ⟦s⟧_Σ          [S-MeasSel]
Σ ⊢ frame Π      ⇒  Frame ⟦Π⟧_Σ                                                       [S-FrameSel]
```

The canonical-product merge takes selected factors. Its parents are the union of every factor's block.

**R2 (`.qec → .sysprog`).** A selected factor's controlled-Pauli CNOTs, in the plain ladder or in its cat
helpers, are emitted inside `when <band>:`, the existing `.sysprog` `Guard` with its selector service. Routes
cover the union. The surgery's rounds are unchanged. As for every guard, time and space are charged
all-taken.

A readout whose selected factors all lie on one logical of one block (the X/Y choice of (T)) is lowered as a
single-block merge. It cannot be a transversal readout, because Y is not transversal on a CSS block. The
selector's decode precedes the merge, through the existing `require_addressed_decoded` and the guard selector.

**VM.** No change: guards, selector services and record readiness are already checked.

### 2.6 Lean: an additive leaf module

`FormalRV/PPM/Semantics/SelectedMeasurement.lean` (namespace `FormalRV.PPM.Prog`) is not imported by the
aggregator, so no existing module rebuilds. `lake build FormalRV.PPM.Semantics.SelectedMeasurement` succeeds
(8 jobs, no warnings), and its theorems use only `propext` and `Quot.sound`:
- `SelFactor`, `selectedProduct` and `stepSelected`: a selected measurement is the ground executor's own
  `measure` of the product selected by the outcomes recorded so far (§2.2).
- `stepSelected_eq_measureSel`: with one selector group it steps exactly as `measureSel` (the X/Y readout of
  (T)).
- `stepSelected_eq_measureSel2`: with two distinct selector groups it steps exactly as `measureSel2` (the
  twisted readouts of (CCZ)).
- `batchSlice_disjoint`, `batchSlice_within`: a `mergebatch`'s per-product helper, check and outcome slices
  are disjoint and lie inside the declared bands.
- `batchLadders_ordered`: under R2's offsets (§3.4) each product's data ladder starts no earlier than the
  previous one ends.

Why not a field on `PFactorS` or a constructor on `QParamPPMAST`. The impact survey found:
- a field breaks every anonymous-constructor use: about 129 library files, 17 of them under `Audit/`;
- an appended constructor breaks non-wildcard matches in 37 library files (2 under `Audit/`), and about 60
  wildcard matches would silently treat it as "other".

Both violate the rule that a redesign leaves other lanes' proofs unaffected. The `.qppm`/`.qec` Lean readers
therefore do not yet parse `^` factors or `mergebatch` descriptors. Adopting them in the shared ASTs is a
separate, owner-scheduled change.

### 2.7 Scratch implementation status (2026-09-27)

| Piece | File | State |
|---|---|---|
| `.qppm` `^m[e]` / `^c[e]` factors: AST field `sel`, reader, ppmc printer | `cx_tree/lib/qppm_ast.ml`, `qppm_parse.ml`, `ppmc.ml` | done |
| `.qec` `^c[lo,hi)` factors: AST field `lsel`, reader, printer | `cx_tree/lib/qec_ast.ml`, `qec_text_input.ml`, `qec_print.ml` | done |
| R1: selected factors resolve like `when` selectors | `rules1.ml` `of_factor` | done |
| R1: `FORMALRV_CCZ_TWIST` (twisted CCZ/Toffoli readouts) | `rules1.ml` `lower_ccz` | done |
| R2: guarded ladders (plain and cat), selector service, refusal of overlapping selected sites | `rules2.ml` `merge_circuit` | done |
| R2: concurrent members that share a block run sequentially (honest cost without B) | `rules2.ml` `rv_pgroup` arm | done |
| `.qppm` rule `autocorrect` (identity T), with translation validation | `qopt/rules_magic.py`; simulator `pbc/qppm_sim.py` | done; 60/60 sites valid on CainXu |
| X and a selected Z on the *same* logical (the Y readout of T): R1 admits the pair; R2 ladders X, then the guarded Z, then a guarded phase on the check qubit fixed by the letter pair and gate order | `rules1.ml` `check_pauli_factors`, `rules2.ml` `pair_fixes` | done: `qopt/tests/y_readout_phase.py` (16 cases), `qopt/tests/sel/t_small.*` VM v42 `RESOURCE_VALIDATED` |
| `.qec` `mergebatch` with descriptor: reader (all products), printer, `canonical_batch` template | `qec_text_input.ml`, `qec_print.ml`, `qec_ast.ml` | done |
| R1: `FORMALRV_QEC_BATCH` emits the three twisted readouts as one `mergebatch` | `rules1.ml` `rv_batch`, `local_plan.ml` `place_batch` | done |
| R2: constructive batch lowering (§3.4) | `rules2.ml` `batch_circuit` | done |
| Loop relocation of selectors and batch descriptors (`shift_syn`/`shift_anc`/`shift_rec`) | `qec_ast.ml` `map_factor_sels` | done (was missing: selectors in `__par` trips read trip 0's records) |
| End-to-end checks | `qopt/tests/sel/sel_small.*`, `qopt/tests/sel/cuc_*` | `.qppm` → `.qec` → `.sysprog`, VM v42 `RESOURCE_VALIDATED` (§2.9) |

### 2.8 What A buys on R2's serial clock (finding)

R2 lowers symbolic programs on one serial clock. `Resource_schedule` only packs literal regions. So A cuts
surgeries on the data, but it does not by itself shorten the schedule:
- **(T)** replaces a conditional S surgery on the data with a Y/X readout surgery on the magic block. Both
  cost about one surgery, so the serial gain is at most the |Y+⟩ preparation.
- **(CCZ)** replaces two parallel fix-up layers on the data with three readouts on the magic blocks. They
  commute, but X_x and Z_x overlap physically, so without B the readouts run one after another.

The time gain comes from either of two general additions:
1. **B**: the three twisted readouts become one joint measurement.
2. **An overlap-aware scheduler** in R2: readouts on the magic block overlap the next data operations, since
   the frames they feed are classical. This is a compiler pass, not a language change. It would also shorten
   every other serial overcharge.

Measured on the CainXu kernel: see §4.

### 2.9 Cuccaro test and three R2 validity defects it exposed

A 3-bit Cuccaro adder (`qopt/tests/sel/cuc_main.qppm`, surface d = 3, three fused Toffolis) was compiled
through R1, R2 (the full te pass set) and VM v42:

| Variant | VM v42 | runtime upper bound |
|---|---|---|
| base (fix-up surgeries on data) | `RESOURCE_VALIDATED` | 3,915,420 ns |
| + twisted readouts (A) | `RESOURCE_VALIDATED` | 3,026,940 ns (−22.7%) |
| + one `mergebatch` per Toffoli (A + B) | `RESOURCE_VALIDATED` | 2,759,340 ns (−29.5%) |

The first runs failed in all three variants alike. Each failure was an existing R2 pass defect that the
larger GE2021 and CainXu listings had not reached:
1. **Merged-round helper check.** On the plain (non-cat) ladder, the surgery ancilla's own check started when
   the data ladder ended, before the joint check's CNOT onto that ancilla had finished. It now starts at the
   ancilla's release (`sa_release`).
2. **Concurrent groups double-booked idle blocks.** Every member of a concurrent `rv_pgroup` maintained every
   idle block, through `MERGE_IDLE` cells or `idle_addressed`, at the same time as the others. Idle
   maintenance is now the group's: members maintain only their own parents, and the group maintains the
   remaining blocks once, after its members.
3. **`PIPELINE_CAT` with `MERGE_IDLE` is not VM-admissible.** Pipelined trips overlap in time. VM v42 then
   requires two inputs of different shapes to have disjoint whole-loop hulls. The every-block cells borrow
   `data[n·rv_all_block …]`, which meets the ladder's operands whenever their shape carries a caller's loop
   binder. R2 cannot see that inside a gadget body, so those merges are no longer pipelined by default.
   `FORMALRV_PIPELINE_IDLE=1` restores it where the VM admits it (GE2021 cp1: 3,452,680 ns validated,
   against 4,055,880 ns without). An unrolled VM-admissible form (U rounds per loop trip) was tried
   and removed: at CainXu scale its listing did not scale. The pipelining gain (about ×1.2 in round period) is
   reported as an our-side inefficiency.

## 3. Addition B: joint measurement batch (`mergebatch`), a compiler pass

### 3.1 Where the batch is stated: revive `.qec` `mergebatch`, with descriptors (recommended)

Commuting PPMs that may run together are already grouped: `__par` loops (par_qppm) and `rv_pgroup` groups
from R1. Two placements of the joint measurement are possible:

- **R2 infers it from the groups.** No `.qec` change, but the batch is invisible in the artifact and has no
  logical obligation.
- **R1 states it (recommended).** R1 emits
  ```
  mergedB NAME = mergebatch P1 & P2 & … & Pt with ancilla[..) checks ancilla[..) -> c[..)
  ```
  measuring each P_i in one shared set of rounds, with one outcome pair per product.

The second is how the existing Lean resource model already describes high-rate surgery, and it keeps the
C11/C12 obligations checkable on the artifact. The products may carry selectors (addition A), so the
twisted CCZ readouts are one `mergebatch`.

R2 lowers a `mergebatch` constructively (§3.4). There is no declared service: the owner ruled
(2026-09-27) that every such trick is a compilation pass.

### 3.2 Syntax

```
batchT NAME = mergebatch P1 & P2 & … & Pt with ancilla[h,h+t) checks ancilla[k,k+t·w) -> c[o,o+t·w)
        commuting=proved
```

- `batchT = canonical_batch base=B products=t …` is declared in the file's template block, like
  `canonical_product`.
- Product i owns helper `h+i`, checks `[k+i·w, k+(i+1)·w)` and outcomes `[o+i·w, o+(i+1)·w)`, with
  w = 2·rounds (Lean `batchSlice`).
- The canonical prefix (`alloc` helpers; `prepare |+>`; `alloc` checks), the extraction of every parent and
  the `split` returning all products are the same as for a single merge.

### 3.3 Semantics

Measuring the batch is measuring P1, …, Pt one after another, each with its own outcome pair. The products
commute, so the order is immaterial. Selected factors (addition A) are allowed.

### 3.4 R2 lowering (`batch_circuit`)

One loop of rounds:
- Each product's round is built as a single merge builds it: helper cat, joint check and helper check.
- Product i's round is shifted so that its data ladder starts when product i−1's ladder ends. Everything else
  in the rounds (cat spreads, readouts, helper checks) touches only per-product qubits and overlaps freely.
- The parents' own round runs once, after the last ladder.
- One selector service and one route precede the loop.
- All products' per-round cat helpers come from one block with one stride. This is the form VM v42's
  loop-privacy rule admits.

The high-rate surgery that qLDPC papers assume (§1.2) is not modelled. Parallel `__par` trips on a shared
block stay concurrent as the paper writes them. That is the granted assumption H4, which the VM refuses; see
§1.2.

## 4. What each paper gets

| Program part | Today | With A | With B |
|---|---|---|---|
| π/8 injections (IQFT, Cuccaro, Gidney adders) | 2 data surgeries per T | 1 data surgery per T | — |
| CCZ/Toffoli in lookups and adders (all three papers) | CCZ coupling + 3 guarded CZ/CX fix-up layers on data | CCZ coupling; twisted readouts on the magic block | — |
| Parallel Toffoli layers on LP blocks (CainXu, qLDPC papers) | VM refuses (the paper's H4) | — | granted as H4 and reported; withheld by `PAR_SERIAL_SHARED` (kernel ×14.7) |

**Measured on the CainXu lookup-addition kernel** (`te/sw/g31_base`, `g33_tw`, `g33_b`; compiler cx31/cx33; full
ledger in `compiler/_scratch/cainxu-sys-20260926/te/GAP_LEDGER.md` v4):

| Kernel | Per lookup-addition | Modexp | × claim |
|---|---|---|---|
| Honest (fix-up surgeries on data) | 656.9 s | 3,833 d | 39.5 |
| + twisted CCZ/Toffoli readouts (A) | 537.3 s (−18.2%) | 3,135 d | 32.3 |
| + one `mergebatch` per CCZ (A + B) | **462.3 s (−29.6%)** | **2,698 d** | **27.8** |

Coset preparation (one call, `te/sw/cp33_*`): honest 44.9 d, with A 34.5 d (−23%), with A + B 27.9 d (−38%).

The earlier figures (415.4, 545.5 and 444.4 s) are superseded. They pipelined merged rounds that VM v42 does not
admit, and they double-booked idle blocks across concurrent group members (§2.9). The 444.4 s listing also
selected on trip 0's records in later trips.

## 5. Owner decisions (2026-09-27)

1. The `^record` syntax and XOR-letter semantics: approved, provided they are mathematically right, clear and
   explicit (§2.2, and §2.6 for the proofs).
2. Reviving `.qec` `mergebatch` with descriptors, lowered constructively by default: approved (§3).
3. Every trick is a compilation optimization pass. No `joint_surgery` machine service or `joint_measure`
   instruction is added.
4. An overlap-aware scheduling pass in R2: only if necessary. Not yet needed; the batch lowering (§3.4)
   provides the overlap that A needed.
5. Extending the Lean mirrors now: done additively (§2.6).
