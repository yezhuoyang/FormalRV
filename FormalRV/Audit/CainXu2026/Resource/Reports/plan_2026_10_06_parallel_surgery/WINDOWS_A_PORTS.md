# Surgery windows, variant A, step 2: two-body products with CCZ ports

Date 2026-10-09 (formalrv-4f, resuming the 2026-10-08 handoff, `../HANDOFF_2026-10-08.md` section 5, steps 1-3).
Owner decisions in force: variant A first; the dense Logical Qubit Assignment of M8 (wire w in LP24 block w / 1480 at
label w mod 1480); X windows stay serial (A5); linear time, no enumeration of trips; fault tolerance out of scope.

Evidence labels as in the gap reports: COMPUTED (a tool's output), COMPILED (accepted by every refusing checker of
the staged compiler), VM-VALIDATED (the independent resource VM).

## 1. What a two-body window is

The adder's Toffolis are CCZ teleports. R1 writes each data measurement as a two-block merge,
`Z[LogicData[w / 1480][w mod 1480]] Z[LogicalAncilla[p][0]]`: one data label and one port block holding a third of a
CCZ state (our layout puts each CCZ output in three LP24 blocks; labelled OURS, an overcharge). A window measures
t such products at once:

- one data slot: a part on the data block, in symmetric mode, measuring t single labels that form whole orbits of
  the shift sigma (its rows print as `ALL s < 91 .` families);
- t port slots, all binding one part (Z[0] on an LP24 block, generated once);
- t bridges, bridge j joining the data part to port slot j, and one system frame row per product.

`Surgery_generator.generate_system` builds this ("star") system. It now shares parts between slots of equal code and
halves, builds a slot with a declared shift in symmetric mode, solves a bridge only on the slots its functional
touches, and lifts one frame row per bridge functional. Nothing is computed over the labels of all slots together.

## 2. The certificate at this scale

`Qec_surgery_certificate.check_system` was dense in (2k labels) x (slots). It now works in H, one coordinate per
(slot, `gives` row), with an exact reduction that relies on the part-level checks every bound part has passed:

- A-S4 (exactness of the system): every kernel class of a part lies in the span of its `gives` classes, so the
  data-only rows and the products are compared in H with the relations among each part's `gives` added to both
  (the map from H to label classes is block diagonal, with exactly those relations as its kernel).
- A-S6 (frame rows): a row is checked on the slots it touches; completeness is checked on one lift per basis vector
  of Y = { y in H* vanishing on the products and the relations }, which is the cross-slot commutant modulo the
  single-slot commutants the parts' own rows cover.

The bridged and star cases are also checked by the test oracle that shares nothing with the certificate (the whole
merged group, the frame by enumeration), with planted defects (a bridge removed, a bridge site removed, a system
frame row removed) refused by both.

Size and time, LP24 orbit basis, one data block with t CCZ ports (COMPUTED, `test/surgery_generator.exe --star
FILE`, this machine):

| Products (orbits x 91) | Bridges (sites) | Declarations | Generate | Certify | Peak heap |
|---|---|---:|---:|---:|---:|
| 91 (1 orbit) | 91 (4,266) | 0.30 MB | 0.6 s | 1.4 s | 406 MB |
| 182 (2 orbits) | 182 (12,531) | 1.6 MB | 1.2 s | 6.2 s | 432 MB |
| 728 (8 orbits, stride 2) | 728 (188,188) | 10.4 MB | 5.4 s | 25 s | 750 MB |
| 1,456 (16 orbits) | 1,456 (659,065) | 18.7 MB | 9.5 s | 87 s | 1,096 MB |

Before the rewrite the 728-product case did not finish in 13 CPU-minutes. The declarations grow with the bridge
sites (about 450 per bridge at 1,456); bridge rows written as shift families would cut that text (open item).

## 3. The pass (`Surgery_windows_pass`, `--opt surgery-windows`)

- **Fission legality.** A loop is split by its statements only when its trips are independent: every band of a
  register fits one cell of the register's pitch (written or read), and no two trips act on one operand (data wire
  or LogicalAncilla block). The second condition is decided per pair of affine operand forms by the extended gcd,
  never by enumerating trips (`conflict`; equal to the trip enumeration on 15,680 cases in `test/surgery_windows`).
  The pass before this change checked the bands only.
- **Affine forms on the loop's range.** R1 writes `(r - 1)*P` in loops from 1; a form is affine on [lo, hi) when no
  truncated subtraction in it truncates there (its operands are compared at both ends).
- **Tails.** A two-body window reads out more record bits than the serial merges it replaces (each port part has
  about 190 ancilla), so window bands no longer go in the trips' space (where, after fission, they overlapped other
  groups' records). R1 reserves a tail at the end of each windowed gadget's frame (`Rules1.tail_reserve`, empty
  unless asked; R1's output is byte-identical otherwise), and `prepare_qec` lowers twice: once to plan each gadget's
  tail, once with the tails reserved (`Surgery_windows_pass.lower_with_windows`).
- **Ports hoisted.** The staged compiler scopes a `LogicalAncilla` allocation to its loop trip, so a window (outside
  the fissioned loops) could not see the CCZ blocks. The pass renames each windowed loop's CCZ blocks into one band
  of the tail's LogicalAncilla range, allocated once before the loops (a renaming of fresh blocks). The staged
  compiler resolves `LogicalAncilla[w v + c]` inside a later loop into that band when an interval check over the
  enclosing loops proves it inside (`Sysc_expand.port_of`, a fallback where it refused before).
- **rv_database** is read as 0 when every call passes it through from the program's 0 (checked on the file).
- **One-trip loops** (`for 0 <= g < 1 - (1 - (1 - (s - 1)))` around a carry level) are replaced by their body in
  a unit that gets a window.

An independent review (2026-10-09) found the rewritten certificate equivalent to the dense one, slightly stricter
in completeness, and `conflict` and the range-aware affine test correct; it found five defects, all fixed before
installation:
- a LogicalAncilla block a statement acts on was not held to its trip's cell, so after fission a frame could act on
  a block before the trip that prepares it ran (each such block is now a one-block band of its register, with a
  regression test);
- reads through syndrome selectors and factor selectors (`lsel`) were not registered (registered by register now;
  a factor with `lsel` makes the loop unknown);
- the staged fallback could prefer an older band to a newer overlapping allocation, and checked only the first
  block of a symbolic-width magic destination (newest first, accept only a containing band, refuse on any other
  group's literal key in range, check to the last block);
- a pin was recorded only when its copy was first made (now the union over every call), and a loop variable
  named like a parameter was taken for it (bound variables are excluded).
The CainXu M9 `.qec` is byte-identical before and after these fixes (md5 f352cad8).

## 4. Window copies (`Split_residues`, `--opt window-copies --point FILE`)

The adder's addresses depend on gadget formals. A formal is window-relevant when it reaches the data address of a
Z product inside a loop, any data address in such a loop, or the bounds of such a loop or of a loop whose variable
is passed to a window-relevant formal of a callee. At a call, each window-relevant argument that names program
parameters only (never a formal of the caller, whatever its name) is evaluated at the point; the callee is copied
for those values unless the census resolves that context completely with no Z window. A loop of at most 16 trips
reaching such a formal is unrolled (the carry levels). Each copy is pinned: it carries `requires x = v` for every
value taken at the point, which the staged compiler assumes and `check_qec_requires` evaluates at the point. An
expression the substitution would overflow (`2^2086`) keeps its formals.

A pin names the copy's formal as R1 lowered it (`Split_residues.attach_pins`). R1's hygiene renames a formal that
shadows a program parameter (`numMults` becomes `qecParam145`), and the first M9 file (md5 f352cad8) wrote five
copies' pins with the source names, so they stated facts about program parameters. One of them was false at the
point (`numMults = 3029`; the parameter is 606), and the staged compiler would have assumed it. `check_qec_requires`
found it before the M9 compile started; 0c59dd1c fixed it (only those five `requires` lines change, md5 ce0c9890).

`check_qec_requires` gives up on a gadget called more than 10^6 distinct times, which covers most adder copies.
It now also evaluates a conjunct over formals once per call site in the text when every site passes those
formals closed arguments (names of inputs only), since each site then gives one value at every call. On M9 at
the paper point: 2,368 conjuncts hold, 0 fail, 934 are not decidable here (COMPUTED), and all 36 pins hold. The
undecided ones are enumerations over 10^6 points, conjuncts that read `dim` (the specs' qubit dimension, which no
input binds), and the 2,086-bit `N`.

## 5. Results so far

**Toy, end to end (VM-VALIDATED).** 12 CCZ-style teleports into four Il422 blocks (`test/surgery_windows.exe`,
two-body part): four windows of one shape in the reserved tail, ports hoisted, admitted, compiled by the staged
compiler, and validated by the resource VM (`--maintenance none`):

| | Runtime bound | Peak qubits | VM operations |
|---|---:|---:|---:|
| serial | 2.804 ms | 95 | 8,808 |
| windows | 2.550 ms | 573 | 6,682 |

The peak is higher because a window holds all its CCZ ports at once.

**CainXu at the paper point (COMPUTED: R1 output, not yet compiled).** With `split-residues`, `window-copies` and
`surgery-windows` (codes file: the LP24 component plus `symmetry sigma of LP24 shift=91 labels=16`):
- 359 gadgets (M8: 68 source gadgets lowered as 68), 76 MB of `.qec` (M8: 17.7 MB);
- 33 windows of 9 shapes, 19,110 products, in `qclaInitG` (2), `qclaSumIn` (2), `qclaGLevel` (11), `qclaCLevel`
  (11), `qclaPLevel` (1), `cxCascade` (2) copies;
- why the other adder loops get none (`FORMALRV_WINDOW_LOG=1`): 135 carry-level loops have no complete orbit set
  on the dense assignment. Example: a P level `for 1 <= r < 1043` over wires `qb + 2r` covers labels 2..1478 of its
  block but never label 0, so orbit 0 is incomplete and with it the block's set. This is variant A's alignment
  limit, which the parked register-aligned assignment (branch `qec-surgery-orbit`) or variant B's literal windows
  would lift.

## 6. Variant B measured before it is built (owner decision "A first, then measure B")

B windows the label sets A cannot: for each adder loop and block, the labels it measures that are not whole
orbits, in one literal window (no symmetry, every row written out) with one CCZ port per product.
`test/surgery_generator.exe --star-literal FILE` generates and certifies two such sets from M9's w-register adder
(COMPUTED):

| Leftover set | Products | Hub part | Declarations | Generate | Certify | Peak heap |
|---|---:|---|---:|---:|---:|---:|
| `qclaGLevel` s = 5, wire 8362 + 32 r (block 6) | 46 | a = 1,280, 3,550 rows | 4.2 MB | 0.7 s | 2.4 s | 490 MB |
| `qclaGLevel` s = 2, wire 10434 + 2 r (block 7) | 521 | a = 1,922, 4,916 rows | 12.5 MB | 5.1 s | 43 s | 785 MB |

A literal hub writes out every row (its new checks, deformed checks and frame rows); the symmetric hub of A writes
one seed per orbit. From the two points, a literal window takes about 3.4 MB plus 17 KB per product (MODEL).

Size of B for the loops of the two main adders that A leaves whole (no complete orbit set; the serial remainders of
A's loops come on top), from M9's `FORMALRV_WINDOW_LOG` lines (COMPUTED counts, MODEL text):

| Adder | Literal windows (loop x block) | Products | Largest | Declarations (est.) |
|---|---:|---:|---:|---:|
| p register | 73 | 11,667 | 1,212 | about 450 MB |
| w register | 67 | 8,543 | 1,141 | about 380 MB |

So B would roughly double the windowed products of the adders (A: 19,110 over all copies) at about 0.8 GB of
`.qec` text, ten times A's whole file, and 140 more certifications of up to a minute each. Shift-family rows do not
apply (the sets are not unions of orbits); what would make B cheaper is the register-aligned Logical Qubit
Assignment (parked), which turns most of these sets into whole orbits for A.

## 7. Open

1. The M9 staged compile and its VM run (memory: the staged compile needs about 16 GB free; this machine's other
   sessions hold most of it).
2. The `requires` conjuncts of M9 that `check_qec_requires` cannot decide (section 4). About 300 of them read
   `dim`, the qubit dimension of the `.prog` specs, which no input binds.
3. Bridge rows as shift families (text size), and the frame-row bandwidth interaction found on the toy: a frame
   helper reserves the machine's whole classical bandwidth, so a frame concurrent with background maintenance exceeds
   capacity in the VM (the toy validates only with `--maintenance none`, with or without `reserve-maintenance`;
   the serial toy is refused the same way, so this is not a property of windows). CainXu's listings carry the same
   helpers (`logicalFrame*_c` at 1,000,000 bits/us). Gidney2025's listing, compiled with the same options, has them
   too and is RESOURCE_VALIDATED with a measured total of 907,062 of 922,272 bits/us, so the question is open
   until a CainXu VM run answers it (M6's and M7's never finished).
4. A decision on B (owner), given section 6; then the gap report: M7, M8, M9.
5. The LP24 component with its `symmetry` line: `scripts/vm_audits/audit_cainxu_code_blocks.py` now emits it; the
   component is regenerated (and re-validated by the VM) when the shared VM build is free. Until then M9's codes
   file is the component's text with that one line added.
