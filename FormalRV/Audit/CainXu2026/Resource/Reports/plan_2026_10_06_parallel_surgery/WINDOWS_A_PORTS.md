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

## 7. Capacity on the paper machine (2026-10-09)

The toy needed `--maintenance none` to pass the VM. The reason is how the listings declare services, and the same
holds for CainXu. Toy evidence is COMPUTED with the staged compiler at f3bbfba3 and the resource VM at 9dabe3ba, on
copies of the toy machine with a smaller classical bandwidth.

1. **Gadget contracts at the machine's whole bandwidth pass only in the VM's measurement mode.**
   `System/Full/CainXu2026.sysspec` declares each of its 68 gadget contracts at the full classical, ancilla and
   routing bandwidth (10^6 per us). By default the VM charges a caller its callee's contract, and it adds the data
   blocks' maintenance for the whole run (40 LP24 blocks at 3,822 bits/us each, 152,880). So in that mode a replay
   of the M6 to M8 listings would end `CAPACITY_NOT_ADMITTED` after hours. On the toy (contract `toyAdd` at the
   machine's 200 bits/us, 48 reserved for 4 data blocks): `classical_data_bandwidth: reservation 248 exceeds limit
   200`. With `FORMALRV_VM_ACTUAL_SERVICES=1` the VM charges callers their measured use, and each gadget's measured
   profile is still held to its contract. Gidney2025's replays run in that mode (formalrv-e1, 2026-10-09: four
   listings RESOURCE_VALIDATED on 9dabe3ba), and so do the toy's: serial 2.804 ms and windows 2.550 ms,
   VM-VALIDATED with background maintenance. The staged compiler has two gaps here (OURS, staged-compiler lane).
   It does not hold an authored contract to the capacity left beside the maintenance reserve. It also declares the
   frame helpers over a band of symbolic width (`logicalFrame*_c`) at the whole capacity. Both pass in measurement
   mode and are refused when contracts are charged.
2. **`derive-contracts` passes when contracts are charged.** With it there is no authored spec: each contract is
   derived from the schedule, and a symbolic width is bounded at the point. It needs the machine in canonical form
   with `decoder_window_rounds` (10, as in Gidney2025's machines; OURS). Toy, background maintenance, default VM
   mode, VM-VALIDATED: serial 1.468 ms at every classical bandwidth tried from 200 bits/us up, windows 0.572 ms from
   12,000 bits/us up. Its schedules are also tighter than the authored configuration's (toy serial 1.468 ms against
   2.804 ms), so figures under the two configurations are not comparable. The LP24 component on the CainXu machine
   is VM-VALIDATED this way too. M8 is recompiled this way; the attempt under the old configuration was stopped
   after 56 minutes.
3. **The maintenance charge of an LP24 block is 3,822 bits/us and 3,822 qubits/us.** Both the scheduler and the
   VM charge an instruction `ceil(1000 x bits / duration)`, and the round helper measures each of its 3,822 checks
   with its own instruction: `ceil(1000 x 1 / 400,000)` = 1 bit/us each, all at once (likewise one ancilla request
   per check over the 100 us reset). The VM measures the round at 3,822 as well: a contract lowered to 10 bits/us is
   refused (`MAINTENANCE_ROUND ... classical_data_bandwidth 10 is below the measured 3822 of surfaceRound`). While
   they run, the round's measurements produce about 10 bits/us (3,822 bits in 400 us), which is what one instruction
   over the whole layer would be charged. At the present charge, the paper machine (10^6 per us) can hold at most
   about 221 LP24 blocks beyond the 40 data blocks.
4. **M9's windows exceed that.** A windowed gadget keeps its CCZ blocks live from their preparation to the window:
   2,085 to 6,255 LP24 blocks (the tails in M9's prepare log), 8 to 24 million bits/us. Under `derive-contracts` the
   staged compiler refuses such a listing (toy at 8,000 bits/us: "`toyAdd` holds classical_data_bandwidth 8352 at
   once, above the machine's 8000"; refused at 9,500, VM-VALIDATED from 12,000 up with a measured peak of 10,280
   bits/us). Capping windows does not rescue the loops with three blocks per trip (at most 73 products, less than
   one orbit).
5. **What runs now** (owner, 2026-10-09: "set the bandwidth much larger just to allow the paper's compilation to
   go through; the sensitivity study comes later; there is no need to fix one machine spec now"). M9 and M8 compile
   under `derive-contracts` on the CainXu machine with classical, ancilla and routing bandwidth at 10^9 per us
   (MODEL, in canonical form with `decoder_window_rounds: 10`; every other field as the paper machine). The
   paper-bandwidth M8 compile was stopped after 1.5 hours and moves to the sensitivity study.

## 8. A paper-consistent M9 (2026-10-09)

Owner, 2026-10-09: "do whatever you can to make the compilation consistent with the paper". The paper runs each
batch of Toffolis as one layer of parallel ZZ teleports and two layers of parallel ZZ or ZX fix-ups, each layer
one surgery cycle of 2d/3 rounds (R1 table, T8-T10, S2, S8). Three changes bring the compile closer to that:

1. **X windows** (fbc71b91). A5 kept X products serial; it is lifted. The orbit basis is shift-covariant on both
   sides (`logX[16 s + o] = sigma^s(xseed_o)`, Y5), so a product `X data x Z port` gets a symmetric hub part as a Z
   product does.
2. **Surgery cycle of 2d/3 rounds** (3529a531). `Code.rounds` gives ceil(2d/3) = 16 rounds for LP24 with
   `FORMALRV_SURGERY_TWO_THIRDS=LP24`, for every surgery of the run (R1, windows, staged compiler, admission). Ours
   was d = 24 (gap A2 of the 10-07 report, "2d/3 to compile").
3. **Uniform fix-ups** (`--opt uniform-fixups`, 0772d641). A CCZ teleport's CX or CZ fix-ups are guarded by the
   teleport outcomes, so their data measurements could not be windowed: a window measures a fixed set of
   products. With the option, R1 lowers each fix-up on two fresh blocks, x in |+> and y in |0>. `M(P1 Z_x)` and
   `M(X_y P2)` always run. Only when the fix-up is needed, a Bell measurement of x and y joins them into the gate;
   then `X_x` and `Z_y` are read out. Only ancilla measurements depend on the outcome, through a positive guard
   (the listing has no negated guard). This is exact for CX and CZ on every outcome (`test/uniform_fixups.ml`,
   a stabilizer simulation with symbolic outcomes, which also checks R1's one-block gadget). The two data
   measurements commute, so a single layer can take both. Each fix-up has its own ancillas, as in the paper's
   "up to 3P ancilla logical qubits".

The pass's port hoisting now takes ports from several allocations in one loop (the CCZ state's and each fix-up's).
Before, such a loop kept every two-body product serial.

CainXu at the paper point (COMPUTED, R1 output; FORMALRV_SURGERY_TWO_THIRDS=LP24):

| `.qec` | Windows (shapes) | Products in windows | Size | md5 |
|---|---:|---:|---:|---|
| M9, Z windows (24 rounds; section 5) | 33 (9) | 19,110 | 76.0 MB | ce0c9890 |
| M9x, Z and X windows | 63 (19) | 37,492 | 192.6 MB | 3583dc24 |
| M9u, Z and X windows, uniform fix-ups | 172 (30) | 87,724 | 340.1 MB | b13b2ce2 |

With the hoisting fix, M9x gets 66 windows (41,860 products); its file above predates the fix. M9u is the compile
in progress; M8x (the serial baseline: 2d/3 rounds, no windows; 17.7 MB, md5 68e31d4b) follows it on the same
machine.

What is still serial in a Toffoli layer:
- 30 loops (28,398 products in M9x) have no complete orbit set on the dense Logical Qubit Assignment. A range that
  does not cover a whole block (for example 2,086 wires from label 271 of block 32) contains no whole orbit.
- The lookup is a unary-iteration chain of Toffolis on the same few control and ancilla qubits, one after another:
  no window applies. The paper takes the adder's log-depth speedup as the whole circuit's (T21) while using
  GE2019's circuit (T23), whose lookup is this sequential chain. This is a gap on the paper's side (AUTHOR),
  measured in the gap report.

## 9. The adder made log-depth: orbit completion (2026-10-09)

Owner, 2026-10-09: "for the adder, first see if we are using QCLA adder, and try to make it log-depth first".

The program's adder is the carry-lookahead adder of Draper, Kutin, Rains and Svore, which the paper names (R1 table,
T21): `qclaRunwayAddC` calls `qclaPieceAddC`, then `qclaInPlace`, then `qclaCompute` (`InitG`, `InitP`, then the P, G and C
rounds over lg = 11 levels). Each level is a loop of independent Toffolis, so the source has about 4 log2 n Toffoli
layers. The compile did not keep that depth: the logical qubits of one LP24 block are measured one product at a
time unless a window takes them, and a window measured only whole orbits of the shift symmetry. The adder's level
s reads its registers at stride 2^s, so on the dense Logical Qubit Assignment most levels are not whole orbits, and
from s = 5 (stride 32) none is.

**Orbit completion** (`--opt window-completion`; 73f6ff0c, d2dc370c, 445b8058). In every block that a two-body
product group touches, one window measures all the orbits its trips touch. Each label that completes those orbits
gets a dummy product: a fresh port in |+> (|0> for an X port), read out after the window in the other basis, and a
Pauli frame on the data label from that readout. The product followed by the readout is the identity up to that
frame (exact on every outcome for Z and X data and ports: `test/uniform_fixups.ml`). The window lists its products in
label order over its orbits, so its system depends on the orbits only (CainXu: 40 systems for 1,163 windows).
Trip r's record is bit pos0 + slope (r - r1). A block where that position is not affine in r stays serial. Trips on
the code's 24 fixed labels stay serial. So does a completed window with fewer than 4 real products: on a two-trip
layer the window and its dummy readouts were slower than the serial merges (toy: 398,575 ns against 310,400 ns).
Toys end to end on the VM at 9dabe3ba, with background maintenance and derive-contracts, are RESOURCE_VALIDATED (a
Toffoli layer with fix-ups on two thirds of each orbit: serial 620,800 ns, completed windows 436,450 ns).

The main-path adder, one in-place addition of 2,086 bits (`qclaInPlace` on registers 0 and 2086, as
`cxModExp -> cxMultiplication -> cxMultiplyAdd -> cxLaAt -> cxLaRunwayAt` calls it at the paper point), COMPUTED
from the `.qec`:

| `.qec` | Serial data merges per addition | Windows per addition |
|---|---:|---:|
| M9u (X windows, 2d/3 rounds, uniform fix-ups) | 90,716 | 65 |
| M9c (and orbit completion) | 3,003 | 515 |

The sequential surgeries of the adder drop by 26 times. The remainder is mostly the fixed labels (up to 24 per
block per product group) and the levels with fewer than 4 Toffolis in a block. M9c: 1,163 windows, 433,143 dummy
products over the program, 584 MB of `.qec` (md5 5e9c6b2b). Each dummy is a fresh LP24 block, held for one window:
the qubit cost of this depth is reported with the compile. A Logical Qubit Assignment that groups each level's
operands into whole orbits (by 2-adic valuation, orbit-major) would cut most dummies; it is not built.

## 10. Open

1. The machine sensitivity study (after the paper-consistent compile): the paper's bandwidths, and the maintenance
   charge of section 7.3 (one instruction per check, each rounded up to 1 bit/us, in the compiler and the VM; one
   instruction per layer would be charged about 400 times less).
2. More of each Toffoli layer in parallel (section 8): the teleports whose labels form no whole orbit (variant B,
   or a Logical Qubit Assignment aligned to the adder's registers), and the conditional fix-ups.
3. The lookup and the unlookup (M7: 40,059 s and 28,624 s of each lookup-addition's 102,004 s, against 33,320 s
   for the adder): the paper takes the adder's speedup as the whole circuit's (R1 table, T21).
4. The staged compiler accepts, without a refusal, an authored contract above the capacity left beside the
   maintenance reserve and a frame helper declared at the whole capacity (section 7.1). Such listings pass only in
   the VM's measurement mode.
5. The `requires` conjuncts of M9 that `check_qec_requires` cannot decide (section 4). About 300 of them read
   `dim`, the qubit dimension of the `.prog` specs, which no input binds.
6. Bridge rows as shift families (text size).
7. A decision on B (owner), given section 6; then the gap report: M7, M8, M9.
8. The LP24 component with its `symmetry` line: `scripts/vm_audits/audit_cainxu_code_blocks.py` now emits it; the
   component is regenerated (and re-validated by the VM) when the shared VM build is free. Until then M9's codes
   file is the component's text with that one line added.
