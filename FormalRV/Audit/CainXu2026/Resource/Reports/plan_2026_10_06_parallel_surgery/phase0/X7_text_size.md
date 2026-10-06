# Phase 0b, item X7: text size of parts, systems and helpers without thickening, and five ways under a cap

Date 2026-10-06. Read-only study with small Python on the installed text. No compiler, lake or VM was run.
Nothing outside this folder was written. Fault tolerance is out of scope (owner rule of 2026-10-06): every
system here has one layer, and a row weight is a cost, not a refusal.

**Result in one paragraph.** With the declared (header) logical basis of LP24 no option fits a cap near the
present stage size. The best literal option, windows on a residue grid at t = 64, needs 319 to 352 data parts:
about 0.6 GB of `.qec` part text, 0.3 to 0.5 GB of system text and 0.8 to 1.9 GB of helpers. The cause is not
the number of rows but two per-part costs: the `by` rows (1.2 to 2.1 MB per part at every t, even at t = 1) and
a round helper per part (2.5 to 5.4 MB). Smaller t makes it worse. The LP24 rows do have an exact regularity:
the shift of the lift group Z_91 maps the 3,822 checks to themselves, and the logical classes contain 16 free
orbits of length 91 (1,456 of the 1,480 logical qubits). In a basis made of those orbits, a window that holds
whole orbits is mapped to itself by the shift, so every row of its part is a family over the shift index. The
14 such Z parts that the adder needs take 0.43 MB as family rows and 0.4 MB of family helpers (34 to 79 MB as
literal helpers). That is the recommended option. It needs a new declared basis, a layout property the program
does not have today, and a grammar extension; the X side of the basis is not built. With the program as it is,
whole-orbit windows cover 40 to 49 % of the adder's products.

## 0. Labels, sources, how to re-run

| Label | Meaning |
|---|---|
| COMPUTED (T) | printed by `X7_text_size.py --sample` (410 s, peak 514 MB); output in `X7_text_size.out.txt` |
| COMPUTED (P) | printed by `X7b_orbit_padding.py` (33 s, peak 418 MB); output in `X7b_orbit_padding.out.txt` |
| MODEL | arithmetic on computed values with a stated assumption |
| QUOTED | read from a report of this folder, with the place |

- Program, paper point, LP24 rows, evaluator and generator: those of `X1.md` section 0 (`X1_lib.py`,
  `X1_windows.py`). The joined `CainXu2026.qec` is 12,348,115 bytes (COMPUTED (T)); the installed `.sysprog`
  stage is 347 MB (QUOTED `X1.md` 3.2).
- "Light text" of a part = its `part` block in the grammar of design section 3.1 without the `by` rows and
  without logical-check sites: header, `init`, `new`, `deform`, `gives`, `read`. It is exact for every part
  (counted, not built). The `by` rows and the naive logical checks are sampled: 16 random parts per
  configuration, seed 20261007.
- Helper bytes are MODEL with the two constants of `X1.md` 3.1 (89.7 bytes per two-qubit site, 234.8 per row).
  "Full" lists the block's 3,822 rows and the part's new rows; "delta" lists the deformed and new rows only
  and needs a base helper that can leave rows out (not designed). Both columns count no logical-check site;
  this is the cost with single-qubit rows. With the naive logical checks the helpers are 2 to 8 times larger
  (section 1).
- System text is MODEL: 4,126 bytes per product of a distinct system, which reproduces the 0.53 GB of `X1.md`
  3.2 at t = 64.
- Runtime is the model of `X6.md`: adder = (two-body steps + 172 port-only steps) x window time; window time
  24.3 ms with a merged round as deep as the base round, and 22 + b layers per round at the upper end, with
  b = 8 at t = 8 and 48 at t = 64 (the single-qubit-row degrees of `X1.md` 2.3), linear in between; program on
  M3 + S2 + S1 phase 2. Without windows the adder is 28,319 s and the program 212,703 to 221,709 d. The ceiling
  of any adder improvement is x3.98 to x4.56 (QUOTED `X6.md` section 6).
- Steps per addition are the mean of the two registers (2,038 for the baseline; `X1.md` gives 2,040 for
  register w).
- All counts are for the case that every fix-up fires, as in X1.

## 1. Baseline: one layer, program-order windows, header basis

| Quantity | t = 64 | t = 8 | Label |
|---|---:|---:|---|
| distinct data parts (identical parts already shared across steps and slots) | 1,228 | 7,988 | COMPUTED (T) |
| window instances | 7,542 | 51,654 | COMPUTED (T) |
| distinct systems | 1,049 | 7,509 | COMPUTED (T) |
| two-body steps per addition | 2,038 | 14,590 | COMPUTED (T) |
| light part text, all parts | 448 MB | 918 MB | COMPUTED (T) |
| `by` rows, mean per part (16 sampled) | 1.49 MB | 2.08 MB | COMPUTED (T) |
| naive logical-check sites, mean per part (16 sampled) | 214,395 | 69,947 | COMPUTED (T) |
| unwanted classes, mean per part (16 sampled) | 628 | 279 | COMPUTED (T) |
| part text with `by` rows | 2.3 GB | 17.5 GB | MODEL (light + parts x mean) |
| the same with the naive logical-check sites printed in the `new` rows (about 9 bytes each) | 4.6 GB | 22.5 GB | MODEL; `X1.md` has 3.8 to 4.6 and 21.4 to 25.7 GB |
| system text | 0.53 GB | 0.52 GB | MODEL |
| helpers, single-qubit rows: full / delta | 6.8 / 3.2 GB | 41.4 / 16.4 GB | MODEL |
| helpers, naive logical checks: full / delta | 30.4 / 26.8 GB | 91.5 / 66.5 GB | MODEL |
| adder with windows | 54 to 105 s | 359 to 416 s | MODEL |
| program gain | x3.94 to x4.53 | x3.82 to x4.36 | MODEL |

Removing thickening changes nothing here: X1 already sized one layer. The figures agree with `X1.md` 3.2.
Where the bytes are: at t = 64 a mean part is 0.38 MB of light text, 1.49 MB of `by` rows and 1.9 MB of
logical-check sites if the naive rows are used. The naive rows are admissible now (no weight bound), but they
cost 214,395 gates per round per part and a qubit of degree up to 1,217, so the generator should use
single-qubit rows where they exist (design section 2.3, revision 4).

## 2. The five options

"Kept" = program gain of the option over the program gain of the baseline at t = 64 (x3.94 to x4.53).

### 2.1 Option (1): share identical parts; parts up to a translation of the index

| Quantity | t = 64 | t = 8 | Label |
|---|---:|---:|---|
| distinct parts after sharing (the baseline already shares) | 1,228 | 7,988 | COMPUTED (T) |
| classes under the plain index translation i -> i + c | 167 | 122 | COMPUTED (T) |

- Sharing identical parts is already in the baseline: 7,542 instances use 1,228 parts.
- A part parametrised by a base offset needs the translation i -> i + c to be a symmetry of the declared rows.
  It is not: the class of the shifted row is a single header class for 123 of 1,480 Z rows and 543 of 1,480 X
  rows only (section 3). The 167 classes are not available in the header basis.
- Verdict: no reduction. Bytes and runtime are the baseline's.

### 2.2 Option (2): windows on a fixed grid of the block index

`grid`: a window is the set of a layer's logicals with the same index // t. `res`: the same after dividing out
the layer's stride on that block: bucket = (index mod stride, index // (stride x t)).

| Cut | t | Parts | Systems | Steps | Light text | With `by` rows | Helpers full / delta | System text | Adder | Program gain | Kept |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| grid | 8 | 2,690 | 9,288 | 20,188 | 207 MB | - | 13.3 / 4.4 GB | 0.49 GB | 495 to 573 s | x3.76 to x4.29 | 0.95 |
| grid | 64 | 812 | 1,785 | 3,828 | 121 MB | - | 4.2 / 1.6 GB | 0.50 GB | 97 to 190 s | x3.91 to x4.50 | 0.99 |
| res | 8 | 1,498 | 5,148 | 11,416 | 174 MB | - | 7.7 / 3.0 GB | 0.49 GB | 282 to 326 s | x3.85 to x4.40 | 0.97 |
| res | 64 | 352 | 781 | 1,732 | 107 MB | 587 MB | 1.9 / 0.86 GB | 0.50 GB | 46 to 90 s | x3.95 to x4.53 | 1.00 |

Counts COMPUTED (T); `by` rows from 16 sampled parts (mean 1.36 MB); the other bytes and the times MODEL.
The residue grid is the best literal cut: 3.5 times fewer parts than program order, and fewer steps (1,732
against 2,038), because strided layers get full windows. It is still 2 to 6 times over a 347 MB cap on the
helpers alone and about 50 times over the present `.qec` size.

### 2.3 Option (3): layout and wire order

| Layout | Cut | t | Parts | Systems | Steps | Light text | With `by` rows | Helpers full / delta | System text | Program gain |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| register bases on block boundaries (wBase 4440, ancZone 8880) | program order | 64 | 1,034 | 784 | 2,011 | 351 MB | - | 5.6 / 2.5 GB | 0.35 GB | x3.94 to x4.53 |
| same | grid | 64 | 795 | 1,519 | 3,797 | 117 MB | - | 4.1 / 1.5 GB | 0.32 GB | x3.91 to x4.50 |
| same | res | 64 | 319 | 606 | 1,733 | 103 MB | 614 MB | 1.7 / 0.79 GB | 0.32 GB | x3.95 to x4.53 |
| same | res | 8 | 1,497 | 3,924 | 11,495 | 172 MB | - | 7.7 / 3.0 GB | 0.32 GB | x3.85 to x4.40 |

Counts COMPUTED (T) by running the installed adder text with the two bases changed; the rest as in 2.2.
Aligning the two bases removes 10 to 16 % of the parts and a third of the system text. It does not change the
order of magnitude: in the header basis two windows repeat only when their index sets are equal, and the
carry tree's levels are stored back to back inside the ancilla zone, so their sets start at arbitrary indices.
Choosing other representatives for the header rows does not make index sets repeat either. What a layout can
do with a regular basis is in 2.4.

### 2.4 Option (4): rows as functions of an index

Section 3 gives the computed regularity. Three variants were counted.

**(a) Orbit-major labelling, logical[91 o + s], parts up to the shift** (layout with 1,456 logicals per
block; bytes with header rows as a stand-in, one part per class):

| Cut | t | Classes (of index sets) | Systems | Steps | Light text | Helpers full / delta | Program gain |
|---|---:|---:|---:|---:|---:|---:|---:|
| program order | 64 | 774 (of 1,027) | 685 | 1,977 | 260 MB | 4.2 / 1.8 GB | x3.94 to x4.53 |
| one orbit per window | 91 | 435 (of 588) | 989 | 2,690 | 77 MB | 2.2 / 0.79 GB | x3.92 to x4.52 |
| res | 64 | 296 (of 315) | 578 | 1,701 | 92 MB | 1.6 / 0.70 GB | x3.95 to x4.53 |

Counts COMPUTED (T). The shift symmetry alone removes a quarter of the parts. Strided layers cut an orbit of
odd length 91 into subsets that are not shifts of one another.

**(b) Interleaved labelling, logical[16 s + o] = sigma^s(seed_o), whole-orbit windows.** A layer of stride 1,
2, 4, 8 or 16 then touches whole orbits. A window that holds whole orbits is invariant under the shift, and
every row of its part (new, deformed, `gives`, logical checks, bridges, `by`) can be chosen as a family over
s. Program unchanged, only the basis relabelled:

| Quantity | Installed bases | Bases on block boundaries | Label |
|---|---:|---:|---|
| whole-orbit data parts (Z + X) | 24 (14 + 10) | 20 (12 + 8) | COMPUTED (T) |
| products in them, per addition | 89,524 (44.0 %) | 81,902 (40.2 %) | COMPUTED (T) |
| the same when a logical that holds no data may be measured alone in the window | 31 parts, 49.0 % | 23 parts, 48.0 % | COMPUTED (P) |
| other windows (partial orbits, the 24 residual logicals) | 189 index sets, 181 classes | 144 sets, 134 classes | COMPUTED (T) |
| steps per addition, all windows / whole-orbit only | 459 / 87 | 445 / 75 | COMPUTED (T) |
| program gain, the other windows as literal parts | x3.82 to x4.55 | x3.82 to x4.55 | MODEL |
| program gain, the other products serial | x1.49 to x1.53 | x1.43 to x1.46 | MODEL |

The upper window time uses the largest bridge degree of a whole-block window, 1,317 (QUOTED `X1.md` 2.2): a
round of 27.3 ms and a window of 0.66 s. Of the products outside whole-orbit windows, 41 to 47 % are in the
carry-tree levels PLevel s = 1, 2, 3 (COMPUTED (P)), whose wires are stored back to back and do not start on
an orbit boundary; the next contributors are InitG, InitP and the first G and C levels.

**(c) The same with a layout made for it** (MODEL; the layout is not in the program and was not simulated).
Take the shape of each (step, block, letter) index set as the program has it:

| Shape of the index set | Share of the products (installed / aligned bases) | Label |
|---|---:|---|
| arithmetic progression of stride 1 | 55.3 % / 55.4 % | COMPUTED (P) |
| stride 2 | 25.8 % / 26.9 % | COMPUTED (P) |
| stride 4, 8, 16 | 10.5 % / 9.8 % | COMPUTED (P) |
| stride 32 to 512, single logicals | 1.6 % / 1.5 % | COMPUTED (P) |
| not a progression | 6.8 % / 6.4 % | COMPUTED (P) |
| **stride 1 to 16 together** | **91.7 % / 92.1 %** | COMPUTED (P) |

If every register tail and every carry-tree level sat alone in its own blocks from index 0, with the unused
logicals of a block measured alone as padding, each progression of stride 1 to 16 would be a union of whole
orbits. The orbit sets are then residue classes: at most 31 per letter, 62 data parts. With the other 8 % of
the products left serial: 260 PPM steps of at most 4 windows per block, adder 2,239 to 3,129 s, program gain
x3.00 to x3.56 (MODEL). With the other 8 % as literal windows the gain returns to x3.8 to x4.5 at the cost of
their parts (not counted for that layout).

Sizes of the whole-orbit Z parts with the 16 seeds of section 3 (COMPUTED (T); the 14 orbit sets of the
installed program):

| Orbits in the window | t | \|Q\| | \|E\| | Unwanted classes | Light text, literal | `gives` rows as seeds | Helper literal, full / delta | Helper as a family |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 (the lightest seed) | 91 | 364 | 273 | 2 | 0.13 MB | 1.3 KB | 4.6 / 0.55 MB | 6 KB |
| 1 (seed of weight 492) | 91 | 1,092 | 819 | 188 | 0.47 MB | 4.9 KB | 5.1 / 1.65 MB | 18 KB |
| 4 | 364 | 1,911 to 2,002 | 1,092 | 463 to 554 | 1.4 to 1.5 MB | 15 to 16 KB | 5.6 / 2.5 MB | 28 KB |
| 8 (one parity class) | 728 | 2,457 | 1,092 | 645 | 2.9 MB | 31 to 32 KB | 5.9 / 2.8 MB | 31 KB |
| 16 (all free orbits) | 1,456 | 2,548 | 1,092 | 8 | 5.7 MB | 64 KB | 5.9 / 2.85 MB | 31 KB |
| **all 14 parts** | | | | | **38.3 MB** | **0.42 MB** | **79 / 34 MB** | **0.4 MB** |

- No stabilizer is supported in Q for any of the 14 parts, so single-qubit rows are not excluded by the
  obstruction of `X1.md` 2.3 item 4.
- The unwanted classes are whole unmeasured orbits plus at most 8 residual classes (2 = 0 x 91 + 2,
  188 = 2 x 91 + 6, 645 = 7 x 91 + 8), as the module structure predicts.
- With a block-wide ancilla numbering (one ancilla qubit per check of the conjugate type, 1,911 per data
  block) the new and deformed rows do not depend on the part. As shift families they are 58 + 21 seed rows per
  letter, about 8.6 KB for both letters (MODEL). The cost is up to 1,911 - |E| idle ancilla qubits per data
  block per window, which is charged.
- `by` rows of an invariant part: one seed row per unmeasured orbit and one row per residual logical, at most
  16 + 24 = 40 rows, against 1,100 to 1,480 literal rows. Their weights are not computed. Each is at most
  1,092 + |B| bits, so at most about 0.3 MB per part (MODEL bound).
- Not built: the X rows dual to the 16 Z orbits. They exist and can be taken as shifts of 16 seeds (section
  3.3), but their weights are unknown, and with them the X parts' sizes.

### 2.5 Option (5): smaller t

| Cut | t | Parts | Steps | Light text | With `by` rows | Helpers full / delta | Adder | Program gain | Kept |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| program order | 1 | 2,960 | 115,476 | 144 MB | 3.7 GB | 14.0 / 3.8 GB | 2,813 to 3,257 s | x2.97 to x3.37 | 0.75 |
| program order | 2 | 10,942 | 57,804 | 734 MB | - | 53.6 / 17.4 GB | 1,410 to 1,633 s | x3.40 to x3.87 | 0.86 |
| res | 4 | 2,756 | 22,420 | 249 MB | - | 14.0 / 5.1 GB | 550 to 636 s | x3.73 to x4.26 | 0.94 |
| program order | 16 | 4,198 | 7,401 | 653 MB | 6.1 GB | 22.1 / 9.1 GB | 184 to 228 s | x3.89 to x4.46 | 0.99 |
| res | 16 | 846 | 5,891 | 131 MB | - | 4.4 / 1.8 GB | 148 to 182 s | x3.91 to x4.48 | 0.99 |
| res | 32 | 519 | 3,126 | 111 MB | - | 2.8 / 1.2 GB | 80 to 118 s | x3.93 to x4.51 | 1.00 |
| res | 128 | 268 | 1,029 | 114 MB | - | 1.5 / 0.69 GB | 29 to 85 s | x3.95 to x4.54 | 1.00 |
| res | 256 | 226 | 676 | 141 MB | - | 1.3 / 0.65 GB | 21 to 99 s | x3.94 to x4.55 | 1.00 |

Counts COMPUTED (T); `by` rows from 16 sampled parts at t = 1 (mean 1.20 MB) and t = 16 (1.30 MB); the rest
MODEL. Smaller t is worse: more distinct parts, and a part does not shrink with t because its `by` rows and
its helper do not. At t = 1 the parts are the 2,960 single logicals, a fixed family that does not depend on
the program, but they cost 3.7 GB of text and keep 0.75 of the gain. Larger t lowers the count to 226 and no
further. The program gain is nearly flat from t = 8 upward, because the adder is already a small part of the
program time.

## 3. Regularity of the LP24 rows (COMPUTED (T))

### 3.1 Checks

sigma: q -> 91 (q // 91) + (q % 91 + 1) % 91 maps all 1,911 X checks to X checks and all 1,911 Z checks to Z
checks. The 5,278 qubits are 58 orbits of length 91; the checks are 21 orbits per type. The new check of a
data qubit and the deformed check of a base check are therefore functions of the orbit and the shift.

### 3.2 Declared logical rows

| Quantity | logZ | logX |
|---|---:|---:|
| ordered pairs (i, j) with row j equal to a shift of row i, as operators | 342 | 2,076 |
| qubit orbits a row touches, min / median / max of 58 | 2 / 12 / 54 | 2 / 12 / 53 |
| header classes in the class of sigma(row i), min / median / max | 1 / 9 / 65 | 1 / 3 / 409 |
| rows whose shift is a single header class | 123 of 1,480 | 543 of 1,480 |

The header basis has traces of the lift structure and is not covariant: the shift of most rows is a product
of several header classes, and an index translation is not a shift.

### 3.3 The module of logical classes

- x^91 + 1 has 10 irreducible factors over GF(2), of degrees 1, 3, 3 and seven times 12. Their multiplicities
  in the module of Z logical classes are 40, 16, 16 and seven times 16.
- So the classes contain a free module of rank 16 over GF(2)[Z_91]: 1,456 logical qubits in 16 orbits of
  length 91. The other 24 logical qubits are classes fixed by the shift (MODEL step: the module is semisimple
  because 91 is odd).
- A greedy pass over the header Z rows by weight finds 16 seeds whose 91 shifts are 1,456 independent classes,
  after trying 742 rows. Seed rows 377, 28, 752, 1101, 460, 1201, 856, 116, 581, 1291, 189, 920, 1379, 1035,
  678, 321; weights 128, 130, 130, 142, 306, 308, 316, 320, 462, 482, 492, 492, 636, 650, 662, 682. Lighter
  seeds were not searched.
- Dual X rows (argument, not computed): the pairing is invariant under the shift and the 24 fixed classes are
  an invariant complement, so the X row dual to sigma^s(seed_o) can be taken as sigma^s of the X row dual to
  seed_o. A covariant symplectic basis on 1,456 logical qubits therefore exists. The weights of its X seeds
  are not known.

### 3.4 Z windows in the orbit basis

| Window | t | \|Q\| | \|E\| | Unwanted classes | Light text |
|---|---:|---:|---:|---:|---:|
| lightest orbit, shifts 0..7 | 8 | 289 | 273 | 10 | 27 KB |
| lightest orbit, shifts 0..63 | 64 | 346 | 273 | 11 | 93 KB |
| lightest orbit, all 91 shifts | 91 | 364 | 273 | 2 | 124 KB |
| lightest orbit, stride 2 | 45 | 364 | 273 | 48 | 72 KB |
| orbit 7 (weight 320), shifts 0..63 | 64 | 723 | 546 | 117 | 225 KB |
| heaviest orbit (weight 682), shifts 0..63 | 64 | 1,456 | 1,092 | 308 | 491 KB |

For comparison, the median header-basis part at t = 64 has |Q| = 1,690 (`X1.md` 2.1) and 0.38 MB of light
text. Shifts of one seed share their qubit orbits, so a whole orbit costs little more than one row.

## 4. Recommendation

**Option (4)(b) with the layout of (4)(c): an orbit basis for LP24 and whole-orbit windows whose rows are
families over the shift.** It is the only option measured here whose text can be of the order of the present
stages.

| Item | Value | Label |
|---|---:|---|
| data parts | at most 62 (31 orbit sets per letter); 14 Z and 10 X in the installed program | bound by construction; COMPUTED (T) |
| `.qec` text of the 14 Z parts as family rows: `gives` seeds / new and deformed families | 0.42 MB / 8.6 KB | COMPUTED (T) / MODEL |
| `by` rows per part | at most 40 seed rows, at most about 0.3 MB | MODEL bound; weights not computed |
| helpers of the 14 Z parts: family / literal delta / literal full | 0.4 / 34 / 79 MB | MODEL |
| the same for 62 parts at the largest part's size, literal full | 62 x 5.9 MB = 370 MB | MODEL bound |
| X parts | not sized: the dual X seeds are not built | - |
| products in whole-orbit windows, program as installed | 40 to 44 %; 48 to 49 % with padding | COMPUTED (T), (P) |
| the same with the layout of (4)(c) | 92 % | MODEL from COMPUTED (P) shapes |
| program gain, layout of (4)(c), the other 8 % serial | x3.00 to x3.56, 0.76 to 0.79 of the baseline's | MODEL |
| program gain, other windows as literal parts | x3.82 to x4.55 | MODEL |

What must be true for it to work.

1. **A new declared basis for LP24**: logZ[16 s + o] = sigma^s(seed_o) and the dual logX rows for 1,456
   logical qubits, the 24 fixed classes at indices 1,456 to 1,479. It replaces the header rows, the
   1,480-arm ladders, the installed listings and the Lean basis import, and it has to be symplectic and
   checked like the present one. The X seeds must be found with acceptable weight. Not done.
2. **Layout**: every register tail and every carry-tree level starts at index 0 of blocks of its own, so that
   a layer of stride 1 to 16 covers every live logical of the orbits it touches. Unused logicals of such a
   block hold no data and are measured alone in the window (declared products without a port). This costs
   data blocks (one or two per tree level) and a change of the adder's index arithmetic. Not simulated.
3. **Grammar**: family rows `ALL s from 0 to 91 . row` on part rows with indices of the form
   91 o + (c + s) % 91, a block-wide ancilla numbering, and one admission rule that the declared shift maps
   the checks and the declared logical rows to themselves (true for the checks, COMPUTED). The rules A-S2 to
   A-S6 are then checked on the seeds and carried by the shift. This is a reader rule that expands a family;
   design decision D2 chose "readers expand nothing", so it needs the owner.
4. **Helpers**: either a family helper (a loop over s whose trips are disjoint and run as parallel layers,
   with addresses modulo 91), which the staged compiler and both VMs must accept and schedule in parallel, or
   literal helpers, which fit the 347 MB cap only while the parts stay near 60. Not checked with the lane
   owners.
5. **Static windows**: the fix-up windows must have a membership that does not depend on run-time bits
   (`X1.md` section 4 item 7, still open).
6. **The remaining 8 %** (strides above 16 and sets that are not progressions) stay serial or get literal
   parts.
7. Window time: a whole-orbit window of several orbits has large degrees (1,317 on a whole block with the
   rows found). The gains above include it at 0.66 s per window; it is a cost, not a refusal.

If the owner does not want a new basis: no option gives a program figure under a cap near the stage size.
The feature then ends with literal instances (O1) on the toy, mid-scale and single LP24 windows, as the
phase 0 gate already said. The least bad literal option is the residue grid at t = 64 (319 to 352 parts,
about 1.7 to 3.0 GB in all with single-qubit rows).

## 5. Not established

1. The X side of the orbit basis: seeds, weights, part sizes, unwanted classes. Every X figure of 2.4 is a
   count of index sets, not a size.
2. Lighter Z seeds than the greedy ones (the heaviest is 682; the lightest declared row is 124).
3. The `by` rows, the logical-check rows and the bridge rows of an invariant part as families: existence
   follows from the shift symmetry and the odd order 91 (an average of a solution over the shifts is a
   solution); no row was built and no weight is known.
4. The layout of 2.4 (c): the 92 % is read off the shapes of today's index sets. The number of extra blocks,
   the changed index arithmetic and the resulting orbit sets are not computed.
5. Whether the non-live logicals of a block hold no data. `X7b_orbit_padding.py` calls a logical live when
   one addition touches it or when it lies in one of the two registers; data of other gadgets was not
   examined.
6. Whether the staged compiler, the scheduler and the VMs accept a family helper and run its trips in
   parallel. Without that the round is serial and the window time model fails (`X6.md` 4.1, W3).
7. The system text of the recommended option. Systems of invariant parts are families as well, but none was
   printed.
8. The `by` means are from 16 parts per configuration; the per-part spread is a factor of about 10
   (`X1.md` 3.1). Totals that use them are good to one significant figure.
9. The upper window times at t other than 8 and 64 use a linear degree model; for whole-orbit windows they
   use the degree 1,317 of one unsearched whole-block system.
10. Port parts, the lookup, the unlookup and the phase fix-up: not evaluated, as in X1.
