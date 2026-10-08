# Phase 0b, item Y5: the LP24 orbit basis and whole-orbit windows, built and certified

Date 2026-10-07. Decision N5 (b) asked for this study before any adoption of the orbit basis (option O6 of
X7). Nothing in the program, the header basis, the installed stages or Lean was changed. Fault tolerance is out
of scope (owner rule of 2026-10-06): one layer, weights are costs.

**Result in one paragraph.** A shift-covariant symplectic basis for LP24 exists and was built and checked on
operators: logZ[16 s + o] = sigma^s(zseed_o), logX[16 s + o] = sigma^s(xseed_o) for 16 orbits of 91, plus 24
fixed pairs; all 2,190,400 pairings are delta. With it, the window generator produces whole-orbit windows
whose every row is a shift family, and the certificate accepts the literal expansion. On the Z side the
windows are small: one window measures all 1,456 free Z logicals of a block with 1,103 ancilla qubits and 11
logical checks, and its part is 83 KB as families against 5.7 MB literal. On the X side the basis is heavy:
the X seeds weigh 634 to 1,680 (header X rows: median 480), and one X orbit window touches 4,186 of the 5,278
data qubits with 3,116 ancilla qubits and a largest new-check weight of 539. Adopting the basis also needs a
new Lean basis import, regenerated stages, a layout change, a family grammar and family helpers; none of that
is built.

## 0. Labels and how to re-run

| Label | Meaning |
|---|---|
| COMPUTED (B) | printed by `Y5_orbit_basis.py` (23 s, peak 114 MB); output in `Y5_orbit_basis.out.txt`; seeds in `Y5_orbit_basis.json` |
| COMPUTED (W) | printed by the window generator test in orbit mode (`compiler/test/surgery_generator.exe --orbit CODES`, CODES written by `Y5_orbit_basis.py --codes CODES`; commits 21d3cd28, 9c5702b7, 10174d66 on `refactor/vanilla-shor-program-layer`) |
| MODEL | arithmetic on computed values with a stated assumption |

The generator is not trusted: each window is printed in the `.qec` grammar, read back, and accepted by
`Qec_surgery_certificate` (A-S1 to A-S6, A-T1, A-T3, A-T4, A-T6) before it is reported. The invariance under
the shift is checked row by row on the literal text (new checks, deformed checks, frame rows of label orbits).

## 1. The basis (COMPUTED (B))

| Step | Result |
|---|---|
| header basis symplectic | 0 of 2,190,400 pairings differ from delta |
| Z seeds | the 16 header rows of X7 3.3 (rows 377, 28, ...); their 1,456 shifts are independent classes |
| kernel of sigma + 1 on Z classes | dimension 40: 16 from the free orbits, 24 fixed classes outside them |
| X duals | rows of (B^T)^-1; covariant as classes because the pairing is shift-invariant; the representative of label (o, s) is sigma^s of the seed's |
| verification on operators | every X row commutes with every Z check, every Z row with every X check, all pairings delta, both sets 1,480 independent classes |

| Rows | Weight min / median / max | Sum |
|---|---|---:|
| Z seeds | 128 / 462 / 682 | 6,338 |
| X seeds, reduced by X checks (greedy) | 634 / 1,264 / 1,680 | 18,922 |
| X seeds before the reduction | 634 / 1,372 / 1,780 | 20,126 |
| fixed Z rows / fixed X rows | 182 / 788 / 1,224 and 182 / 546 / 1,274 | 16,110 / 14,778 |
| all 1,480 Z rows / X rows | 128 / 462 / 1,224 and 182 / 1,166 / 1,680 | 592,868 / 1,736,680 |
| header Z rows / X rows (for comparison) | 128 / 682 / 1,532 and 124 / 480 / 1,486 | 1,051,482 / 654,568 |

The Z side gets lighter than the header (sum x0.56). The X side gets heavier (sum x2.65). Given the Z basis,
each X class is fixed; only its representative can change, and a greedy pass over the X checks gains 6 %. A
lighter X side needs other Z seeds (the X duals depend on the whole Z basis); that search was not done.

### 1.1 Other seed choices (COMPUTED by `Y5b_seed_search.py`, 104 s, peak 58 MB; output `Y5b_seed_search.out.txt`)

| Strategy | Z seed sum | X seed sum | Larger side |
|---|---:|---:|---:|
| A. Z first, greedy by weight (section 1) | 6,338 | 18,922 | 18,922 |
| B. X first, greedy by weight | 16,748 | 8,186 | 16,748 |
| C. Z first, best of 6 random orders of all header Z rows | 11,058 | 16,224 | 16,224 |

Choosing seeds among the header rows moves weight between the two sides; it does not remove it. The total of
both sides stays at 25,000 to 33,000 in every trial, and the heavier side drops by at most 14 %. A real
reduction would need seeds that are not header rows (an invertible change of generators over GF(2)[Z_91],
mixing orbits); that was not tried.

## 2. Whole-orbit windows (COMPUTED (W))

The generator has a symmetry mode (a permutation of the data qubits mapping checks to checks, with its action
on the labels). For a window whose products are single labels closed under the shift, the logical-check and
frame rows of a label orbit are one seed row moved by the shift; a label orbit whose functionals have rank 1 on
the kernel gets one group-averaged invariant row (the order 91 is odd). "As families" counts one seed row per
shift orbit of rows plus 16 bytes for the family binder, and every fixed row literally.

| Window | Products | \|Q\| | Ancilla (logical checks) | Cokernel | Frame rows (in orbits) | Largest new-check weight | Part text literal / as families | Generate / certify |
|---|---:|---:|---|---:|---|---:|---|---|
| Z orbit 0 (seed weight 128) | 91 | 364 | 275 (2) | 2 | 919 (910) | 5 | 965 KB / 17 KB | 0.9 s / 12.6 s |
| Z orbit 6 (seed weight 316) | 91 | 728 | 644 (98) | 7 | 1,193 (1,183) | 52 | 2.07 MB / 36 KB | 1.0 s / 44.5 s |
| Z orbits 0-3 | 364 | 637 | 275 (2) | 2 | 647 (637) | 6 | 1.06 MB / 18 KB | 2.7 s / 20.3 s |
| Z orbits 0-15 (all free) | 1,456 | 2,548 | 1,103 (11) | 11 | 19 (0) | 10 | 5.74 MB / 83 KB | 11.8 s / 99 s |
| X orbit 0 | 91 | 4,186 | 3,116 (1,205) | 196 | 1,388 (1,365) | 539 | 14.98 MB / 223 KB | 9.5 s / 5,097 s |
| X orbits 0-3 | 364 | 4,732 | 2,934 (1,023) | 194 | 1,115 (1,092) | 483 | 13.20 MB / 199 KB | 12.5 s / 1,797 s |

Every window above is invariant under the shift (checked) and certified. Peak memory of each run is below
0.7 GB.

What the table shows:
- On the Z side, measuring more orbits at once is cheap: four orbits (364 products) cost the same ancilla as
  one, and all 1,456 free Z logicals of a block need 1,103 ancilla qubits (0.21 n). The unwanted classes are
  few (2 to 11 logical checks), as X7 3.4 predicted for whole-orbit sets.
- The family text matches the X7 estimate: 17 to 83 KB per Z part, so the 14 Z parts of the adder are of the
  order of the 0.42 MB X7 gave.
- On the X side the window covers 79 % of the block's data qubits, and the unwanted classes are many (1,205
  logical checks for one orbit). This is a consequence of the heavy X seeds, not of the construction.
- Certification time grows faster than the window: 85 minutes for one X orbit. Most of it is the all-pairs
  commutation check (A-S2). For an invariant window it suffices to check the seed rows against all rows (the
  shift is a code automorphism), a factor of up to 91; that equivariant mode of the certificate is not built.

## 3. What adoption (option O6) would need

| Item | State |
|---|---|
| the basis | built and verified (section 1); the X side is heavy |
| a declared basis in the repository | not done. The LP24 basis is imported in `FormalRV/QEC/Codes/LiftedProduct/LP24BasisImport.lean` (hash in `FormalRV/Audit/Resource/PaperInputs/components/CainXu2026Codes/LP24/AUDIT.json`); a new basis replaces that import, the code declaration of the `.qppm`/`.qec`, and with them every CainXu stage, the ladders and the installed listing |
| family rows in the `.qec` grammar | not done (decision N5); the generator already produces the seeds |
| family helpers in the staged compiler | not done; the staged-compiler owner's lane |
| a layout in which layers cover whole orbits | not done; with the program as it is whole-orbit windows hold 40 to 49 % of the adder's products, a layout made for it about 92 % (MODEL, X7 2.4) |
| the equivariant certificate | not built; needed for the X side's certification time |
| the generator's symmetry mode | built and tested (section 2) |

## 4. Recommendation

- The Z side is ready to be used as soon as a declared basis, family rows and a layout exist: small windows,
  small text, a few logical checks.
- Seed choice among header rows trades one side against the other (section 1.1). Whichever side the program
  measures in whole orbits more often should get the light seeds: X7 counts 14 Z parts and 10 X parts in the
  adder, so strategy A (light Z) is the default; a generator change over GF(2)[Z_91] is the open way to
  lighten both.
- The decision N5 (b) stays with the owner. This study does not change any program figure.
