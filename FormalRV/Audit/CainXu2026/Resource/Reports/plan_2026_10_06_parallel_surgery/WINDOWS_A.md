# Surgery windows, variant A: whole-orbit windows on the dense Logical Qubit Assignment

Date 2026-10-08. Owner decisions: "a verified [Logical Qubit Assignment] suffices" (the M8 assignment: one family,
wire w in LP24 block w / 1480 at label w mod 1480) and "A first, then measure B". Standing rule: linear time, no
enumeration of trips or instances.

## 1. Step 1 (done): which products a whole-orbit window can take

`compiler/lib/qppm_to_qec/surgery_windows.ml`, worktree commits 9d76b8f3 and 7b504b0c.

- **What it computes.** Take a loop measuring one product on wire c + a·r, for lo ≤ r < hi. In each block, the
  whole orbits it measures form an arithmetic progression of orbit indices. That progression follows from the
  loop's end points, so the work is linear in the number of blocks touched.
- **Unit test.** Equal to a brute-force oracle on 3,150 progressions.

Census of one addition at the paper point. COMPUTED by `test/surgery_windows.exe CainXu2026.qppm
CainXu2026.paper_point.inputs`, under 0.01 s.

| | w register (base 4173) | p register (base 0) |
|---|---|---|
| Products | 203,500 | 203,500 (both equal to X7b's enumeration) |
| In whole-orbit windows | 83,720 (41.1 %) | 80,717 (39.7 %) |
| In complete orbit sets (all a / 16 residues of a block) | 83,720 (41.1 %) | 57,512 (28.3 %) |

- **Distinct window shapes:** 21 (letter, first orbit, stride, orbit count); 18 with complete sets.
- **Unresolved sites:** none.
- **Why below X7b's 44.0 %.** An orbit counts here only when every one of its logicals is hit. X7b admits
  logicals that hold no data.

## 2. Step 2: the emission (QEC to QEC pass `surgery-windows`, off by default)

The pass runs on R1's `.qec` output, not inside R1, so R1 stays unchanged. Its input is a gadget copy whose loop
bases are fixed by facts: the specialisation pass's copies, carried as `requires`, which the pins read.

1. **Fission.** Take a loop `for lo <= r < hi:` whose body is a sequence of groups G1 .. Gm. A group is one
   product: alloc, prepare, merge, extract, decode, split. A frame or a `when` block is its own group. The loop
   becomes m loops, one per group, in order. This is legal when two trips touch disjoint footprints:
   - data addresses are distinct, by the gadget's `requires`;
   - a logical ancilla, a physical ancilla band, a syndrome band or a record band is affine in r, with stride at
     least its width.

   The proof is symbolic, on the strides; no trip is enumerated. Otherwise the pass does not fire.
2. **Trip ranges.** Take a fissioned loop of one unconditional two-body merge `Z[data(c + a·r)] Z[port(r)]`.
   Split it into [lo, r1) serial, then one window per block, then (r2, hi) serial. With complete orbit sets each
   block's trips are contiguous, and r1, r2 and the block boundaries follow from the arithmetic of step 1.
3. **Window statement.**

   ```
   SYS W = surgery ALL v from R1 to R2 . Z[LogicData[B][c + a*v - 1480*B]] Z[LogicalAncilla[f(v)][0]]
           on LogicData[B], ALL v from R1 to R2 . LogicalAncilla[f(v)] with ancilla[..) -> c[..)
   ```

   It is followed by `extract surgery W`, the decodes, and the split. The targets are in trip order, so the
   record of trip r is `c[wbase + r - R1]`, which is affine. Later fissioned loops that read the merge's
   per-trip record have that read rewritten to this address. A-T1 compares the expanded targets with the
   system's product rows by label, which is linear in the window's size.
4. **Bands.** The window's ancilla, syndrome and record bands are placed inside the union of its trips' own
   bands. They fit, because a window is smaller than the sum of its trips' merges. The gadget headers
   (`c:`, `ancilla:`) therefore do not change.
5. **Parts and systems.** There is one data part per shape, 18 in all, generated in symmetric mode
   (`ALL s < 91 .` rows) and certified once each. A system is a data part plus t port slots; one system per
   (shape, t).
6. **Conditional groups.** The `when` blocks of the Toffoli fix-ups stay serial, in their fissioned loops.
   Measuring them in a window would need a run-time mask per member (variant A does not do this).

### 2.1 Refinements after formalrv-89's answers and the toy compile (2026-10-08)

**Statement families (done, worktree commit 5f48d441).** `ALL v from LO to HI . ITEM` is available for a
surgery's products, its bound blocks and a split's yields. Every consumer reads them through
`Qec_ast.surgery_products` / `surgery_blocks`, so a window of t products prints in O(1) text. The certificate's
A-T1 and A-T6 are linear in t.

**R1's shape** (toy: a loop of `measure Z q[r]` on Il422, then `when c[r]: frame X q[r]`):

```
for 0 <= r < 12:
  alloc ancilla[r*17,..); prepare |+>; alloc ancilla[..)
  merged1 M = merge Z[LogicData[r/6][r%6]] with .. checks .. -> c[r*4,r*4 + 4) commuting=proved
  extract M[0][0] rounds=2 .. -> syndrome[r*12,..); decode syndrome; decode c[r*4,r*4 + 4)
  Z[LogicData[r/6][r%6]] = split M
for 0 <= r < 12:
  frame on c[r*4 + 2,r*4 + 4) X[LogicData[r/6][r%6]]
```

A product's outcome is the parity of the last `rounds` bits of the merge's record band, here
`c[r*4 + 2, r*4 + 4)`.

**Order: trip order.** The statement and the system list the products in trip order, v = r.
- Everything is then affine in v: the data label `c + a*v - k*B`, the port `LogicalAncilla[f(v)]`, and the record
  `c[sout.lo + v - R1]`. formalrv-89's port loop (form B', next step) needs f affine.
- With complete orbit sets, the window's trips are one contiguous range [R1, R2]. Trips whose label is a fixed
  class (1456 and up) fall after R2 and stay serial.
- The data part stays symmetric (`ALL s < 91 .` rows).
- The system's product rows are written out, one per product. That text is linear in the window's size but is
  paid once per shape (18 systems), not per instance.
- A read of the merge's outcome band in a later loop becomes the one-bit band `c[sout.lo + r - R1, +1)`; its
  parity is the bit. Any other read of the merge's record band makes the pass not fire on that loop.

**Bands** (89's Q2):
- The window's ancilla band is one `alloc ancilla[lo, hi)` keyed by its `with ancilla` lo, inside the replaced
  trips' ancilla space.
- The syndrome band is the window's own, after the loop's syndrome extent; it is counted by qec_extents.
- The records go in the replaced trips' record space, each written once.

**Window size.** `--opt surgery-windows` caps the products per window at T, default 4. The full-orbit windows
wait for 89's shared-unit lowering (form B'), estimated at 1 to 2 days.

## 3. Questions for the staged lowering (formalrv-89)

- Q1. Is a `surgery` statement at a symbolic block index `LogicData[B]` (B folds once the copy's pins are
  substituted) inside a gadget body accepted? It would carry an `ALL v from R1 to R2 .` target family of up to
  1,456 products and `ALL v . LogicalAncilla[f(v)]` port slots.
- Q2. Is a window band placed inside the union of the fissioned trips' bands acceptable to the staged allocation
  (single-assignment ancillas, record bands)? Or should the window get bands of its own, charged in the header?
- Q3. Fission turns one loop into m loops over the same range. Does the staged compiler's pipelining (`pack-loops`,
  `pipeline-loops`, `independent-trips`) need anything from R1 to keep the fissioned loops as fast as the fused one?

## 4. Estimate

- Step 2: 1.5 to 2 days.
- Then the window-gain trigger in the specialisation pass, the M9 compile, the VM, and the report: about 1 day.
