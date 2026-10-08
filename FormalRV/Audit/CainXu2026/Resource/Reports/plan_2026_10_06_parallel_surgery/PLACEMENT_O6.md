# Placement of program qubits on code blocks, chosen by the compiler (O6 step 4, revised)

Date 2026-10-07. Owner's answer on step 4: "The whole point of a VM is to avoid considering layout." So the
`.prog`, the `.qppm` and their Lean proofs keep their index arithmetic as written. Where a program qubit sits in
which LP24 block is a choice of the compiler, declared and checked below the program. This replaces step 4 of
`ADOPTION_O6.md` (".prog edit with Lean re-proof"). The scoping that led here: a `.prog` relayout touches about
30 Lean modules (~18k lines, ~130 theorems name the offsets), one of them shared with GE2021.

## 1. What a whole-orbit window needs from placement

In the orbit basis a block's labels are l = 16 s + o (o < 16, s < 91). A layer of single-row products is a union
of whole orbits when, inside each block, its label set is a union of residue classes mod 16 over all 91 values
of s. For the adder's layers (progressions of stride 1 to 16, X7 2.4 (c)) that holds if every region the layer
runs over starts at label 0 of its own block and the region is padded to whole blocks (an idle logical in the
padding is measured alone; it holds no data). Regions at the paper point (scoping of 2026-10-07, all
`.prog` formulas unchanged):

| Region | Program indices | Length |
|---|---|---|
| p register: acc half, addend half | [0, 2086), [2086, 4173) | 2,086 / 2,087 |
| w register: acc half, addend half | [4173, 6259), [6259, 8346) | 2,086 / 2,087 |
| adder scratch qz | [8346, 10433) | 2,087 |
| adder scratch qx: P-tree level s = 1 .. 10 | qx + n' - n'//2^(s-1) + [1, n'//2^s) | 1,042 down to 2 |
| address zone, coset registers, exponent, records, control | as declared by `cxLayout` | |

Present placement: block = p / 1480, label = p mod 1480 (dense). Proposed: about 51 blocks instead of 40.

## 2. The mechanism

A placement declaration in the `.qec` header, a list of regions with symbolic bounds in the program's
parameters:

```
placement LogicData:
  region [LO, HI) at block B          (LO, HI, B: expressions in the parameters)
  ...
  rest dense from block B0
```

- Meaning: a program index p in region i lives at block B_i + (p - LO_i) / 1456, label (p - LO_i) mod 1456. An
  index in no region is packed densely from block B0, as today. Labels 1456..1479 of a placed region's blocks are
  unused, so the regions are padded to whole blocks.
- Why a declared function and not new address formulas from R1: gadget bodies address qubits through their
  arguments (`qx + n - n//2^(s-1) + r`). Which region an address falls in is known only where the arguments
  are concrete, at the paper point. So R1 prints addresses as `place(p)`. The staged compiler evaluates them
  with the declaration, as it evaluates every other index expression at the point.
- Checks:
  - in R1 / admission: the regions are disjoint and inside the program's qubit range;
  - at the point: every region's blocks fit the block count;
  - placement is a bijection onto its image (no two program qubits share a slot).

  Placement is a renaming of qubits. The program's semantics, and every proof about it, do not change.
- Who chooses the regions: a placement pass in R1 reads the layer index sets of the gadgets that the
  `surgery-windows` pass (step 5) targets. It takes the base registers from the layout predicate of the
  program's spec (`cxLayout`) and the scratch levels from the gadget arguments. For CainXu at the paper point
  this gives the table of section 1. The pass is general, not a CainXu pass; off by default.

## 3. Lanes and order

| Piece | Lane | Size |
|---|---|---|
| `placement` declaration (syntax, admission checks), R1 printing addresses through it, the placement pass | mine | 2 days |
| the staged compiler evaluates `place(p)` at the point (one index form), block count from the declaration | formalrv-89 | their estimate (one index form) |
| the VM evaluates the same form | formalrv-70 | their estimate (one index form) |
| step 5 (the `surgery-windows` pass) uses the placed index sets | mine | 2 to 3 days, as in ADOPTION_O6 |

Steps 1-3 of `ADOPTION_O6.md` are unchanged: the basis is generated, the M8 compile is queued and the family
grammar is installed (2d52d526). Without placement, M8 also gives the serial figure on the new basis.

## 4. Decision

| # | Decision | Recommendation |
|---|---|---|
| P1 | A `placement` declaration in the `.qec`, evaluated by the staged compiler and the VM; the `.prog` untouched | yes |
| P2 | Regions padded to whole blocks; 24 fixed labels per placed block unused; about 51 blocks at the paper point (charged) | yes |
| P3 | The placement pass in R1, off by default, general | yes |

## 5. Addresses stay affine: resolved per address site (agreed 2026-10-07 with the staged-compiler and VM owners)

A chain of `IfLt` over the regions would be opaque to the staged compiler's prover (allocation separation, trip
and tiling checks would go open), and it would split VM loops at every sign change. So R1 resolves the region per
address site. It prints the existing affine form B_i + (p - LO_i) / 1456, (p - LO_i) mod 1456, with
LO_i <= p < HI_i carried as `requires`, and splits a loop at a region boundary or refuses. No new index form, and
nothing new in the VM. The block-boundary splits the VM makes are the ones dense addressing (p / 1480) already
causes.

Measured with `phase0/Y6_placement_sites.py` (COMPUTED at the paper point, the installed adder text, 13 s; output
`phase0/Y6_placement_sites.out.txt`):
- 67 LogicData address sites in the adder's gadgets;
- no site crosses a region boundary within one call, so no loop needs splitting;
- 36 sites meet different regions in different calls: `qclaPLevel` (15 of 18 sites, one region per level s),
  `qclaInitG` / `qclaInitP` / `qclaSumIn` (the p or the w register), `qclaGLevel` / `qclaCLevel` (6 of 18 each).

Each of these depends on a gadget argument that is fixed within a call (the level s, the register base), so R1
specialises such a gadget per region signature of its calls (a clone per signature; about 10 for the P levels,
times 2 registers where they differ). Each clone's addresses are affine with fixed regions.

## 6. Building it on the existing layout mechanism (first attempt, 2026-10-07)

R1 already places program wires on code families: `prepare_qec --layout FILE`, with lines
`FAMILY CODE d=D wires=[LO,HI)` and symbolic endpoints (`compiler/lib/inputs/code_layout.ml`). Each family gets
its own blocks and family-local addresses. `Clone_by_family` copies a gadget per family its calls need, and its
semantics preservation is `FormalRV/Compile/Passes/ClonePass.lean`. The staged compiler and the VM already handle
multi-family `.qec` files (the Gidney yoked layout). Placement by families therefore needs nothing new in their
lanes.

The attempt: `Resource/System/Placement/CainXu2026.layout`, one family per region of section 1 (the register
halves, `Qz`, `P1`-`P10`, `Rest`; 16 families, about 51 blocks). R1's log is
`Resource/System/Placement/r1_layout_attempt_2026_10_07.txt`. R1 refuses:
`cosetPrepFromZero` calls `hadamards` over a whole register, and a register split into two families gives that
call no single family. The finding: families must contain the footprint of every call, but the adder addresses a
register in halves while other gadgets touch it whole.

What placement needs beyond the existing mechanism (my lane):
1. segments: a family made of block-aligned segments (a register stays one family; each half, and each P level,
   starts a block inside it);
2. loop splitting at a segment boundary in R1, for whole-register gadgets (Y6: none of the adder's sites crosses
   a boundary within a call);
3. unrolling small literal loops whose calls fall in different segments (the loop over the level s, 10 trips at
   the paper point), so that each `qclaPLevel` call lies in one segment;
4. the specialisation to the paper point that 1-3 need (`--specialize`; the placed `.qec` represents that
   parameter slice, as R1 reports).

Estimate: 3 to 5 days on my side. Still nothing new for the staged compiler or the VM.

Second and third attempts (same evening):
- with every small parameter of the paper point specialised (50 `--specialize` bindings), the refusal is the
  same (`hadamards`, wire `base + ...`). Each call of `hadamards` does lie in one family (the coset preparation's
  first 38 qubits of p or w, and the exponent register in `Rest`). The gadget is not cloned because cloning by
  family runs only in the verified pass chain (`lower_passes.ml`, `Clone_by_family.apply`).
- CainXu is lowered with R1 because three of its optional passes are not in the verified chain yet: `autoccz`,
  `reset-read` and `fuse-fanout` (R1 says so in its log).

So placement by families needs one of the following:
- (i) cloning by family inside R1, a port of `Clone_by_family` to the R1 path;
- (ii) those three passes in the verified chain, after which CainXu's lowering takes the chain and its cloning.

Item (ii) also moves CainXu onto the verified chain, which is worth having in itself. Either one comes before
segments (6.1) and unrolling (6.3).

Fourth attempt (same evening): R1 ran the chain's family cloning first (an experiment; reverted, not committed).
Cloning copied the synthesis items into `Rest` but not `hadamards`. Its call sits inside
`cosetPrepFromZero(regBase)`, called with the p and the w register. `cosetPrepFromZero` itself touches several
regions (its register, and the coset registers in `Rest`), so no family holds it, and family cloning cannot
separate its two calls.

Finding. Placement by regions needs gadgets specialised by the values of the arguments that choose a region (the
register base, the level s): a copy per value, called from the matching call site. Family cloning (one copy per
family) is not enough when a gadget spans regions. The cost depends on whether those arguments are fixed at each
call site in the `.qec` text, or vary with loop trips (an addition into p or into w chosen by a loop variable).
That is the next measurement (Y7). If they vary with trips, region placement of the adder needs the loops split
by that choice, or the adder written once per register, and this route stops being cheap.

## 7. Plan after attempt 4 (owner decision 2026-10-07: continue, at-the-point specialisation in R1)

Y7 (read from the `.qppm`): `cxMultiplyAdd` calls `cxLaAt` with register base
`pBase + (wBase - pBase)·((m + pass) mod 2)`, so one call site adds into p or into w by the parity of the
multiplication index. All steps are general passes, off by default, each with a test and a refusal control:

| Piece | What | Why |
|---|---|---|
| 1. unroll by modulus | `for v < M: B(v)` with `(v + c) mod k` in a call argument becomes `for j < M/k: B(kj); ...; B(kj+k-1)` plus the remainder, in order | the register selector folds to a literal at each copy; the order of trips (multiplications do not commute) is kept |
| 2. clone by argument value | a gadget called with different literal values of the arguments that choose a region gets one copy per value | each copy's addresses lie in fixed regions |
| 3. unroll small literal loops | the level loop of the carry rounds (10 trips at the point) | each level call lies in one segment |
| 4. segments in `Code_layout` | a family made of block-aligned segments | a register stays one family; its halves and the P levels start blocks |
| 5. `surgery-windows` | whole-orbit layers become windows | the program figure |

Checkpoints: weekly, with what each piece measured. The serial baseline M8 is independent of all of this.

### 7.1 Piece 1 in detail: specialisation by residue (`--opt split-residues`, QPPM -> QPPM)

In CainXu the residue is chosen two calls away from the loop. `cxModExp` loops over m and calls
`cxMultiplication(.., m, ..)`, which passes m to `cxMultiplyAdd`, where `(m + pass) mod 2` chooses the register.
The pass:
1. Sites: in a gadget g, a term `e mod k` (k literal, 2 <= k <= 8) whose dividend is a natural polynomial
   (`+`, `*`, literals, variables; no truncated subtraction) in a formal x of g.
2. Upward: a call `g(.., a, ..)` in h, whose argument a for x is a polynomial in a formal y of h, makes y a site
   of h with the same k. If a is in a loop variable v of h, the loop over v is the one to unroll.
3. Loop: `for v in [lo, hi): B` becomes `for j < (hi - lo) / k: B[v := lo + k j]; ..; B[v := lo + k j + k - 1]`
   followed by the tail `for t < (hi - lo) mod k: B[v := lo + k ((hi - lo) / k) + t]`. The trips keep their order,
   because the multiplications do not commute. The tail calls the unspecialised gadget.
4. Clones: a call whose argument for x has a known residue r (a = k a' + r as polynomials) calls `g__x_r` with
   a'. The clone is g with x := k x' + r, its `requires` instantiated by the same substitution, and every
   `e mod k` reduced on the polynomial (coefficients mod k). Clones of clones follow down the chain until the
   residue folds to a literal.
5. Semantics: unrolling in order, and substituting a formal by an expression equal to the actual argument, are
   identities. Each rewrite is checked by the existing admission (`Qppm_admission`) and by a test that compares
   the program's resource census before and after.

The census comparison covers operations, records and qubits. The register choice is then a literal at each
`cxLaAt` call, and piece 2 (clone by value) places the adder per register.

### 7.2 Status, 2026-10-08 night

- Piece 1, `split-residues`, is built and tested (4044b7a4). Its test checks the same traces as the source on a
  shared interpreter. On CainXu it unrolls `cxModExp`'s loop by 2, and the four `cxMultiplyAdd` copies call
  `cxLaAt` with `pBase` or `wBase` literally. R1 accepts the program in 22 s.
- Piece 2, first form (`clone-by-value`: a copy for every closed argument of a formal that reaches an
  address), failed:
  - the first run, without a budget, reached 27 GB before I killed it (no other session's job was lost);
  - with budgets it refuses cleanly at 256 copies, in `unaryQROMSegCoh` (the address zone).
  A copy must be made only where the values put the gadget's addresses, through its whole call subtree, in
  different layout families. That holds for the register of `cxLaAt` (p or w) and the level of
  `qclaPLevel`; the address zone stays in `Rest`. That criterion needs family resolution, by
  `Code_layout.resolve` under the program's `requires`, of each copy's subtree inside the pass. It is the next
  step.
- The surgery certificate is about 17 times faster on LP24: the largest window takes 34 s instead of 584 s
  (6f131cce).
