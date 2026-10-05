# The first loop leaves an unvented readout phase: the coherent rows above `gLoop1` are false as transcribed (2026-09-15)

`gApproxModexp` is the last Gidney2025 unit without an implementation theorem. Sizing it exposed
that it cannot be proved, and neither can `gOnePrime` or `gPrimes` as coherent rows, because the
transcribed circuit never corrects the phases its first loop leaves behind. This note records the
compiled evidence, the argument, and the repair options. No source was edited.

## The compiled evidence

`Gidney2025/HoareLoop1Coherent.lean` (one module, registered in `Audit/Hoare.lean`) proves the
exact channel of the lowered parsed `gLoop1` body on every superposition of labels of the row's
shape (`command_eval`; `parsed_body_eval` binds it to the parsed body through the existing
`HoareLoop1Lowering.body_lower`). Every leaf is a maintained channel theorem: the copy
(`HoareTailWindow.copy_family`), the ANF lookup (`HoareLookupCoherent.lookup_superposition`),
the measured adder (`HoareAddNoCarryCoherent.addNoCarry_superposition`) and the X-basis readout
of the lookup register (`HoareXReadoutInstrument.chain_family`).

After `n` windows the state is

```
(1/2)^{n (lk + D - 1)} · mix (lookup and adder records of the windows < n)
  ( (1/2)^{D n} · Σ_{M < 2^{D n}}  |ψ_M⟩⟨ψ_M| ),
|ψ_M⟩ = Σ_x α_x · Π_{i<n} sgn(m_i, tv_i(y_x)) · |lab n M x⟩
```

where `m_i` is window `i`'s readout word inside `M`, `tv_i(y)` is the window's lookup word
(the ANF fold of the table cube at `tOff + i·2^w1` at the exponent slice), and
`sgn(m, a) = (-1)^{popcount(m ∧ a)}` (`window_eval`, `pass_eval`). The label `lab n M x` carries
the exponent word unchanged, the no-carry sum of the lookup words on rail 1, clean rails 0 and 2,
a clean address and product workspace, the readout records holding their words, and the caller's
spectators elsewhere.

The sign is what an X-basis measurement of a register reading `a` with outcome `m` leaves. The
record `m_i` is uniform and is never read again by anything in the transcribed circuit, so the
exponent register's branches are averaged over it: `sgn_sum` proves
`Σ_{m < 2^D} sgn(m, a) = 2^D` if the low `D` bits of `a` are zero and `0` otherwise, i.e. every
cross term between two exponents whose window words differ vanishes.

## Why the coherent rows above are false

`spec gOnePrime`, `spec gPrimes`, `spec gApproxModexp` and `spec gidney2025` all end in a pure
`Σ z y … α(…) |…⟩` family up to the forgotten record wires. `gOnePrime`'s body starts with
`gLoop1`; its other five callees avoid the exponent register and `gLoop1`'s record band, so the
marginal on those wires after `gOnePrime` is the marginal after the first loop, and that marginal
is `Σ_M 2^{-Dn} |ψ_M⟩⟨ψ_M|` with `M`-dependent relative phases on the exponent branches. Such a
mixture is not a pure family unless every window word is constant on the family's support. The
row's own `requires` pins the window tables to `lookup1(P, mx, D, w1, i, j, ·)`, the discrete-log
differences `dAtEH − dPrevEH` of the paper, which are not constant. So the `ensures` of every unit
from `gOnePrime` up fails on any two-term exponent family whose window words differ, i.e. for
every genuine instance.

This is the source's own "⚠⚠⚠ OPEN FINDING — THIS VENT IS MISAIMED ON BOTH HALVES" at
`tailAfterPrimes` (`Gidney2025.prog`, the comment above `gQftStage`): the paper resolves the
`(|P|+1)·W1` X-basis lookup releases of `loop1` with one deferred phaseup per window keyed by the
runtime table `loop1_vent[j]`; the transcription keys its phase flips on the Z-band of the dlog
delete (which the law `dlogAfter(P+1, y) = 0` forces to read zero, so the `when` never fires) and
on prime zero's cube only. The first loop's own records `c[cb + j·(2^w1 − w1 + 2D − 2) +
2^w1 − w1 − 1 + D − 1 + b]` are written and never read (grep of every `when c[…]` in the file).

## What kind of bug this is

A transcription defect of the circuit body, not of the spec text and not of the paper. The paper
(`detailed_example_code.py:94-96`, `qpu.z(loop1_vent[j, Q_k])`) accumulates the vent classically
over all passes and applies it once per window at the end. That runtime table has no counterpart
in the `.prog` language, whose `Tbar` is a static array, so a faithful transcription of the
deferred vent is not expressible as written. Three repairs are on the table:

- **A. Vent before release, inside `gLoop1`'s window (recommended).** Keep the power-product tree
  alive across the adder and the readout: `copy ; powerProduct ; table CXs ; adder ; mxDescending ;
  for b < D: when c[own readout record b]: Z on every product wire `S` with bit `b` of the cube's
  entry set ; powerProductRelease ; uncopy`. The phase lookup with the full one-hot tree is a row
  of single-qubit `Z`s, so the Toffoli count is unchanged and the record band is unchanged; only
  the Clifford column of `gLoop1` (and every sum above it) grows, and the tail's misaimed vent loop
  becomes dead and should go (which shrinks `cWidthApprox` by the tail's release records). The
  coherent row of `gLoop1` then becomes true and statable (`∀α`, as `lookupPP`'s is), and
  `gOnePrime`, `gPrimes`, `gApproxModexp` become provable from coherent callee rows.
- **B. A correctly aimed deferred vent in the tail.** For every window `j`, every pass `i ≤ P` and
  every bit `b`: `when c[pass i's readout record (j, b)]: maskedPhaseFlips(…, cube(i, j, b))`.
  Clifford-only extra cost, the paper's Toffoli tally kept. But the intermediate units keep a
  record-correlated phase on the exponent register, which the spec language cannot state as an
  `ensures` (a classical mixture over records with branch phases is neither a pure family nor a
  pure family up to forgotten wires), so `gOnePrime` and `gPrimes` could only carry per-basis rows
  and `gApproxModexp`'s coherent row would have to be proved from channel theorems of the whole
  body, never from its callees' rows. It also needs the checker to admit a `when` on a slot another
  unit measured.
- **C. Vent at the end of each `gOnePrime`.** Recompute the two half trees per window per prime
  and flip; coherent rows all true, but `P·W1` extra tree pairs of Toffolis beyond the paper.

A is the only option that keeps both the paper's Toffoli count and the recursive-contract
discipline. It is a circuit edit that invalidates the twenty `HoareLoop1*` cells modules, the
tail row and every band spelling above them, and changes the Clifford resource lines; it is the
owner's decision and was not applied here.

## What this leaves, honestly

- `gQftMeasure` (the readout) and every Gidney2025 row below the six loops stay proved.
- `gLoop1`'s per-basis row stays true and proved (phases are global on a basis state).
- `gOnePrime`, `gPrimes`, `gApproxModexp` and the program row are not provable as transcribed;
  `gOnePrime` was already only a premise of the theorems that consume it. The chain above the
  first loop is blocked by the circuit, not by proof effort.
- After repair A, `HoareLoop1Coherent` is the first half of the coherent `gLoop1` row: the same
  lemma chain with the vent's `Z`s cancelling `sgn(m_i, tv_i)` branch by branch.

**Validation.** `lake --no-cache build FormalRV.Audit.Hoare` **4686 jobs, verified**, 1260 frozen inputs, 6 clean checks and 3 dependency gates all found accepting in the build log (`tmp/l1coh-validation.json`, log `tmp/l1coh-aggregate.log`); no source byte changed. The implementation census of the `gQftMeasure` checkpoint earlier today (`tmp/impl-census-report-qft.json`) stands: no row statement changed.

## Repair A applied (2026-09-15, later the same day)

The user chose A ("it is not our duty to construct the table for the author"). The `.prog`
edit (`gLoop1` only; before-copy `tmp/Gidney2025.prog.before_loop1vent`):

```
for 0 ≤ j < W1:
  cxCascade(min(w1, m - j*w1), 1, expBase+j*w1, 1, addrBase) @ id()
  powerProduct(w1, addrBase, ppBase) @ id()
  for 0 ≤ S < 2^w1: for 0 ≤ jOut < D:              # the ANF table, inlined
    if (Tanf[tOff + j*2^w1 + S] >> jOut) % 2 = 1: CX(ppBase+S, dlogBase + 3*jOut)
  gidneyAddNoCarry(D, cb + j*stride) @ shift(dlogBase)
  mxDescending(D, dlogBase, 3, cb + j*stride + D - 1) @ id()
  for 0 ≤ b < D: when c[cb + j*stride + D - 1 + b]:  # the vent, on the live tree
    for 0 ≤ S < 2^w1: if (Tanf[tOff + j*2^w1 + S] >> b) % 2 = 1: Z(ppBase+S)
  powerProductRelease(w1, addrBase, ppBase, cb + j*stride + 2*D - 1) @ id()
  cxCascade(min(w1, m - j*w1), 1, expBase+j*w1, 1, addrBase) @ id()
```

with `stride = 2^w1 - w1 + 2*D - 2` unchanged (the sub-bands are now in the TIME order the
checker demands: adder `D-1`, readout `D`, release `2^w1-w1-1`), zero extra Toffolis, and
`cliffL1` extended by one Clifford per table `CX` (the `Z`s). The spec of `gLoop1` became the
coherent `∀ i < P + 1 . ∀α .` row over `Σ y < 2^m . Σ x0 < 2^D . α(y + 2^m·x0) · |…⟩`, with the
same `requires`.

**The proof.** `HoareLoop1Coherent` (rewritten; v1 kept at `tmp/HoareLoop1Coherent.lean.v1`)
runs the same stage-label development with the vent as a diagonal `Z` row under each readout
record: `zph_eq` reads the vent's sign on the live one-hot tree as bit `b` of the ANF word
(`TableLoop.tblAcc_eq_anfFold_bit`), `phase_cancel` multiplies it against the readout's
`(-1)^popcount(m ∧ a)` to `1` branch by branch, `sum_branch_mix` turns the readout branches into the
record mixture, and `window_eval`/`command_eval` give the clean channel
`state j ↦ (1/2)^stride · mix(records)(state (j+1))`. `HoareLoop1Contract` binds it to the parsed
row (`parsed_contract`: `Block` under the parsed `i`/`α` binders at the parsed body, fuel `G+27`),
via the family density of the parsed double sum (`family_density`), the source's `pyLoop1` as the
dlog rail through the parsed table law (`dl_eq_accumulator`, from
`HoareLoop1LookupAgreement.table_agreement`), and `forgetRest_normalized_mix` for the records.
`command_cells` is the same channel at a single label — the basis cells triple — and the tail
row (`HoareTailRow`) now consumes it (its §4 lowers the eight-statement window at the substituted
body; `loop1_command_avoids` is the row's own `command_avoids_above`). The five per-basis Loop1
modules (`HoareLoop1FramedUpdate`, `Handoff`, `Invariant`, `AdderReadout`,
`LookupAdderReadout`) and `HoareLoop1Frame` §2 are removed (copies in `tmp/obsolete_loop1/`);
the adder avoidance lemmas moved to `HoareAddNoCarryAvoids` so that `HoareAddNoCarryCoherent` no
longer imports the tail row.

**Resource lane.** `Resource/Qft.lean`: `l1Trip.cliff` gains `cxTableN w1 D (tv + j·2^w1) tb`
and `gLoop1_elab_cost` prices the eight statements (fuel `f+24`); the tail's witness Cliffords
118 → 126 and 94 → 102; `ResourceWitness` 182813 → 179547 (etc.) — the latter also absorbs the
earlier `cliffCmp` re-pricing (13n−3 → 11n−3) already in the dirty tree, which had left the
witness stale.

**What is left.** The tail's misaimed vent loop is now dead code (kept in the source, not
reasoned about). `gOnePrime`'s coherent row needs coherent (pair-level) rows for the other five
loops — those rows are per-basis today; then `gPrimes`, `gApproxModexp`, the program.

**Validation.** `scripts/build/build_hoare.py --source-directory FormalRV/Audit/Gidney2025` (fresh source bindings, `lake --no-cache build FormalRV.Audit.Hoare`) built everything but the `gQftMeasure` chain (a stale `open` of the moved adder-avoidance lemmas in five consumers, repointed), and the incremental `lake build FormalRV.Audit.Hoare` on top of it (`tmp/l1vent-supplement.log`) **completed 4683 jobs, verified**; 1257 frozen inputs, 122 clean checks and 65 dependency gates all found accepting in the build log (`tmp/l1vent-validation.json`, log `tmp/l1vent-aggregate.log`); one source byte change, `Gidney2025.prog` (sha256 `a6bd48e7da9b…` → `1cf689710056…`). Fresh census (`tmp/impl-census-report-l1vent.json`): Gidney2025 49 spec rows, 48 with an implementation theorem, without one: ['gApproxModexp']; `gLoop1` is body-bound by `HoareLoop1Contract.parsed_contract` and call-bound by `HoareLoop1CallContract.parsed_contract` (the call-form module was built incrementally on top of the aggregate: `tmp/l1vent-supplement.log`, 4683 jobs).

## Spectator scope (2026-09-16)

A ket assertion is `satisfiesKetStab`: equal AFTER `forgetRest` of the wires it does not name. A coherent row that names only its own bands therefore demands that the named band's marginal be the PURE prepared state, and cannot be applied where a coherent parent entangles those registers with the rest of the machine — which `gOnePrime`'s family `α(z + 2^dim*(y + 2^m*a))` does. `spec gLoop1` now carries full spectator scope: `Σ z < 2^dim` with `|z⟩_q[0, expBase)` and five `|z >> lo⟩_q[lo, hi)` slices between the bands, every wire named, the ensures forgetting the record band only. `HoareLoop1Contract` was re-proved on that family (the label is the coherent lane's `lab` at the spectator background; the writers' pointwise `if` normal form is closed by a fourteen-way region split with `omega` discharging every condition), the bridge `cells_of_block` takes the basis input's own spectator bits, and the tail row consumes the row through it. Validation: 4683 jobs, verified (`tmp/spect-validation.json`); census `tmp/impl-census-report-spect.json`.
