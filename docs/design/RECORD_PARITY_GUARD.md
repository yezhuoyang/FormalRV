# Record-parity guard: design for canonical adoption

## Status (2026-09-29)

**Unparked.** On 2026-09-29 the user approved the XOR-combined unlookup and asked for every open
gap to be closed, so the Lean side and the GE2021 source change are going ahead.

- **Lean infrastructure: installed 2026-09-29 18:27.** The scripts are in `compiler/_scratch/parity_lean`
  (patch scripts `p27`–`p60`, hash-checked `install.py`): 126 patched files and 3 new modules; the
  pre-install copies are in `pre_install_backup/`. Before the install, a scratch mirror compiled the
  critical path (622 modules) and the wider affected set (1,090 modules), with no new failure.
  - A kernel check (`test/GeArtifact.lean`) reproduces a parity GE2021 `.qppm` from its `.prog`
    by `qppm_kernel_rfl`, using only the axioms [propext, Classical.choice, Quot.sound].
  - `Circ.cifPar` carries every structural arm and uses the involutive per-record lowering of
    §7. The lowering is pinned by `toBaseCom_cifPar_foldl` and `Circ.toBaseCom_of_parBody`.
  - The `.qppm` `parity` step (`parityC`) is a classical leaf. It is grounded as one parity
    wire that each selected record flips, and the body is guarded on that wire.
  - The ground form and the per-record form are linked by `parity_capsule`
    (`Descent/Passes/ObsParity.lean`), which rests on the involution lemmas in
    `ParityInvolution.lean`. `GP.parity` (`GroundParity.lean`) and `condPar_sound`
    (`GroundSound.lean`) carry this through the pass chain.
  - Admission (`GroundAdmit`) accepts a parity body that is one X, CX or CZ on wires distinct
    from the records and from the parity wire.
- **GE2021 source change: one combined switch, owned by the GE2021 semantics session
  (formalrv-3c).** The §3 edit (`compiler/_scratch/unlookup/apply_parity_canonical.py`,
  additive: `maskedPhaseFlips` stays) is staged together with the one-address-zone layout edit.
  The switch lands with its re-proved rows, after the Lean install.
- **Measured in scratch, provisional:** 18.4 days with parity, 17.5 days with `--opt grid-layers`
  as well (`DECLARED_TRIP_CLOCKS.md`). Both runs used the uniform streamed-decode rule, so they
  are to be rerun under `STREAMED_DECODE.md`.

## Earlier status (2026-09-26, superseded)

**Owner decision (2026-09-27): no inlining, no implicit caller records.** A
callee never reads its caller's state, and neither the caller nor the compiler
supplies it implicitly. The §5.2 call-site expansion (`record_imports.ml`) and
the source inliner it used have been removed. Inferred import formals (§5.2
design) and inferred imports in the Lean parser are excluded for the same reason.
A record read no writer in its unit accounts for reads the source record register
instead (`compiler/README.md`), which the target keeps and every write stores, so
no caller supplies anything and no source syntax was needed.

**Compiler and VM: implemented.** The canonical compiler supports the guard
from `.prog` through SysProg; the caller-record import of §5.2 is withdrawn. The
canonical OCaml resource VM accepts the `parity` instruction, and so does the
literal VM (`ftq_vm/sysprog.py`, 2026-09-27). Both are tested (§8). No canonical program uses the guard yet.

**GE2021 source and Lean: parked, by the owner's decision.**

- Lean needs a new `Circ` constructor (§7). The parity form cannot be a
  derived form, because spec costs are exact equalities with `costN?`. A
  derived form built from `forRange`, `ite` and `cif` charges the body once
  per selected record. That makes the count depend on the table, and the form
  is then the existing per-bit program.
- The constructor needs arms at 339 match sites in 87 files. Nine of those files
  are in other papers' audit folders, and about twenty semantic-bridge files
  need real proof cases.
- The gain is limited. At the paper-shared scale, the unlookup is 3.7 s of a
  29 s lookup-add step, and parity removes most of that. The remaining gap to
  the paper is about 500×, and it is dominated by the merge model.

So `GE2021.shared.prog` keeps its per-bit unlookup, and Lean is unchanged.
The parity unlookup is a disclosed deviation used only in scratch. No proof
covers it. The adoption order below still applies if this work resumes:

1. these designs;
2. the user's approval;
3. implementation;
4. the GE2021 semantics session re-proving `maskedPhaseParity`,
   `ge2021UnlookPhaseup`, `ge2021Unlookup` and the top row.

## 1. Purpose

GE2021's unlookup (`ge2021UnlookPhaseup`) measures `W` output qubits. For each
outcome bit `i` that is 1, it calls `maskedPhaseFlips`, which applies
`CZ(ppLow + mL, ppHigh + mH)` for every cell whose table bit
`t_i(mL, mH) = bit(Tbar[tOff·(W·2^kL) + i·2^kL + mL], mH)` is 1. The cost is
up to `W · 2^kL · 2^kH` CZs.

The CZs are diagonal, commute with one another, and square to the identity.
They also act on wires disjoint from the measured ones. So the whole product is
one pass over the grid, applying `CZ` exactly when `⊕_i (c_i ∧ t_i(mL, mH))` is
1. That is at most `2^kL · 2^kH` CZs, a factor of up to `W` fewer.

The owner approved record parity as a language addition. The construct is the
guard `when ⊕ i < n . (c[e(i)] ∧ P(i)): body`.

## 2. Source language (`.prog`)

```
when ⊕ i < n . (c[e(i)] ∧ P(i)):
  body
```

- `i` is bound in `e` and `P` only; it must not shadow an enclosing binder.
- `c[e(i)]` for `i < n` are records written before the guard in program
  order, by this unit or, via §5.2, by its caller.
- `P` is a positive, record-free predicate: parameters, tables, binders.
- `body` is restricted to an involution (`body; body` is the identity). The
  admitted forms are a single `X`, `Z`, `CX` or `CZ`, which is all GE2021 needs.
  Wider forms can be admitted later, with a proof.
- Meaning: run `body` once iff `⊕_{i<n} (value(c[e(i)]) ∧ P(i)) = 1`.
- Counting rule: like every `when`, the body is charged unconditionally; the
  parity itself costs nothing.

Scratch: `prog.ml` `CCifPar`, `parse_parity_guard`; `progc.ml` and
`ctrl_elim.ml` arms.

## 3. GE2021 source change

Gadget bodies, as reviewed with the GE2021 semantics session:

```
gadget ge2021UnlookPhaseup[q: cb, c: cb + W](W, posBase, posStride, segLen, segStride,
                                              kL, kH, ppLow, ppHigh, tOff, cb):
  for 0 ≤ i < W:
    H((posBase + segStride*(i//segLen) + posStride*(i%segLen)))
    measure (posBase + segStride*(i//segLen) + posStride*(i%segLen)) ↦ c[cb + i]
    when c[cb + i]:
      X((posBase + segStride*(i//segLen) + posStride*(i%segLen)))
  maskedPhaseParity(W, kL, kH, ppLow, ppHigh, tOff, cb) @ id()

gadget maskedPhaseParity[q: cb, c: cb + W](W, kL, kH, ppLow, ppHigh, tOff, cb):
  for 0 ≤ mL < 2^kL:
    for 0 ≤ mH < 2^kH:
      when ⊕ i < W . (c[cb + i] ∧ (Tbar[tOff*(W*2^kL) + i*2^kL + mL] >> mH) % 2 = 1):
        CZ(ppLow + mL, ppHigh + mH)
```

Spec, in the reviewed and corrected form (GE2021 semantics session,
2026-09-26). Lean lowers `when c[k]: B` to `Com.meas k B' cskip`, which
measures the record wire and so dephases the record band. A row over all `z`
that reads the records from `z` would be false for inputs coherent across
record values.

The row therefore fixes the records to a basis value `r` inside the word:

- `r` is a binder, not a `given`; re-measuring the band changes nothing.
- The caller's records are classical after its own measurements, so
  `ge2021UnlookPhaseup` applies this row branch by branch over the mixture on
  `r`.

```
define parityPhase(W, kL, kH, ppLow, ppHigh, tOff, r, z) = Σ i < W . bit(r, i)*maskedPhase(kL, kH, ppLow, ppHigh, tOff*(W*2^kL) + i*2^kL, z)

spec maskedPhaseParity:
  ∀ r < 2^W . ∀α .
    requires  ppLow + 2^kL ≤ ppHigh  ∧  ppHigh + 2^kH ≤ cb  ∧  cb + W ≤ dim
    assumes   {{ Σ z < 2^dim . α(z) * |setReg(z, cb, W, r)⟩_q[0, dim) }}
    ensures   {{ Σ z < 2^dim . α(z)
                   * ((-1)^(parityPhase(W, kL, kH, ppLow, ppHigh, tOff, r, z))
                      * |setReg(z, cb, W, r)⟩_q[0, dim)) }}
    outcomes  none
    resource  { toffoli: 0, t: 0, clifford: 3*2^kL*2^kH, rot: 0, meas: 0 }
```

- `ge2021UnlookPhaseup` keeps its requires, assumes, ensures and outcomes.
- Its resource `clifford` becomes `2*W + 3*2^kL*2^kH`, down from
  `2*W + 3*Σ_i czMasked(...)`.
- The outcome-dependent CZ count
  `czParity = Σ_{mL,mH} (Σ_i bit(r,i)·t_i(mL,mH)) % 2` belongs in reports only:
  a resource clause cannot depend on record values.

## 4. `.qppm`: the `parity` step (ppmc)

ppmc lowers the guard to a classical step writing a fresh outcome slot,
followed by an ordinary `when` on that slot:

```
parity m[d] <- ⊕ i < n . (c[e(i)] ∧ P(i))
when m[d]:
  <lowered body>
```

Checks:

- **Admission.** `m[d]` is fresh and written once; every `c[e(i)]` is a read;
  `P` reads no record.
- **Effects and footprint.** The step reads the family `{c[e(i)] : i < n}`
  and writes `m[d]`. It has no quantum effect.
- **Scope and hygiene.** `i` is local to the step; inlining substitutes
  through it like any binder.
- **Counts.** Zero. The `when` charges its body unconditionally, as today.
- **Lean export.** The step is exported with its binder, count, source family,
  predicate and destination.

Scratch: `qppm_ast.ml` `ParityC`, and the matching arms in `ppmc.ml`,
`qppm_parse.ml`, `qppm_admission.ml`, `qppm_effects.ml`,
`qppm_record_footprint.ml`, `qppm_scope.ml`, `qppm_hygiene.ml`,
`qppm_inline.ml` and `lean_export.ml`.
ppmc output is byte-identical on programs without the guard.

## 5. R1 (`.qppm` → `.qec`)

### 5.1 The step

The `parity` step becomes the `.qec` statement

```
parity c[d, d+1) <- ⊕ i < n . (sel(i) ∧ mask(i))
```

- `sel(i)` is the record selector of `c[e(i)]`, a band whose decoded parity is
  the outcome.
- `mask` is `P` as a 0/1 index expression.
- R1 allocates one record bit and binds `m[d]` to it, so the following `when`
  resolves as usual.
- A family must resolve to a per-trip band: one loop export whose band is
  affine in `i`. Otherwise R1 refuses by name.

Scratch: `rules1.ml` `ParityC` arm; `qec_ast.ml` `ParityRec`; `.qec` text in
`qec_print.ml` and `qec_text_input.ml`.

### 5.2 Caller-record import (withdrawn, 2026-09-27)

Withdrawn by the owner's decision above: both the inferred formals and the
call-site expansion make the caller supply the callee's input implicitly. What
follows is the record of the withdrawn design.

**Today.** R1 exports a callee's written records to its caller (`c_exports`).
A read inside a callee of a record its caller wrote cannot be resolved:

- the callee's body is lowered once, independently of its call sites;
- such reads get a raw pass-through selector and are counted in
  `drops.outcome_slot`, i.e. treated as defects.

The scratch candidate therefore inlines the grid into `ge2021UnlookPhaseup`,
labelled "scratch-only deviation, not proof-covered".

**Design.**

- **Callee side.**
  - A record read with no writer in the callee, inside the callee's declared
    record extent (`c:` header), is an *import*.
  - Reads of the same affine family `c[e(i)]` share one import, and each
    import adds three idx formals `imp_base`, `imp_stride` and `imp_width`.
  - The read `c[e(i)]` becomes
    `SelBits(CRec, [imp_base + imp_stride·(e(i) − e₀), + imp_width), Import)`,
    where `e₀` is the family's first index.
  - `Import` marks the band as caller-frame absolute, so R2 does not rebase it
    by the callee's record base.
  - A read outside the declared extent, or with no affine family, is refused
    by name.
- **Caller side,** at each call.
  - Instantiate the import's range `[e₀, e₀ + n)` with the actual arguments.
  - Resolve it in the caller's last-writer map (`c_exports`, then `c_slots`)
    to one export with an affine per-trip band `(base, stride, width)`.
  - Pass `base + stride·(e₀ − origin)`, `stride` and `width` as the extra
    arguments; R2 relocates the base by the caller's own record base.
  - If the caller has no writer but the range lies in its own import, pass
    its import formals through (chained import).
  - Otherwise refuse by name.
- **Checks.**
  - Every index of the range has a writer before the call. Symbolic coverage
    that cannot be proved is kept as an obligation, as for fused-operand
    separations.
  - The callee writes no bit of an imported band, checked with the record
    footprint.
  - One width per import.
- **R2 and SysProg.** Imported bands are ordinary absolute record reads.
  Records are single-assignment, and the VM already checks read-after-write on
  absolute indices.
- **Effect on GE2021.** The `.qec` of the canonical call form is the scratch
  inline form, split at the call boundary: the same operations, so the same
  resources.

**As implemented (2026-09-26): expansion at the call site, not new formals.**

- **What was built.** Tracing records across calls showed the formal-based
  import above to be invasive: `Call_summary`'s fixed formal roles, four
  positional argument shifts, SysProg export rebasing, loop shifts of call
  arguments (which carry no depth), and several checkers. The canonical
  compiler instead reaches the same `.qec` by expanding each importing gadget at
  its call sites before R1 lowers.
  - This uses the existing hygienic source-level inliner (`Qppm_inline`).
  - It runs in `Rules1.compile`, so `prepare_qec` and the export tools agree.
  - It is implemented in `compiler/lib/record_imports.ml`.
- **What is selected.** A gadget is expanded only when its body contains a
  record-parity step, reads `c`, and writes no `c`. This is narrow on purpose:
  every program without the construct lowers byte-identically.
- **The checks carry over.**
  - A read whose writer is not before the call stays unresolved, and the
    pipeline refuses it.
  - A callee that writes `c` is not an import.
  - A second write of a slot is refused by the single-assignment checks.
- **Cost.** The QEC and SysProg listings lose the callee's gadget boundary.
  The operations and resources are those of the call form. The formal-based
  import remains a possible refinement.
- **Test.** `test/record_import.ml`.

## 6. R2, SysProg and VM

- R2 lowers `ParityRec` to the SysProg classical op
  `parity bits=N ⊕ i < n . (c[band(i)] ∧ mask)`:
  - it reads the family's hull and writes one record bit;
  - its duration is the Pauli-frame update latency;
  - there are no quantum operands.
- The VM (scratch v32, validated by the differential check and the unit
  modules) accepts this as the only non-measurement instruction that writes a
  record, exactly one bit. Traffic counts the bits read plus the one written.

Scratch: `rules2.ml` `ParityRec` arm and `hold_of`, `sys_ast.ml`
`ParityRecord`, `sys_scope.ml`; VM patch `vm_v32.py`.

**As implemented** in the canonical OCaml resource VM
(`ftq_vm/ocaml/resource_vm.ml`, which the paper-scale audits use):

- `bits=N` is required, and `N` must be positive and at most the read hull.
- The instruction writes exactly one record bit.
- Refusals carry the code `PARITY`.
- The test is `ftq_vm/test_ocaml_record_parity.py`. It checks timing, peak and
  record traffic on a small case. It also checks that the traffic is charged
  against the record bandwidth, and it covers four refusals.

The Python reference VM (`ftq_vm/sysprog.py`) runs small hand-written cases
only. It does not accept `parity`.

## 7. Lean: `Circ` and `BaseCom`

`BaseCom` has no classical computation. A record is a wire: `measure q c` flips
wire `c` on outcome 1, and `cif c b` lowers to `Com.meas c b' cskip`.

**Proposed lowering**, for an involutive body `B`:

```
cifPar i n e P B  ↦  seq over i < n with P(i) of  (cif e(i) B)
                  =  Com.meas e(i₀) B' cskip ; … ; Com.meas e(i_k) B' cskip
```

- **Correctness.** `B² = I` gives `B^(⊕ᵢ rᵢ·Pᵢ) = Πᵢ B^(rᵢ·Pᵢ)`: the guarded
  body runs an odd number of times exactly when the parity is 1.
- **Size.** Linear, with no fresh wire.
- **Proof structure.** The grid's pair action is a product of record-controlled
  CZ factors, i.e. the existing per-bit structure reordered, so it is
  analogous to `mpf_pairAction`.

**Decision** (reviewed by the GE2021 semantics session, 2026-09-26).

- Lean uses the involutive per-record lowering above. It has the same record
  semantics as the existing `cif`, and its pair action is the per-bit grid, so
  the proof stays close to `mpf_pairAction`.
- ppmc and the compiler keep the single parity record of §4 and §5.1; the one
  lemma above links the two.
- The fresh-wire alternative (a CX parity onto a new zero record wire, then
  `cif`) is not adopted: it would add a wire to the full-state word.

**Requirements on the Lean side.**

1. **Cost.** The `Circ`-level cost of the new constructor charges `B` once,
   unconditionally. That matches ppmc's single parity record and the spec's
   `3*2^kL*2^kH`. The `BaseCom` lowering is for semantics only, and resource
   counting must not count the unrolled `cif`s.
2. **Structural arms.** The constructor gets every structural arm the existing
   `cif` has: elaboration (`substE`, `isGround`, depth), `EmbedIsAMap`,
   `reverse`, `comReady`, `basisDefined` and the rest.
3. **Pinned lowering.** A Lean check states that `cifPar` over an involutive
   `B` lowers to the same `BaseCom` as the per-record sequence, by `rfl` or by
   a lemma. This pins both the semantics and the link to the single-record
   form.

Proofs of the GE2021 rows remain with the GE2021 semantics session.

### 7.1 Elaboration keeps an admitted parity as one node (2026-09-30)

**Defect (found by formalrv-3c).** Requirement 1 held for `costN?` on a source `cifPar`, but
`elabAt` unrolled every parity into its per-record `cif` chain. Every resource proof reads the cost
of the *elaborated* program, so it charged the body once per selected record: a table-dependent
count for an operation the compiler emits once.

**Fix (user-approved, 2026-09-29).** `Circ.instantiate` keeps a parity whose body is a parity leaf
that does not read the binder (`parKeeps v b := Circ.parBody b && v ∉ b.freeVars []`, exactly the
bodies the surface admits) as one ground node. It has these parts:

- a literal count;
- the record index and the 0/1 selection as literal tables over the binder
  (`GExpr.parTable`, an `ifLt` chain);
- the body elaborated once.

Any other parity still unrolls. `isGround` accepts exactly the node that elaboration builds, and
`costN?` then charges the body once on the elaborated program too.

- `elab_cifPar` has an if-form. It comes with `elab_cifPar_keep` (for `parKeeps v b = true`) and
  `elab_cifPar_unroll` (for `false`).
- Lemmas in `Elab.lean`:
  - reading the tables back: `parTable_read`, `parSel_read`;
  - taking a ground node apart: `isGround_cifPar_parts`;
  - substitution: `substE_of_isGround_cifPar`, and `parKeeps_substE` (whether a parity stays one
    node does not depend on substitutions that avoid the binder);
  - the ground leaf's wires at any environment: `parLeaf_wires_env`.
- `GroundSource.toBaseCom_elab_cifPar_unfold` replaces the old elaboration equality. The kept node
  and the per-record loop lower to the same `BaseCom` at every reader environment. `GAt.cifPar_unfold`
  keeps its statement.
- **A parity's footprint (`Circ.wires`) holds its body once at `v = 0`**, as well as at every
  selected record. That is where `costN?` and `opSupports` charge the body, whether or not a record
  is selected. With a ground parity now reachable, Grover's `opSupports_mem_wires` (every
  support wire is a wire of the circuit) needs this. `opSupports` itself is unchanged, because
  `opSupports_countP_eq_costN_toff` pairs it with `costN?` for every circuit. `mem_wires_cifPar`
  gains the disjunct `w ∈ b.wires ((v, 0) :: env)`. `writeWires` is unchanged.

**Record discipline in the Lean parser** (agreed with the GE2021 semantics
session, 2026-09-26). `QParamSpec/Parser.lean` checks records per gadget
(`slotReadBeforeWrite`, own-base origins), so a callee that only reads its
caller's records is refused today. The counterpart of §5.2 infers imports,
with no new syntax:

1. **What is an import.** A read of a slot inside the gadget's own `c:` header
   range, from its record base, with no local write. A read outside that range
   keeps today's refusal. The spec's `assumes` already names the band the
   callee reads.
2. **Call-site check.** Each call site shows, in the caller, that every
   imported slot (instantiated with the actual arguments) was written before
   the call.
   - This includes a range written by a loop: `for i < W: measure … ↦ c[cb + i]`
     must discharge the slots `cb … cb + W − 1`.
   - If the parser cannot decide a symbolic range, it refuses. The OCaml side
     may keep such a case as an obligation; the Lean parser is decisive.
3. **Writes.** A callee that writes an imported slot is refused, and so is a
   caller that writes one twice (the existing `slotWrittenTwice`).
4. **Tests.** Two parser regression tests sit beside the existing
   record-discipline tests:
   - positive: the GE-shaped caller/callee pair;
   - negative: an import the caller has not written before the call, for
     example the call placed before the loop.

## 8. Adoption checklist

1. The GE2021 semantics session reviews §§2–7.
2. The user approves canonical changes to the `.prog` grammar, ppmc, `.qppm`,
   R1 (including §5.2), R2, SysProg, the VM and Lean `Circ`.
3. Implementation in the canonical compiler, with tests:
   - the scratch `fused_cx` record-parity check (64 table/input cases);
   - a call-boundary import test;
   - byte-identical output on every program without the guard.

   **Status (2026-09-26): done for the compiler and the VM.** Approved by the
   user on 2026-09-26.
   - `dune test` passes. It includes:
     - `surgery_semantics` (64 cases, 512 branches, and a dropped-mask mutation
       that is refused);
     - `record_parity_text`;
     - `record_import`.
   - `progc --check` finds every checked-in `.qppm` unchanged, apart from the
     `Gidney2025` difference that predates this change.
   - The VM suites pass: 47 tests.
   - Lean `Circ`: parked (see Status).
4. The canonical `GE2021.shared.prog` edit (§3); `.qppm` regenerated;
   `check_paper_generation` rerun.
5. That session re-proves `maskedPhaseParity`, `ge2021UnlookPhaseup`,
   `ge2021Unlookup` and the top row. The resource rows are updated on the
   resource side.
