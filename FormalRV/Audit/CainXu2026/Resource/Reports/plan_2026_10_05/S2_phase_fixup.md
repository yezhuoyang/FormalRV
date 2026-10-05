# S2: per-bit phase fix-up in CainXu `cxPhaseFixup` (design, 2026-10-05)

## Finding that settles the report's open question

The report (§4.4, §10.1) says "whether the language can express a run-time-combined table is OPEN".
It is not open. The record-parity guard `when ⊕ i < n . (c[e(i)] ∧ P(i)): body` was approved by the
owner (2026-09-26 / 2026-09-29), and it is installed end to end (`docs/design/RECORD_PARITY_GUARD.md`):

- `.prog` grammar, ppmc `parity` step, R1 `ParityRec` (rules1.ml), staged R2 (sysc_expand / sysc_keep /
  sysc_listing / sysc_schedule), the `parity` op in the OCaml VM;
- Lean `Circ.cifPar`, kept as one node by `elabAt` (`elab_cifPar_keep`), lowered to the per-record
  sequence (`toBaseCom_cifPar_foldl`).

GE2021 already uses it. `GE2021.shared.prog/maskedPhaseParity.prog`:

```
gadget maskedPhaseParity[q: cb, c: cb + W](W, kL, kH, ppLow, ppHigh, tOff, cb):
  for 0 ≤ mL < 2^kL:
    for 0 ≤ mH < 2^kH:
      when ⊕ i < W . (c[cb + i] ∧ (Tbar[tOff*(W*2^kL) + i*2^kL + mL] >> mH) % 2 = 1):
        CZ(ppLow + mL, ppHigh + mH)
```

Its row is proved (`GidneyEkera2021/Semantic/FullState/Lookup/MaskedPhase.lean`: `mpp_parsedCall`,
`mpp_rowAction`, `mpp_lower`). The compiled form is in `GE2021.qec/maskedPhaseParity.qec`
(with grid-layers) and `GE2021.sysprog/maskedPhaseParity.sysprog`, through the same staged compiler and
checkers CainXu uses. CainXu still has the per-bit form that GE2021 dropped. `CxShared` in
`Semantic/FullState/Shared/Transport.lean:217` says: "CainXu's table carries the per-bit
`maskedPhaseFlips` gadget (GE2021's no longer does)".

The table index matches exactly. CainXu's call passes `tOff*(W*2^(w//2)) + i*2^(w//2)` as
maskedPhaseFlips' `tOff`, and maskedPhaseParity reads `Tbar[tOff*(W*2^kL) + i*2^kL + mL]` with
`kL = w//2`. So the parity gadget computes exactly the XOR-combined table, with no new table.

## Recommendation: route (a), the `.prog` edit, which reuses GE2021's proved gadget

### Edits (CainXu2026.prog stage folder; regenerate `sources` order if needed)

1. Add `maskedPhaseParity.prog` and `maskedPhaseParity.spec.prog`, byte-identical to GE2021.shared's.
   That is the precondition for `CxShared.shared_transport`.
2. Header `CainXu2026.prog`:
   - add `define parityPhase(W, kL, kH, ppLow, ppHigh, tOff, r, z) = Σ i < W . bit(r, i)*maskedPhase(kL, kH, ppLow, ppHigh, tOff*(W*2^kL) + i*2^kL, z)`
     (GE2021.shared.prog:130, byte-identical);
   - `define czUnlookup(ww, w, tOff) = 2^halfLo(w)*2^halfHi(w)`
     (GE2021.shared.prog:129; was `Σ i < ww . czMasked(...)`). Delete `czMasked` if nothing else uses it.
3. `cxPhaseFixup.prog` body. Only the tail changes:
   ```
     powerProduct(w//2, addrBase, ppLow) @ id()
     powerProduct(w - w//2, addrBase + w//2, ppHigh) @ id()
     maskedPhaseParity(W, w//2, w - w//2, ppLow, ppHigh, tOff, cb) @ id()
     for 0 ≤ i < W:
       when c[cb + i]:
         X(posBase + segStride*(i//segLen) + posStride*(i%segLen))
   ```
4. `cxPhaseFixup.spec.prog`: no textual change. Requires, assumes and ensures stay the same. The
   resource clause `3*czUnlookup(W, w, tOff)` stays and is now `3*2^kL*2^kH` through the define.
   `cxUnlookup` and every caller spec are untouched, so `cx_top_semantic` above `cxPhaseFixup` is
   untouched (encapsulation).
5. Delete `maskedPhaseFlips.prog` / `.spec.prog`, which are now dead in CainXu, as GE2021 did.
   Keeping them would also be harmless.

### Soundness

- Invariant: after the read sweep the records are classical. Each `when c_i: CZ` cell is diagonal,
  an involution, and acts on pp wires that are disjoint from the records and from the pos wires
  (the requires). So `Π_i CZ^(c_i·t_i) = CZ^(⊕_i c_i·t_i)` cell by cell. The X corrections act on pos
  wires disjoint from the pp wires, so they commute.
- Proof: GE2021's `mpp_rowAction` gives the grid's PairAction at record band `r`: sign
  `(-1)^parityPhase(...)`. In the cxPhaseFixup branch with records `s`, that sign equals the old
  `wprod ω` product. Only `pf_pair` needs to be restated: reads, then PP, then grid, then X-only
  corrections.
- Brute-force check: `S2_phase_fixup_check.py` compares the old and new tails as full unitaries.
  It covers W ≤ 3, kL, kH ≤ 2, 12 random Tbar tables each and every record vector: 312 cases,
  0 mismatches.
- Faithfulness: GE2019 / Gidney measurement-based uncomputation applies the phase lookup once, with
  the measured-bit-combined table. The per-bit form is our deviation, so the edit moves the audit
  program toward the paper's cited construction.

### Checkers that already guard it downstream

progc + `check_paper_generation` + Lean `qppm_kernel_rfl` (gadgets/program are the compilation);
R1 admission + record footprint (`parity` reads only, fresh record); `dune test`:
`surgery_semantics` (64 record-parity cases, dropped-mask mutant refused), `record_parity_text`,
`record_import`; staged C2 / C4 / C5 / L2 census / L3 / C6. All of these already pass on GE2021's
identical gadget. The VM `PARITY` refusals: `ftq_vm/test_ocaml_record_parity.py`.

### Effect (MODEL on COMPILED, report numbers)

| | per unlookup | program |
|---|---:|---:|
| now: W·2^kL·2^kH = 2,097,152 CZ slots × 3.179 s | 77.16 d | 64.13 M d |
| S2: 1,024 parity-guarded CZ slots × 3.179 s | 0.0377 d | 25.06 M d (×2.56 alone; ×7.88 after S1, as in §5) |
| S2 + repaired row pitch | 0.019 d | fix-up total 9,543 d |

The parity op adds 1,024 classical parities per unlookup (2,048 record reads each). Each takes one
frame-update latency, which is negligible on this machine. The X corrections (component 5) are
unchanged.

### Lean impact (route a)

| File | Change | Effort |
|---|---|---|
| Shared/Transport.lean | add `maskedPhaseParity` to sharedGadgets, `parityPhase` to sharedDefs, `sMPP`, `mpp_parsedCall` by `shared_transport` from `GEFullStatePilot.mpp_parsedCall`; drop sMPF/mpf_parsedCall/cx_mpfDefines | 0.5 d |
| Lookup/PhaseFixup.lean (1,218 l.) | reads sweep (l.1-154) unchanged; corrections become X-only (`crCell` variant or `useq cskip` lemma); `pf_pair` gains a grid stage (sign = wprod); `pf_margAction` / `pf_lower` (l.1052-1125) / `pf_parsedCall` re-done for the new body, with the grid entering through `mpp_rowAction` instead of `hPi` | 2-3 d |
| Lookup/Unlookup.lean | none (calls only the cxPhaseFixup row; spec unchanged) | 0 |
| Cleanup/HoareDeferredLowering.lean | the `maskedPhaseFlips` call in its deferred body | 0.25 d |
| Compilation/Admission/{Lookup,Contracts,Top}.lean | swap `ok_flips` for GE2021's maskedPhaseParity admission case | 0.5 d |
| Resource/Logical/Gadgets/Program.lean | `czUnlookupN` = `2^halfLo*2^halfHi` (table-free; follow GE2021 Chain.lean §13) | 1 d |
| PrintedSpec / gadgets_are_the_compilation | regenerate `.qppm`, re-run kernel checks (one lake build at a time) | 0.5 d + build |

Total: about 5-6 days, of which 0.5 d is the `.prog` edit, 4-5 d is Lean, and the rest is
regeneration. Recompiling `.qec → .sysprog` takes about 3.5 h wall.

## Route (b), a general verified pass: costed and rejected for now

The rule would be `parity-fold`, as a P2 twin like `!ctl!` (.prog→.qppm):

```
for lo ≤ i < hi: when c[r(i)]: { g(ā(i)); S(i) }
  ⇒  for lo ≤ i < hi: when c[r(i)]: S(i);   g!par(ā', r, lo, hi)
```

Side conditions: g's body is only loops, record-free `if`s and one involutive diagonal leaf
(CZ/Z); its wires do not depend on i; and they are disjoint from S(i) and from the records.

The scratch prototype is `compiler/_scratch/qopt/rules_loops.py` `interchange`, with `skew`. It is
not verified:

- Python, on lowered `.qppm` runs;
- it inlines the callee body into the caller;
- side conditions are checked at ≤ 8 witness instances (`_side_ok`);
- involution is checked numerically.

Costs and blockers:

1. Encapsulation: the pass must read g's body from the caller. The owner rule allows callers and
   compilers only the callee spec, so this needs owner approval (precedent: ctrl twins).
2. Exact cost semantics: `.prog` resource clauses are exact `costN?` equalities. The pass makes the
   `.qppm` cheaper than the source clause, so the clause would have to become `bound: upper`, or be
   rewritten. RECORD_PARITY_GUARD.md already rejected the derived form for this reason. This is a
   cost-semantics change and needs owner approval.
3. Lean:
   - commutation of meas-guarded diagonal involutions with each other and with disjoint gates (new);
   - loop fission;
   - a generic twin-row theorem;
   - P2 mirror integration plus kernel re-checks.
4. OCaml: matcher, twin generation and obligations in progc, 3-5 d.

Total: about 13-20 days plus two owner approvals. The gain is that the audited `.prog` and its
Lean proofs stay unchanged, and that Gidney2025's three per-bit sites (`gUnloop3Step` ×2,
`tailAfterPrimes`) are covered without touching its closed proofs. Gidney2025 is a later candidate,
not needed for S2.

## Owner / lanes

- `.prog`: the CainXu audit lane. The last commit on the stage folder is c17b67ee (2026-10-05).
- Semantic proofs: the CainXu semantics lane. `Semantic/FullState/` is untracked after today's move,
  so coordinate before editing.
- GE2021's rows (source of the transport): formalrv-3c. No edit is needed there.
- No sysc_* (formalrv-45) and no R1 change.

## Smallest test

1. Run `S2_phase_fixup_check.py` (done: 312/312).
2. Run `progc` on the edited folder, then `check_paper_generation`. Diff the `.qppm`: only
   cxPhaseFixup, the new maskedPhaseParity and the dropped maskedPhaseFlips may change.
3. Compile a one-gadget input with the same `--opt` list: cxUnlookup at W=4, w=4 (kL=kH=2), LP24.
   Then run the staged R2 on it with C2/C5/L2/L3/C6. Expected: 16 `parity` ops, each followed by one
   guarded CZ cell, where today there are 64 cells.
4. Run `dune test` (record_parity_text, surgery_semantics, record_import).
5. Do the full recompile, and read `cxUnlookup`'s span from `runtime_breakdown_at_paper_point.txt`.
   Expected: 77.36 d → about 0.24 d. Of that, 0.173 d is the 2,048 word-bit X readouts at 7.317 s,
   0.038 d the grid and 0.026 d the power products.
