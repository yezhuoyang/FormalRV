# Review of S2_phase_fixup (route (a): reuse GE2021 maskedPhaseParity in CainXu cxPhaseFixup)

Verdict: SOUND_AND_FEASIBLE, with the minor corrections below.

## Claims I checked against the repo

- `CainXu2026.prog/cxPhaseFixup.prog`: there is a per-bit tail `for i<W: when c[cb+i]: maskedPhaseFlips(w//2, w-w//2, ppLow, ppHigh, tOff*(W*2^(w//2)) + i*2^(w//2)); X(pos(i))`. It is exactly as described.
- `GE2021.shared.prog/maskedPhaseParity.prog` reads `Tbar[tOff*(W*2^kL) + i*2^kL + mL]`. That is the same index as the per-bit call composed with `maskedPhaseFlips`' `Tbar[tOff' + mL]`. CONFIRMED.
- `GE2021.shared.prog:129-130` holds `czUnlookup = 2^halfLo(w)*2^halfHi(w)` and `parityPhase`. CONFIRMED.
- `maskedPhaseParity` requires `ppLow+2^kL ≤ ppHigh ∧ ppHigh+2^kH ≤ cb ∧ cb+W ≤ dim`. All three are already in `cxPhaseFixup`'s requires.
- `CainXu Transport.lean:217` says the per-bit gadget is kept, and GE2021 no longer has it. CONFIRMED.
- `sharedDefs` already contains `bit` and `maskedPhase`. So adding `parityPhase` keeps `DefClosedOn`, and `maskedPhaseParity` has no calls (`genvClosedB`).
- `MaskedPhase.lean` has `mpp_rowAction` (l.687), `mpp_lower` (l.738) and `mpp_parsedCall` (l.809). CONFIRMED.
- The sysc_* files now live in `compiler/lib/qec_to_sys/`, not `compiler/lib/sysc_*.ml`; the brief's path is stale. The GE2021 listing `GE2021.sysprog/maskedPhaseParity.sysprog` emits `parity bits=W ...` through the grid-layers pass. CainXu's `--opt` list (Resource/System/Full/README.md:14) includes `grid-layers`.
- VM `PARITY` (ftq_vm/sysprog.py:534) and the dune tests `record_parity_text.ml` and `surgery_semantics.ml` exist.
- Report numbers check out:
  - 2048·32·32·3.179 s = 77.16 d;
  - 39,089,531 d is 60.95 %;
  - 1024·3.179 s = 0.0377 d, and ×506,616 = 19,086 d;
  - 64.13 M → 25.06 M (×2.56); ladder S2 = 7.88 (report l.289).
- Risk 2 (record import across the call) is effectively retired. GE2021's `ge2021UnlookPhaseup [q: cb, c: cb+W]` writes `c[cb+i]` and then calls `maskedPhaseParity(..., cb)`, which is the same pattern as `cxPhaseFixup`.

## Soundness

- Semantics are preserved. After the read sweep the records are classical, every cell is a diagonal involutive CZ on pp wires, and the pp wires are disjoint from the pos wires and the records (by the requires). So per cell Π_i CZ^(c_i t_i) = CZ^(⊕ c_i t_i). The X corrections commute with the grid.
- The brute-force script only illustrates commuting diagonals; it is not the verification. The verification is the Lean re-proof of the CainXu `cxPhaseFixup` row from the transported `mpp_rowAction`, together with the existing parity guard checks.
- Encapsulation holds. The callee reads only the records named by its explicit `cb` parameter and its declared `c:` footprint, which is the same as GE2021.
- Exact cost is fine. The new `czUnlookup` matches `maskedPhaseParity`'s clause `3*2^kL*2^kH`, and the H and X counts stay at `2*W`.
- Faithfulness: the per-bit form is recorded as OURS in `gap_audit_notes_2026_10_02/program_fidelity_notes.md` §6.4. The earlier kernel `.qppm` already used parity.

## Issues / corrections

1. The Lean effort is likely underestimated.
   - `PhaseFixup.lean` is 1218 lines. The per-bit phase is woven into `corrs_pair`, `wprod`, `coef_one` and `pf_margAction`.
   - Splitting it into an X-only `corrs` stage plus a grid stage whose sign equals `wprod` is more like 3-5 d than 2-3 d. Expect Lean 5-8 d in total.
   - A cheaper option is to copy the proof shape of GE2021's `Semantic/FullState/Lookup/UnlookPhaseup.lean`, which already composes measure, X and parity.
2. The file list misses `Resource/Logical/Gadgets/Status.lean`, which references `czUnlookup` and `cliffUnlookup`.
3. Proof-status regression window. Until `PhaseFixup.lean`, Admission and Resource are re-proved, the CainXu `cxPhaseFixup` row and the kernel compilation checks are red.
   - Land the `.prog` edit and the re-proof together, on a branch or as one install.
   - Coordinate with the owner of the untracked `Semantic/FullState` tree, following the memory rule "a redesign must leave other agents' proofs untouched".
4. The per-slot time stays 3.179 s. `GE2021.sysprog/maskedPhaseParity.sysprog` has the same two-arm `gridpass` case structure that causes the doubled pitch. So 19,086 d is the right figure until the S3/P6 arm-max fix lands; 9,543 d comes after it.
   - Note also that the grid rows are pitched serially. A parallel grid-layers layer (32 instead of 1024 slots) is a separate compiler item.
5. Test 2's expected `.qppm` diff is understated. It also touches the header defines (`czUnlookup`, `parityPhase`, the dropped `czMasked`). Any printed resource clause that expands `cliffUnlookup` changes value but not text.
6. Wording: the "unchanged spec" is textually unchanged only. The value of its resource clause changes through the define. The design does say this.

## Rules check

- No language, VM or compiler change; parity is already approved and installed.
- The whole program is still compiled, and nothing is pruned.
- The program is a folder stage, and the generated stages are regenerated, not hand-edited.
- This is a general construction already used by GE2021, not a paper compiler.
- Route (b) is correctly deferred, since it needs two owner approvals.
