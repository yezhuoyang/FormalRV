# Review: small_machines design (read-only; nothing built or run)

Verdict: NEEDS_CHANGES. The direction is right: the Gidney2025 program stays unchanged, the moves are
built from existing PPM only, and the pass is general. However, the call relocation is mis-specified,
the validator is incomplete, the model underestimates the cost, and the effort is optimistic.

## Verified true

- **Moves.** In `compiler/lib/qppm_passes/ppm_transfer.ml`, `split_z_at` measures X_h then Z_c Z_h,
  and `erase_z_branch_at` measures X_c. A move back measures X_c, Z_h Z_c, X_h. The memory side
  therefore sees only Z_c Z_h and X_c, which matches the paper (main.tex:209, 444).
- **MoveSound.lean.** It has `move_out_sound` (l.243), `move_back_sound` (l.250),
  `move_span_consumed` (l.260) and `move_span_back` (l.272). `hspan` is an open hypothesis
  (l.33).
- **Code registry.** `lp20` and `lpproc` are in the registry (`compiler/lib/inputs/code.ml`, about
  l.700). LP24 and BB18 come only through `--codes-from`, which `prepare_qec` accepts (l.11, l.32),
  and `Code_layout.parse` resolves declared codes.
- **Layout parser.** It has `stream-to=` only. `validate_width` requires the last HI to equal the
  program width, so M1's `scratch` and `stage-to=` really are new.
- **Paper figures.** 11,033 and 13,255 atoms, the 7,177 / 367 / 1,609 / 2,565 / 924 / 1,904 zone
  split, and the factory's 10 CCZ per 120 cycles all check against main.tex:69-70, 520 and the
  table near l.612.
- **Algorithm.** The paper names Gidney 2025 as its RSA circuit (main.tex:721-731).
- **Precedent cold compile.** It exists, but with caveats:
  - the 10-03 prepare refused on layout single-family at `scatterBand` `accBase+3*b+1`;
  - `final` (10-05 00:51) was still in P6 when last seen.

## Issues

1. **The call relocation is mis-specified.** stream-z relocates a call only when every callee wire is
   `base + offset` of one base formal, with offsets preserved.
   - The design's map `h_i = F.lo + i` is not a shift. What must fit in F is the span (max − min + 1),
     not the number of distinct wires.
   - `lookupPP` addresses `q[jOut·posStride+posBase]` with a non-unit stride. It also calls
     `powerProduct(a, addrBase, ppBase)`, which has two base formals.
   - So the claims "a balanced lookup is one unit" and "on LPProc nothing is unfolded" are
     unsupported. Making them true needs either a new relocation rule (multi-base plus stride-argument
     rewriting, covered by the validator) or inlining.
2. **`inline_sound` is not a reuse.** `QParamPPM/ScopedCalls.inlineAt` is an ancilla-scoping adapter
   into ToCirc. It is not a `.qppm` source inliner with an `Instrument.eval` equivalence theorem, so
   this is new Lean work.
   - Inlining also removes gadgets that `gadgets.sysspec` contracts and R2's
     pack-calls/trip-clocks key on.
3. **The validator and M3 are incomplete for soundness.** A rename check alone would let these wrong
   outputs pass:
   - (a) A move_out into an h that is live or resident. `split_z`'s X_h measurement discards h.
   - (b) Non-injective c_i or h_i across loop binders.
   - (c) Any access to c while it is resident at h after a cancel or hoist: leaves, frames, or a
     `when`.
   - (d) The "consumed" rule. Gidney measures and then reuses wires (mz/mx followed by frames,
     prepConst). "Consumed" must mean dead for the rest of the program, which needs liveness, or else
     the pass must always move back.

   M3 as specified checks only merge forms and the residency count.
4. **Scratch semantics.** After staging, the scratch wires end in |+> (erase), not untouched. The
   frame lemma (original ⊗ id) covers only the unstaged widening. The staged claim holds with the
   scratch traced out (the Tr_anc form), and the design should say so.
5. **There is an alternative to M1.** `top` is a `.qppm` parameter with only lower-bound requires:
   `ppBase+2^w ≤ top`, `top ≤ dim`, `top ≤ cb`.
   - Specializing `top = 1791 + k` gives untouched wires inside the verified parametric program, with
     no layout-format change. cb, recBase and dim must be adjusted to keep the requires true.
   - Caveat: the ensures of `gApproxModexp` claims |0> on `[ppBase, top)`. The scratch must therefore
     be restored to |0> at the end (one Z measurement and frame per wire), and PaperPointRequires must
     be re-proved at the new point.
   - Present both options to the owner.
6. **The hoist condition is wrong for the target case.** "Touched by every trip" fails in
   `lookupPP`, whose bits sit under `if (Tanf..)`, so the paper's partial I/O would never fire there.
   The condition is also not needed for soundness: a move pair is the identity whenever h is reserved
   and c is not touched directly.
7. **M3 checks only the memory side.** The paper restricts the factory side too (Z_i P or X_j).
   Either check the LogicalAncilla factors as well, or do not claim the paper's allowed forms.
   - Some R1 fuse passes (hcxh, cx-pair) may emit X_c·P. M3 would refuse those, so the design should
     list which fuse passes are compatible.
8. **Factory input.** `sysc_expand.expand_magic` allocates its own `workspace_qubits` per request.
   10 factories at 120 ms can therefore be charged up to 10 × 1,464 concurrently, against the paper's
   single 2,565-atom zone that yields a batch of 10.
   - Use 1 factory at 12 ms per CCZ (the same throughput), or confirm how concurrency is charged.
     Otherwise the capacity verdict is inflated by our own input.
9. **The model underestimates our cost.** It scales the paper's PPM-per-Toffoli count (10 or 48) by
   1.5–2 and ignores Gidney's power-product lookup CXs.
   - The table writes come to about 33·64/2 ≈ 1,056 CX for about 57 Toffolis per lookup, roughly 18 CX
     per Toffoli.
   - Each CX is 3 multi-qubit PPMs, 3 single X_anc measurements and 3 |Y+> preparations, and
     fuse-fanout is off (S1 is in-block, and the processor is one block too).
   - The lookup half is then about 70–240× the paper at balanced. Treat 8–46× as a floor, or derive
     the figure from a leaf census of the program.
   - S1 (in-block fan-out) is a prerequisite here as well, not only for CainXu Full.
10. **Effort is optimistic.** stream_z.ml is about 1,200 lines and handles one cold pattern; the M2
    OCaml needs multi-base and stride relocation, an inliner, liveness, residency, hoist and the
    validator.
    - Realistic: 8–12 OCaml + 6–10 Lean, 18–28 days in total, and 10–14 days to a first listing.
    - It also depends on formalrv-0e's final cold compile.
11. **Owners.** stream_z.ml and code_layout.ml are not in any owners.json path. formalrv-0e is an
    inference from commit e976e7ad and its scratch lanes, and should be stated as one.
    optional_passes.ml is shared.
12. **ECC.** It is out of scope here. Cross-reference the separate `ecc_design.md`, because the owner
    asked for ECC as well.

## Smallest test

The proposed test is adequate if mutants for (3a–d) are added:
- a move_out onto a resident h;
- an access to c while it is resident;
- a "consumed" wire that is reused later;
- aliased loop wires.
