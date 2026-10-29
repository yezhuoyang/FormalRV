# Linking the `fuse-fanout` leaf to the printed `.qec` (design for the Lean owners)

formalrv-70, 2026-10-07. Owner decision: "Option A, coordinated": an optional fan field, default `none`.
Nothing in the tree is changed yet. This note is for the owners of the files it touches. It asks for
review before any edit.

## Why

The compiler's `fuse-fanout` pass prints a merge whose target ranges over a family:

    merge X[LogicalAncilla[..]] * PROD v from lo to hi if mask . X[Hot2[base + v*3]] ...

Today the Lean model of `.qec` has no meaning for the `PROD` part. `MergedBlock` has no field for it;
`Env.target` maps a fixed `List LFactor`; `ArtifactRead` drops it. The leaf theorem `simK_fan`
(`LayoutSoundFanM.lean`, in scratch) proves the fused block correct against `fusedBlockM` on the
*selected* target list at a parameter point. The step from the printed text to that block is missing.
So the end-to-end theorem does not cover the compiled `.qec`. The Gidney2025 cold figures (57.17 d)
depend on this pass and are labelled provisional until it is closed.

## Where the selected targets appear in the fused block

In `fusedBlockM π₁ π₂ c ts …` (`FormalRV/Compile/Passes/Layout/LayoutRulesM.lean`) the target list `ts` occurs in four places:
1. the second surgery's merge target `ancillaFactor .x :: ts`;
2. that surgery's extract parents and split yields (`c₂.parent π₂ width₂`);
3. two conditional frames on `ts`;
4. the width obligation `hwidth₂` (parent blocks of the target).

## Proposed change, smallest first

**(a) Frames: no language change.** A frame on the family is a loop of frames, one per selected
trip. It uses existing constructs: `forRange v lo hi`, then the parameter branch on `mask` (lowered
as `forRange g 0 mask`, as `simulates_ite` already does), then `condFrame sel [t(v)]`. Pauli frames
commute, so this equals one frame on the product. Proof: a fold lemma over `forRange`.

**(b) Merge, extract, split: one optional field.**
- `Syntax.lean`: `structure Fan { binder, lo, hi, mask : IdxExpr, factor : LFactor }`. Add the
  field `fan : Option Fan := none` to `MergedBlock` and to `ExtractSite`/`SplitSite`, or a single
  field on `MergedBlock` that the extract and split read through the seam (see the question below).
- `QecSemantics.stmt`:
  - `.mergeOp target (some m)`: the effective target is `env.target target ++ fanGround env m.fan`,
    where `fanGround env none = []`, so every existing merge is unchanged definitionally after
    `simp [fanGround]`.
  - The seam stores the effective target.
  - `.extract`'s parent check compares against the same effective list.
- `ArtifactRead`: parse `* PROD v from lo to hi if mask . F` into the field. Today it is dropped
  silently, which is itself a reader defect: a printed `PROD` must be read or refused.
- `KernelEq`: the field is compared, as patch 3 of Part A already does. Patch 3 was checked in a
  mirror.

**(c) The rule and its soundness.**
- `LayoutRulesM.Lays`: a constructor `fan` whose source is the guarded loop. Its target is the
  printed block guarded by the bit window: `forRange g 0 G (fused block with fan)` then
  `forRange e 0 (1 - G) skip`, where `G = [c/2^lo % 2^(hi-lo) ≠ 0]`.
- `LayoutMainM`: the case for `fan`. It uses:
  - `simK_fan` for the guarded branch: `hsel` comes from the guard via `exists_testBit_window`,
    proved in `FormalRV/Compile/Passes/Fuse/FanGuard.lean`;
  - the skip rule for the other branch: an empty selection makes the source loop the identity.
- A lemma that `fusedBlockM` on the expanded list and the printed block with `fan` have the same
  `runBody`. This is the actual "printed-form link".

## Effect on existing proofs

- With `none` everywhere, `stmt` changes only by a `++ []` behind one definition.
- Proofs that unfold `stmt` on `.mergeOp` or `.extract` may need `simp [fanGround]`. Those are in
  `LayoutSim`, `LayoutSound*`, `AllocationSound*` and the `Ccz*` files; I have not counted them yet.
- `Env.target` itself does not change (193 uses, including `QParamSpecSys/Call*`).
- Every importer of `QParamQEC.Syntax` must be rebuilt once.

## Questions for the owners

1. Is a field on `MergedBlock` read through the seam acceptable, or do you prefer the field
   duplicated on `ExtractSite`/`SplitSite`?
2. Who builds: one rebuild after formalrv-53's current lake build exits. Can it be scheduled?
3. Any objection to `ArtifactRead` refusing a printed `PROD` it cannot read? Today it drops it, so a
   fused `.qec` reads back with a different meaning.

## Effort

| Step | Estimate |
|---|---|
| (a) and (b) in a private mirror | 1–2 days |
| (c) | 1–2 days |
| Repairs after the rebuild | ½ day |
| OCaml guard emission and regenerating the cold `.qec` | ½ day |
| Recompile | about 10 h |

## Addendum 2026-10-07: the extraction range, and what it needs (owner decision: prove it harmless)

**Finding.** The compiler sizes the fused block's extraction for every block of the family range:
- `Lower_alloc.fan_block` sets `parents = hi - lo + 1`;
- the printed band is, for example, `(W + 1) * 15600` syndrome bits, independent of the selection.

`fusedBlockM` (and therefore `simK_fan`) extracts only the selected targets: `hwidth₂` is taken over
`fanTargets`. So the printed program and the proved block differ in the extraction.

**What exists.**
- `SurgeryTemplate.extract_phase` (l.219): extracting the checks of `parentBlocks t` on a state in
  their codespace leaves the state and only clears the syndrome bits, PROVIDED the checks commute
  with the merged logical `P`.
- `Model.Laws.check_commutes` (QecSemantics l.114) gives that only for checks of blocks inside the
  merge's own target.

**What is missing.**
1. A law that every block's checks commute with every logical: `∀ t P, M.logical t = some P → ∀ b,
   ∀ S ∈ M.checks b, S * P = P * S`.
   - For a block outside `t` this holds only because the blocks occupy disjoint wires. The generic
     model does not state that: `place` is an arbitrary function.
   - Plan: add the law to `Model.Laws`. It has two constructions, `codeModel_laws` in `FormalRV/Compile/Passes/CodeModel.lean` and
     `codeModelM_laws` in `FormalRV/Compile/Passes/FamilyTable.lean`; prove it there from a placement-disjointness fact, or take it as a
     hypothesis of those two theorems.
2. `fusedBlockM` gets an "extracted parents" list separate from the merged target: the extraction
   covers `anc :: all family members`, the merge `anc :: selected`. This is a variant definition
   for the fan rule, so the other fused rules are untouched.
3. `extract_phase` generalised to an extraction set that contains the merge's parents.
4. `simK_fan` restated on that variant: `hwidth₂` over all family members.

**Revised effort.** 5–8 days in total for verified Part A, touching shared core definitions.
