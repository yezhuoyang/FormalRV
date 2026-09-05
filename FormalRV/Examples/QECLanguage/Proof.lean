/-
  FormalRV.Examples.QECLanguage.Proof
  ──────────────────────────────────
  **EVERY `.qec` EXAMPLE, BOUND — the corpus in `FormalRV/Examples/QECLanguage/`.**

  Nine source files, read in order, each one changing exactly one thing from the last — plus `21`,
  which is the first to change the STATEMENT rather than a parameter:

  | file | changes | shows |
  |---|---|---|
  | `01_memory_surface_d3` | — | the simplest QEC program: memory, NO merge, extraction only |
  | `02_memory_surface_d5` | the DISTANCE | syndrome register grows as `d²`, not `d` |
  | `03_memory_steane` | the CODE | same distance, different stabilizer structure |
  | `04_memory_lp39` | `k = 7` | ONE block, SEVEN logical qubits |
  | `05_merge_two_logicals_one_block` | which logicals | weights 4 + 10 → 13 ancillas |
  | `06_merge_cheap_logicals_one_block` | ★ only the INDICES | weights 4 + 4 → 7 ancillas |
  | `07_merge_two_blocks` | two patches | the ordinary surgery merge |
  | `08_merge_cross_code` | two CODES | ⚠ knowingly under-counted: no bridge yet |
  | `09_cnot_surface_d3` | three seams | disjoint syndrome ranges |
  | `21_merge_batch` | ★ the STATEMENT | ONE seam, TWO logical products — `merges: 1, ppms: 2` |

  ★★ **05 vs 06 is the pair to read.** Same file structure, same code, same distance, same block —
  only the two logical indices differ, and the ancilla demand nearly doubles.  A resource model
  parameterised by `(code, distance)` cannot tell them apart, and the shipped `surgeryPhysQubits`
  does not: `LPSurgeryCostModel.T5e_lp39_identical_footprints` proves it reports `78` for both.

  ⚠ Binding a file only proves it PARSES to some statements.  The `resource` line does not exist in
  the grammar yet, so nothing here checks a declared cost against a computed one — that is the next
  piece of work, not a claim this file makes.
-/
import FormalRV.QParamQEC.FromQec
-- ★ §5 reads the SEAM and PRODUCT columns off the bound term.  Imported explicitly so the numbers
--   come from the canonical counters rather than from a count written here.
import FormalRV.QEC.Kernel.Resource
import FormalRV.QEC.Semantics.BatchRank

namespace FormalRV.QParamQEC

open FormalRV.QEC.Kernel FormalRV.PPM.Prog

qec_def mem_surface_d3  from "FormalRV/Examples/QECLanguage/01_memory_surface_d3.qec"
qec_def mem_surface_d5  from "FormalRV/Examples/QECLanguage/02_memory_surface_d5.qec"
qec_def mem_steane      from "FormalRV/Examples/QECLanguage/03_memory_steane.qec"
qec_def mem_lp39        from "FormalRV/Examples/QECLanguage/04_memory_lp39.qec"
qec_def merge_costly    from "FormalRV/Examples/QECLanguage/05_merge_two_logicals_one_block.qec"
qec_def merge_cheap     from "FormalRV/Examples/QECLanguage/06_merge_cheap_logicals_one_block.qec"
qec_def merge_two_blks  from "FormalRV/Examples/QECLanguage/07_merge_two_blocks.qec"
qec_def merge_crosscode from "FormalRV/Examples/QECLanguage/08_merge_cross_code.qec"
qec_def merge_batch2    from "FormalRV/Examples/QECLanguage/21_merge_batch.qec"

/-! ## §1. ★ EVERY MEMORY EXAMPLE HAS NO MERGE AT ALL.

Two statements: `extract` then `decode`.  A memory joins nothing to anything, so there is no seam
to open — and the parser now REFUSES a one-operand `merge`, which is what an earlier draft of
these files wrongly used to satisfy a parser that needed a preceding merge. -/

theorem mem_d3_is_two_statements : mem_surface_d3.length = 2 := rfl
theorem mem_d5_is_two_statements : mem_surface_d5.length = 2 := rfl
theorem mem_steane_is_two_statements : mem_steane.length = 2 := rfl
theorem mem_lp39_is_two_statements : mem_lp39.length = 2 := rfl

/-- The extraction round count is the one thing that differs between 01 and 02. -/
theorem d3_extracts_3_rounds : mem_surface_d3[0]? = some (QECStmt.extract (.lit 3)) := rfl
theorem d5_extracts_5_rounds : mem_surface_d5[0]? = some (QECStmt.extract (.lit 5)) := rfl

/-! ## §2. ★★ 05 vs 06 — the same program shape, different logical indices.

Both merge two logical qubits of `lp39` block 0.  The STATEMENTS differ only in the `logical`
field of the two `LFactor`s — which is exactly the information a flat wire index would have lost. -/

theorem costly_merge_names_logicals_1_and_6 :
    merge_costly[0]?
      = some (QECStmt.mergeOp [⟨.lit 0, .lit 1, PKind.z⟩, ⟨.lit 0, .lit 6, PKind.z⟩]) := rfl

theorem cheap_merge_names_logicals_1_and_2 :
    merge_cheap[0]?
      = some (QECStmt.mergeOp [⟨.lit 0, .lit 1, PKind.z⟩, ⟨.lit 0, .lit 2, PKind.z⟩]) := rfl

/-- ★ **THE TWO PROGRAMS ARE DIFFERENT**, and the difference is the logical index alone —
same patch (`0`), same axis, same code, same distance. -/
theorem costly_and_cheap_differ : merge_costly ≠ merge_cheap := by
  intro h
  have h0 : merge_costly[0]? = merge_cheap[0]? := by rw [h]
  rw [costly_merge_names_logicals_1_and_6, cheap_merge_names_logicals_1_and_2] at h0
  simp at h0

/-! ## §3. The cross-code example declares TWO families; the rest declare one. -/

theorem crosscode_merge_spans_two_patches :
    merge_crosscode[0]?
      = some (QECStmt.mergeOp [⟨.lit 0, .lit 0, PKind.z⟩, ⟨.lit 1, .lit 0, PKind.z⟩]) := rfl

/-! ## §4. The two-block merge is on patches 0 and 1 of one family. -/

theorem two_block_merge_shape :
    merge_two_blks[0]?
      = some (QECStmt.mergeOp [⟨.lit 0, .lit 0, PKind.z⟩, ⟨.lit 1, .lit 0, PKind.z⟩]) := rfl

/-! ## §5. ★★ THE PARALLEL SEAM BINDS — `QECStmt.mergeBatch` reaches Lean FROM TEXT.

Before `ParserProgram` gained its production, `mergeBatch` was a constructor no `.qec` the ground
reader could read would ever produce, so every consumer of it — `Resource.stmtPPMs`,
`QParamSpecQEC.stmtCost` — could only ever see terms built by hand in Lean.  That is the same shape
of hole `syscall magic` was in, and it is how `QParamSpecQEC.stmtCost` came to price a batch in a
way that flatly contradicted `Kernel.Resource.stmtMerges` without anything going red.

⚠⚠ **BINDING PROVES THE LANGUAGE CAN STATE A WIDTH-2 SEAM.  IT PROVES NOTHING ABOUT PHYSICS.**  No
`t > 1` same-block surgery gadget is constructed here or in Cain–Xu
(`Semantics/BatchSurgery.lean:48-51`, `Syscall/PPMContract.lean:220-223`).

⚠ AND THE TWO RAILS CHECK DIFFERENT THINGS ON THESE BYTES.  This reader does not check the merged
`k` at all (its header says so); `File.obMergedK` does, at `Σ k − t = 4 − 2 = 2`, and `File`'s §9a
additionally checks that the two targets have disjoint PHYSICAL support.  A green `qec_def` here is
therefore NOT evidence that the file is well-formed on both rails — `FilePins`/`§16d` is. -/

theorem batch2_is_four_statements : merge_batch2.length = 4 := rfl

theorem batch2_shape :
    merge_batch2 =
      [ QECStmt.mergeBatch [ [⟨.lit 0, .lit 0, PKind.z⟩, ⟨.lit 1, .lit 0, PKind.z⟩]
                           , [⟨.lit 2, .lit 0, PKind.z⟩, ⟨.lit 3, .lit 0, PKind.z⟩] ]
      , QECStmt.extract (.lit 3), QECStmt.split, QECStmt.decode (.lit 3) ] := rfl

/-- ★★ THE WIDTH IS TWO, AND IT IS READ OFF THE TERM — not off the file's prose. -/
theorem batch2_measures_two_products :
    (merge_batch2.map FormalRV.QEC.Kernel.Resource.stmtPPMs).foldl (· + ·) 0 = 2 := rfl

/-- ⚠ …AND IT IS STILL **ONE SEAM**.  `stmtMerges` and `stmtPPMs` agree on every other statement in
this corpus; a batch is the first place they differ, and that difference IS the claim. -/
theorem batch2_is_one_seam :
    (merge_batch2.map FormalRV.QEC.Kernel.Resource.stmtMerges).foldl (· + ·) 0 = 1 := rfl

/-- ★★★ AND THE HONEST COLUMN AGREES WITH THE DECLARED ONE HERE — `dim⟨L⟩ = 2 = |L|`, so this file
is not claiming a speedup it does not have.  A batch naming one operator twice would still report
`stmtPPMs = 2` and would report `batchRank = 1`. -/
theorem batch2_products_are_independent :
    (merge_batch2.map (FormalRV.QEC.Semantics.BR.stmtPPMRank (fun _ => 0))).foldl (· + ·) 0 = 2 :=
  rfl

end FormalRV.QParamQEC

-- ⚠ touched: `.qec` edits are invisible to Lake, so a green build of this file can be a REPLAY.
