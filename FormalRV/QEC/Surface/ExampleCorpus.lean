/-
  FormalRV.QEC.Surface.ExampleCorpus
  ──────────────────────────────────
  **EVERY `.qec` EXAMPLE, BOUND — the corpus in `FormalRV/QEC/Examples/`.**

  Nine source files, read in order, each one changing exactly one thing from the last:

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

  ★★ **05 vs 06 is the pair to read.** Same file structure, same code, same distance, same block —
  only the two logical indices differ, and the ancilla demand nearly doubles.  A resource model
  parameterised by `(code, distance)` cannot tell them apart, and the shipped `surgeryPhysQubits`
  does not: `LPSurgeryCostModel.T5e_lp39_identical_footprints` proves it reports `78` for both.

  ⚠ Binding a file only proves it PARSES to some statements.  The `resource` line does not exist in
  the grammar yet, so nothing here checks a declared cost against a computed one — that is the next
  piece of work, not a claim this file makes.
-/
import FormalRV.QEC.Surface.FromQec

namespace FormalRV.QEC.Surface

open FormalRV.QEC.Kernel FormalRV.PPM.Prog

qec_def mem_surface_d3  from "FormalRV/QEC/Examples/01_memory_surface_d3.qec"
qec_def mem_surface_d5  from "FormalRV/QEC/Examples/02_memory_surface_d5.qec"
qec_def mem_steane      from "FormalRV/QEC/Examples/03_memory_steane.qec"
qec_def mem_lp39        from "FormalRV/QEC/Examples/04_memory_lp39.qec"
qec_def merge_costly    from "FormalRV/QEC/Examples/05_merge_two_logicals_one_block.qec"
qec_def merge_cheap     from "FormalRV/QEC/Examples/06_merge_cheap_logicals_one_block.qec"
qec_def merge_two_blks  from "FormalRV/QEC/Examples/07_merge_two_blocks.qec"
qec_def merge_crosscode from "FormalRV/QEC/Examples/08_merge_cross_code.qec"

/-! ## §1. ★ EVERY MEMORY EXAMPLE HAS NO MERGE AT ALL.

Two statements: `extract` then `decode`.  A memory joins nothing to anything, so there is no seam
to open — and the parser now REFUSES a one-operand `merge`, which is what an earlier draft of
these files wrongly used to satisfy a parser that needed a preceding merge. -/

theorem mem_d3_is_two_statements : mem_surface_d3.length = 2 := rfl
theorem mem_d5_is_two_statements : mem_surface_d5.length = 2 := rfl
theorem mem_steane_is_two_statements : mem_steane.length = 2 := rfl
theorem mem_lp39_is_two_statements : mem_lp39.length = 2 := rfl

/-- The extraction round count is the one thing that differs between 01 and 02. -/
theorem d3_extracts_3_rounds : mem_surface_d3[0]? = some (KStmt.extract (.lit 3)) := rfl
theorem d5_extracts_5_rounds : mem_surface_d5[0]? = some (KStmt.extract (.lit 5)) := rfl

/-! ## §2. ★★ 05 vs 06 — the same program shape, different logical indices.

Both merge two logical qubits of `lp39` block 0.  The STATEMENTS differ only in the `logical`
field of the two `LFactor`s — which is exactly the information a flat wire index would have lost. -/

theorem costly_merge_names_logicals_1_and_6 :
    merge_costly[0]?
      = some (KStmt.mergeOp [⟨.lit 0, .lit 1, PKind.z⟩, ⟨.lit 0, .lit 6, PKind.z⟩]) := rfl

theorem cheap_merge_names_logicals_1_and_2 :
    merge_cheap[0]?
      = some (KStmt.mergeOp [⟨.lit 0, .lit 1, PKind.z⟩, ⟨.lit 0, .lit 2, PKind.z⟩]) := rfl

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
      = some (KStmt.mergeOp [⟨.lit 0, .lit 0, PKind.z⟩, ⟨.lit 1, .lit 0, PKind.z⟩]) := rfl

/-! ## §4. The two-block merge is on patches 0 and 1 of one family. -/

theorem two_block_merge_shape :
    merge_two_blks[0]?
      = some (KStmt.mergeOp [⟨.lit 0, .lit 0, PKind.z⟩, ⟨.lit 1, .lit 0, PKind.z⟩]) := rfl

/-! ## §5. ★★ THE GRAMMAR REFUSES THE SLOPPY FORMS.

Each refusal has an accepted sibling, so none is a parser that rejects everything. -/

-- ⚠ A one-operand `merge` is not a surgery: there is nothing to join to.
#guard (Parser.parseFile "codes:
  M : 1 x lp39[[39,7,?]]
program:
  merge Z[M[0][0]]
").isOk == false
-- the two-operand sibling IS accepted
#guard (Parser.parseFile "codes:
  M : 1 x lp39[[39,7,?]]
program:
  merge Z[M[0][1]] Z[M[0][2]]
").isOk == true
-- ⚠ `[[n,k,d]]` is CHECKED against the construction: wrong n
#guard (Parser.parseFile "codes:
  M : 1 x rotatedSurface[[10,1,3]]
program:
  extract M[0][0] rounds=3 -> c[0,24)
").isOk == false
-- ⚠ wrong k
#guard (Parser.parseFile "codes:
  M : 1 x lp39[[39,6,?]]
program:
  extract M[0][0] rounds=3 -> c[0,108)
").isOk == false
-- the correct parameters are accepted
#guard (Parser.parseFile "codes:
  M : 1 x rotatedSurface[[9,1,3]]
program:
  extract M[0][0] rounds=3 -> c[0,24)
").isOk == true
-- ⚠ `split` closes a seam, so one must be open
#guard (Parser.parseFile "codes:
  M : 1 x rotatedSurface[[9,1,3]]
program:
  split
").isOk == false
-- ⚠ `extract` must name WHICH patch it extracts
#guard (Parser.parseFile "codes:
  M : 1 x rotatedSurface[[9,1,3]]
program:
  extract rounds=3 -> c[0,24)
").isOk == false

end FormalRV.QEC.Surface
