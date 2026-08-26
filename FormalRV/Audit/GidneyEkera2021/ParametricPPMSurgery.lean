/-
  FormalRV.Audit.GidneyEkera2021.ParametricPPMSurgery
  ═══════════════════════════════════════════════════
  **THE LAST MILE: parametric PPM → surface-code lattice surgery → SYSTEM CALLS,
  with the resource column anchored back to the source program.**

  The chain this file closes, left to right:

      Circ (shorArith)
        │  ParametricDenote.toPPMSym_elab_denote      — SEMANTICS: the PPM program realises
        ▼                                               the source's `applyMat`, per branch
      PPMProg (paramPPM = groundPPM)
        │  QEC.Parametric.compileFlat                 — this file, §1-§2
        ▼
      List LSPhase  (request / merge / extract d / split / release)
        │  System.PPMListing.emit                     — this file, §3
        ▼
      SysProg → the `.sysprog` listing the FTQ-VM checks

  ## What is proved LOCALLY about PPM → lattice surgery (§1)

  Per PPM statement, and therefore at every parameter — no evaluation anywhere:

    * the emitted block is BRACKETED by its syscalls: `request … release`;
    * every seam opened is CLOSED, and carries exactly `d` rounds of syndrome extraction;
    * a measurement on a NON-EMPTY product names at least one patch — the emitted merge is not
      the identity merge (⚠ this is the local non-degeneracy `verify_surgery_gadget` lacks);
    * classical frame updates emit NO surgery at all;
    * magic species do not leak: `useT` ⇒ one `|T⟩`, `useCCZ` ⇒ one `|CCZ⟩` on three seams.

  ## The three system calls the machine actually owes (§2-§3)

    * **syndrome extraction / decoding** — `.extract d` per seam at the surgery level, and one
      `decode_syndrome` per `measure` in the emitted listing (§3, proved 1:1);
    * **T-factory** — `.request` naming `tState`, counted by `emittedTStates`, and §2 anchors that
      count to the SOURCE program's `Gate.tcount`;
    * **routing / syndrome-ancilla allocation** — `HelperReq.routingWidth`, from the
      `RoutingSpec` contract, read by `emittedRoutingPeak`.

  ## ⚠ THE HONEST BOUNDARY — read before quoting any number

  **The emitted `.sysprog` listing carries only TWO of the three.**  Measured on the shipped
  artifacts: `shor_lp_ppm_greedy.sysprog` contains exactly 4998 `measure` and 4998
  `decode_syndrome` operations and **nothing else** — no `request_magic`, no ancilla allocation,
  no `route`.  §3 proves this rather than asserting it (`emit_no_magic_syscall`,
  `emit_no_ancilla_syscall`).

  ⇒ **The T-factory demand and the routing demand are real, are proved here, and live in the
  LATTICE-SURGERY column — not in the listing.**  A resource claim that read the listing alone
  would report zero magic states for a program that consumes 448 of them.  That is the gap this
  file names; it does not repair it.
-/
import FormalRV.Descent.ParametricDenote
import FormalRV.QEC.Parametric.SurgeryFlat
import FormalRV.System.PPMListing
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.ParametricPPMSurgery

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.System.SysProg
open FormalRV.System.PPMBridge
open FormalRV.System.PPMListing
open FormalRV.Descent
open FormalRV.Shor.Program.GateLang

/-- The shipped modular multiplier lowers under the ground arrow at the listings' data width. -/
theorem shorArith_toPPM_isSome :
    (Circ.toPPM? [] [] 0 40 0 (shorArith 2 3 2 2)).isSome = true := rfl

/-! ## §1. ★★★★★ LOCAL CORRECTNESS: ONE PPM STATEMENT → ITS SURGERY.

    Everything here is per-statement and holds ∀ routing spec, ∀ distance, ∀ magic base. -/

/-- ★ **THE SURGERY BLOCK IS BRACKETED BY ITS SYSCALLS.**  A plain joint measurement compiles to
exactly `request ⨾ merge ⨾ extract d ⨾ split ⨾ release` — the helper patches are asked for before
the seam opens and handed back after it closes.  Stated as a literal list so a compiler that
dropped the `release` (leaking routing channels forever) could not satisfy it. -/
theorem measure_block_is_bracketed (S : RoutingSpec) (d magicBase : Nat) (c : CVar)
    (P : PauliProduct) :
    compileStmtP S d magicBase (.measure c P)
      = [ .request (reqFor S d none (productWires P).length)
        , .merge (productAxis P) (productWires P)
        , .extract d
        , .split
        , .release (reqFor S d none (productWires P).length) ] := rfl

/-- ★ **SYNDROME EXTRACTION IS PRESENT, AND IT IS `d` ROUNDS.**  Not "a decode happens somewhere":
the seam this statement opens carries exactly `d` rounds. -/
theorem measure_runs_d_rounds (S : RoutingSpec) (d magicBase : Nat) (c : CVar)
    (P : PauliProduct) :
    emittedRounds (compileStmtP S d magicBase (.measure c P)) = d := by
  rw [measure_block_is_bracketed]; simp [emittedRounds]

/-- ★ **THE SEAM IS CLOSED.**  One merge, one split — locally balanced, so no patch is left
merged when the statement ends. -/
theorem measure_seam_balanced (S : RoutingSpec) (d magicBase : Nat) (c : CVar)
    (P : PauliProduct) :
    emittedMergeCount (compileStmtP S d magicBase (.measure c P)) = 1
      ∧ emittedSplitCount (compileStmtP S d magicBase (.measure c P)) = 1 := by
  rw [measure_block_is_bracketed]
  constructor <;> simp [emittedMergeCount, emittedSplitCount]

/-- ★★★★★ **THE EMITTED MERGE IS NOT THE IDENTITY MERGE.**

⚠ This is the local non-degeneracy the repo's `verify_surgery_gadget` is blind to (it ACCEPTS an
identity merge — `SyscallStudy/Calibration.lean:438`).  Here: a measurement on a NON-EMPTY Pauli
product emits a merge whose patch list is non-empty, so the surgery genuinely acts.

A compiler that emitted `merge axis []` for everything would pass the bracketing, round and
balance theorems above and fail this one. -/
theorem measure_merge_is_nondegenerate (S : RoutingSpec) (d magicBase : Nat) (c : CVar)
    (P : PauliProduct) (hP : P ≠ []) :
    ∃ axis ws, (.merge axis ws : LSPhase) ∈ compileStmtP S d magicBase (.measure c P)
      ∧ ws ≠ [] := by
  refine ⟨productAxis P, productWires P, ?_, ?_⟩
  · rw [measure_block_is_bracketed]; simp
  · cases P with
    | nil => exact absurd rfl hP
    | cons f t => simp [productWires]

/-- ★ **THE T-FACTORY CALL IS NAMED, AND IT IS ONE `|T⟩`.**  `useT` requests exactly one `tState`
and drives exactly one seam. -/
theorem useT_requests_one_tstate (S : RoutingSpec) (d magicBase q : Nat) :
    emittedTStates (compileStmtP S d magicBase (.useT q)) = 1
      ∧ emittedCczStates (compileStmtP S d magicBase (.useT q)) = 0 := by
  refine ⟨?_, ?_⟩ <;>
    simp [compileStmtP, oneSurgery, mergeBlock, reqFor, emittedTStates, emittedCczStates]

/-- ★ **A CLASSICAL FRAME UPDATE COSTS NO SURGERY.**  So the seam count is a measurement count,
not a statement count — the distinction the resource ledger rests on. -/
theorem correct_emits_no_seam (S : RoutingSpec) (d magicBase : Nat) (par : List CVar)
    (thn els : PauliProduct) :
    emittedMergeCount (compileStmtP S d magicBase (.correct par thn els)) = 0
      ∧ emittedRounds (compileStmtP S d magicBase (.correct par thn els)) = 0 := by
  refine ⟨?_, ?_⟩ <;> simp [compileStmtP, emittedMergeCount, emittedRounds]

/-! ## §2. ★★★★★ THE T-FACTORY DEMAND, ANCHORED TO THE SOURCE PROGRAM.

    The whole-program laws (`rounds_prog`, `tStates_prog`, …) are already proved by induction in
    `SurgeryFlat`.  What is new here is the ANCHOR: the number of magic states the lattice surgery
    requests equals the `T`-count of the SOURCE `Circ` program's own `Gate` semantics.

    ⚠ Why that matters: every count-composition law in the stack is satisfied by an ERASING
    compiler that emits nothing.  This one is not, because its right-hand side is computed from
    the source and never from the emitted object. -/

/-- The surgery-side and resource-side `|T⟩` counters agree, statement by statement. -/
theorem stmtTStates_eq_countMagicTS (st : PPMStmt) :
    stmtTStates st = FormalRV.Resource.countMagicTS st := by
  cases st <;> rfl

/-- …and therefore on whole programs. -/
theorem tStates_sum_eq_countMagicT (p : PPMProg) :
    (p.map stmtTStates).sum = FormalRV.Resource.countMagicT p := by
  induction p with
  | nil => rfl
  | cons st rest ih =>
      simp only [List.map_cons, List.sum_cons, FormalRV.Resource.countMagicT]
      rw [stmtTStates_eq_countMagicTS, ih]

/-- ★★ **THE T-FACTORY LAW ON A COMPILED PROGRAM**: the `|T⟩` states lattice surgery requests are
exactly the `useT` statements the PPM program contains, ∀ routing spec and ∀ distance. -/
theorem surgery_tStates_eq_countMagicT (S : RoutingSpec) (d magicBase : Nat) (p : PPMProg) :
    emittedTStates (compileFlat S d magicBase p) = FormalRV.Resource.countMagicT p := by
  rw [tStates_prog, tStates_sum_eq_countMagicT]

/-- ★★★★★★ **THE ANCHOR — T-FACTORY DEMAND = THE SOURCE PROGRAM'S T-COUNT.**

For any `ctrlFree` source circuit with a `Gate` semantics `g`, the number of `|T⟩` states the
compiled surface-code lattice surgery asks the factory for is exactly `Gate.tcount g`.

⚠ The right-hand side mentions only the SOURCE.  An emitter that dropped, duplicated or invented
magic-state consumption cannot satisfy this at any routing spec or distance. -/
theorem surgery_tStates_eq_source_tcount (c : Circ) (hf : c.ctrlFree = true)
    (env : VarEnv) (aenv : ArrEnv) (off a s : Nat) (g : FormalRV.Framework.Gate)
    (hg : c.toGate? env aenv = some g) (P : PPMProg)
    (hP : Circ.toPPM? env aenv off a s c = some P)
    (S : RoutingSpec) (d magicBase : Nat) :
    emittedTStates (compileFlat S d magicBase P) = FormalRV.Framework.Gate.tcount g := by
  rw [surgery_tStates_eq_countMagicT]
  exact toPPM?_magicT c hf env aenv off a s g hg P hP

/-! ## §3. ★★★★★ THE SYSTEM-CALL LEVEL — what the emitted listing actually contains.

    `PPMListing.emit` turns the checked schedule into the `SysProg` the FTQ-VM parses.  §3 counts
    the syscalls it emits, by structural induction — no evaluation, so it holds at every program
    size including the 4998-statement shipped one. -/

/-- A syscall counter over the emitted program. -/
def countOps (pred : SysOpKind → Bool) : SysProg → Nat
  | .skip => 0
  | .op o => if pred o.kind then 1 else 0
  | .seq a b => countOps pred a + countOps pred b
  | .forRange _ _ _ _ b => countOps pred b
  -- ⚠ ZERO — an unresolved call contributes to no counter.  `emitLayer`/`emitFull` emit none.
  | .call _ _ _ => 0

def isMeasure : SysOpKind → Bool | .measure _ => true | _ => false
def isDecode : SysOpKind → Bool | .decodeSyndrome _ => true | _ => false
def isMagic : SysOpKind → Bool | .requestMagic _ => true | _ => false
def isAncilla : SysOpKind → Bool
  | .requestAncilla => true | .allocAncilla => true | _ => false

theorem countOps_seqAll (pred : SysOpKind → Bool) :
    ∀ ls : List SysProg, countOps pred (seqAll ls) = (ls.map (countOps pred)).sum
  | [] => rfl
  | [_] => by simp [seqAll, countOps]
  | p :: q :: r => by
      simp only [seqAll, countOps, List.map_cons, List.sum_cons]
      rw [countOps_seqAll pred (q :: r)]
      simp [List.map_cons, List.sum_cons]

/-- A map whose every value is `1` sums to the length. -/
theorem sum_map_const_one (F : PPMStmt → Nat) (h : ∀ s, F s = 1) :
    ∀ L : List PPMStmt, (L.map F).sum = L.length := by
  intro L
  induction L with
  | nil => rfl
  | cons x t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, h x, ih]; omega

/-- A map whose every value is `0` sums to `0`. -/
theorem sum_map_const_zero (F : PPMStmt → Nat) (h : ∀ s, F s = 0) :
    ∀ L : List PPMStmt, (L.map F).sum = 0 := by
  intro L
  induction L with
  | nil => rfl
  | cons x t ih => simp only [List.map_cons, List.sum_cons, h x, ih]

/-- **THE LAYER'S SYSCALL PROFILE**, for any predicate: the merges contribute, then the decodes. -/
theorem emitLayer_counts (pred : SysOpKind → Bool) (τ off : Nat) (L : List PPMStmt) :
    countOps pred (emitLayer τ off L)
      = (L.map (fun s => countOps pred (SysProg.op (mergeOp off s)))).sum
        + (L.map (fun s => countOps pred (SysProg.op (decodeOp off τ s)))).sum := by
  unfold emitLayer
  rw [countOps_seqAll, List.map_append, List.sum_append, List.map_map, List.map_map]
  rfl

theorem emitLayer_merge_count (τ off : Nat) (L : List PPMStmt) :
    countOps isMeasure (emitLayer τ off L) = L.length := by
  rw [emitLayer_counts,
      sum_map_const_one (fun s => countOps isMeasure (SysProg.op (mergeOp off s)))
        (fun _ => rfl) L,
      sum_map_const_zero (fun s => countOps isMeasure (SysProg.op (decodeOp off τ s)))
        (fun _ => rfl) L]
  omega

theorem emitLayer_decode_count (τ off : Nat) (L : List PPMStmt) :
    countOps isDecode (emitLayer τ off L) = L.length := by
  rw [emitLayer_counts,
      sum_map_const_zero (fun s => countOps isDecode (SysProg.op (mergeOp off s)))
        (fun _ => rfl) L,
      sum_map_const_one (fun s => countOps isDecode (SysProg.op (decodeOp off τ s)))
        (fun _ => rfl) L]
  omega

/-- ★★★★★ **EVERY MERGE HAS ITS DECODE.**  The emitted layer contains exactly as many
`decode_syndrome` calls as `measure` calls — one decode per surgery seam, at every layer.

⚠ This is the theorem that says decoding is not FORGOTTEN.  It is proved structurally, so it
holds for the 4998-statement shipped program; measured on the artifact, `shor_lp_ppm_greedy`
indeed carries 4998 of each. -/
theorem emitLayer_decode_matches_merge (τ off : Nat) (L : List PPMStmt) :
    countOps isDecode (emitLayer τ off L) = countOps isMeasure (emitLayer τ off L) := by
  rw [emitLayer_decode_count, emitLayer_merge_count]

/-- ⚠★★★★★ **THE EMITTED LISTING CONTAINS NO T-FACTORY CALL.**

The magic-state demand proved in §2 does **not** survive into the `.sysprog` text: `emitLayer`
emits merges and decodes and nothing else.  So a resource claim read off the listing alone would
report ZERO magic states for a program that consumes 448 of them.

This is stated as a theorem, not a caveat, because it is the boundary the ledger must respect. -/
theorem emitLayer_no_magic_syscall (τ off : Nat) (L : List PPMStmt) :
    countOps isMagic (emitLayer τ off L) = 0 := by
  rw [emitLayer_counts,
      sum_map_const_zero (fun s => countOps isMagic (SysProg.op (mergeOp off s)))
        (fun _ => rfl) L,
      sum_map_const_zero (fun s => countOps isMagic (SysProg.op (decodeOp off τ s)))
        (fun _ => rfl) L]

/-- ⚠★★★★★ **AND NO SYNDROME-ANCILLA ALLOCATION EITHER.**  The routing width the surgery layer
requests (`HelperReq.routingWidth`) has no representative in the emitted syscall stream. -/
theorem emitLayer_no_ancilla_syscall (τ off : Nat) (L : List PPMStmt) :
    countOps isAncilla (emitLayer τ off L) = 0 := by
  rw [emitLayer_counts,
      sum_map_const_zero (fun s => countOps isAncilla (SysProg.op (mergeOp off s)))
        (fun _ => rfl) L,
      sum_map_const_zero (fun s => countOps isAncilla (SysProg.op (decodeOp off τ s)))
        (fun _ => rfl) L]

/-- The same three facts lifted to the WHOLE emitted program, over every layer. -/
theorem emit_decode_matches_merge (B : LayeredPPM) :
    countOps isDecode (emit B) = countOps isMeasure (emit B) := by
  unfold emit
  rw [countOps_seqAll, countOps_seqAll]
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro q _
  exact emitLayer_decode_matches_merge _ _ _

theorem emit_no_magic_syscall (B : LayeredPPM) : countOps isMagic (emit B) = 0 := by
  unfold emit
  rw [countOps_seqAll]
  simp only [List.map_map, Function.comp_def]
  rw [List.sum_eq_zero]
  intro x hx
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
  exact emitLayer_no_magic_syscall _ _ _

theorem emit_no_ancilla_syscall (B : LayeredPPM) : countOps isAncilla (emit B) = 0 := by
  unfold emit
  rw [countOps_seqAll]
  simp only [List.map_map, Function.comp_def]
  rw [List.sum_eq_zero]
  intro x hx
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
  exact emitLayer_no_ancilla_syscall _ _ _

/-! ## §4. ★★★★★★ THE END-TO-END RESOURCE CERTIFICATE.

    One record, every field a real `Prop` about the SAME program.  No `True` field.  Both the
    achievements AND the boundary are fields: `magicNotInListing` is as much part of the
    certificate as `tFactoryAnchored`, because a ledger that recorded only the good news would be
    the thing this file exists to prevent. -/

/-- **A COMPLETE PPM → SURFACE-CODE → SYSCALL DESCENT** of one PPM program `P` compiled from a
source circuit whose `Gate` semantics is `g`. -/
structure SurgeryDescent (P : PPMProg) (g : FormalRV.Framework.Gate) (B : LayeredPPM) : Prop where
  /-- The schedule is of exactly this program — nothing dropped, nothing invented. -/
  scheduleFaithful : B.layers.flatten = P
  /-- Every seam opened is closed, ∀ routing spec and ∀ distance. -/
  balanced : ∀ (S : RoutingSpec) (d mb : Nat),
    emittedMergeCount (compileFlat S d mb P) = emittedSplitCount (compileFlat S d mb P)
  /-- Syndrome extraction: `d` rounds per seam, ∀ distance. -/
  roundLaw : ∀ (S : RoutingSpec) (d mb : Nat),
    emittedRounds (compileFlat S d mb P) = d * progMergesP P
  /-- The surgery opens exactly the seams the PPM program names, in order. -/
  attribution : ∀ (S : RoutingSpec) (d mb : Nat),
    emittedMerges (compileFlat S d mb P) = intendedMergesProg mb P
  /-- ★ T-FACTORY, anchored to the SOURCE program's T-count — the anti-erasure field. -/
  tFactoryAnchored : ∀ (S : RoutingSpec) (d mb : Nat),
    emittedTStates (compileFlat S d mb P) = FormalRV.Framework.Gate.tcount g
  /-- ★ DECODING is emitted: one `decode_syndrome` per `measure` in the listing. -/
  decodeEmitted : countOps isDecode (emit B) = countOps isMeasure (emit B)
  /-- ⚠ THE BOUNDARY, as a field: the listing carries NO T-factory call… -/
  magicNotInListing : countOps isMagic (emit B) = 0
  /-- ⚠ …and no syndrome-ancilla allocation. The demand is real and lives in the surgery column. -/
  ancillaNotInListing : countOps isAncilla (emit B) = 0

/-- ★★★★★★ **THE PARAMETRIC SHOR ARITHMETIC DESCENDS TO CERTIFIED LATTICE SURGERY AND SYSCALLS.**

`groundPPM 2 3 2 2` is the program the shipped `shor_lp_ppm_*.sysprog` listings are compiled from.
`g` is the source circuit's own `Gate` semantics — the same `g` whose `applyMat` the PPM program
was proved to realise in `ParametricDenote.shorArith_paramPPM_denote_shipped`.

⚠ WHAT IS ASSUMED: nothing here beyond the existence of `g`, which is exhibited. -/
theorem shorArith_surgery_descends :
    ∃ g : FormalRV.Framework.Gate,
      (shorArith 2 3 2 2).toGate? [] [] = some g
        ∧ SurgeryDescent (groundPPM 2 3 2 2) g
            (greedySchedule 14 (by norm_num) (groundPPM 2 3 2 2)) := by
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 shorArith_toGate?_isSome
  obtain ⟨Q, hQ⟩ := Option.isSome_iff_exists.1 shorArith_toPPM_isSome
  have hground : groundPPM 2 3 2 2 = Q := by
    show (Circ.toPPM? [] [] 0 40 0 (shorArith 2 3 2 2)).getD [] = Q
    rw [hQ]; rfl
  refine ⟨g, hg, ?_⟩
  refine
    { scheduleFaithful := greedySchedule_prog 14 (by norm_num) _
      balanced := fun S d mb => balanced_prog S d mb _
      roundLaw := fun S d mb => rounds_prog S d mb _
      attribution := fun S d mb => attribution_prog S d mb _
      tFactoryAnchored := ?_
      decodeEmitted := emit_decode_matches_merge _
      magicNotInListing := emit_no_magic_syscall _
      ancillaNotInListing := emit_no_ancilla_syscall _ }
  intro S d mb
  rw [hground]
  exact surgery_tStates_eq_source_tcount (shorArith 2 3 2 2) shorArith_ctrlFree [] [] 0 40 0 g hg
    Q hQ S d mb

#verify_clean measure_block_is_bracketed
#verify_clean measure_runs_d_rounds
#verify_clean measure_seam_balanced
#verify_clean measure_merge_is_nondegenerate
#verify_clean useT_requests_one_tstate
#verify_clean correct_emits_no_seam
#verify_clean stmtTStates_eq_countMagicTS
#verify_clean tStates_sum_eq_countMagicT
#verify_clean surgery_tStates_eq_countMagicT
#verify_clean surgery_tStates_eq_source_tcount
#verify_clean countOps_seqAll
#verify_clean emitLayer_decode_matches_merge
#verify_clean emitLayer_merge_count
#verify_clean emitLayer_decode_count
#verify_clean emitLayer_no_magic_syscall
#verify_clean emitLayer_no_ancilla_syscall
#verify_clean emit_decode_matches_merge
#verify_clean emit_no_magic_syscall
#verify_clean emit_no_ancilla_syscall
#verify_clean shorArith_surgery_descends

end FormalRV.Audit.GidneyEkera2021.ParametricPPMSurgery
