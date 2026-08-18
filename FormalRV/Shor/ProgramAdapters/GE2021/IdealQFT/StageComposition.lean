/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition
  ══════════════════════════════════════════════════════════════════════════════
  ★★★★★★ **RESIDUE R2, CLOSED AT THE INSTANTIATED TERM — GE2021'S WHOLE COHERENT EXPONENT READ,
  LOWERED AND SPLIT BY BLOCK.**

  ⚠ R2 as `ReadIsTwoRegQFT` §7 states it has TWO halves.  *"composing groups into a whole `nA`
  block … needs `Circ.instantiate` first"* is what this module closes.  *"and hence the two-block
  reference `IQFTStageSpec.idealReadRef`"* is NOT closed here: reaching `idealReadRef` also needs
  R1 (`MirrorIsBitReversalConjugation`), which is untouched.  What §4 delivers instead is the
  two-block split against the repo's `countdown`, at exactly the spec's block widths
  `a = nA = 4` and `b = nExp − nA = 2` (so `IQFTStageSpec.BothBlocksNonEmpty a b` holds).

  `ReadIsTwoRegQFT` closes ONE exponent group.  Its §7 names the obstruction to composing groups:
  `gIdealIQFT` is `forRange "m" 0 numMults (call "gIdealIQFTRead" …)` and `Circ.toBaseCom` returns
  `none` on EVERY `.call`, so the gadget-body route is closed (§1 below restates that as a `rfl`
  fact about the SHIPPED body, not merely about an abstract `.call`).

  The fix is this column's standard idiom: state everything at the INSTANTIATED term.
  `Circ.instantiate` inlines calls (literalising arguments, so it is capture-safe unlike
  `Circ.expand`) and UNROLLS `forRange` into a `.seq` chain seeded at `.skip`.  The instantiated
  stage (5) is therefore call-free and DOES lower.

  ## What is CLOSED

  §2  `stage_lowering_is_stageU` (`rfl`) — the instantiated stage's lowering has a composite
      unitary, and that unitary is EXACTLY a fold of `ReadIsTwoRegQFT.readLadderU` cells:

          stageU dim off
            = SKIP ⨟ groupU (off+400) 0 1 ⨟ groupU (off+400) 2 3 ⨟ groupU (off+404) 0 1

      with `groupU gb k₀ k₁ = SKIP ⨟ readLadderU gb k₀ ⨟ readLadderU gb k₁`.  Nothing is
      transcribed: the subject term is `PhysFactorScope.idealQFTStageInst`, which
      `idealQFTStageCall_is_stage_five` / `idealQFTInst_reaches_the_qft_stage` already anchor to
      stage (5) of `ge2021IdealQFTFullShor`.

  §3  ⚠ **THE SPLIT IS BY BLOCK, NOT BY GROUP — and the per-group reading is REFUTED.**
      Groups `m = 0` and `m = 2` ARE standalone width-2 reads (`groupU … 0 1 = readStageU … 2`,
      `rfl`).  Group `m = 1` is NOT (`group1_is_not_a_standalone_read`): its cells carry two and
      three controls reaching back to wires `400, 401`, so it CONTINUES block A's ladder.  This is
      `ReadIsTwoRegQFT.shipped_group1_is_not_block_aligned` seen from the composition side.

  §4  `stageU_is_the_two_block_read` — the stage's unitary is the width-4 read on block A
      (wires `off+400 … off+403`) followed by the width-2 read on block B (`off+404, off+405`):

          uc_eval (stageU dim off)
            = uc_eval (readStageU dim (off+400) 4 ⨟ readStageU dim (off+404) 2)

      Chaining §4 with `ReadIsTwoRegQFT.readStageU_is_mirrored_countdown` at each block gives the
      two-factor shape the measured ground truth reports
      (`.recycle_design/validate_idealqft_reference_unitary.py`: the stage is
      `(BR·countdown·BR)_a ⊗ (BR·countdown·BR)_b`) — see `stage_is_two_mirrored_countdowns`.

  §5  The single-six-wire reading is REFUTED TWO ways: a constructor clash on the fifth cell
      (`shipped_fifth_cell_is_not_the_six_wire_cell`) and an OP COUNT (10 + 3 = 13 against 21),
      every number anchored to `Bodies.idealReadBody`'s own lowering.  A third theorem names the
      PHYSICAL content of the difference — the cross-block `CNOT` a width-6 read would carry — but
      it is the POSITIVE half only; see its own ⚠.

  ## ⚠ WHAT IS **NOT** PROVED — read this before quoting anything

  * **"⊗" IS NOT PROVED AS A TENSOR FACTORISATION.**  §4 is a COMPOSITION equation
    (`readStageU … 4` then `readStageU … 2`).  That the two factors act on DISJOINT wire windows
    is visible in the syntax (`stage_lowering_is_stageU` pins every cell's base wire) and is what
    makes the composition a tensor product, but this module proves no support/disjointness lemma
    and no `⊗` operator equation.  `AvoidsWire` exists only for `EGate`, not for `BaseUCom`.
  * **"THE FOLD OVER `m` OF THE PER-GROUP `readStageU`" IS FALSE** at the shipped bindings, and §3
    delivers the named refutation rather than a weakened proof.  The true fold over `m` is over
    `groupU` (`stageU_is_the_fold_over_m`), and only two of the three `groupU`s are `readStageU`s.
  * `readStageU`'s identification with the repo's inverse-QFT countdown carries `ReadIsTwoRegQFT`'s
    own hypotheses (`0 < W`, `gb + W ≤ dim`); §4's corollary carries them too.  Without the fit
    condition `uc_eval` is the ZERO matrix on both sides (`pad_u_ill_typed`).
  * `ReadIsTwoRegQFT`'s residue **R1** (`MirrorIsBitReversalConjugation`) is untouched, so the
    per-block reference is still `map_qubits (mirrorWire …) (countdown W W)` and NOT yet
    `IQFTStageSpec.idealReadRef`.
  * Nothing here says the ladder is the correct inverse Fourier transform of the exponent
    register, nor anything about outcome probabilities.  That is the seam's `realizes` field.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each
  deliverable.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (arrs)
open FormalRV.Shor.Program.GE2021IdealQFT
  (ge2021IdealQFTFullShor ge2021IdealQFTFullShorInst ge2021IdealQFTGadgets idealEnv idealEnvG)
open FormalRV.Shor.ProgramAdapters.SignedBasis (comUnitary LowersToUnitary)
open FormalRV.Shor.ProgramAdapters.SignedTopLevel (comOps)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies (idealReadBody)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope
  (idealQFTStageCall idealQFTStageInst)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT
  (readStageU readLadderU readEnv mirrorWire UHas uHas_foldl_of_mem uc_eval_skip
   readStageU_contains_CNOT readStageU_is_mirrored_countdown)
open FormalRV.SQIRPort (controlled_Rz map_qubits real_QFTinv_layer)

set_option autoImplicit false

-- The instantiated stage is a fully unrolled `.seq` chain of 13 gates; the `rfl`s that read it
-- need more than the default unfolding budget.  Nothing here is `decide`d.
set_option maxRecDepth 40000
set_option maxHeartbeats 1000000

/-! ## §1. ⚠ THE GADGET-BODY ROUTE IS CLOSED, AND THIS IS THE NAMED REASON

`ReadIsTwoRegQFT.call_does_not_lower` states it for an abstract `.call`.  What is needed is the
statement about the SHIPPED body, because that is the term a composition proof would have had to
attack. -/

/-- The `gIdealIQFT` gadget body, transcribed — and anchored below, so it cannot drift. -/
def idealIQFTBody : Circ :=
  Circ.forRange "m" (GExpr.lit 0) (GExpr.var "numMults")
    (Circ.call "gIdealIQFTRead"
      [GExpr.var "wExp", GExpr.var "expWire", GExpr.var "m", GExpr.var "nA"] MapExpr.idM)

/-- ⚠ **THE ANCHOR (V5).**  The subject term is read out of the shipped gadget library by
`GadgetEnv.find`, not transcribed. -/
theorem idealIQFTBody_is_library :
    ((ge2021IdealQFTGadgets.find "gIdealIQFT").map (·.body)) = some idealIQFTBody := rfl

/-- **★ THE REASON, GENERAL FORM.**  `Circ.toBaseCom` has no `.call` arm.  (Restated from
`ReadIsTwoRegQFT.call_does_not_lower` so this module's §1 is self-contained.) -/
theorem call_does_not_lower {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (nm : String) (args : List GExpr) :
    (Circ.call nm args MapExpr.idM).toBaseCom aenv dim env off = (none : Option (BaseCom dim)) := rfl

/-- **★★★★★ THE REASON, AT THE SHIPPED BODY.**  At the shipped bindings the loop runs three times,
each trip is a `.call`, and the whole `forRange` fold collapses to `none`.  So no amount of loop
machinery could have folded `ReadIsTwoRegQFT.idealReadBody_lowersTo_readStageU` up at this level:
there is nothing to fold. -/
theorem idealIQFTBody_does_not_lower (dim off : Nat) :
    idealIQFTBody.toBaseCom arrs dim idealEnvG off = (none : Option (BaseCom dim)) := rfl

/-- ⚠ **CONTROL (V2, empty range) — the failure is the CALLS, not the loop shape.**  Rebind
`numMults := 0` and the very same body lowers, to `Com.cskip`.  So `idealIQFTBody_does_not_lower`
is attributable to the `.call` nodes the loop visits, not to `forRange` being unlowerable. -/
theorem idealIQFTBody_lowers_at_zero_numMults (dim off : Nat) :
    idealIQFTBody.toBaseCom arrs dim (("numMults", 0) :: idealEnvG) off
      = some (Com.cskip : BaseCom dim) := rfl

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition.idealIQFTBody_is_library
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition.call_does_not_lower
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition.idealIQFTBody_does_not_lower
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition.idealIQFTBody_lowers_at_zero_numMults

/-! ## §2. ★★★★★★ THE INSTANTIATED STAGE LOWERS, AND ITS UNITARY IS THE FOLD OF LADDER CELLS -/

/-- **The unitary ONE instantiated group emits.**  `toBaseCom`'s `forRange` arm folds from
`some Com.cskip` and `Circ.instantiate`'s from `.skip`, so the seed `SKIP` is not decoration — it is
the shape both produce.  `gb` is the group's BLOCK base and `k₀`, `k₁` are the indices, WITHIN that
block, of the group's two ladder cells. -/
noncomputable def groupU (dim gb k0 k1 : Nat) : BaseUCom dim :=
  UCom.seq (UCom.seq BaseUCom.SKIP (readLadderU dim gb k0)) (readLadderU dim gb k1)

/-- **The whole stage-(5) unitary** — three groups, seeded at `SKIP`, with the block bases the
shipped schedule forces: `wExp = 2`, `numMults = 3`, `nA = 4`, `expWire = 400`.

⚠ Read the cell indices: groups `0` and `1` share the block base `off+400` and carry cells
`0,1` and `2,3`; group `2` starts a NEW block at `off+404`.  That is the block split, visible in
the syntax. -/
noncomputable def stageU (dim off : Nat) : BaseUCom dim :=
  UCom.seq (UCom.seq (UCom.seq BaseUCom.SKIP
      (groupU dim (off + 400) 0 1)) (groupU dim (off + 400) 2 3)) (groupU dim (off + 404) 0 1)

/-- **★★★★★★ DELIVERABLE — THE WHOLE STAGE LOWERS, AND ITS UNITARY IS `stageU`.**

One `rfl` against the INSTANTIATED stage-(5) term.  Every cell is
`ReadIsTwoRegQFT.readLadderU`, the same object the single-group result is stated about — so this
really is that result lifted through the outer `m` loop, not a fresh transcription.

⚠ `off` is universally quantified and `dim` is free: no wire fit is assumed here, because this is a
SYNTACTIC identification.  The fit conditions enter in §4, where matrices do. -/
theorem stage_lowering_is_stageU (dim off : Nat) :
    (idealQFTStageInst.toBaseCom arrs dim idealEnvG off).bind comUnitary
      = some (stageU dim off) := rfl

/-- …and in `LowersToUnitary` form, which is what the loop/gadget calculus consumes. -/
theorem stage_lowersToUnitary (dim off : Nat) :
    LowersToUnitary arrs dim idealQFTStageInst idealEnvG off (stageU dim off) :=
  stage_lowering_is_stageU dim off

/-- **★ THE SUBJECT TERM IS THE SHIPPED PROGRAM'S STAGE (5).**  Reuses
`PhysFactorScope.idealQFTInst_reaches_the_qft_stage`, so the unitary above is the sixth `.seq`
factor of `ge2021IdealQFTFullShorInst` and not an isolated gadget. -/
theorem shipped_program_reaches_a_stage_that_lowers_to_stageU (dim off : Nat) :
    ∃ p1 p2 p3 p4 p5 tail : Circ,
      ge2021IdealQFTFullShorInst
        = Circ.seq p1 (Circ.seq p2 (Circ.seq p3 (Circ.seq p4 (Circ.seq p5
            (Circ.seq idealQFTStageInst tail)))))
      ∧ LowersToUnitary arrs dim idealQFTStageInst idealEnvG off (stageU dim off) := by
  obtain ⟨p1, p2, p3, p4, p5, tail, hchain⟩ :=
    FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.idealQFTInst_reaches_the_qft_stage
  exact ⟨p1, p2, p3, p4, p5, tail, hchain, stage_lowersToUnitary dim off⟩

/-- …and the uninstantiated anchor, so the `.call` in §1 and the term in §2 are the same stage. -/
theorem stageCall_is_stage_five :
    ∃ p1 p2 p3 p4 p5 tail : Circ,
      ge2021IdealQFTFullShor
        = Circ.seq p1 (Circ.seq p2 (Circ.seq p3 (Circ.seq p4 (Circ.seq p5
            (Circ.seq idealQFTStageCall tail))))) :=
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.idealQFTStageCall_is_stage_five

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition.stage_lowering_is_stageU
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition.stage_lowersToUnitary
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition.shipped_program_reaches_a_stage_that_lowers_to_stageU
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition.stageCall_is_stage_five

/-! ## §3. ⚠⚠ THE SPLIT IS BY BLOCK, NOT BY GROUP

`ReadIsTwoRegQFT.shipped_group1_is_not_block_aligned` rejects group `1`.  Here is what that
rejection means on the composition side: two of the three groups ARE standalone reads and one is
not. -/

/-- Unfolding lemma — `rfl`, but named so the proofs below read. -/
theorem readStageU_two_cells (dim gb : Nat) :
    readStageU dim gb 2
      = UCom.seq (UCom.seq BaseUCom.SKIP (readLadderU dim gb 0)) (readLadderU dim gb 1) := rfl

/-- …and at width 4, which is block A. -/
theorem readStageU_four_cells (dim gb : Nat) :
    readStageU dim gb 4
      = UCom.seq (UCom.seq (UCom.seq (UCom.seq BaseUCom.SKIP (readLadderU dim gb 0))
          (readLadderU dim gb 1)) (readLadderU dim gb 2)) (readLadderU dim gb 3) := rfl

/-- **★ A GROUP THAT STARTS A BLOCK IS EXACTLY A WIDTH-2 READ.**  `groupU`'s fold shape and
`readStageU`'s coincide at cell indices `0, 1`. -/
theorem groupU_at_block_start_is_a_read (dim gb : Nat) :
    groupU dim gb 0 1 = readStageU dim gb 2 := rfl

/-- Group `0` — block A's first two wires. -/
theorem group0_is_a_standalone_read (dim off : Nat) :
    groupU dim (off + 400) 0 1 = readStageU dim (off + 400) 2 := rfl

/-- Group `2` — block B, both of its wires. -/
theorem group2_is_a_standalone_read (dim off : Nat) :
    groupU dim (off + 404) 0 1 = readStageU dim (off + 404) 2 := rfl

/-- A ladder cell at index `2` has a two-gate phase fold; a cell at index `0` has none.  Constructor
clash, so this is not a shape test dressed up: it is the presence of a controlled phase. -/
theorem readLadderU_two_ne_zero_cell (dim gb gb' : Nat) :
    readLadderU dim gb 2 ≠ readLadderU dim gb' 0 := by
  intro h
  injection h with h1 _
  cases h1

/-- …the same at index `4`, which §5 needs. -/
theorem readLadderU_four_ne_zero_cell (dim gb gb' : Nat) :
    readLadderU dim gb 4 ≠ readLadderU dim gb' 0 := by
  intro h
  injection h with h1 _
  cases h1

/-- **⚠★★★★★ REFUTATION — GROUP `1` IS NOT A STANDALONE READ ON ITS OWN TWO WIRES.**

Were the stage the fold over `m` of PER-GROUP reads, group `1` would emit
`readStageU dim (off+402) 2`.  It does not: its first cell is `readLadderU dim (off+400) 2`, a cell
whose phase fold reaches back to wires `off+400, off+401`, whereas a block-starting cell has an
empty fold.  ⇒ the tensor split is by BLOCK, and this is the theorem that forces it. -/
theorem group1_is_not_a_standalone_read (dim off : Nat) :
    groupU dim (off + 400) 2 3 ≠ readStageU dim (off + 402) 2 := by
  intro h
  rw [readStageU_two_cells] at h
  injection h with h1 _
  injection h1 with _ h2
  exact readLadderU_two_ne_zero_cell dim (off + 400) (off + 402) h2

/-- A `CNOT` inside a ladder cell's phase fold, named at concrete wires.  Same inner navigation as
`ReadIsTwoRegQFT.readStageU_contains_CNOT`, at the CELL rather than the whole stage — which is what
`stageU` is built from. -/
theorem readLadderU_contains_CNOT {dim : Nat} (gb j k : Nat) (hjk : j < k) :
    UHas (BaseUCom.CNOT (gb + j) (gb + k) : BaseUCom dim) (readLadderU dim gb k) := by
  refine Or.inr (Or.inl ?_)
  refine uHas_foldl_of_mem (BaseUCom.CNOT (gb + j) (gb + k) : BaseUCom dim)
    (fun j => controlled_Rz (gb + j) (gb + k) (-(Real.pi / (2 : ℝ) ^ (k - j)))) j
    ?_ (List.range k) (List.mem_range.mpr hjk) _
  exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition.readStageU_two_cells
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition.readStageU_four_cells
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition.groupU_at_block_start_is_a_read
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition.group0_is_a_standalone_read
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition.group2_is_a_standalone_read
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition.readLadderU_two_ne_zero_cell
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition.readLadderU_four_ne_zero_cell
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition.group1_is_not_a_standalone_read
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition.readLadderU_contains_CNOT

/-! ## §4. ★★★★★★ THE STAGE IS (BLOCK A READ) THEN (BLOCK B READ) -/

/-- **The honest fold over `m`** — a matrix product of the THREE per-group unitaries, in program
order.  This is the shape "a fold over `m`" asks for; what it is a fold of is `groupU`, and §3 shows
only two of the three `groupU`s are `readStageU`s. -/
theorem stageU_is_the_fold_over_m (dim off : Nat) (hdim : 0 < dim) :
    (uc_eval (stageU dim off) : Square dim)
      = uc_eval (groupU dim (off + 404) 0 1)
        * (uc_eval (groupU dim (off + 400) 2 3) * uc_eval (groupU dim (off + 400) 0 1)) := by
  have hs : (uc_eval (BaseUCom.SKIP : BaseUCom dim) : Square dim) = 1 := uc_eval_skip hdim
  show (uc_eval (UCom.seq (UCom.seq (UCom.seq BaseUCom.SKIP
      (groupU dim (off + 400) 0 1)) (groupU dim (off + 400) 2 3))
      (groupU dim (off + 404) 0 1)) : Square dim) = _
  simp only [uc_eval_seq, hs, Matrix.mul_one]

/-- **★★★★★★ DELIVERABLE — THE BLOCK DECOMPOSITION.**

The instantiated stage's unitary is the width-4 read on Ekerå–Håstad block A (`off+400 … off+403`,
groups `0` and `1`) followed by the width-2 read on block B (`off+404, off+405`, group `2`).

⚠ This is a COMPOSITION equation.  The two factors act on disjoint wire windows — visible in
`stage_lowering_is_stageU`, which pins every cell's base wire — and that is what makes the
composition a tensor product, but no support lemma is proved here and no `⊗` is claimed. -/
theorem stageU_is_the_two_block_read (dim off : Nat) (hdim : 0 < dim) :
    (uc_eval (stageU dim off) : Square dim)
      = uc_eval (UCom.seq (readStageU dim (off + 400) 4) (readStageU dim (off + 404) 2)) := by
  have hs : (uc_eval (BaseUCom.SKIP : BaseUCom dim) : Square dim) = 1 := uc_eval_skip hdim
  show (uc_eval (UCom.seq (UCom.seq (UCom.seq BaseUCom.SKIP
      (groupU dim (off + 400) 0 1)) (groupU dim (off + 400) 2 3))
      (groupU dim (off + 404) 0 1)) : Square dim) = _
  rw [readStageU_four_cells, readStageU_two_cells]
  simp only [groupU, uc_eval_seq, hs, Matrix.mul_one, Matrix.mul_assoc]

/-- **★★★★★ …AND EACH BLOCK IS THE REPO'S INVERSE-QFT COUNTDOWN, MIRRORED.**

Chains §4 with `ReadIsTwoRegQFT.readStageU_is_mirrored_countdown` at both blocks.  This is the
two-factor shape the measured ground truth reports.  Both fit conditions are hypotheses, because
`uc_eval` is the ZERO matrix on an ill-typed leaf and a version without them would be `0 = 0`. -/
theorem stage_is_two_mirrored_countdowns (dim off : Nat) (hdim : 0 < dim)
    (hfit : off + 406 ≤ dim) :
    (uc_eval (stageU dim off) : Square dim)
      = uc_eval (map_qubits (mirrorWire (off + 404) 2)
            (real_QFTinv_layer.countdown 2 2 : BaseUCom 2) : BaseUCom dim)
        * uc_eval (map_qubits (mirrorWire (off + 400) 4)
            (real_QFTinv_layer.countdown 4 4 : BaseUCom 4) : BaseUCom dim) := by
  rw [stageU_is_the_two_block_read dim off hdim]
  show (uc_eval (readStageU dim (off + 404) 2) : Square dim)
      * uc_eval (readStageU dim (off + 400) 4) = _
  rw [readStageU_is_mirrored_countdown (dim := dim) (off + 400) 4 (by omega) (by omega),
    readStageU_is_mirrored_countdown (dim := dim) (off + 404) 2 (by omega) (by omega)]

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition.stageU_is_the_fold_over_m
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition.stageU_is_the_two_block_read
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition.stage_is_two_mirrored_countdowns

/-! ## §5. ⚠ IT IS **NOT** A SINGLE SIX-WIRE READ — two independent refutations, plus a naming -/

/-- **(i) CONSTRUCTOR CLASH ON THE FIFTH CELL.**  A width-6 read's fifth cell is
`readLadderU (off+400) 4`, with four controls.  `stage_lowering_is_stageU` pins the shipped stage's
fifth cell to `readLadderU (off+404) 0`, with none. -/
theorem shipped_fifth_cell_is_not_the_six_wire_cell (dim off : Nat) :
    readLadderU dim (off + 400) 4 ≠ readLadderU dim (off + 404) 0 :=
  readLadderU_four_ne_zero_cell dim (off + 400) (off + 404)

/-- **(ii) THE CROSS-BLOCK GATE — the physical content of the difference, POSITIVE HALF ONLY.**

A width-6 read carries a controlled phase from wire `off+400` onto wire `off+404` — a `CNOT`
between the two Ekerå–Håstad registers.  Named at concrete wires by reuse of
`ReadIsTwoRegQFT.readStageU_contains_CNOT`.

⚠ **THIS IS NOT ITSELF A REFUTATION.**  That `stageU dim off` does NOT contain this gate is not
proved here (`UHas` is a positive predicate and `¬ UHas` over a 13-gate tree with `controlled_Rz`
leaves is a separate case bash).  The refutations are (i) and (iii); this theorem only says what a
width-6 read would have had to do. -/
theorem six_wire_read_has_a_cross_block_CNOT (dim off : Nat) :
    UHas (BaseUCom.CNOT (off + 400) (off + 404) : BaseUCom dim)
      (readStageU dim (off + 400) 6) :=
  readStageU_contains_CNOT (off + 400) 6 0 4 (by omega) (by omega)

/-- **(iii) THE OP COUNT.**  Block A as a single width-4 read emits 4 Hadamards and 6 controlled
phases; block B, 2 and 1.  Every number is `comOps` of `Bodies.idealReadBody`'s own lowering at the
corresponding bindings, so none is asserted. -/
theorem blockA_read_has_ten_ops (dim off : Nat) :
    ((idealReadBody.toBaseCom [] dim (readEnv 400 4 0 4) off).map comOps) = some 10 := rfl

theorem blockB_read_has_three_ops (dim off : Nat) :
    ((idealReadBody.toBaseCom [] dim (readEnv 404 2 0 2) off).map comOps) = some 3 := rfl

theorem six_wire_read_has_twentyone_ops (dim off : Nat) :
    ((idealReadBody.toBaseCom [] dim (readEnv 400 6 0 6) off).map comOps) = some 21 := rfl

/-- **★★★★★ THE COUNT LEDGER.**  The shipped stage's lowering has `10 + 3` ops — the two-block
split — and a single six-wire read would have `21`.  The first conjunct is
`PhysFactorScope.idealQFTStage_lowering_has_thirteen_ops`, reused unchanged. -/
theorem stage_op_count_is_the_block_split (dim off : Nat) :
    ((idealQFTStageInst.toBaseCom arrs dim idealEnvG off).map comOps) = some (10 + 3)
    ∧ ((idealReadBody.toBaseCom [] dim (readEnv 400 6 0 6) off).map comOps) = some 21
    ∧ (10 + 3 : Nat) ≠ 21 :=
  ⟨FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.PhysFactorScope.idealQFTStage_lowering_has_thirteen_ops
      dim off,
    six_wire_read_has_twentyone_ops dim off, by omega⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition.shipped_fifth_cell_is_not_the_six_wire_cell
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition.six_wire_read_has_a_cross_block_CNOT
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition.blockA_read_has_ten_ops
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition.blockB_read_has_three_ops
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition.six_wire_read_has_twentyone_ops
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition.stage_op_count_is_the_block_split

/-! ## §6. ⚠ ANTI-VACUITY — named gates, a count, and a firing control at `numMults = 0`

Per this repo's rule none of these is a shape test: each pins a NAMED gate at a CONCRETE wire, or a
count, or exhibits the degenerate instance and shows the discriminant fails on it. -/

/-- **★ A NAMED GATE IN THE COMPOSITE — the last block's closing Hadamard, wire `off+405`.**  It
lives in group `2`'s second cell, i.e. in block B, so the composite is not block A alone. -/
theorem stageU_contains_H_405 (dim off : Nat) :
    UHas (BaseUCom.H (off + 405) : BaseUCom dim) (stageU dim off) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

/-- **★ …AND A CROSS-GROUP CONTROL INSIDE BLOCK A — `CNOT (off+402) (off+403)`.**  Emitted by
group `1`, whose ladder continues block A's. -/
theorem stageU_contains_cross_group_CNOT (dim off : Nat) :
    UHas (BaseUCom.CNOT (off + 402) (off + 403) : BaseUCom dim) (stageU dim off) :=
  Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
    (readLadderU_contains_CNOT (off + 400) 2 3 (by omega)))))))

/-- **★★ THE GATE THAT ONLY A CONTINUED LADDER CAN SUPPLY — `CNOT (off+400) (off+403)`.**  Control
in group `0`'s window, target in group `1`'s.  No fold of per-group width-2 reads contains it, so
this single gate is the positive counterpart of `group1_is_not_a_standalone_read`. -/
theorem stageU_contains_cross_group_long_CNOT (dim off : Nat) :
    UHas (BaseUCom.CNOT (off + 400) (off + 403) : BaseUCom dim) (stageU dim off) :=
  Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
    (readLadderU_contains_CNOT (off + 400) 0 3 (by omega)))))))

/-- **★ …AND BLOCK B'S OWN LADDER IS NON-DEGENERATE — `CNOT (off+404) (off+405)`.**  Both blocks
therefore carry a controlled phase, so neither factor of §4 is an empty product. -/
theorem stageU_contains_blockB_CNOT (dim off : Nat) :
    UHas (BaseUCom.CNOT (off + 404) (off + 405) : BaseUCom dim) (stageU dim off) :=
  Or.inr (Or.inr (Or.inr (Or.inr
    (readLadderU_contains_CNOT (off + 404) 0 1 (by omega)))))

/-- ⚠ **CONTROL (V2) — AT `numMults = 0` THE STAGE IS THE IDENTITY.**  `Circ.instantiate`'s
`forRange` arm folds from `.skip`, so a zero-trip outer loop instantiates to `.skip` and lowers to
`Com.cskip`, whose composite unitary is `SKIP`. -/
theorem stage_at_zero_numMults_is_skip (dim off : Nat) :
    ((Circ.instantiate idealEnv arrs 59994 (("numMults", 0) :: idealEnvG)
        idealQFTStageCall).toBaseCom arrs dim (("numMults", 0) :: idealEnvG) off).bind comUnitary
      = some (BaseUCom.SKIP : BaseUCom dim) := rfl

/-- …and the control FIRES: the degenerate stage carries none of §6's named gates. -/
theorem stage_at_zero_numMults_has_no_named_gate (dim off : Nat) :
    ¬ UHas (BaseUCom.H (off + 405) : BaseUCom dim) (BaseUCom.SKIP : BaseUCom dim)
    ∧ ¬ UHas (BaseUCom.CNOT (off + 404) (off + 405) : BaseUCom dim)
        (BaseUCom.SKIP : BaseUCom dim) := by
  constructor
  · intro h
    have h' : (BaseUCom.H (off + 405) : BaseUCom dim) = UCom.app1 BaseUCom.U_I 0 := h
    injection h' with _ hq
    omega
  · intro h
    have h' : (BaseUCom.CNOT (off + 404) (off + 405) : BaseUCom dim)
        = UCom.app1 BaseUCom.U_I 0 := h
    simp [BaseUCom.CNOT] at h'

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition.stageU_contains_H_405
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition.stageU_contains_cross_group_CNOT
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition.stageU_contains_cross_group_long_CNOT
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition.stageU_contains_blockB_CNOT
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition.stage_at_zero_numMults_is_skip
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition.stage_at_zero_numMults_has_no_named_gate

/-! ## §7. THE LEDGER -/

/-- **★★★★★★ R2, IN ONE STATEMENT.**  The gadget body does not lower; the INSTANTIATED stage does,
to `stageU`; that unitary is the two-block read; it is not the single six-wire read; and it carries
a named gate in each block. -/
theorem stageComposition_ledger (dim off : Nat) (hdim : 0 < dim) :
    idealIQFTBody.toBaseCom arrs dim idealEnvG off = (none : Option (BaseCom dim))
    ∧ (idealQFTStageInst.toBaseCom arrs dim idealEnvG off).bind comUnitary
        = some (stageU dim off)
    ∧ (uc_eval (stageU dim off) : Square dim)
        = uc_eval (UCom.seq (readStageU dim (off + 400) 4) (readStageU dim (off + 404) 2))
    ∧ readLadderU dim (off + 400) 4 ≠ readLadderU dim (off + 404) 0
    ∧ UHas (BaseUCom.CNOT (off + 400) (off + 403) : BaseUCom dim) (stageU dim off)
    ∧ UHas (BaseUCom.H (off + 405) : BaseUCom dim) (stageU dim off) :=
  ⟨idealIQFTBody_does_not_lower dim off, stage_lowering_is_stageU dim off,
    stageU_is_the_two_block_read dim off hdim,
    shipped_fifth_cell_is_not_the_six_wire_cell dim off,
    stageU_contains_cross_group_long_CNOT dim off, stageU_contains_H_405 dim off⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition.stageComposition_ledger

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageComposition
