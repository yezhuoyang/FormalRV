import FormalRV.QEC.Kernel.Compile
import FormalRV.QEC.Kernel.Residency
import FormalRV.QEC.Kernel.Gadgets
import FormalRV.Verifier.ProofGate

/-!
# Extraction-and-decode discipline for lattice-surgery seams

This module defines `extractionOK d p`, a static scan (`stmtScanE`, `scanE` over `ExState`)
requiring every seam in `p` to be extracted for `d` rounds and then decoded, checked in time linear
in the syntax without entering loops. `compileK_extractionOK` proves that every program produced by
`Compile.compileK` satisfies it, at every source, layout and distance, and the controls show the
scan rejects unextracted, wrongly counted and undecoded seams (`unextracted_seam_rejected`,
`wrong_round_count_rejected`, `undecoded_seam_rejected`). Idle extraction on the rest of the board
cannot be a scan, because `QECStmt.extract` carries no patch list, so it is charged as
`idleChecks`, board patches times elapsed cycles times checks per round
(`idle_charge_is_zero_when_nothing_is_allocated`, `idle_charge_is_positive_on_a_live_board`).

## Why the obligation

A lattice-surgery seam is correct not because it was opened but because it was held for `d` rounds
of syndrome extraction and the syndrome was decoded. A compiler that emits the merge and forgets
the rounds, or emits the rounds and forgets the decode, produces text that looks right and is not.
The scan has the same shape as the corridor discipline of `Syscall.lean`: the loop arm only asks
that a body return the state it received, so one pass covers every trip count.

## The half this does not close

An idle logical qubit needs syndrome extraction too, since the whole board is measured every
cycle. That is not expressible as a discipline on this AST: `QECStmt.extract` carries a round
count and no patch list, so "extract patch `p`" cannot be written. §4 therefore states idle
extraction as a charge, and shows that the current compiler's charge is exactly zero because it
never allocates: every check figure reported at this layer is the active merge's extraction alone,
and the whole-board syndrome is missing.

Sections: §1 the extraction state and scan, §2 the compiler theorem, §3 the rejecting controls,
§4 the idle charge, §5 the `#verify_clean` gate.
-/

namespace FormalRV.QEC.Kernel.Discipline

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.Compile

/-! ## §1. The extraction state and the scan. -/

/-- What the discipline tracks: is a seam open, has it been extracted, is a decode owed. -/
structure ExState where
  seam      : Bool
  extracted : Bool
  owed      : Bool
  deriving DecidableEq, Repr

/-- Nothing open, nothing owed. -/
def quiet : ExState := ⟨false, false, false⟩

/-- **The per-statement discipline**, at required round count `d`.  `none` is a violation.

Note the two permissive arms: an `extract` with no seam open, and a `decode` with nothing owed, are
allowed and change nothing.  That is deliberate — those are exactly the idle-board rounds of §4, and
a discipline that rejected them would forbid the fix. -/
def stmtScanE (d : IdxExpr) : QECStmt → ExState → Option ExState
  | .alloc _, σ => some σ
  | .free, σ => some σ
  | .request _, σ => some σ
  | .mergeOp _ _, σ => if σ.seam || σ.owed then none else some ⟨true, false, false⟩
  | .condMerge _ _ _, σ => if σ.seam || σ.owed then none else some ⟨true, false, false⟩
  | .mergeBatch _, σ => if σ.seam || σ.owed then none else some ⟨true, false, false⟩
  | .extract r _, σ => if σ.seam then (if r = d then some ⟨true, true, false⟩ else none) else some σ
  | .split _, σ => if σ.seam && σ.extracted then some ⟨false, false, true⟩ else none
  | .release, σ => some σ
  | .decode r _, σ =>
      if σ.owed then (if r = d then some ⟨σ.seam, σ.extracted, false⟩ else none) else some σ
  | .magic _ _ _, σ => some σ
  -- A frame is always permitted and changes nothing.  It opens no seam, extracts nothing and
  --   owes no decode, so it is `some σ` exactly as `alloc`/`request`/`release` are.
  -- It must not be `none`.  `none` here means "a discipline violation", and a Pauli-frame update
  --   between a merge and its decode is not one — it is classical bookkeeping.  Rejecting it would
  --   make `decodeBeforeFeedforward` refuse the very programs R1 now emits.
  | .frameUpd _, σ => some σ
  | .condFrame _ _, σ => some σ
  | .ppmRot .., σ => some σ

/-- **The program scan.**  The `forRange` arm is the design: a loop is disciplined iff its body
returns the state it received.  No trip count appears. -/
def scanE (d : IdxExpr) : QECProg → ExState → Option ExState
  | .skip, σ => some σ
  | .stmt s, σ => stmtScanE d s σ
  | .seq a b, σ => match scanE d a σ with
                   | none => none
                   | some τ => scanE d b τ
  | .forRange _ _ _ body, σ =>
      match scanE d body σ with
      | none => none
      | some τ => if τ = σ then some σ else none
  -- A call is refused.  A safety scan declines to certify what it cannot see: an unresolved
  --   callee could leave a seam open or a decode owed, and threading σ unchanged would pass it.
  --   Same direction as `Syscall.syscallScan`, `Decode.ffScan` and `Exec.exec`.
  | .call _ _, _ => none

/-- **The top-level check.**  Start and end quiet: no seam left open, no decode left owed. -/
def extractionOK (d : IdxExpr) (p : QECProg) : Bool := scanE d p quiet = some quiet

/-! ## §2. The compiler cannot emit an undecoded seam. -/

/-- One surgery block runs the full cycle and returns quiet. -/
theorem surgeryBlock_scan (L : Layout) (d : IdxExpr) (ax : PKind) (ws : List IdxExpr) :
    scanE d (surgeryBlock L d ax ws) quiet = some quiet := by
  simp [surgeryBlock, scanE, stmtScanE, QECStmt.merge, quiet]

theorem surgeryBlockCond_scan (L : Layout) (d : IdxExpr) (sel : List IdxExpr) (tT tE : LTarget) :
    scanE d (surgeryBlockCond L d sel tT tE) quiet = some quiet := by
  simp [surgeryBlockCond, scanE, stmtScanE, quiet]

theorem tBlock_scan (L : Layout) (d : IdxExpr) (q m : IdxExpr) :
    scanE d (tBlock L d q m) quiet = some quiet := by
  simp [tBlock, scanE, stmtScanE, surgeryBlock, QECStmt.merge, quiet]

/-- Every per-statement lowering returns quiet — including the eight-`tBlock` `magicCCZ`. -/
theorem compileStmt_scan (L : Layout) (d : IdxExpr) (s : QecStmtS) :
    scanE d (compileStmt L d s) quiet = some quiet := by
  cases s with
  | meas _ op => exact surgeryBlock_scan L d op.axis op.wires
  | measSel _ sel oT oE => exact surgeryBlockCond_scan L d sel _ _
  | magicT q m => exact tBlock_scan L d q m
  | magicCCZ a b c mA mB mC =>
      simp only [Compile.compileStmt, scanE, tBlock_scan]
  | frameUpd _ => rfl
  | condFrame _ _ => rfl

/-- **Every compiled program is extraction-disciplined.**  At every source program, every layout
and every distance: each seam the compiler emits is held for exactly `d` rounds and its syndrome is
handed to the decoder before the next seam opens.

The loop arm needs no trip count, so this covers an RSA-scale program without entering a loop. -/
theorem compileK_scan (L : Layout) (d : IdxExpr) :
    ∀ q : QecProgS, scanE d (compileK L d q) quiet = some quiet
  | .skip => rfl
  | .stmt s => compileStmt_scan L d s
  | .seq a b => by
      simp only [compileK, scanE, compileK_scan L d a, compileK_scan L d b]
  | .forRange v lo hi b => by
      simp [compileK, scanE, compileK_scan L d b]

/-- ...stated at the top-level checker. -/
theorem compileK_extractionOK (L : Layout) (d : IdxExpr) (q : QecProgS) :
    extractionOK d (compileK L d q) = true := by
  simp [extractionOK, compileK_scan L d q]

/-! ## §3. The check is not vacuous.

A scan that accepted everything would satisfy §2.  These are the programs it must reject. -/

/-- **A seam with no extraction is rejected.** -/
theorem unextracted_seam_rejected (d : IdxExpr) :
    extractionOK d (.seq (.stmt (.mergeOp [⟨.lit 0, .lit 0, PKind.z⟩])) (.stmt .split)) =
    false := by
  simp [extractionOK, scanE, stmtScanE, quiet]

/-- **A seam extracted for the wrong number of rounds is rejected.**  `d − 1` rounds is not `d`
rounds, and the discipline is what notices. -/
theorem wrong_round_count_rejected :
    extractionOK (.lit 25)
      (.seq (.stmt (.mergeOp [⟨.lit 0, .lit 0, PKind.z⟩])) (.stmt (.extract (.lit 24)))) =
      false := by
  simp [extractionOK, scanE, stmtScanE, quiet]

/-- **An extracted but undecoded seam is rejected.**  This is the one that matters: the program
text looks complete — request, merge, `d` rounds, split, release — and the syndrome is never handed
to the decoder.  Nothing else in this repository catches it. -/
theorem undecoded_seam_rejected :
    extractionOK (.lit 25)
      (.seq (.stmt (.mergeOp [⟨.lit 0, .lit 0, PKind.z⟩]))
        (.seq (.stmt (.extract (.lit 25))) (.stmt .split))) = false := by
  simp [extractionOK, scanE, stmtScanE, quiet]

/-- ...and adding the decode fixes it, so the control discriminates the decode and not the shape. -/
theorem decoded_seam_accepted :
    extractionOK (.lit 25)
      (.seq (.stmt (.mergeOp [⟨.lit 0, .lit 0, PKind.z⟩]))
        (.seq (.stmt (.extract (.lit 25)))
          (.seq (.stmt .split) (.stmt (.decode (.lit 25)))))) = true := by
  simp [extractionOK, scanE, stmtScanE, quiet]

/-! ## §4. The idle half — a charge, not an insertion.

`QECStmt.extract` carries a round count and no patch list, so per-patch extraction is not writable
and idle extraction cannot be a scan.  It is a charge: every resident patch is measured every
cycle. -/

/-- **The idle syndrome charge.**  Board area times elapsed cycles times the per-patch, per-round
check count — the shape both Gidney papers use for their spacetime volume. -/
def idleChecks (P : ResourceLayers.PhysSpec) (d : Nat) (env : String → Nat) (p : QECProg) : Nat :=
  Residency.progBoardPatches env p * Resource.progCycles env p * P.checksPerRound 1 d

/-- **The compiler's idle charge is zero — because nothing is ever allocated.**

Not an approximation and not a modelling choice: `compileStmt` emits no `QECStmt.alloc`, so the
board is empty, so the idle term vanishes identically. Every check figure this layer reports is
therefore the active merge's extraction alone, and the whole-board syndrome — which is most of what
a real machine spends its rounds on — is missing.

This composes `Residency.noAlloc_board_zero` with the definition above; it is the defect stated as a
theorem rather than as a header caveat. -/
theorem idle_charge_is_zero_when_nothing_is_allocated
    (P : ResourceLayers.PhysSpec) (d : Nat) (env : String → Nat) (p : QECProg)
    (h : Residency.touchesBoard p = false) :
    idleChecks P d env p = 0 := by
  rw [idleChecks, Residency.noAlloc_board_zero env p h]
  simp

/-- **And the charge is not vacuous** — on a board that is allocated, it is positive.  So the zero
above is a fact about the compiler, not about `idleChecks`. -/
theorem idle_charge_is_positive_on_a_live_board
    (P : ResourceLayers.PhysSpec) (d : Nat) (hP : 0 < P.checksPerRound 1 d) :
    0 < idleChecks P d (fun _ => 0)
      (.seq (.stmt (.alloc Residency.slot)) (.stmt (.extract (.lit 25)))) := by
  have hb : Residency.progBoardPatches (fun _ => 0)
      (.seq (.stmt (.alloc Residency.slot)) (.stmt (.extract (.lit 25)))) = 1 := rfl
  have hc : Resource.progCycles (fun _ => 0)
      (.seq (.stmt (.alloc Residency.slot)) (.stmt (.extract (.lit 25)))) = 25 := rfl
  rw [idleChecks, hb, hc]
  omega

/-! ## §5. The gate. -/

#verify_clean surgeryBlock_scan
#verify_clean surgeryBlockCond_scan
#verify_clean tBlock_scan
#verify_clean compileStmt_scan
#verify_clean compileK_scan
#verify_clean compileK_extractionOK
#verify_clean unextracted_seam_rejected
#verify_clean wrong_round_count_rejected
#verify_clean undecoded_seam_rejected
#verify_clean decoded_seam_accepted
#verify_clean idle_charge_is_zero_when_nothing_is_allocated
#verify_clean idle_charge_is_positive_on_a_live_board

end FormalRV.QEC.Kernel.Discipline
