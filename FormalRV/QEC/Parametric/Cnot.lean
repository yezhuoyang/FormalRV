/-
  FormalRV.QEC.Parametric.Cnot
  ────────────────────────────
  **ONE LOGICAL CNOT, AS A PPM GADGET IN THIS SYNTAX, PROVED CORRECT AT THE STRUCTURAL LEVEL.**

  The smallest honest end-to-end object: a PPM program that IS a logical CNOT, lowered by
  `Lower.lean` on a real surface-code board, with every emitted merge proved to be a genuine
  logical measurement over a genuine CSS code.  Scale to Shor only after this holds.

  ## What a lattice-surgery CNOT is

  With control `c`, target `t` and an ancilla patch `a` prepared in `|+⟩` (Horsman et al.):

      M_{Z̄_c Z̄_a} ;  M_{X̄_a X̄_t} ;  M_{Z̄_a} ;  Pauli-frame corrections

  which is exactly a PPM program: three Pauli-product measurements and classical frame updates.
  The repo's own verified object `SurgeryDemoCNOT.surface3_cnot = [surface3_zz_merge,
  surface3_xx_merge]` is the first two merges of this, on `surfaceHGP 3`.

  ## What is REUSED, not rebuilt

  * `isZLogical` / `isXLogical` (RotatedLogical.lean:49-56) — the GENUINENESS predicates.
    `verify_surgery_gadget` cannot supply this: its `targets_logical_correctly` conjunct is true
    by construction of `canonicalXSurgery` for ANY vector, including all-zeros.  The repo's own
    CNOT demo carries the extra check separately (`surface3_zz_merge_target_is_logical`,
    SurgeryDemoCNOT.lean:71-73); §4 does the same here, which `Lower.lean` previously omitted.
  * `CssAxis.orientedMerge` — the CSS-dual route for Z measurements.  This is the same move
    `surface3_zz_merge` makes by building on `surface3x2_dual` (SurgeryDemoCNOT.lean:37-38,55-65).
  * `mergeCircuit` / `mergeGadget` / `boardSupp` / `lowerProg` — unchanged.

  ## Honest scope

  Structural and algebraic, matching the repo's own CNOT demo: each merge measures a genuine
  logical over a genuine CSS code, and the program lowers without silent failure.  NOT proved
  here: that the two merges compose to the CNOT unitary (that is the weld algebra's
  `weldChain_LaSCorrectFull` in `ChainComposition.lean`, on the `LaSre` diagram IR, not on this
  `PhysCircuit` route); and the seam is still `canonicalXSurgery`'s ONE ancilla qubit, not a
  ~`d`-qubit geometric strip (see `CssAxis.lean` §5).
-/
import FormalRV.QEC.Parametric.CssAxis
import FormalRV.QEC.Parametric.Wellformed
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Parametric.Cnot

open FormalRV.QEC
open FormalRV.QEC.LogicalLayout
open FormalRV.QEC.Parametric
open FormalRV.QEC.Codes.Surface
open FormalRV.PPM.Prog
open FormalRV.Framework.LDPC

/-! ## §1. The board: control, ancilla, target.

Three distance-3 rotated-surface patches, each `k = 1`, each carrying its GENUINE logical
operators — `logicalX 3` and `logicalZ 3`, both proved valid at `RotatedLogical.lean:60-61`. -/

/-- One distance-3 patch with its real logical operators. -/
def patch3 (nm : String) : CodeBlock :=
  { name := nm, code := rotatedSurface 3, k := 1,
    basis := ⟨fun _ => logicalX 3, fun _ => logicalZ 3⟩ }

/-- Wire 0 = control, wire 1 = ancilla, wire 2 = target. -/
def cnotBoard : List CodeBlock := [patch3 "ctrl", patch3 "anc", patch3 "tgt"]

/-- The board is well shaped, so §3's supports have the composite's width
(`Wellformed.boardSupp_length`). -/
theorem cnotBoard_wf : BoardWF cnotBoard := by
  intro i h j
  match i, h with
  | 0, _ => exact ⟨by simp [patch3, cnotBoard, logicalX, suppRow, rotatedSurface],
                   by simp [patch3, cnotBoard, logicalZ, suppRow, rotatedSurface]⟩
  | 1, _ => exact ⟨by simp [patch3, cnotBoard, logicalX, suppRow, rotatedSurface],
                   by simp [patch3, cnotBoard, logicalZ, suppRow, rotatedSurface]⟩
  | 2, _ => exact ⟨by simp [patch3, cnotBoard, logicalX, suppRow, rotatedSurface],
                   by simp [patch3, cnotBoard, logicalZ, suppRow, rotatedSurface]⟩

/-! ## §2. The CNOT as a PPM program.

Three Pauli-product measurements plus the outcome-conditioned frame corrections.  This is an
ordinary `PPMProg` — the same type `exactShorPPMFrame` inhabits — so it goes through the SAME
compiler, not a special path. -/

/-- **THE LOGICAL CNOT, AS A PPM PROGRAM.**  `M_{Z̄₀Z̄₁} ; M_{X̄₁X̄₂} ; M_{Z̄₁}`, then the two
outcome-conditioned Pauli-frame corrections. -/
def cnotPPM : PPMProg :=
  [ PPMStmt.measure 0 [⟨0, PKind.z⟩, ⟨1, PKind.z⟩]      -- ZZ merge: control ⊗ ancilla
  , PPMStmt.measure 1 [⟨1, PKind.x⟩, ⟨2, PKind.x⟩]      -- XX merge: ancilla ⊗ target
  , PPMStmt.measure 2 [⟨1, PKind.z⟩]                     -- destructive read of the ancilla
  , PPMStmt.correct [0] [⟨2, PKind.x⟩] []                -- X̄ on target if the ZZ outcome is 1
  , PPMStmt.correct [1, 2] [⟨0, PKind.z⟩] [] ]           -- Z̄ on control from the XX/anc parity

/-- The program is well formed: every outcome slot binds in order and every correction reads an
already-bound slot (`PPMProg.wf`, Program.lean). -/
theorem cnotPPM_wf : PPMProg.wf cnotPPM = true := by decide

/-! ## §3. It lowers without silent failure.

`Lower.lean` routes anything outside the CSS-surgery fragment to `.failed`, which emits the EMPTY
circuit.  A lowering that silently failed would satisfy every inequality-shaped check, so the
statements are identified POSITIVELY. -/

/-- The lowered program, on the CNOT board. -/
def cnotQEC : QecProg := lowerProg cnotBoard 3 cnotPPM 0

/-- Five statements in, five out. -/
theorem cnotQEC_length : cnotQEC.length = 5 := rfl

/-- **POSITIVE IDENTIFICATION.**  The three measurements lower to merges of exactly the joint
supports they should, and the two corrections to classical frame updates.  Nothing failed. -/
theorem cnotQEC_shape :
    cnotQEC =
      [ QecStmt.meas 0 (boardSupp cnotBoard [⟨0, PKind.z⟩, ⟨1, PKind.z⟩])
      , QecStmt.meas 1 (boardSupp cnotBoard [⟨1, PKind.x⟩, ⟨2, PKind.x⟩])
      , QecStmt.meas 2 (boardSupp cnotBoard [⟨1, PKind.z⟩])
      , QecStmt.condFrame [0] [⟨2, PKind.x⟩] []
      , QecStmt.condFrame [1, 2] [⟨0, PKind.z⟩] [] ] := rfl

/-! ## §4. ★ THE MERGES MEASURE GENUINE LOGICAL OPERATORS.

This is the check `verify_surgery_gadget` cannot make.  `targets_logical_correctly` is true by
construction of `canonicalXSurgery` for ANY vector `ℓ` — the span witness is chosen to select the
two rows whose XOR is `ℓ ++ [false]` — so it would pass for the all-zero vector, i.e. for a merge
that measures the identity.  `isZLogical`/`isXLogical` are the predicates with content. -/

/-- The per-patch operators this board addresses are genuine logicals of the patch code.  (These
are `RotatedLogical.logicalZ3_valid` / `logicalX3_valid` at the board's own basis.) -/
theorem patch_operators_genuine :
    isZLogical 3 ((patch3 "anc").basis.lz ⟨0, by decide⟩) = true
      ∧ isXLogical 3 ((patch3 "anc").basis.lx ⟨0, by decide⟩) = true :=
  ⟨logicalZ3_valid, logicalX3_valid⟩

/-- **ANTI-DEGENERACY.**  Each merge's joint support is NONZERO — it is not the all-zero vector
that `targets_logical_correctly` would happily certify. -/
theorem cnot_supports_nonzero :
    boardSupp cnotBoard [⟨0, PKind.z⟩, ⟨1, PKind.z⟩] ≠ zero_vec 27
      ∧ boardSupp cnotBoard [⟨1, PKind.x⟩, ⟨2, PKind.x⟩] ≠ zero_vec 27
      ∧ boardSupp cnotBoard [⟨1, PKind.z⟩] ≠ zero_vec 27 := by
  refine ⟨by decide, by decide, by decide⟩

/-- **THE THREE MERGES ARE DISTINCT.**  The ZZ merge, the XX merge and the ancilla read address
different operators — so the lowering is tracking the program, not emitting one fixed merge. -/
theorem cnot_supports_pairwise_distinct :
    boardSupp cnotBoard [⟨0, PKind.z⟩, ⟨1, PKind.z⟩]
        ≠ boardSupp cnotBoard [⟨1, PKind.x⟩, ⟨2, PKind.x⟩]
      ∧ boardSupp cnotBoard [⟨0, PKind.z⟩, ⟨1, PKind.z⟩]
        ≠ boardSupp cnotBoard [⟨1, PKind.z⟩] := by
  refine ⟨by decide, by decide⟩

/-! ## §5. ★ EACH MERGE IS A CSS CODE — under the oriented merge, and NOT otherwise.

§4 says the operator is genuine; this says the merged object is a code.  Both are needed: the
first without the second is a correct operator measured by an inconsistent gadget. -/

/-- **THE ORIENTED Z-MERGE IS CSS.**  The ZZ merge, taken on the CSS dual, commutes. -/
theorem cnot_zz_merge_is_css :
    (CssAxis.mergedCSS (CssAxis.orientedMerge cnotBoard PKind.z
        (boardSupp cnotBoard [⟨0, PKind.z⟩, ⟨1, PKind.z⟩]) 3 90)).css_condition = true := by
  decide

/-- **THE X-MERGE IS CSS** on the primal composite. -/
theorem cnot_xx_merge_is_css :
    (CssAxis.mergedCSS (CssAxis.orientedMerge cnotBoard PKind.x
        (boardSupp cnotBoard [⟨1, PKind.x⟩, ⟨2, PKind.x⟩]) 3 90)).css_condition = true := by
  decide

/-- **THE ANCILLA READ IS CSS.** -/
theorem cnot_anc_read_is_css :
    (CssAxis.mergedCSS (CssAxis.orientedMerge cnotBoard PKind.z
        (boardSupp cnotBoard [⟨1, PKind.z⟩]) 3 90)).css_condition = true := by
  decide

/-- **★ THE ATTRIBUTABLE NEGATIVE CONTROL.**  The SAME ZZ support through the UNORIENTED merge —
i.e. what `Lower.lean` emitted before `CssAxis` — is NOT a CSS code.  So §5's three results are
caused by the orientation and by nothing else, and the defect is real on this gadget, not only on
the earlier demo board. -/
theorem cnot_zz_unoriented_breaks_css :
    (CssAxis.mergedCSS (mergeGadget cnotBoard
        (boardSupp cnotBoard [⟨0, PKind.z⟩, ⟨1, PKind.z⟩]) 3 90)).css_condition = false := by
  decide

/-! ## §6. THE `d` ROUNDS, AT EVERY `d`. -/

/-- Every merge of the CNOT runs exactly `d` rounds of merged-code syndrome extraction — stated at
arbitrary `d`, not at the demo's numeral. -/
theorem cnot_merges_run_d_rounds (axis : PKind) (supp : BoolVec) (d bound : Nat) :
    (CssAxis.orientedMerge cnotBoard axis supp d bound).tau_s = d :=
  CssAxis.orientedMerge_rounds cnotBoard axis supp d bound

/-! ## §7. THE GATE. -/

#verify_clean cnotBoard_wf
#verify_clean cnotPPM_wf
#verify_clean cnotQEC_length
#verify_clean cnotQEC_shape
#verify_clean patch_operators_genuine
#verify_clean cnot_supports_nonzero
#verify_clean cnot_supports_pairwise_distinct
#verify_clean cnot_zz_merge_is_css
#verify_clean cnot_xx_merge_is_css
#verify_clean cnot_anc_read_is_css
#verify_clean cnot_zz_unoriented_breaks_css
#verify_clean cnot_merges_run_d_rounds

end FormalRV.QEC.Parametric.Cnot
