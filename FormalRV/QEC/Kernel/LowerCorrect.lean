/-
  FormalRV.QEC.Kernel.LowerCorrect
  ────────────────────────────────
  **THE LOWERING MEASURES WHAT THE SOURCE SAYS.**

  The architecture: semantic correctness stops at the PPM layer.  Below it a SYNTACTIC correspondence
  suffices — provided the QEC duties are discharged.  This module discharges two of the four:

      PPM GADGET LOWERED CORRECTLY          — every `QecStmtS` emits the seams its gadget needs
      LOGICAL PAULI MEASUREMENT LOWERED     — and the operator each seam measures is the one the
        CORRECTLY                             SOURCE STATEMENT NAMED, with its axis and its wires

  That second one is the load-bearing claim of the whole lowering.  A compiler that emitted a
  perfectly disciplined surgery block measuring `X̄₀X̄₁` where the source asked for `Z̄₀Z̄₁` would pass
  every other check in this layer: the seam count, the syscall discipline, the extraction discipline,
  the board, the cost columns.  None of them look at the operator.

  ## WHAT IS PROVED

      meas_lowers_to_its_own_pauli        ★★ `.meas dst op` measures exactly `op` — nothing else
      measSel_lowers_to_the_branch        ★★ `.measSel` measures the branch its parity selects
      magicT_lowers_to_joint_ZZ           ★  `.magicT q m` measures the joint `Z̄_q Z̄_m`
      magicCCZ_emits_eight_measurements   ★  the Cain–Xu arm emits eight, not one
      axis_is_carried / wires_are_carried ★  negative controls: a lowering that flipped the axis or
                                             dropped a wire would fail these

  ## ⚠ WHAT THIS DOES NOT DISCHARGE

  * That `Compile.tBlock` is the RIGHT gadget.  It measures the joint `Z̄_q Z̄_m` correctly and then
    stops; Litinski's π/8 block needs a second measurement destroying the magic patch.  See
    `MagicWeld.tBlock_is_not_the_gadget`.  This module proves the emitted seam measures what it
    claims; `MagicWeld` proves the emitted SEQUENCE is half a teleportation.
  * That the extraction circuit measures the surface code's stabilizers.  That is duty 1's second
    half, it is proved on another rail (`QEC/Circuit/CircuitSemantics.extractionRound_measures_code`)
    and it is NOT yet welded to `QECStmt.extract`.
  * Anything about loops: `progOperators`' `forRange` arm is `[]`, because the operator a loop
    measures depends on the trip index.  Every theorem here is about a straight-line BLOCK, which is
    what `compileStmt` emits.  Stated rather than hidden.

  No `sorry`, no `axiom`, no `native_decide`.  Every theorem `#verify_clean`-gated in §5.
-/
import FormalRV.QEC.Kernel.Compile
import FormalRV.QEC.Kernel.StmtSem
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Kernel.LowerCorrect

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.Compile
open FormalRV.QEC.Kernel.Adaptive
open FormalRV.QEC.Kernel.LPauli

/-! ## §1. What a compiled block measures. -/

/-- **THE OPERATORS A STRAIGHT-LINE BLOCK HANDS TO THE CODE**, in order.  Syscalls, extraction,
split and magic draws measure nothing — that is `StmtSem.nonMerge_operator_is_empty`, and it is why
only the two seam constructors contribute here.

⚠ The `forRange` arm is `[]` by design: which operator a loop measures depends on the trip index, so
a trip-blind list would be a lie.  `compileStmt` emits straight-line blocks, which is the scope of
every theorem below. -/
def progOperators (outs : Outcomes) (env : String → Nat) : QECProg → List GTarget
  | .skip => []
  | .stmt (.mergeOp t) => [groundTarget env t]
  | .stmt (.condMerge sel tT tE) =>
      [groundTarget env (if parityOf outs env sel then tT else tE)]
  | .stmt _ => []
  | .seq a b => progOperators outs env a ++ progOperators outs env b
  | .forRange _ _ _ _ => []
  -- ★ `[]` for the same reason `forRange` gives `[]`: which operator a CALL measures depends on
  --   the arguments, and a caller-blind list would be a lie.  Resolve first.
  | .call _ _ => []

/-! ## §2. ★★ THE LOGICAL PAULI MEASUREMENT IS LOWERED CORRECTLY. -/

/-- **★★ `.meas dst op` MEASURES EXACTLY `op`.**

The compiled block is `request ; merge ; extract d ; split ; release ; decode d`, and the ONE
operator it measures is `groundTarget env (opTarget op)` — the source statement's own logical Pauli,
with its axis and its wires, evaluated in the environment.  Not a superset, not a permutation, not a
different axis: a one-element list containing precisely that operator.

This is the duty "logical Pauli measurement lowered correctly", discharged at every layout, every
distance, every environment and every source operator. -/
theorem meas_lowers_to_its_own_pauli (L : Layout) (d : IdxExpr) (outs : Outcomes)
    (env : String → Nat) (dst : IdxExpr) (op : LogicalOp) :
    progOperators outs env (compileStmt L d (.meas dst op))
      = [groundTarget env (opTarget op)] := by
  simp [Compile.compileStmt, surgeryBlock, progOperators, QECStmt.merge, opTarget]

/-- ...spelled out factor by factor, so the claim is legible without unfolding `opTarget`: wire `p`
of the source operator becomes patch `p`, logical qubit `0`, kind `op.axis`. -/
theorem meas_operator_factors (L : Layout) (d : IdxExpr) (outs : Outcomes)
    (env : String → Nat) (dst : IdxExpr) (op : LogicalOp) :
    progOperators outs env (compileStmt L d (.meas dst op))
      = [op.wires.map (fun p => (⟨p.eval env, 0, op.axis⟩ : GFactor))] := by
  simp [Compile.compileStmt, surgeryBlock, progOperators, QECStmt.merge, groundTarget, groundFactor,
        IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand]

/-- **★★ AND THE ADAPTIVE STATEMENT MEASURES THE BRANCH ITS PARITY SELECTS.**  Litinski's selective
destruction: the operator is not known when the corridor is requested, and the compiled block
measures the `then` target exactly when the XOR-parity of the named outcome slots is set. -/
theorem measSel_lowers_to_the_branch (L : Layout) (d : IdxExpr) (outs : Outcomes)
    (env : String → Nat) (dst : IdxExpr) (sel : List IdxExpr) (oT oE : LogicalOp) :
    progOperators outs env (compileStmt L d (.measSel dst sel oT oE))
      = [groundTarget env (if parityOf outs env sel then opTarget oT else opTarget oE)] := by
  simp [Compile.compileStmt, surgeryBlockCond, progOperators]

/-! ## §3. ★ THE MAGIC GADGETS. -/

/-- **★ `.magicT q m` MEASURES THE JOINT `Z̄_q Z̄_m`.**  The teleportation's joint measurement, on the
data patch and the system-supplied magic patch, in the `Z` basis. -/
theorem magicT_lowers_to_joint_ZZ (L : Layout) (d : IdxExpr) (outs : Outcomes)
    (env : String → Nat) (q m : IdxExpr) :
    progOperators outs env (compileStmt L d (.magicT q m))
      = [[⟨q.eval env, 0, PKind.z⟩, ⟨m.eval env, 0, PKind.z⟩]] := by
  simp [Compile.compileStmt, tBlock, surgeryBlock, progOperators, QECStmt.merge, groundTarget, groundFactor,
        IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand]

/-- **★ THE CAIN–XU ARM EMITS EIGHT MEASUREMENTS, NOT ONE.**  A `magicCCZ` is eight `|T⟩`
teleportations, so eight joint measurements reach the code — the count a one-`|CCZ⟩` model would
report as three. -/
theorem magicCCZ_emits_eight_measurements (L : Layout) (d : IdxExpr) (outs : Outcomes)
    (env : String → Nat) (a b c mA mB mC : IdxExpr) :
    (progOperators outs env (compileStmt L d (.magicCCZ a b c mA mB mC))).length = 8 := by
  simp [Compile.compileStmt, tBlock, surgeryBlock, progOperators, QECStmt.merge]

/-- **★ AND THE CLASSICAL STATEMENTS MEASURE NOTHING.**  A Pauli-frame update is bookkeeping; it
must not reach the code.  Zero here is correct, not an omission. -/
theorem frame_statements_measure_nothing (L : Layout) (d : IdxExpr) (outs : Outcomes)
    (env : String → Nat) (op : LogicalOp) (par : List IdxExpr) :
    progOperators outs env (compileStmt L d (.frameUpd op)) = []
      ∧ progOperators outs env (compileStmt L d (.condFrame par op)) = [] :=
  ⟨rfl, rfl⟩

/-! ## §4. ★★ NEGATIVE CONTROLS.

Every theorem above would still hold if the lowering silently rewrote the operator — unless the
operator is actually READ.  These pin that it is. -/

/-- **★★ THE AXIS IS CARRIED.**  A source statement asking for a `Z` measurement does not lower to an
`X` one.  A compiler that fixed the axis would pass every count, every discipline and every cost
column in this layer, and fail exactly here. -/
theorem axis_is_carried (L : Layout) (d : IdxExpr) (outs : Outcomes) (env : String → Nat)
    (dst : IdxExpr) (ws : List IdxExpr) (hws : ws ≠ []) :
    progOperators outs env (compileStmt L d (.meas dst ⟨PKind.z, ws⟩))
      ≠ progOperators outs env (compileStmt L d (.meas dst ⟨PKind.x, ws⟩)) := by
  rw [meas_operator_factors, meas_operator_factors]
  cases ws with
  | nil => exact absurd rfl hws
  | cons w rest => simp

/-- **★★ THE WIRES ARE CARRIED.**  Two different wire lists give two different measured operators —
so the lowering reads the source's wires rather than emitting a fixed patch pair. -/
theorem wires_are_carried (L : Layout) (d : IdxExpr) (outs : Outcomes) (env : String → Nat)
    (dst : IdxExpr) (ax : PKind) (p q : IdxExpr) (h : p.eval env ≠ q.eval env) :
    progOperators outs env (compileStmt L d (.meas dst ⟨ax, [p]⟩))
      ≠ progOperators outs env (compileStmt L d (.meas dst ⟨ax, [q]⟩)) := by
  rw [meas_operator_factors, meas_operator_factors]
  simpa using h

/-- **★ AND THE ADAPTIVE BRANCH IS REALLY ADAPTIVE.**  The two parities select different operators,
so `measSel` is not a `mergeOp` wearing a selector — the failure mode `verify_surgery_gadget` has. -/
theorem measSel_branches_differ (L : Layout) (d : IdxExpr) (env : String → Nat)
    (dst : IdxExpr) (p q : IdxExpr) (h : p.eval env ≠ q.eval env) :
    progOperators (fun _ => true) env
        (compileStmt L d (.measSel dst [.lit 0] ⟨PKind.z, [p]⟩ ⟨PKind.z, [q]⟩))
      ≠ progOperators (fun _ => false) env
        (compileStmt L d (.measSel dst [.lit 0] ⟨PKind.z, [p]⟩ ⟨PKind.z, [q]⟩)) := by
  rw [measSel_lowers_to_the_branch, measSel_lowers_to_the_branch]
  simp only [Adaptive.parityOf, List.foldr, Bool.xor_false]
  simpa [groundTarget, groundFactor, opTarget] using h

/-! ## §5. THE GATE. -/

#verify_clean meas_lowers_to_its_own_pauli
#verify_clean meas_operator_factors
#verify_clean measSel_lowers_to_the_branch
#verify_clean magicT_lowers_to_joint_ZZ
#verify_clean magicCCZ_emits_eight_measurements
#verify_clean frame_statements_measure_nothing
#verify_clean axis_is_carried
#verify_clean wires_are_carried
#verify_clean measSel_branches_differ

end FormalRV.QEC.Kernel.LowerCorrect
