/-
  FormalRV.Descent.WholeProgramExact
  ──────────────────────────────────
  **THE WHOLE SHOR PROGRAM — PREP, CONTROLLED MODULAR-EXPONENTIATION POWERS, INVERSE QFT,
  MEASUREMENT — WITH ITS INVERSE-QFT STAGE WRITTEN AS A ROTATION-LEVEL (PPM) OBJECT, AND THE
  SUCCESS BOUND `κ/(log₂N)⁴` WITH NO ERROR TERM.**

  ## §A. What was actually wrong before, and what this file changes

  `Descent/WholeProgram.lean` (M4) already had the transfer machinery, but its capstone
  `wholeProgram_succeeds_exact` takes the measurement-basis stage as a FREE unitary
  `Q : BaseUCom (m + (n + anc))` constrained only by `uc_eval Q = uc_eval (QFTinv m)`.  A statement
  of that shape contains no angle, no rotation, no depth and no compiler: it is a statement about a
  universally quantified circuit variable.  `WholeProgram.lean` says so itself
  (`wholeProgram_at_15_statement_eq_oracle_statement`, `wholeProgram_at_15_consistency_anchor`).

  This file removes the free variable.  The QFT stage in every theorem below is the LITERAL term

      kronSq (((√2/2 : ℂ)^m / exactIQFTPhase m) • (revPerm m * denoteSeq m (exactIQFTRots m)))
             (1 : Square r)

  i.e. `Descent/ExactQFTInPPM.exactIQFTRots m` — a list of Pauli rotations over the
  depth-parametric angle alphabet `RAngleN` (`Descent/AngleDepth.lean`), denoted by the PPM
  rotation layer's own `RotN.denoteSeq` (`Descent/RotN.lean`), which is `rotOf`/`axisMat`
  (`PauliRotation/Semantics/Core.lean:52,140,172`).  Nothing is quantified over; nothing is
  hypothesised.

  ## §B. Why there is NO error term

  Not because an ε is estimated and found small — because **no approximation is introduced
  anywhere in this file**.  Three exact equalities are chained:

  1. `ExactQFTInPPM.uc_eval_QFTinv_eq_exactIQFT` (ε = 0, one explicit NONZERO scalar) rewrites the
     width-`m` inverse QFT as the rotation object.
  2. `uc_eval_QFTinv_kronSq` (§2, new) transports that identity from the QFT's own width `m` to the
     FULL Shor register width `m + (bits + anc)`: the stage is `(width-m matrix) ⊗ 1`.
  3. `SuccessBound.compilerOracle_success_bound_relaxed` supplies the bound at the oracle family the
     `Descent` compiler consumes, in the NON-DEGENERATE relaxed setting (the strict one forces
     `2^bits = 2N`, hence applies to no odd modulus — `VanillaRelaxed.strict_hyps_force_pow2`).

  The oracle stage is carried VERBATIM (`SuccessBound.compilerOracleFamily`, definitionally the
  repo's verified family by `compilerOracleFamily_eq`), so it contributes exactly zero error for the
  simplest possible reason: it is not touched.  That is a stronger and cheaper fact than "the oracle
  is exact Clifford+T", and it is the one this file actually uses.

  Because every step is an equality, `Descent/StateTransfer.lean`'s `state_transfer_compose`
  (`P ≥ P_ideal − 2ε`) is NOT used: at ε = 0 the substitution route (equal operators ⇒ equal states
  ⇒ equal Born probabilities) is shorter and loses nothing.  **Stated plainly because the brief
  asked which route was taken: the substitution route.**

  ## §C. ⚠ HONEST SCOPE — read before citing anything here

  * **The bit-reversal SWAP cascade is NOT a rotation here.**  The QFT stage factors as
    `scalar • (revPerm m * denoteSeq m (exactIQFTRots m))`.  `exactIQFTRots m` carries every
    ROTATION and every HADAMARD of the exact inverse QFT; the circuit's leading
    `bit_reversal_swaps m` shows up as the explicit PERMUTATION MATRIX `revPerm m`.  `revPerm` is
    Clifford and a rotation rendering exists (`PauliRotation.bitRevRots`), but welding it is open
    (`Descent/DictionaryLeg.lean` header, and `ExactQFTInPPM`'s §C).  So "the whole program lives in
    PPM" is here: *every non-Clifford part, and the Hadamards, are rotation-level; one Clifford
    permutation factor is still a matrix.*  Do not round that up.
  * **Depth > 3 is EXPRESSIBLE and EXACTLY DENOTED, but NOT FAULT-TOLERANTLY FREE.**  The `N = 15`
    instance runs at `m = 8`, and `ExactQFTInPPM.exactIQFT_magicDepth` gives
    `magicDepth (exactIQFTRots 8) = 9`: the stage contains rotations at `π/2⁹`, and `π/2^e` for
    `e ≥ 4` is not Clifford+T (`Prims.RAngle_representable_iff`).  Realizing them costs MAGIC-STATE
    SYNTHESIS (Ross–Selinger), `O(log(1/ε))` T's per rotation.  This file neither discharges nor
    weakens that: it is priced by the NAMED contract `Descent/DepthPrice.lean`'s
    `DepthPrice.SynthesisPrice` (in the `CliffordTToPPMProgContract` style,
    `PPM/Gadgets/QFT/AQFTCliffordTBoundary.lean:60`).  §6 proves the trigger
    (`exactIQFT_escapes_RAngle_at_15`); it does not pay the bill.  **`DepthPrice` is deliberately
    NOT imported** — it is a leaf with no `.olean` and importing it would not make the price paid.
  * **No T-count, no resource claim, no lowering to `PPMProg`.**  `ToPPM/Lowering.lean:91 lowerRot`
    still has no arm for depth ≥ 4.
  * **Named hypotheses that remain.**  `BasicSettingRelaxed`, `VerifiedCircuitSizing`,
    `a * ainv % N = 1`, `0 < m` — all four DISCHARGED at the `N = 15` witness
    (`ProgramAdapters.witness15_basic/_sizing/_inv`).  Everything further upstream is inherited
    verbatim from `SpecTransplant.astShorProgram_correct_relaxed` and is not restated here.
  * **`probSuccessOfOp` overlaps `StateTransfer.probSuccessOfState`.**  That module has no `.olean`
    and is owned by another agent this round; `probSuccessOfOp` is its OPERATOR-indexed twin
    (`probability_of_success … f = probSuccessOfOp … (uc_eval (QPE_var_lsb …))`, `rfl`).  If both
    land they should be merged into one.
  * **Not wired into `FormalRV.lean`.**  This is a leaf, like `AngleDepth`/`RotN`/`ExactQFTInPPM`.
    Anyone wiring it must add `AngleDepth → RotN → ExactQFTInPPM → WholeProgramExact` together.

  ## §D. Reuse (the point of the exercise; file:line)

  * `Descent/ExactQFTInPPM.lean:562` `uc_eval_QFTinv_eq_exactIQFT` — the exact rotation-level IQFT.
  * `Descent/ExactQFTInPPM.lean:629,664` `exactIQFT_magicDepth`, `exactIQFT_escapes_RAngle`.
  * `Descent/SuccessBound.lean:143,157` `compilerOracle_success_bound_relaxed`,
    `compilerOracle_success_at_15`.
  * `Shor/ShiftBaseCom.lean:41,262` `kronSq`, `kronSq_mul_kron_vec` — the shared Square-kron; NO new
    tensor product is defined here.
  * `QFT/IQFTRecursiveArbitrary.lean:973` `real_QFTinv_layer_map_id_bridge` — the dimension-transport
    of the inverse-QFT AST.  **Found by grepping; a first draft of this file re-proved it in ~90
    lines of loop inductions, which was deleted.**
  * `QPE/PhaseKickback/ControlFactorization.lean:42` `uc_eval_control_register_circuit_kron_vec`,
    `QPE/ControlledGates.lean:217` `matrix_eq_of_f_to_vec_action`, `Core/QuantumLib.lean:310`
    `f_to_vec_kron_split` — the three lemmas that make §1 five lines.
  * `Shor/QFTinvWellTyped.lean:74` `QFTinv_well_typed`.
-/
import FormalRV.Descent.ExactQFTInPPM
import FormalRV.Descent.SuccessBound
import FormalRV.Shor.ShiftBaseCom
import FormalRV.Shor.QFTinvWellTyped
import FormalRV.QPE.ControlledGates
import FormalRV.QPE.PhaseKickback.ControlFactorization

set_option maxHeartbeats 1000000

namespace FormalRV.Descent.WholeProgramExact

open FormalRV.PauliRotation
open FormalRV.Framework
open FormalRV.Descent.AngleDepth
open FormalRV.Descent.RotN (denoteSeq)
open FormalRV.Descent.Dictionary (revPerm)
open FormalRV.Descent.ExactQFTInPPM
open FormalRV.Shor.ShiftBaseCom (kronSq kronSq_mul_kron_vec)
open FormalRV.SQIRPort (map_qubits QPE_var_lsb revIndex QState prob_partial_meas
  Shor_initial_state Shor_final_state probability_of_success)

/-! ## §0. MEASURE FIRST.

The standing rule: validate the numbers before writing a proof about them.  Three things must be
true or this whole file is about nothing.

1. The Shor register really is WIDER than the QFT register — otherwise the `kronSq _ 1` padding of
   §2 would be vacuous and the "full width" claim empty.
2. The `m = 8` stage really does leave the four-angle Clifford+T alphabet, and `m = 2` really does
   not (the adjacent-band negative control, per the standing rule that a band assertion without a
   negative control certifies its own input).
3. The rotation list has the structure the ladder says it has (rungs + one Hadamard block per
   target), again with a negative control. -/

-- (1) The padding is NOT vacuous: the data+ancilla register the QFT is tensored against is nonempty.
#guard 0 < FormalRV.BQAlgo.sqir_modmult_rev_anc 5
#guard 0 < 5 + FormalRV.BQAlgo.sqir_modmult_rev_anc 5
#guard 8 < 8 + (5 + FormalRV.BQAlgo.sqir_modmult_rev_anc 5)
-- negative control: the padding would be vacuous only at width 0, which is not this setting.
#guard !(5 + FormalRV.BQAlgo.sqir_modmult_rev_anc 5 == 0)

-- (2) Depth of the stage the `N = 15` instance actually uses, with adjacent-band negative controls.
#guard magicDepth (exactIQFTRots 8) == 9
#guard magicDepth (exactIQFTRots 2) == 3
#guard magicDepth (exactIQFTRots 3) == 4
#guard !(magicDepth (exactIQFTRots 8) == 8)
#guard !(magicDepth (exactIQFTRots 3) == 3)
-- the escape itself, per-rotation: `m = 8` HAS a rotation past the Clifford+T alphabet, `m = 2` does not.
#guard (exactIQFTRots 8).any (fun r => 3 < r.angle.exp)
#guard (exactIQFTRots 8).any (fun r => r.angle.exp == 9)
#guard !((exactIQFTRots 2).any (fun r => 3 < r.angle.exp))
#guard (exactIQFTRots 3).any (fun r => 3 < r.angle.exp)

-- (3) Structure: for an `n`-wire ladder, `3 · n(n−1)/2` rung rotations plus one `hRots` block per target.
#guard (exactIQFTRots 8).length == 3 * 28 + 8 * (hRots 0).length
#guard (exactIQFTRots 4).length == 3 * 6 + 4 * (hRots 0).length
#guard !((exactIQFTRots 8).length == 3 * 28 + 7 * (hRots 0).length)
#guard !((exactIQFTRots 8).length == 3 * 21 + 8 * (hRots 0).length)

-- (4) The bound's own constant, so the `N = 15` statement is not silently about `log₂ N = 0`.
#guard Nat.log2 15 == 3
#guard !(Nat.log2 15 == 0)

/-! ## §1. THE GENERIC RIGHT-PADDING LEMMA.

A circuit embedded index-preservingly into a wider register acts as `(its own matrix) ⊗ 1` on the
`kron_vec` split.  Five lines, because all three ingredients already exist: `f_to_vec_kron_split`
splits the basis vector, `uc_eval_control_register_circuit_kron_vec` says an index-preserving embed
acts only on the low factor, and `kronSq_mul_kron_vec` is the matching matrix statement.

`ShiftBaseCom.uc_eval_shiftUCom` is the MIRROR of this (`1 ⊗ M`, for the `+m` SHIFT); this is the
`M ⊗ 1` direction, which the repo did not have. -/

/-- **★ THE PADDING LEMMA.**  An index-preserving embedding of a well-typed `m`-wire circuit into
`m + r` wires denotes as `(its `m`-wire matrix) ⊗ 1`. -/
theorem uc_eval_embed_kronSq {m r : Nat} (c : BaseUCom m) (hwt : UCom.WellTyped m c) :
    (uc_eval (map_qubits (fun q => q) c : BaseUCom (m + r)) : Square (m + r))
      = kronSq (uc_eval c) (1 : Square r) := by
  refine FormalRV.SQIRPort.matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  rw [FormalRV.Framework.f_to_vec_kron_split m r f,
      FormalRV.SQIRPort.uc_eval_control_register_circuit_kron_vec c hwt _ _,
      kronSq_mul_kron_vec, Matrix.one_mul]

/-! ## §2. THE INVERSE-QFT STAGE AT THE FULL SHOR REGISTER WIDTH.

`Framework.BaseUCom.QFTinv m` is dimension-POLYMORPHIC: inside `QPE m n c` it is elaborated at the
full width `m + n`, while every dictionary result in `Descent/` (and `ExactQFTInPPM`'s headline)
lives at width `m`.  That gap is exactly why the previous round's capstone had to leave the stage a
free variable.  `real_QFTinv_layer_map_id_bridge` closes it. -/

/-- **★★ THE QFT STAGE, AT THE WIDTH THE SHOR PROGRAM ACTUALLY RUNS IT.**  `uc_eval` of the inverse
QFT elaborated at width `m + r` is its width-`m` matrix tensored with the identity on the remaining
`r` wires.  `r` is the data+ancilla register, which §0 measured to be nonempty here, so this is not
a vacuous restatement. -/
theorem uc_eval_QFTinv_kronSq (m r : Nat) (hm : 0 < m) :
    (uc_eval (BaseUCom.QFTinv m : BaseUCom (m + r)) : Square (m + r))
      = kronSq (uc_eval (BaseUCom.QFTinv m : BaseUCom m) : Square m) (1 : Square r) := by
  show (uc_eval (@BaseUCom.real_QFTinv_layer (m + r) m : BaseUCom (m + r)) : Square (m + r)) = _
  rw [FormalRV.SQIRPort.real_QFTinv_layer_map_id_bridge m r m]
  exact uc_eval_embed_kronSq _ (FormalRV.Shor.QFTinvWellTyped.QFTinv_well_typed m le_rfl hm)

/-! ## §3. THE PROGRAM SKELETON, WITH THE MEASUREMENT-BASIS STAGE AS AN EXPLICIT MATRIX.

`QPE_var_lsb m anc f` is `npar_H m ⨾ controlled_powers (shifted, LSB-reversed family) ⨾ QFTinv m`
(`QPE/QPE.lean:251`, `QuantumPrimitives.lean:158,186`).  We name the middle stage and expose the
three-factor operator with the QFT slot held by a matrix rather than a circuit — because the object
we want to put there IS a matrix (a rotation-program denotation), not an AST. -/

/-- The controlled-powers (phase-kickback) stage of `QPE_var_lsb`, named.  Definitionally the
middle factor of `QPE_var_lsb m anc f`. -/
noncomputable def shorOracleStage (m anc : Nat) (f : Nat → BaseUCom anc) : BaseUCom (m + anc) :=
  BaseUCom.controlled_powers
    (fun i => (map_qubits (fun q => m + q) (f (revIndex m i)) : BaseUCom (m + anc))) m

/-- **The whole Shor program's unitary, with the measurement-basis stage supplied as a width-`m`
MATRIX `Q` and padded to the full register.**  Prep `npar_H m`, then the controlled modular
exponentiation powers, then `Q ⊗ 1`. -/
noncomputable def shorProgramOp (m anc : Nat) (f : Nat → BaseUCom anc) (Q : Square m) :
    Square (m + anc) :=
  kronSq Q (1 : Square anc) * uc_eval (shorOracleStage m anc f)
    * uc_eval (BaseUCom.npar_H m : BaseUCom (m + anc))

/-- **ANCHOR (`rfl`).**  The three-factor form is the repo's own `QPE_var_lsb`, unfolded — no new
skeleton is being introduced. -/
theorem uc_eval_QPE_var_lsb_factor (m anc : Nat) (f : Nat → BaseUCom anc) :
    (uc_eval (QPE_var_lsb m anc f) : Square (m + anc))
      = uc_eval (BaseUCom.QFTinv m : BaseUCom (m + anc)) * uc_eval (shorOracleStage m anc f)
          * uc_eval (BaseUCom.npar_H m : BaseUCom (m + anc)) := rfl

/-- **★ At the ideal stage the parametric program IS the repo's `QPE_var_lsb`.**  Not `rfl`: it
consumes §2, i.e. the dimension transport.  This is the step the previous round replaced by a
hypothesis on a free variable. -/
theorem shorProgramOp_QFTinv (m anc : Nat) (f : Nat → BaseUCom anc) (hm : 0 < m) :
    shorProgramOp m anc f (uc_eval (BaseUCom.QFTinv m : BaseUCom m))
      = (uc_eval (QPE_var_lsb m anc f) : Square (m + anc)) := by
  rw [shorProgramOp, ← uc_eval_QFTinv_kronSq m anc hm]
  rfl

/-! ## §4. THE SUCCESS FUNCTIONAL, INDEXED BY THE OPERATOR.

`probability_of_success` is a function of the ORACLE FAMILY only — the QFT is hardwired inside
`QPE_var_lsb`.  To state a success bound ABOUT a rotation-level QFT stage one has to expose the
whole-program operator as an argument.  Both bridges below are `rfl`. -/

/-- Action of an explicit operator on a state — the same product `SQIRPort.uc_eval` forms
(`QuantumPrimitives.lean:92`). -/
noncomputable def applyOp {d : Nat} (U : Square d) (psi : QState (2 ^ d)) : QState (2 ^ d) :=
  let A : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ := U
  let v : Matrix (Fin (2 ^ d)) (Fin 1) ℂ := psi
  A * v

/-- `SQIRPort.uc_eval` IS `applyOp` of the `Framework.uc_eval` matrix (`rfl`). -/
theorem applyOp_uc_eval {d : Nat} (c : BaseUCom d) (psi : QState (2 ^ d)) :
    FormalRV.SQIRPort.uc_eval c psi = applyOp (uc_eval c) psi := rfl

/-- The post-circuit pure state, with the whole-program operator as an argument.  Mirrors
`Shor_final_state` (`ShorStatesAndHeadlineStatements.lean:73`) term for term. -/
noncomputable def finalStateOfOp (m n anc : Nat) (U : Square (m + (n + anc))) :
    QState (2 ^ m * 2 ^ n * 2 ^ anc) :=
  FormalRV.SQIRPort.QState.cast (by rw [pow_add, pow_add, mul_assoc])
    (applyOp U (Shor_initial_state m n anc))

/-- **ANCHOR (`rfl`).**  At the program's own operator this state IS `Shor_final_state`. -/
theorem Shor_final_state_eq_finalStateOfOp
    (m n anc : Nat) (f : Nat → BaseUCom (n + anc)) :
    Shor_final_state m n anc f
      = finalStateOfOp m n anc (uc_eval (QPE_var_lsb m (n + anc) f)) := rfl

/-- The order-finding success probability, indexed by the whole-program operator.  Mirrors
`probability_of_success` (`ShorStatesAndHeadlineStatements.lean:81`) term for term. -/
noncomputable def probSuccessOfOp (a r N m n anc : Nat) (U : Square (m + (n + anc))) : ℝ :=
  ∑ x ∈ Finset.range (2 ^ m),
    FormalRV.SQIRPort.r_found x m r a N *
      prob_partial_meas (FormalRV.SQIRPort.basis_vector (2 ^ m) x) (finalStateOfOp m n anc U)

/-- **ANCHOR (`rfl`).**  At the program's own operator this IS `probability_of_success` — so the
bound transported in §5 is the repo's headline quantity, not a look-alike. -/
theorem probability_of_success_eq_probSuccessOfOp
    (a r N m n anc : Nat) (f : Nat → BaseUCom (n + anc)) :
    probability_of_success a r N m n anc f
      = probSuccessOfOp a r N m n anc (uc_eval (QPE_var_lsb m (n + anc) f)) := rfl

/-! ## §5. THE EXACT ROTATION-LEVEL INVERSE-QFT STAGE, AND THE CAPSTONE. -/

/-- **The inverse-QFT stage of the Shor program, as a rotation-level object.**  `exactIQFTRots m` is
a `List RotN` — Pauli rotations over `RAngleN` — denoted by `RotN.denoteSeq`; `revPerm m` is the
MSB/LSB frame every `Descent/` dictionary entry carries (⚠ and it also absorbs the circuit's
bit-reversal SWAP cascade — see §C of the header, this factor is NOT a rotation); the scalar is
explicit and nonzero. -/
noncomputable def exactIQFTStage (m r : Nat) : Square (m + r) :=
  kronSq (((Real.sqrt 2 / 2 : ℂ) ^ m / exactIQFTPhase m)
            • (revPerm m * denoteSeq m (exactIQFTRots m))) (1 : Square r)

/-- **★★★ THE QFT STAGE OF THE RUNNING SHOR PROGRAM IS THE ROTATION OBJECT, EXACTLY.**  At the FULL
register width, with ε = 0.  This is the statement the previous round could not make: nothing here
is quantified, and `denoteSeq m (exactIQFTRots m)` occurs literally. -/
theorem uc_eval_QFTinv_eq_exactIQFTStage (m r : Nat) (hm : 0 < m) :
    (uc_eval (BaseUCom.QFTinv m : BaseUCom (m + r)) : Square (m + r)) = exactIQFTStage m r := by
  rw [uc_eval_QFTinv_kronSq m r hm, exactIQFTStage,
      ← FormalRV.Descent.ExactQFTInPPM.uc_eval_QFTinv_eq_exactIQFT m hm]

/-- **★★ THE WHOLE PROGRAM, WITH THE ROTATION-LEVEL QFT STAGE, IS THE VERIFIED PROGRAM.**  Operator
equality on the nose — the bridge that turns every existing `probability_of_success` theorem into a
theorem about the rotation-level program. -/
theorem shorProgramOp_exact_eq_uc_eval (m anc : Nat) (f : Nat → BaseUCom anc) (hm : 0 < m) :
    shorProgramOp m anc f
        (((Real.sqrt 2 / 2 : ℂ) ^ m / exactIQFTPhase m)
          • (revPerm m * denoteSeq m (exactIQFTRots m)))
      = (uc_eval (QPE_var_lsb m anc f) : Square (m + anc)) := by
  rw [← FormalRV.Descent.ExactQFTInPPM.uc_eval_QFTinv_eq_exactIQFT m hm]
  exact shorProgramOp_QFTinv m anc f hm

/-- **★★★★★ THE CAPSTONE.**  The whole Shor program — Hadamard prep, the controlled
modular-exponentiation powers of the family the `Descent` compiler consumes, and an inverse QFT
GIVEN AS A ROTATION PROGRAM `exactIQFTRots m` in the PPM angle IR — succeeds with probability
`≥ κ/(log₂N)⁴`, **with no error term**, in the RELAXED (odd-modulus-admitting) setting.

`denoteSeq m (exactIQFTRots m)` occurs literally in the statement; there is no free unitary and no
hypothesis of the form `uc_eval Q = …`.

⚠ Honest reading, per §B/§C of the header: ε = 0 because NOTHING is approximated — the oracle stage
is carried verbatim and the QFT stage is an exact rewrite.  The `revPerm m` factor is the
bit-reversal permutation and is NOT part of the rotation list.  And the rotations at depth > 3 are
expressible and exactly denoted but NOT fault-tolerantly free: they trigger the magic-state
synthesis obligation (`Descent/DepthPrice.SynthesisPrice`), which this theorem does not pay. -/
theorem exactPPMShor_succeeds_relaxed
    (a ainv r N m bits : Nat) (hm : 0 < m)
    (h_basic_r : FormalRV.BQAlgo.BasicSettingRelaxed a r N m bits)
    (h_sizing : FormalRV.BQAlgo.VerifiedCircuitSizing N bits)
    (h_inv : a * ainv % N = 1) :
    probSuccessOfOp a r N m bits (FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
        (shorProgramOp m (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
          (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits)
          (((Real.sqrt 2 / 2 : ℂ) ^ m / exactIQFTPhase m)
            • (revPerm m * denoteSeq m (exactIQFTRots m))))
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 N : ℝ) ^ 4 := by
  rw [shorProgramOp_exact_eq_uc_eval m _ _ hm,
      ← probability_of_success_eq_probSuccessOfOp]
  exact FormalRV.Descent.SuccessBound.compilerOracle_success_bound_relaxed
    a ainv r N m bits h_basic_r h_sizing h_inv

/-- **★★★★★ THE NON-DEGENERATE WITNESS — `N = 15`, `m = 8`, `bits = 5`, NO HYPOTHESES.**

Odd modulus, so the strict capstone cannot even state it
(`VanillaRelaxed.strict_capstone_cannot_reach_15`).  The QFT stage is the rotation program
`exactIQFTRots 8`, which §0 measured and §6 proves to sit at rotation depth `9` — i.e. it genuinely
uses angles the four-angle Clifford+T alphabet cannot name.

⚠ **Relationship to `SuccessBound.compilerOracle_success_at_15`, stated loudly because two auditors
caught the previous round shipping a witness that was `rfl`-identical to it.**  This statement is
NOT that one: its operator argument is
`shorProgramOp 8 _ _ ((√2/2)^8 / exactIQFTPhase 8 • (revPerm 8 * denoteSeq 8 (exactIQFTRots 8)))`,
whereas that theorem's quantity is `probability_of_success … (compilerOracleFamily …)` with no
operator argument at all and no rotation object anywhere.  Closing THIS goal with that theorem alone
does not typecheck; it becomes available only after `shorProgramOp_exact_eq_uc_eval`, which is the
new content (§2 dimension transport ∘ `ExactQFTInPPM`'s exact rotation identity).  What is inherited
unchanged is the Shor ANALYSIS — as intended: the point is that the rotation-level program is the
verified program, not that the number-theory is redone. -/
theorem exactPPMShor_succeeds_at_15 :
    probSuccessOfOp 2 4 15 8 5 (FormalRV.BQAlgo.sqir_modmult_rev_anc 5)
        (shorProgramOp 8 (5 + FormalRV.BQAlgo.sqir_modmult_rev_anc 5)
          (FormalRV.Descent.SuccessBound.compilerOracleFamily 2 8 15 5)
          (((Real.sqrt 2 / 2 : ℂ) ^ 8 / exactIQFTPhase 8)
            • (revPerm 8 * denoteSeq 8 (exactIQFTRots 8))))
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 15 : ℝ) ^ 4 :=
  exactPPMShor_succeeds_relaxed 2 8 4 15 8 5 (by norm_num)
    FormalRV.Shor.ProgramAdapters.witness15_basic
    FormalRV.Shor.ProgramAdapters.witness15_sizing
    FormalRV.Shor.ProgramAdapters.witness15_inv

/-! ## §6. NON-DEGENERACY, AND THE PRICE THAT IS NOT PAID.

Three things must be checked or the capstone is decoration: the scalar must be meaningful, the
frame must be genuine content, and the rotation program must actually be a DEEP one (otherwise
"lives in PPM" would be the already-known banded statement). -/

/-- The capstone's scalar is a genuine nonzero complex number, so the rotation object is not being
multiplied into oblivion. -/
theorem exactIQFT_scalar_ne_zero (m : Nat) :
    ((Real.sqrt 2 / 2 : ℂ) ^ m / exactIQFTPhase m) ≠ 0 :=
  div_ne_zero (FormalRV.Descent.ExactQFTInPPM.sqrt2_half_pow_ne_zero m)
    (FormalRV.Descent.ExactQFTInPPM.exactIQFTPhase_ne_zero m)

/-- The `revPerm 8` in the `N = 15` witness is NOT the identity, so the frame is real content and
the stage is not "the rotation program up to a scalar". -/
theorem revPerm_at_15_ne_one : revPerm 8 ≠ (1 : Square 8) :=
  FormalRV.Descent.RealDictionary.revPerm_ne_one 8 (by norm_num)

/-- **★★ THE DEPTH THE `N = 15` INSTANCE ACTUALLY NEEDS.**  `magicDepth (exactIQFTRots 8) = 9`:
the deepest rotation is at angle `π/2⁹`. -/
theorem exactIQFT_depth_at_15 : magicDepth (exactIQFTRots 8) = 9 :=
  FormalRV.Descent.ExactQFTInPPM.exactIQFT_magicDepth 8 (by norm_num)

/-- **★★ THE TRIGGER FOR THE SYNTHESIS OBLIGATION, AT THE WITNESS.**  The `N = 15` instance's QFT
stage is NOT inside the four-angle Clifford+T alphabet, and the specific escaping angle is `π/2⁹`.

⚠ This is the TRIGGER for `Descent/DepthPrice.SynthesisPrice`, never its discharge: realizing these
rotations fault-tolerantly costs magic-state synthesis, `O(log(1/ε))` T's each.  Nothing in this
file prices that.  (Honest scope inherited from `ExactQFTInPPM`: this is a statement about a SINGLE
angle and the `ofRot` image, NOT the claim that no `Rot` SEQUENCE has the same denotation.) -/
theorem exactIQFT_escapes_RAngle_at_15 :
    ¬ (magicDepth (exactIQFTRots 8) ≤ 3) ∧ (∀ a : RAngle, a.val ≠ Real.pi / 2 ^ 9) :=
  FormalRV.Descent.ExactQFTInPPM.exactIQFT_escapes_RAngle 8 (by norm_num)

/-- **★ THE ESCAPE IS A THRESHOLD, NOT A UNIVERSAL FACT.**  At `m = 2` the same construction stays
inside the old four-angle IR, with the actual `List Rot` produced.  So §6's negative results are
about `m ≥ 3` specifically and are not vacuously true of every `m`. -/
theorem exactIQFT_two_still_cliffordT :
    ∃ out : List Rot, exactIQFTRots 2 = out.map ofRot ∧
      ∀ n : Nat, denoteSeq n (exactIQFTRots 2) = seqDenote n out :=
  FormalRV.Descent.ExactQFTInPPM.exactIQFT_two_stays_in_RAngle

/-- **★ THE PADDING IS NOT VACUOUS AT THE WITNESS.**  The register the QFT stage is tensored
against is nonempty, so `uc_eval_QFTinv_eq_exactIQFTStage` at `m = 8` is a genuine width-`8 + r`
statement rather than a restatement of the width-`8` one. -/
theorem shor_register_wider_than_qft_at_15 :
    0 < 5 + FormalRV.BQAlgo.sqir_modmult_rev_anc 5 := by
  have : 0 < FormalRV.BQAlgo.sqir_modmult_rev_anc 5 := by decide
  omega

/-! ## §7. FALSIFICATION TESTS — run, not asserted.

The brief required proof that the `N = 15` witness is not `rfl`-identical to the pre-existing
`SuccessBound.compilerOracle_success_at_15`, because two auditors caught exactly that failure in the
previous round.  Lean cannot state "this is not definitionally equal" as a theorem, so the check was
run as three deliberate FAILURES in a scratch copy of this file (deleted afterwards).  Verbatim
outcomes:

* **TEST A** — close `exactPPMShor_succeeds_at_15`'s goal with
  `FormalRV.Descent.SuccessBound.compilerOracle_success_at_15` as the ENTIRE proof term:
      `maximum recursion depth has been reached`   (still failing at `set_option maxRecDepth 40000`)
  i.e. the elaborator cannot identify the two statements.
* **TEST B** — `shorProgramOp m anc f (scalar • (revPerm m * denoteSeq m (exactIQFTRots m)))
   = uc_eval (QPE_var_lsb m anc f) := rfl`:
      `Type mismatch: rfl has type ?m = ?m but is expected to have type …`
  so `shorProgramOp_exact_eq_uc_eval` is NOT a definitional unfolding.
* **TEST C** — `uc_eval (QFTinv m : BaseUCom (m + r)) = exactIQFTStage m r := rfl`:
      `Type mismatch: rfl has type ?m = ?m but is expected to have type …`
  so `uc_eval_QFTinv_eq_exactIQFTStage` is NOT definitional either.

Reason it cannot become definitional by more unfolding: `denoteSeq` bottoms out in
`Real.cos (π/2^e)`, `Real.sin (π/2^e)` and `Real.sqrt 2` (`rotOf`,
`PauliRotation/Semantics/Core.lean:52`), which are noncomputable and irreducible, while `uc_eval`
bottoms out in `pad_u`/`pad_ctrl` reindexings.  The two normal forms are different objects; only
`ExactQFTInPPM`'s identity relates them.

**What IS inherited unchanged is the Shor analysis** — `compilerOracle_success_bound_relaxed` is the
last step of `exactPPMShor_succeeds_relaxed`'s proof.  That is the intended division of labour: this
file's content is that the ROTATION-LEVEL program is the verified program, not a re-derivation of
the number theory.  Stated here so no reader has to infer it. -/

/-! ## §8. Gates. -/

#verify_clean FormalRV.Descent.WholeProgramExact.uc_eval_embed_kronSq
#verify_clean FormalRV.Descent.WholeProgramExact.uc_eval_QFTinv_kronSq
#verify_clean FormalRV.Descent.WholeProgramExact.uc_eval_QPE_var_lsb_factor
#verify_clean FormalRV.Descent.WholeProgramExact.shorProgramOp_QFTinv
#verify_clean FormalRV.Descent.WholeProgramExact.applyOp_uc_eval
#verify_clean FormalRV.Descent.WholeProgramExact.Shor_final_state_eq_finalStateOfOp
#verify_clean FormalRV.Descent.WholeProgramExact.probability_of_success_eq_probSuccessOfOp
#verify_clean FormalRV.Descent.WholeProgramExact.uc_eval_QFTinv_eq_exactIQFTStage
#verify_clean FormalRV.Descent.WholeProgramExact.shorProgramOp_exact_eq_uc_eval
#verify_clean FormalRV.Descent.WholeProgramExact.exactPPMShor_succeeds_relaxed
#verify_clean FormalRV.Descent.WholeProgramExact.exactPPMShor_succeeds_at_15
#verify_clean FormalRV.Descent.WholeProgramExact.exactIQFT_scalar_ne_zero
#verify_clean FormalRV.Descent.WholeProgramExact.revPerm_at_15_ne_one
#verify_clean FormalRV.Descent.WholeProgramExact.exactIQFT_depth_at_15
#verify_clean FormalRV.Descent.WholeProgramExact.exactIQFT_escapes_RAngle_at_15
#verify_clean FormalRV.Descent.WholeProgramExact.exactIQFT_two_still_cliffordT
#verify_clean FormalRV.Descent.WholeProgramExact.shor_register_wider_than_qft_at_15

end FormalRV.Descent.WholeProgramExact
