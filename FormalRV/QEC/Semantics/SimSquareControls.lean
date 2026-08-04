/-
  FormalRV.QEC.Semantics.SimSquareControls
  ────────────────────────────────────────
  **THE NON-VACUITY BUDGET FOR `SimSquare`, DISCHARGED AT `lp15`.**

  A simulation square is exactly the kind of theorem this repository has been burned by: a
  `Prop`-valued relation, a `valid` predicate that might be decoration, and a step that might be
  the identity.  Eight ways `sim_square_ops` could be true and say nothing, and a control for
  each, at ONE instantiation — the `[[15,3,·]]` lifted product whose logical basis
  `LPLogicalBasis` already certified:

  | vacuity mode                              | control |
  |-------------------------------------------|---------|
  | zero-width code                           | `NC0` |
  | `k = 0` (every `∀ i : Fin k` vacuous)     | `NC0` |
  | empty logical state                       | `NC1` |
  | length truncation makes `commutes` `true` | `NC2` |
  | degenerate encoding (all logicals ↦ `I`)  | `NC3` |
  | identity step (`find_anticommuting = none`)| `NC4` |
  | hypotheses jointly unsatisfiable          | `NC5` |
  | `Dual` is decoration                      | `NC6` |

  `NC6` is the load-bearing one.  ⚠ Note the trap it avoids: the all-zero basis is NOT a valid
  counterexample — with `lx = lz = 0` every logical encodes to the all-`I` string, the encoded
  state never moves, both columns coincide, and the square HOLDS.  The correct falsifier is a
  basis with the same nonzero supports and a SHIFTED addressing: it is not dual, and it disturbs
  the wrong logical qubit.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Semantics.SimSquare
import FormalRV.Verifier.ProofGate

set_option maxRecDepth 100000

namespace FormalRV.QEC.Semantics.Controls

open FormalRV.Framework.LDPC
open FormalRV.Framework.PauliSem
open FormalRV.Framework.PPMOp
open FormalRV.QEC
open FormalRV.QEC.LogicalFinder
open FormalRV.QEC.Codes.LP.Basis
open FormalRV.QEC.Semantics.Enc
open FormalRV.QEC.Semantics.GA
open FormalRV.QEC.Semantics.Sim

/-! ## §1. The instance: `lp15` with its certified basis. -/

/-- The encoding basis of `lp15`, taken verbatim from `LPLogicalBasis` — the same vectors
`lp15_pairing` and `lp15_logical0_genuine` are about. -/
def B15 : EncBasis := ⟨lp15LX, lp15LZ⟩

/-- **★ THE BASIS IS WELL-FORMED AND DUAL** — computed, not assumed. -/
theorem B15_wfB : B15.WfB 15 3 = true := by decide

theorem B15_wf : B15.Wf 15 3 := EncBasis.Wf_of_WfB B15_wfB

/-- **★ THE CODE IS COMPATIBLE WITH IT** — the checks are shaped and orthogonal to the opposite
logicals.  This is `x_in_ker_hz ∧ z_in_ker_hx`, computed. -/
theorem lp15_compatB : CompatB lp15 B15 = true := by decide

theorem lp15_compat : Compat lp15 B15 := Compat_of_B lp15_compatB

theorem lp15_n_eq : lp15.n = 15 := rfl

/-! ## §2. Logical fixtures. -/

/-- The logical `X̄ⱼ` generator on 3 logical qubits. -/
def lgX (j : Nat) : PauliString :=
  ⟨.plus, (List.range 3).map (fun i => if i = j then Pauli.X else Pauli.I)⟩

/-- The logical `Z̄ⱼ` generator. -/
def lgZ (j : Nat) : PauliString :=
  ⟨.plus, (List.range 3).map (fun i => if i = j then Pauli.Z else Pauli.I)⟩

/-- The all-`|+̄⟩` logical state, a genuine 3-generator stabilizer state. -/
def log0 : StabilizerState := [lgX 0, lgX 1, lgX 2]

/-- The measurement: `Z̄₀`. -/
def P0 : PauliString := lgZ 0

/-! ## §3. ★ NC0–NC2 — the shape is not degenerate. -/

/-- **NC0 · THE CODE AND THE LOGICAL REGISTER ARE BOTH NON-TRIVIAL.**  At `n = 0` every
`commutes` is `true` on an empty `zip`; at `k = 0` every `∀ i : Fin k` is vacuous. -/
theorem NC0 : 0 < lp15.n ∧ lp15.n = 15 ∧ 0 < B15.X.length ∧ B15.X.length = 3 := by
  refine ⟨by decide, rfl, by decide, by decide⟩

/-- **NC1 · THE LOGICAL STATE IS NON-EMPTY** and the encoded state has the expected shape: three
encoded logicals followed by the code's twelve checks. -/
theorem NC1 : log0 ≠ [] ∧ (encState lp15 B15 log0).length = 3 + 12 := by
  refine ⟨by decide, by decide⟩

/-- **NC2 · NO TRUNCATION.**  Every encoded generator really is 15 qubits wide, so `commutes`
compares full strings and cannot return `true` by running off the end of a `zip`. -/
theorem NC2 : (encPauli 15 B15 (lgX 0)).ops.length = 15
    ∧ (encPauli 15 B15 P0).ops.length = 15
    ∧ ∀ g ∈ encState lp15 B15 log0, g.ops.length = 15 := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## §4. ★★ NC3 — THE δ PATTERN AT THE ENCODING LAYER.

If the encoding collapsed — every logical to the same string, or to the identity — the square
would hold and mean nothing.  It does not collapse: it is ADDRESSABLE, separating logical qubit
0 from logical qubit 1 exactly as the δ-pairing says it must.  This is
`LPScheduleCompose.disturbance_is_the_delta` one layer up, on `encPauli` rather than on a merged
stabilizer set. -/

theorem NC3_enc_is_addressable :
    ((encPauli 15 B15 (lgX 0)).commutes (encPauli 15 B15 (lgZ 0)) = false)
    ∧ ((encPauli 15 B15 (lgX 0)).commutes (encPauli 15 B15 (lgZ 1)) = true)
    ∧ ((encPauli 15 B15 (lgX 1)).commutes (encPauli 15 B15 (lgZ 1)) = false)
    ∧ ((encPauli 15 B15 (lgX 1)).commutes (encPauli 15 B15 (lgZ 0)) = true) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- ...and no encoded logical is the identity string, which is the crudest collapse. -/
theorem NC3_no_collapse :
    (encPauli 15 B15 (lgX 0)).ops ≠ (encPauli 15 B15 (lgX 1)).ops
    ∧ (encPauli 15 B15 (lgX 0)).ops ≠ List.replicate 15 Pauli.I := by
  refine ⟨by decide, by decide⟩

/-! ## §5. ★★ NC4 — BOTH SIDES GENUINELY MOVE. -/

/-- **NC4 · THE STEP IS NOT THE IDENTITY.**  The measurement finds an anticommuting generator on
both sides and changes both states.  Without this the square would be `rfl`. -/
theorem NC4_step_moves :
    (find_anticommuting log0 P0).isSome = true
    ∧ apply_PPM_pos log0 P0 ≠ log0
    ∧ (apply_PPM_pos (encState lp15 B15 log0) (encPauli 15 B15 P0)).map (·.ops)
        ≠ (encState lp15 B15 log0).map (·.ops) := by
  refine ⟨by decide, by decide, by decide⟩

/-- ...and the square's two sides are what actually gets compared: the post-measurement encoded
state IS the encoding of the post-measurement logical state, on this instance. -/
theorem NC4_square_holds_here :
    (apply_PPM_pos (encState lp15 B15 log0) (encPauli 15 B15 P0)).map (·.ops)
      = (encState lp15 B15 (apply_PPM_pos log0 P0)).map (·.ops) := by decide

/-! ## §6. ★★ NC5 — EVERY HYPOTHESIS, JOINTLY, AT ONE INSTANTIATION.

The `bundle-inhabited-but-step-unsatisfiable` failure mode: each hypothesis satisfiable on its
own, the conjunction not.  One theorem, one instantiation, all of them — plus the non-degeneracy
facts, so the witness cannot be a trivial one. -/

theorem NC5_hypotheses_jointly_inhabited :
    B15.Wf lp15.n 3
    ∧ Compat lp15 B15
    ∧ (∀ g ∈ log0, g.ops.length = 3)
    ∧ P0.ops.length = 3
    ∧ log0 ≠ []
    ∧ 0 < lp15.n
    ∧ antiCount log0 P0 = 1 := by
  refine ⟨B15_wf, lp15_compat, by decide, by decide, by decide, by decide, by decide⟩

/-- **★★ AND THE GENERAL THEOREM FIRES ON THAT WITNESS.**  This is the theorem that would be
missing if `sim_square_ops`'s hypotheses were jointly unsatisfiable: the general statement,
instantiated, with nothing left to discharge. -/
theorem NC5_general_theorem_applies :
    (apply_PPM_pos (encState lp15 B15 log0) (encPauli lp15.n B15 P0)).map (·.ops)
      = (encState lp15 B15 (apply_PPM_pos log0 P0)).map (·.ops) :=
  sim_square_ops B15_wf lp15_compat log0 P0 (by decide) (by decide)

/-- ...and so does the SCHEDULE theorem, on a two-instruction schedule that addresses two
different logical qubits — the shape a parallel-PPM round actually has. -/
theorem NC5_schedule_applies :
    (runPPM (encState lp15 B15 log0) ([P0, lgZ 1].map (encPauli lp15.n B15))).map (·.ops)
      = (encState lp15 B15 (runPPM log0 [P0, lgZ 1])).map (·.ops) :=
  sim_square_schedule B15_wf lp15_compat [P0, lgZ 1] log0 (by decide) (by decide)

/-! ## §7. ★★★ NC6 — `Dual` IS LOAD-BEARING.

The control that decides whether the δ-pairing is doing work or is decoration.  `Bbad` has the
SAME supports as `B15` — same weights, same rows, nothing zeroed — with the Z-addressing rotated
by one.  It is not dual, and the square FAILS on it.

⚠ The all-zero basis would NOT work as this control: it makes `encPauli` constant, the encoded
state never moves, and the square holds vacuously.  A control has to be attributable. -/

/-- The same rows, addressed wrongly. -/
def Bbad : EncBasis := ⟨lp15LX, [lp15LZ.getD 1 [], lp15LZ.getD 2 [], lp15LZ.getD 0 []]⟩

/-- The shifted basis has the same supports — this is what makes the control attributable. -/
theorem NC6_same_supports : Bbad.X = B15.X ∧ Bbad.Z.length = B15.Z.length := by
  refine ⟨rfl, by decide⟩

/-- **★ IT IS NOT DUAL** — the δ-pairing is exactly what fails. -/
theorem NC6_not_dual : dualB Bbad.X Bbad.Z = false := by decide

/-- **★★★ AND THE SQUARE FAILS.**  Same code, same logical state, same measurement, same
theorem statement — only the pairing is broken, and the conclusion is now false. -/
theorem NC6_square_fails :
    (apply_PPM_pos (encState lp15 Bbad log0) (encPauli 15 Bbad P0)).map (·.ops)
      ≠ (encState lp15 Bbad (apply_PPM_pos log0 P0)).map (·.ops) := by decide

/-- ...and the failure is attributable to the pairing and not to a shape slip: `Bbad` still has
15-wide rows and still passes the code-compatibility check.  Only `dualB` says no. -/
theorem NC6_failure_is_attributable :
    Bbad.Z.all (fun r => decide (r.length = 15)) = true
    ∧ CompatB lp15 Bbad = true
    ∧ Bbad.WfB 15 3 = false := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## §7b. ★★ Y-TYPE LOGICAL MEASUREMENTS ARE FREE HERE — AND STILL BLOCKED DOWNSTREAM.

`Pauli` has a `.Y` constructor and `ofSym (true, true) = .Y`, so `opsOfSupports` produces `Y` at
every position where both encoded supports are set, with no special case anywhere in
`PauliEncode`.  The whole proof runs on `(x|z)` bits, so a Y-type logical measurement costs the
square exactly nothing.

⚠ THIS DOES NOT MEAN Y IS SOLVED.  The square is `logical PPM ⟷ encoded PPM`.  A Y-type
measurement still cannot be realised by a CSS lattice-surgery merge — `MixedMergeCSS` §5 records
that `twistFor` assigns ONE axis per block, so a within-block Y is unrepresentable there.  That
obstruction is at the surgery layer, is real, and is untouched by this module.  What §7b shows is
that it is not the ENCODING that blocks Y. -/

/-- A Y-type logical generator. -/
def lgY (j : Nat) : PauliString :=
  ⟨.plus, (List.range 3).map (fun i => if i = j then Pauli.Y else Pauli.I)⟩

/-- **★ THE ENCODING HANDLES Y** — the image is a genuine 15-qubit operator, not the identity,
and it carries `Y` letters where the X- and Z-supports overlap. -/
theorem NC7_Y_is_encoded :
    (encPauli 15 B15 (lgY 0)).ops.length = 15
    ∧ (encPauli 15 B15 (lgY 0)).ops ≠ List.replicate 15 Pauli.I
    ∧ (encPauli 15 B15 (lgY 0)).ops ≠ (encPauli 15 B15 (lgX 0)).ops := by
  refine ⟨by decide, by decide, by decide⟩

/-- **★★ AND THE SQUARE COVERS IT**, from the general theorem, with no extra hypothesis. -/
theorem NC7_square_covers_Y :
    (apply_PPM_pos (encState lp15 B15 log0) (encPauli lp15.n B15 (lgY 0))).map (·.ops)
      = (encState lp15 B15 (apply_PPM_pos log0 (lgY 0))).map (·.ops) :=
  sim_square_ops B15_wf lp15_compat log0 (lgY 0) (by decide) (by decide)

/-- ...and a Y-measurement is not a disguised X- or Z-measurement: it disturbs the all-`X̄` state,
which `X̄₀` does not. -/
theorem NC7_Y_is_not_X :
    antiCount log0 (lgY 0) = 1 ∧ antiCount log0 (lgX 0) = 0 := by
  refine ⟨by decide, by decide⟩

/-! ## §8. THE GATE. -/

#verify_clean B15_wfB
#verify_clean B15_wf
#verify_clean lp15_compatB
#verify_clean lp15_compat
#verify_clean NC0
#verify_clean NC1
#verify_clean NC2
#verify_clean NC3_enc_is_addressable
#verify_clean NC3_no_collapse
#verify_clean NC4_step_moves
#verify_clean NC4_square_holds_here
#verify_clean NC5_hypotheses_jointly_inhabited
#verify_clean NC5_general_theorem_applies
#verify_clean NC5_schedule_applies
#verify_clean NC7_Y_is_encoded
#verify_clean NC7_square_covers_Y
#verify_clean NC7_Y_is_not_X
#verify_clean NC6_same_supports
#verify_clean NC6_not_dual
#verify_clean NC6_square_fails
#verify_clean NC6_failure_is_attributable

end FormalRV.QEC.Semantics.Controls
