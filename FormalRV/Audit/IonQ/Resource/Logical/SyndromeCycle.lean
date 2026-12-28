import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import FormalRV.Verifier.ProofGate

/-!
# IonQ 2026: transport steps of a syndrome-extraction cycle

The paper gives the depth of a syndrome-extraction cycle of its two generalized-bicycle codes, 27.0
operation cycles for Q102 and 17.0 for Q66 (`tab:architecture-qec-codes`), and the order in which
the ancillas visit the monomials of the code's polynomials (`tab:memory-code-schedule-instances`),
but not how the depth follows from the order. This module prices the ancilla transport of a schedule
(`shiftSteps`) by the rule that reproduces the "Cyclic shift" entries of the Walking Cat
architecture's two generalized-bicycle codes (arXiv:2604.19481, `tab:loss_leakage_summary`;
`walking_cat_q102`, `walking_cat_q54`): between two rounds the `X` and the `Z` ancillas each move
the shorter way round their ring of `ℓ` sites, in parallel, and a change between the `a` and the `b`
polynomial moves every ancilla `ℓ` sites further. The rule is inferred from those two entries, not
stated in either paper. On the IonQ paper's schedules it gives `ionq_q102` and `ionq_q66`, and
`sec_depth_q102`, `sec_depth_q66` compare the resulting depth of a cycle with the printed one;
`four_factories_need` gives the Q66 depth above which four factories no longer meet the paper's own
criterion. `FormalRV.Targets.IonQ` builds this module.
-/

namespace FormalRV.Audit.IonQ.Resource.Logical

/-- The polynomial a monomial of a schedule belongs to. -/
inductive Family where
  | a
  | b
  deriving DecidableEq, Repr

/-- One round of a schedule: the family, the index of the monomial the `X` ancillas visit and the
index of the monomial whose transpose the `Z` ancillas visit. -/
structure Round where
  family : Family
  xTerm : Nat
  zTerm : Nat

/-- A generalized-bicycle code `x^ℓ = 1` with the exponents of `a(x)` and `b(x)`. -/
structure Bicycle where
  ell : Nat
  aExp : List Nat
  bExp : List Nat

/-- Exponent of monomial `i` of a family. -/
def Bicycle.exp (c : Bicycle) : Family → Nat → Nat
  | .a, i => c.aExp.getD i 0
  | .b, i => c.bExp.getD i 0

/-- Sites moved by a cyclic shift of `s` on a ring of `ℓ` sites, the shorter way round. -/
def ringSteps (ell s : Nat) : Nat := min (s % ell) (ell - s % ell)

/-- Transport steps between two consecutive rounds. The `X` ancillas shift by the difference of the
exponents they visit, the `Z` ancillas by the opposite difference (a transposed monomial is its
inverse); both move at once, and a change of family adds a shift of `ℓ` sites. -/
def transitionSteps (c : Bicycle) (r s : Round) : Nat :=
  let sx := (c.exp s.family s.xTerm + c.ell - c.exp r.family r.xTerm % c.ell) % c.ell
  let sz := (c.exp r.family r.zTerm + c.ell - c.exp s.family s.zTerm % c.ell) % c.ell
  max (ringSteps c.ell sx) (ringSteps c.ell sz) + (if r.family = s.family then 0 else c.ell)

/-- Transport steps of a whole schedule. -/
def shiftSteps (c : Bicycle) : List Round → Nat
  | r :: s :: rest => transitionSteps c r s + shiftSteps c (s :: rest)
  | _ => 0

/-- Q102, `[[102, 22, 9]]`: `ℓ = 51`, `a = x²² + x²⁶ + x³⁷ + x⁵⁰`, `b = x¹⁹ + x²⁸ + x²⁹ + x³⁵`. -/
def q102 : Bicycle := ⟨51, [22, 26, 37, 50], [19, 28, 29, 35]⟩

/-- Q66, `[[66, 4, 10]]`: `ℓ = 33`, `a = 1 + x + x³ + x¹⁰`, `b = 1 + x + x⁸`. -/
def q66 : Bicycle := ⟨33, [0, 1, 3, 10], [0, 1, 8]⟩

/-- Q54 of the Walking Cat architecture, `[[54, 2, 10]]`: `ℓ = 27`, `a = x⁸ + x¹³ + x¹⁵ + x¹⁶`,
`b = x⁷ + x⁸ + x¹⁰ + x¹⁵`. -/
def q54 : Bicycle := ⟨27, [8, 13, 15, 16], [7, 8, 10, 15]⟩

/-- The Walking Cat architecture's schedule of Q102,
`((B₁,B₄ᵀ),(A₁,A₂ᵀ),(A₃,A₄ᵀ),(B₂,B₃ᵀ),(B₃,B₂ᵀ),(A₄,A₃ᵀ),(A₂,A₁ᵀ),(B₄,B₁ᵀ))`. -/
def walkingCatQ102 : List Round :=
  [⟨.b, 0, 3⟩, ⟨.a, 0, 1⟩, ⟨.a, 2, 3⟩, ⟨.b, 1, 2⟩, ⟨.b, 2, 1⟩, ⟨.a, 3, 2⟩, ⟨.a, 1, 0⟩, ⟨.b, 3, 0⟩]

/-- The Walking Cat architecture's schedule of Q54,
`((B₂,B₁ᵀ),(A₁,A₄ᵀ),(B₄,B₃ᵀ),(A₃,A₂ᵀ),(A₂,A₃ᵀ),(B₃,B₄ᵀ),(A₄,A₁ᵀ),(B₁,B₂ᵀ))`. -/
def walkingCatQ54 : List Round :=
  [⟨.b, 1, 0⟩, ⟨.a, 0, 3⟩, ⟨.b, 3, 2⟩, ⟨.a, 2, 1⟩, ⟨.a, 1, 2⟩, ⟨.b, 2, 3⟩, ⟨.a, 3, 0⟩, ⟨.b, 0, 1⟩]

/-- The IonQ paper's schedule of Q102,
`((A₁,A₂ᵀ),(B₁,B₄ᵀ),(B₂,B₃ᵀ),(A₃,A₄ᵀ),(A₄,A₃ᵀ),(B₃,B₂ᵀ),(B₄,B₁ᵀ),(A₂,A₁ᵀ))`. -/
def ionqQ102 : List Round :=
  [⟨.a, 0, 1⟩, ⟨.b, 0, 3⟩, ⟨.b, 1, 2⟩, ⟨.a, 2, 3⟩, ⟨.a, 3, 2⟩, ⟨.b, 2, 1⟩, ⟨.b, 3, 0⟩, ⟨.a, 1, 0⟩]

/-- The IonQ paper's schedule of Q66,
`((B₂,B₁ᵀ),(A₂,A₁ᵀ),(A₃,A₄ᵀ),(B₃,B₃ᵀ),(A₄,A₃ᵀ),(A₁,A₂ᵀ),(B₁,B₂ᵀ))`. -/
def ionqQ66 : List Round :=
  [⟨.b, 1, 0⟩, ⟨.a, 1, 0⟩, ⟨.a, 2, 3⟩, ⟨.b, 2, 2⟩, ⟨.a, 3, 2⟩, ⟨.a, 0, 1⟩, ⟨.b, 0, 1⟩]

/-- Operation cycles of `s` transport steps: a step is a twentieth of an operation cycle. -/
def stepsPoc (s : Nat) : ℚ := s / 20

/-- The rule gives the Walking Cat architecture's entry for Q102: 313 steps, `15.65` operation
cycles. -/
theorem walking_cat_q102 : shiftSteps q102 walkingCatQ102 = 313 ∧ stepsPoc 313 = 1565 / 100 := by
  refine ⟨by decide, by unfold stepsPoc; norm_num⟩

/-- The rule gives the Walking Cat architecture's entry for Q54: 202 steps, `10.10` operation
cycles. -/
theorem walking_cat_q54 : shiftSteps q54 walkingCatQ54 = 202 ∧ stepsPoc 202 = 1010 / 100 := by
  refine ⟨by decide, by unfold stepsPoc; norm_num⟩

/-- The IonQ paper's schedule of Q102 moves the ancillas 295 steps, `14.75` operation cycles: 91
steps within a family and four changes of family of 51 steps. -/
theorem ionq_q102 :
    shiftSteps q102 ionqQ102 = 295 ∧ stepsPoc 295 = 1475 / 100 ∧ 295 = 91 + 4 * 51 := by
  refine ⟨by decide, by unfold stepsPoc; norm_num, by decide⟩

/-- The IonQ paper's schedule of Q66 moves the ancillas 162 steps, `8.1` operation cycles: 30
steps within a family and four changes of family of 33 steps. -/
theorem ionq_q66 :
    shiftSteps q66 ionqQ66 = 162 ∧ stepsPoc 162 = 81 / 10 ∧ 162 = 30 + 4 * 33 := by
  refine ⟨by decide, by unfold stepsPoc; norm_num, by decide⟩

/-- Depth of a cycle in operation cycles: `gates` layers of two-qubit gates, the transport, the
three cycles of the loss and leakage detection unit, the readout of the ancillas, and `reset`
cycles (one or none) for their preparation, which the detection unit's last layer may absorb. -/
def secDepth (gates steps reset : Nat) : ℚ := gates + stepsPoc steps + 3 + 1 + reset

/-- Q102 by this accounting takes `26.75` operation cycles if the detection unit's last layer also
prepares the ancillas and `27.75` if it does not; the paper prints `27.0`, between the two. -/
theorem sec_depth_q102 :
    secDepth 8 (shiftSteps q102 ionqQ102) 0 = 2675 / 100 ∧
    secDepth 8 (shiftSteps q102 ionqQ102) 1 = 2775 / 100 ∧
    secDepth 8 (shiftSteps q102 ionqQ102) 0 < 27 ∧ 27 <
    secDepth 8 (shiftSteps q102 ionqQ102) 1 := by
  rw [ionq_q102.1]; unfold secDepth stepsPoc; norm_num

/-- Q66 by this accounting takes `19.1` or `20.1` operation cycles; the paper prints `17.0`. The
four changes of family alone are `6.6` operation cycles of transport, so with the seven gate layers,
the detection unit and the readout a cycle is at least `17.6` whatever the order within a family. -/
theorem sec_depth_q66 :
    secDepth 7 (shiftSteps q66 ionqQ66) 0 = 191 / 10 ∧
    secDepth 7 (shiftSteps q66 ionqQ66) 1 = 201 / 10 ∧
    (17 : ℚ) < secDepth 7 (4 * 33) 0 ∧ secDepth 7 (4 * 33) 0 = 176 / 10 := by
  rw [ionq_q66.1]; unfold secDepth stepsPoc; norm_num

/-- Operation cycles from the preparation of a `CCZ` state to the release of its Q66 block, as the
paper composes them (Eq. `eastin-factory-mean-depth`): `19.5173` Q66 cycles of preparation with
restarts, the injection of `147.48` operation cycles, and a phase fix-up of `4.44` Q66 cycles and
one operation cycle. `s` is the depth of a Q66 cycle. -/
def factoryDepth (s : ℚ) : ℚ := 195173 / 10000 * s + 14748 / 100 + (444 / 100 * s + 1)

/-- At the printed `17.0` the factory takes `555.75` operation cycles, below four injections of
`147.48`: four factories meet the paper's criterion. At `19.1` and at `20.1` it takes more than
four injections, so the criterion asks for five factories; the threshold is a Q66 cycle of `18.42`
operation cycles. -/
theorem four_factories_need :
    factoryDepth 17 = 5557541 / 10000 ∧ factoryDepth 17 < 4 * (14748 / 100) ∧
    4 * (14748 / 100 : ℚ) < factoryDepth (191 / 10) ∧ factoryDepth (191 / 10) < 5 * (14748 / 100) ∧
    4 * (14748 / 100 : ℚ) < factoryDepth (201 / 10) ∧ factoryDepth (201 / 10) < 5 * (14748 / 100) ∧
    factoryDepth (1842 / 100) < 4 * (14748 / 100) ∧
    4 * (14748 / 100 : ℚ) < factoryDepth (1843 / 100) := by
  unfold factoryDepth; norm_num

#verify_clean walking_cat_q102
#verify_clean walking_cat_q54
#verify_clean ionq_q102
#verify_clean ionq_q66
#verify_clean sec_depth_q102
#verify_clean sec_depth_q66
#verify_clean four_factories_need

end FormalRV.Audit.IonQ.Resource.Logical
