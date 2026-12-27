import FormalRV.QParamSpec.Hoare
import FormalRV.QPE.QPEAmplitude
import FormalRV.Arithmetic.Cuccaro.CuccaroAdderCorrectness
import FormalRV.QEC.CSSCode
import FormalRV.QEC.LatticeSurgery.SurgeryCorrect
import FormalRV.QEC.Semantics.CanonicalSurgery
import FormalRV.Compile.SysPasses.Chain
import FormalRV.Compile.SysPasses.Syscall
import FormalRV.Resource.Runtime.LongestPath

/-!
# The headline theorems of the library, as statements

Each theorem below is stated with `sorry` in place of its proof. `lake comparator`, configured by
`comparator.json`, checks that `FormalRVChallenge.Proofs.Core` proves each of them under the same name
with the same statement, that the proofs rest only on `propext`, `Quot.sound` and `Classical.choice`, and
that Lean's kernel accepts them when they are replayed from an export.

To know what the library proves, read this file and the definitions its statements name. No proof has
to be read: the definitions come from the modules imported above, and nothing else is trusted.
-/

set_option warn.sorry false

namespace FormalRV.Headline

/-! ## Program logic of QParam -/

section ProgramLogic

open FormalRV.Framework FormalRV.QParamSpec.Hoare

/-- Sequencing: a triple for `C₁` and a triple for `C₂` that meet at `Q` give a triple for `C₁ ;; C₂`. -/
theorem hoare_seq {dim : ℕ} {P Q R : Predicate dim} {C₁ C₂ : BaseCom dim}
    (h₁ : {{ P }} C₁ {{ Q }}) (h₂ : {{ Q }} C₂ {{ R }}) : {{ P }} (C₁ ;; C₂) {{ R }} := sorry

/-- Bounded loop: an invariant that every executed iteration keeps holds after `n` iterations. -/
theorem hoare_range {dim : ℕ} (cell : ℕ → BaseCom dim) (I : ℕ → Predicate dim) (n : ℕ)
    (hstep : ∀ k, k < n → {{ I k }} (cell k) {{ I (k + 1) }}) :
    {{ I 0 }} (for k < n do cell k) {{ I n }} := sorry

end ProgramLogic

/-! ## Algorithm and arithmetic -/

section PhaseEstimation

open FormalRV.Framework

/-- The peak of phase estimation: when the phase discrepancy `2^m · θ - y` is at most `1/2` in absolute
value, the outcome `y` has probability at least `4/π²`. -/
theorem qpe_prob_peak_bound (m y : ℕ) (θ : ℝ) (hφ : |qpe_phase_discrepancy m y θ| ≤ 1 / 2) :
    qpe_prob m y θ ≥ 4 / Real.pi ^ 2 := sorry

end PhaseEstimation

section Adder

open FormalRV.Arithmetic FormalRV.Framework FormalRV.Framework.Gate FormalRV.Framework.Boolean

/-- The Cuccaro adder on `bits`-bit inputs `a` and `b`: the circuit is well typed on `2 * bits + 1`
qubits, the target register holds `(a + b) mod 2^bits`, the read register still holds `a`, and the
carry-in qubit is back to 0. -/
theorem cuccaro_adder_correct_full (bits q_start a b : ℕ) (ha : a < 2 ^ bits) (hb : b < 2 ^ bits) :
    Gate.WellTyped (q_start + (2 * bits + 1)) (cuccaro_n_bit_adder_full bits q_start)
    ∧ cuccaro_target_val bits q_start
          (Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
            (cuccaro_input_F q_start false a b)) = (a + b) % 2 ^ bits
    ∧ cuccaro_read_val bits q_start
          (Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
            (cuccaro_input_F q_start false a b)) = a
    ∧ Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
          (cuccaro_input_F q_start false a b) q_start = false := sorry

end Adder

/-! ## Error correction -/

section StabilizerCodes

open FormalRV.QEC FormalRV.Framework.LDPC FormalRV.Framework.PauliSem FormalRV.Framework.PPMOp
  FormalRV.Framework.PPMUpdate

/-- For a well-shaped CSS code, the measured operators form a valid stabilizer code exactly when the
check matrices satisfy the CSS condition `H_X · H_Zᵀ = 0`. -/
theorem syndrome_circuit_implements_code (c : CSSCode) (hws : c.well_shaped = true) :
    StabilizerState.valid (c.toStabilizers) c.n = true ↔ c.css_condition = true := sorry

end StabilizerCodes

section CodeSurgery

open FormalRV.Framework.SurgeryCorrect FormalRV.Framework.PauliSem FormalRV.Framework.PPMUpdate
  FormalRV.Framework.PPMOp FormalRV.Framework.LDPC FormalRV.Framework.SurgeryReadout

/-- A surgery gadget that passes the structural verifier measures its target logical operator: the
product of the selected signed merged X checks is the target operator signed by the parity of their
outcomes, every logical operator commuting with the measured checks survives the measurement, and the
measured checks commute pairwise. -/
theorem surgery_implements_logical_measurement
    (g : SurgeryGadget) (n : ℕ) (signs : List Bool)
    (hn : 0 < n) (hshape : ∀ r ∈ g.merged_hx, r.length = n)
    (hsig : signs.length = g.merged_hx.length)
    (hverify : g.verify_surgery_gadget = true) :
    (selectedSignedProduct g.span_witness g.merged_hx signs
        = signedXRow (selectedParity g.span_witness signs) g.target_pauli)
    ∧ (∀ (L : PauliString) (s : StabilizerState), L ∈ s →
        (∀ P ∈ merged_stabilizers_X g, L.commutes P = true) →
        L ∈ measureChecks (merged_stabilizers_X g) s)
    ∧ (∀ p ∈ merged_stabilizers_X g, ∀ q ∈ merged_stabilizers_X g,
        p.commutes q = true) := sorry

end CodeSurgery

section SurgeryInstrument

open Matrix FormalRV.PauliRotation FormalRV.QEC.Semantics.Instr FormalRV.QEC.Semantics.CanonicalSurgery
open scoped Kronecker

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The canonical merge followed by the Z split acts on every input matrix as the branch `b` of the
measurement of `P`. -/
theorem surgery_run_eq_source (P ρ : Matrix d d ℂ) (b : Bool) :
    run P ρ b = projHalf P b * ρ * projHalf P b := sorry

/-- The same with the syndrome circuits written out: fresh check ancillas, the merge, the readout by
exclusive or, and the split. -/
theorem surgery_runExtracted_eq_source (P ρ : Matrix d d ℂ) (hP : P.conjTranspose = P) (b : Bool) :
    runExtracted P ρ b = projHalf P b * ρ * projHalf P b := sorry

/-- Decoding: for commuting involutions `Ms` measured with outcomes `m`, the product of `Ms` acts on
the branch of those outcomes by the sign of the exclusive or of `m`. -/
theorem decode_reads_product (Ms : List (Matrix d d ℂ)) (m : List Bool)
    (hlen : Ms.length = m.length)
    (hinv : ∀ M ∈ Ms, M * M = 1) (hcomm : ∀ M ∈ Ms, ∀ N ∈ Ms, M * N = N * M) :
    Ms.prod * bigProj Ms m = sgn (m.foldr xor false) • bigProj Ms m := sorry

end SurgeryInstrument

/-! ## Resource checking -/

section ResourceChecks

open FormalRV.Compile.SysPasses FormalRV.Compile.SysPasses.Chain

/-- Resource soundness at one point. Under the four checker verdicts and the three links to the
executed listing: every kind of demanded work is executed at least as often as demanded, by the
allocated program and by the listing; dependent operations are ordered in time; every operation ends
within the declared span; the ancilla bands are pairwise disjoint. -/
theorem resource_sound {α C : Type} [DecidableEq C]
    (A L : Keep.Prog α) (tr : List (Exec α C)) (demand : (α → Bool) → ℕ)
    (keys : List (α → Bool)) (span : ℕ) (P : Allocation.Prog) (lo hi : ℕ)
    (hkeep : Keep.Keeps A L)
    (hdemand : ∀ key ∈ keys, demand key ≤ Census.census key L)
    (horder : Order.Check (fun _ => (0, 0)) (tr.map (·.ev)))
    (hc5 : Allocation.Checked P lo hi)
    (hkinds : tr.map (·.kind) = Keep.run L)
    (hspan : ∀ x ∈ tr, x.ev.fin ≤ span)
    (hbands : bandsOf tr = Allocation.bands P) :
    (∀ key ∈ keys, demand key ≤ (Keep.run A).countP key ∧ demand key ≤ (tr.map (·.kind)).countP key)
    ∧ (tr.map (·.ev)).Pairwise (fun a b => Order.Dep a b → a.fin ≤ b.start)
    ∧ (∀ x ∈ tr, x.ev.fin ≤ span)
    ∧ (bandsOf tr).Pairwise Allocation.Disjoint := sorry

end ResourceChecks

section SystemCalls

open FormalRV.Compile.SysPasses.Syscall

/-- The system-call checker is sound: every run of an accepted program succeeds from any state that
dominates the checker's start state, and ends in a state that dominates the checker's end state. -/
theorem syscall_check_runs {p : Prog} {tr : List Op} (hrun : Runs p tr) :
    ∀ {s t s' : St}, Le s t → check s p = some s' → ∃ t', run t tr = some t' ∧ Le s' t' := sorry

end SystemCalls

section Runtime

open FormalRV.Resource.Runtime

/-- No schedule that keeps the dependencies finishes before the longest path of the dependency graph. -/
theorem longestPath_le_makespan {c : Contract} {es : List Event} {ts : List Timed}
    (hev : ts.map Timed.ev = es) (hdeps : DepsOK c ts) : longestPath c es ≤ makespan c ts := sorry

/-- The longest path is attained by the schedule that starts every event as early as possible. -/
theorem longestPath_attained (c : Contract) (es : List Event) :
    (asap c es).map Timed.ev = es ∧ DepsOK c (asap c es) ∧
      makespan c (asap c es) = longestPath c es := sorry

/-- The runtime bound: under the service guarantee every executed event completes by the makespan,
and the events that any selection keeps still form a valid schedule. -/
theorem execution_meets_makespan {c : Contract} {ready : List ℕ} {ts : List Timed}
    (h : Valid c ready ts) {runs : ℕ → Bool} {done : ℕ → ℕ} (hg : Guarantee c ts runs done) :
    (∀ i, i < ts.length → runs i = true → done i ≤ makespan c ts) ∧
      ∀ sel : Timed → Bool, Valid c ready (ts.filter sel) := sorry

end Runtime

end FormalRV.Headline
