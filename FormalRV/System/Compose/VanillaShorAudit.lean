/-
  FormalRV.System.Compose.VanillaShorAudit
  ────────────────────────────────────────
  **THE AUDIT: RUNNING TIME AND QUBIT COUNT OF VANILLA SHOR, COMPILED.**

  The subject is `exactShorPPMFrame` — the vanilla Shor PPM program this repo proves correct — put
  through the compiler in `QEC/Parametric/` and priced with GE2021's machine parameters under the
  corrected cycle model.

  ## The chain, and what carries it

      exactShorPPMFrame                                    the proven vanilla Shor PPM program
        ─compileFlat→  List LSPhase                        explicit lattice surgery
             ↑ shor_compiled_attribution : the surgery opens EXACTLY the seams Shor names
             ↑ shor_compiled_balanced    : every seam opened is closed
        ─extract d→    physical prep/cx/meas               PhysProg, loops preserved
             ↑ cost_model_matches_emitted_preps : the cost model = what the program emits
        ─cycle model→  time, gates, qubits                 CycleModel, board-wide extraction

  ## ⚠ TIME vs GATES — the distinction that matters

  Idle patches extract IN PARALLEL with the surgery.  So board-wide extraction changes the GATE
  count and the QUBIT count, and does **not** change the RUNTIME: runtime is
  `cycles × d × cycleUs`, set by the number of logical cycles, not by how many patches are being
  corrected during each one.  (An earlier note of mine claimed the runtime figure had to be
  discarded; that was wrong, and this file is the corrected account.)
-/
import FormalRV.System.Compose.VanillaShorD25
import FormalRV.QEC.Parametric.CycleModel
import FormalRV.Verifier.ProofGate

namespace FormalRV.System.VanillaShorAudit

open FormalRV.QEC.Parametric
open FormalRV.QEC.Parametric.ShorSeams
open FormalRV.QEC.Parametric.CycleModel
open FormalRV.QEC.Parametric.ResourceLayers
open FormalRV.System.GE2021Timing
open FormalRV.System.VanillaShorD25

/-! ## §1. The audit vector. -/

/-- Everything the audit reports. -/
structure Audit where
  /-- Logical patches on the board (one per logical qubit, plus magic patches). -/
  patches : Nat
  /-- Lattice-surgery seams = logical cycles. -/
  cycles : Nat
  /-- Syndrome-extraction rounds. -/
  rounds : Nat
  /-- Runtime, µs. -/
  wallclockUs : Nat
  /-- Physical qubits on the board (data + syndrome ancillas + boundary). -/
  qubits : Nat
  /-- Stabilizer checks measured over the whole run, board-wide. -/
  checks : Nat
  /-- Physical operations: preps, CNOTs, measurements. -/
  preps : Nat
  cxs : Nat
  measGates : Nat
  /-- Magic states the program consumes. -/
  tStates : Nat
  deriving Repr

/-- **THE AUDIT FUNCTION.**  Every field is computed from the program's seam count `M`, its magic
demand, the board width, and the machine's `d` and check weight `w`.  Nothing is quoted. -/
def audit (M patches tStates d w : Nat) : Audit :=
  let rounds := M * roundsPerCycle d
  let checks := totalBoardChecks patches d M
  { patches := patches
    cycles := M
    rounds := rounds
    wallclockUs := rounds * RSA2048.cycleUs
    qubits := boardQubits patches d
    checks := checks
    preps := checks
    cxs := checks * w
    measGates := checks
    tStates := tStates }

/-! ## §2. ★ THE AUDIT IS DERIVED, NOT QUOTED. -/

/-- Runtime is rounds × cycle time. -/
theorem audit_wallclock (M patches t d w : Nat) :
    (audit M patches t d w).wallclockUs = M * d * RSA2048.cycleUs := rfl

/-- **RUNTIME IS SET BY CYCLES, NOT BY BOARD SIZE.**  Two boards of different widths running the
same program take the same time — idle extraction is parallel.  This is the theorem that corrects
my earlier claim that board-wide extraction inflates the runtime. -/
theorem runtime_independent_of_patches (M p q d w : Nat) :
    (audit M p 0 d w).wallclockUs = (audit M q 0 d w).wallclockUs := rfl

/-- **BUT THE GATE COUNT IS NOT.**  A wider board costs strictly more physical operations for the
same program — which is exactly what the idle-extraction correction added. -/
theorem gates_grow_with_patches (M p q d w : Nat)
    (hpq : p < q) (hd : 2 ≤ d) (hM : 0 < M) :
    (audit M p 0 d w).preps < (audit M q 0 d w).preps := by
  show totalBoardChecks p d M < totalBoardChecks q d M
  unfold totalBoardChecks boardChecksPerRound roundsPerCycle ancillaQubits
  have h4 : 4 ≤ d * d := Nat.mul_le_mul hd hd
  have hanc : 0 < d * d - 1 := by omega
  have hMd : 0 < M * d := Nat.mul_pos hM (by omega)
  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hpq hanc) hMd

/-- Preps and measurements balance — one ancilla reset and one readout per check per round. -/
theorem audit_prep_eq_meas (M p t d w : Nat) :
    (audit M p t d w).preps = (audit M p t d w).measGates := rfl

/-- The CNOT count is derived from the check count and the fan. -/
theorem audit_cx_derived (M p t d w : Nat) :
    (audit M p t d w).cxs = (audit M p t d w).preps * w := rfl

/-- Board qubits include syndrome ancillas — `2(d+1)²` per patch, proved in `CycleModel` to cover
data plus ancillas. -/
theorem audit_qubits (M p t d w : Nat) :
    (audit M p t d w).qubits = p * (2 * (d + 1) * (d + 1)) := rfl

/-! ## §3. ★ THE AUDIT IS ABOUT VANILLA SHOR.

`M` above is not a free parameter of the report: it is the compiled program's own seam count, and
the compiler is proved to open exactly the seams Shor names. -/

/-- **THE SEAM COUNT IS SHOR'S.**  Instantiating the audit at the compiled program's seam count is
instantiating it at `progMergesP (exactShorPPMFrame …)`. -/
theorem audit_at_shor_rounds (S : RoutingSpec) (mb k bits N a ainv anc patches t w : Nat) :
    (audit (progMergesP
        (FormalRV.Descent.FixedBridgeProof.exactShorPPMFrame k bits N a ainv anc))
        patches t 25 w).rounds
      = emittedRounds (shorD25 S mb k bits N a ainv anc) := by
  show progMergesP _ * 25 = _
  rw [shorD25_rounds]
  omega

/-- **AND THE COMPILED SURGERY IS SHOR'S** — attribution, carried into the audit.  Without this the
numbers would be a count of something that merely resembles Shor. -/
theorem audit_subject_is_shor (S : RoutingSpec) (mb k bits N a ainv anc : Nat) :
    emittedMerges (shorD25 S mb k bits N a ainv anc)
      = intendedMergesProg mb
          (FormalRV.Descent.FixedBridgeProof.exactShorPPMFrame k bits N a ainv anc) :=
  shorD25_attribution S mb k bits N a ainv anc

/-! ## §4. ★ FEASIBILITY. -/

/-- The audit fits the machine: runtime inside the wallclock budget, qubits inside the device. -/
def AuditFits (A : Audit) (F : TFactorySpec) (budgetUs qubitBudget : Nat) : Prop :=
  A.wallclockUs ≤ budgetUs
    ∧ A.qubits + factoryQubits F ≤ qubitBudget
    ∧ MagicFits F A.tStates budgetUs

/-- **ALL THREE CONSTRAINTS BIND.**  Time, space, and magic bandwidth are separate conjuncts — a
program can fail any one of them.  The third is the one that was inert before `CycleModel`. -/
theorem auditFits_unfold (A : Audit) (F : TFactorySpec) (b q : Nat) :
    AuditFits A F b q
      ↔ (A.wallclockUs ≤ b ∧ A.qubits + factoryQubits F ≤ q ∧ magicSupplyUs F A.tStates ≤ b) :=
  Iff.rfl

/-! ## §5. THE GATE. -/

#verify_clean audit_wallclock
#verify_clean runtime_independent_of_patches
#verify_clean gates_grow_with_patches
#verify_clean audit_prep_eq_meas
#verify_clean audit_cx_derived
#verify_clean audit_qubits
#verify_clean audit_at_shor_rounds
#verify_clean audit_subject_is_shor
#verify_clean auditFits_unfold

end FormalRV.System.VanillaShorAudit
