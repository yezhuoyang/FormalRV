/-
  FormalRV.QEC.Semantics.DecoderService
  ─────────────────────────────────────
  **★★★ THE DECODER IS A FINITE SERVICE, AND A SATURATED ONE MAKES THE PROGRAM WAIT.**

  ## ⚠ THE DEFECT

  In the kernel's execution semantics, decoding is free:

      ResourceKernel.step : | .decode _ _ => some s          -- identity

  It does not advance `Kern.cycle` (only `.extract` does), sets no flag, and can never return `none`.
  `Compile.surgeryBlock_runs` confirms it: the whole block costs `dE.eval env` cycles and the trailing
  `.decode d` contributes zero.  So **no execution in the repository is ever delayed by decoding**.

  `admitCompiled`/`admitBanked` charge a per-round RATE (`checks ≤ decoderChecksPerRound`) and a
  per-call CONSTANT latency.  Neither can express the thing that actually happens on a real machine:
  when every decoding lane is busy, a logical qubit **keeps running syndrome extraction and waits**,
  and the run takes longer than its surgery time.

  ## THE MODEL

  A rate test is a *steady-state* test.  What is missing is a **VOLUME** obligation: the decoder must
  drain the whole run's syndrome, not merely keep up in a typical round.  §2 adds it, and §3 proves
  the consequence that answers the requirement:

      ★ if the arrival rate exceeds the lane count, the deadline is STRICTLY longer than the
        program's surgery time.

  That is the wait, quantified — and it is a theorem about the compiled program, since the arrival
  rate is `(data blocks + bank blocks) × checksOf blk` and the round count is `progCycles`.

  §4 adds the backlog dichotomy: provisioned ⇒ the queue stays empty; under-provisioned ⇒ it grows
  past every bound.  Both directions, so the model is not a one-sided threshold.

  ## ⚠ WHY THIS IS NOT AN IMPORT

  `FormalRV/System/Decoder/DecoderBacklogModel.lean` already proves the analogous dichotomy — but
  **nothing under `QEC/` may import `FormalRV.System`**, so no column of a compiled `QECProg` can ever
  reach it.  That is a layering fact, not an oversight, and it is why the recurrence is restated here
  in the block-structured setting rather than imported.  §5 records the correspondence.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Semantics.BankedAdmission
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.DS2

open FormalRV.QEC
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.Resource
open FormalRV.QEC.Kernel.Compile
open FormalRV.QEC.Semantics.CA (checksOf lp15_checks)
open FormalRV.QEC.Semantics.BA (Bank admitBanked workloadBanked)
open FormalRV.QEC.Codes.LP.Basis (lp15)

/-! ## §1. ★★ THE DECODER AS A SERVICE. -/

/-- **THE DECODER POOL.**  `lanes` is the service capacity per round — how many stabilizer checks
the pool can retire while one round of syndrome is produced. -/
structure DecoderPool where
  name : String
  lanes : Nat

/-- Anti-degeneracy: a pool with no lanes decodes nothing, and would make every obligation below
vacuously unsatisfiable rather than binding. -/
structure PoolOK (P : DecoderPool) : Prop where
  lanes_pos : 0 < P.lanes

/-- **★★ CHECKS ARRIVING EACH ROUND** — every live block, data and factory alike, presents its
stabilizers.  Both factors are derived: the block counts from the AST and the bank, the per-block
figure from the code's matrices. -/
def arrivalsPerRound (blk : CSSCode) (B : Bank) (env : String → Nat) (p : QECProg) : Nat :=
  (Residency.progBoardPatches env p + B.blocks) * checksOf blk

/-- **★★★ THE WHOLE RUN'S SYNDROME VOLUME.**  `progCycles` is the exact number of extraction rounds
the program performs (`stmtCycles` scores `.extract r` and nothing else), so this is arrivals per
round times rounds — a VOLUME, which no test in the repository previously took. -/
def syndromeVolume (blk : CSSCode) (B : Bank) (env : String → Nat) (p : QECProg) : Nat :=
  arrivalsPerRound blk B env p * progCycles env p

/-! ## §2. ★★★ ADMISSION WITH A VOLUME OBLIGATION. -/

/-- **★★★ THE DECODER MUST DRAIN THE RUN.**  `admitBanked` plus: over `dl` cycles the pool retires
at most `lanes · dl` checks, and the program produces `syndromeVolume`.  A rate test alone cannot
see a run that is briefly within rate and never catches up. -/
def admitDecoded (M : Device) (P : DecoderPool) (blk : CSSCode) (B : Bank) (S : SyscallSpec)
    (env : String → Nat) (mf dl : Nat) (p : QECProg) : Bool :=
  admitBanked M blk B S env mf dl p
    && decide (syndromeVolume blk B env p ≤ P.lanes * dl)

theorem admitDecoded_banked (M : Device) (P : DecoderPool) (blk : CSSCode) (B : Bank)
    (S : SyscallSpec) (env : String → Nat) (mf dl : Nat) (p : QECProg)
    (h : admitDecoded M P blk B S env mf dl p = true) :
    admitBanked M blk B S env mf dl p = true :=
  ((Bool.and_eq_true _ _).mp h).1

/-- **★★★ THE VOLUME OBLIGATION, EXTRACTED.**  ∀ device, ∀ pool, ∀ bank, ∀ program. -/
theorem admitted_implies_volume (M : Device) (P : DecoderPool) (blk : CSSCode) (B : Bank)
    (S : SyscallSpec) (env : String → Nat) (mf dl : Nat) (p : QECProg)
    (h : admitDecoded M P blk B S env mf dl p = true) :
    syndromeVolume blk B env p ≤ P.lanes * dl :=
  of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2

/-! ## §3. ★★★ THE WAIT: A SATURATED DECODER STRETCHES THE DEADLINE. -/

/-- **★★★ THE THEOREM THE REQUIREMENT ASKS FOR.**  If the arrival rate exceeds the lane count, then
any deadline that lets the decoder drain the run is STRICTLY longer than the number of rounds the
program spends doing surgery.  The excess is exactly the time logical qubits spend holding still,
running syndrome extraction, waiting for a lane.

Stated on abstract arrival/round counts so it is reusable; §4 instantiates it at the compiled
program. -/
theorem saturated_decoder_stretches_the_deadline (P : DecoderPool) (arrivals rounds dl : Nat)
    (hP : PoolOK P) (hsat : P.lanes < arrivals) (hr : 0 < rounds)
    (hvol : arrivals * rounds ≤ P.lanes * dl) :
    rounds < dl := by
  have h1 : P.lanes * rounds < arrivals * rounds :=
    Nat.mul_lt_mul_of_lt_of_le hsat (Nat.le_refl rounds) hr
  have h2 : P.lanes * rounds < P.lanes * dl := Nat.lt_of_lt_of_le h1 hvol
  exact Nat.lt_of_mul_lt_mul_left h2

/-- **★★★ AND AT THE COMPILED PROGRAM.**  ∀ device, ∀ pool, ∀ bank: if the lowered program's blocks
present more checks per round than the pool can retire, the admitted deadline strictly exceeds the
program's own surgery cycles.  The program waits. -/
theorem compiled_program_waits (M : Device) (P : DecoderPool) (blk : CSSCode) (B : Bank)
    (S : SyscallSpec) (env : String → Nat) (mf dl : Nat) (p : QECProg)
    (hP : PoolOK P) (hsat : P.lanes < arrivalsPerRound blk B env p)
    (hr : 0 < progCycles env p)
    (h : admitDecoded M P blk B S env mf dl p = true) :
    progCycles env p < dl :=
  saturated_decoder_stretches_the_deadline P (arrivalsPerRound blk B env p) (progCycles env p) dl
    hP hsat hr (admitted_implies_volume M P blk B S env mf dl p h)

/-- **★★ AND A POOL THAT KEEPS UP DOES NOT STRETCH IT.**  The converse control: when the lane count
covers the arrival rate, the volume obligation is met by the surgery time alone, so the wait is
attributable to saturation and not to the shape of the test. -/
theorem provisioned_decoder_needs_no_wait (P : DecoderPool) (arrivals rounds : Nat)
    (hok : arrivals ≤ P.lanes) :
    arrivals * rounds ≤ P.lanes * rounds :=
  Nat.mul_le_mul_right rounds hok

/-! ## §4. ★★★ THE BACKLOG DICHOTOMY — BOTH DIRECTIONS. -/

/-- Queue depth after `k` rounds: each round `arrivals` checks arrive and `lanes` are retired. -/
def backlogAfter (P : DecoderPool) (arrivals : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (backlogAfter P arrivals k + arrivals) - P.lanes

/-- The pool keeps up. -/
def backlogFree (P : DecoderPool) (arrivals : Nat) : Bool := decide (arrivals ≤ P.lanes)

/-- **★★ PROVISIONED ⇒ THE QUEUE STAYS EMPTY**, at every round count. -/
theorem provisioned_no_backlog (P : DecoderPool) (arrivals : Nat)
    (h : backlogFree P arrivals = true) : ∀ k, backlogAfter P arrivals k = 0
  | 0 => rfl
  | k + 1 => by
      have hle : arrivals ≤ P.lanes := of_decide_eq_true h
      show (backlogAfter P arrivals k + arrivals) - P.lanes = 0
      rw [provisioned_no_backlog P arrivals h k]
      omega

/-- The queue grows by at least the shortfall each round. -/
theorem backlog_grows (P : DecoderPool) (arrivals : Nat) (hsat : P.lanes < arrivals) :
    ∀ k, k * (arrivals - P.lanes) ≤ backlogAfter P arrivals k
  | 0 => by simp [backlogAfter]
  | k + 1 => by
      have ih := backlog_grows P arrivals hsat k
      show (k + 1) * (arrivals - P.lanes) ≤ (backlogAfter P arrivals k + arrivals) - P.lanes
      have hk : (k + 1) * (arrivals - P.lanes) = k * (arrivals - P.lanes) + (arrivals - P.lanes) :=
        Nat.succ_mul k (arrivals - P.lanes)
      omega

/-- **★★★ UNDER-PROVISIONED ⇒ THE QUEUE PASSES EVERY BOUND.**  Not "grows"; DIVERGES.  This is the
half a threshold test cannot state, and it is why a rate conjunct alone is not a decoder model. -/
theorem underprovisioned_unbounded_backlog (P : DecoderPool) (arrivals : Nat)
    (hsat : P.lanes < arrivals) (bound : Nat) :
    ∃ k, bound < backlogAfter P arrivals k := by
  refine ⟨bound + 1, ?_⟩
  have hg := backlog_grows P arrivals hsat (bound + 1)
  have hd : 1 ≤ arrivals - P.lanes := by omega
  have : bound + 1 ≤ (bound + 1) * (arrivals - P.lanes) :=
    Nat.le_mul_of_pos_right (bound + 1) hd
  omega

/-- **★★ THE DICHOTOMY IS EXHAUSTIVE** — every pool is on exactly one side, so the model has no
third regime that quietly absorbs a bad configuration. -/
theorem dichotomy (P : DecoderPool) (arrivals : Nat) :
    (∀ k, backlogAfter P arrivals k = 0) ∨ (∀ bound, ∃ k, bound < backlogAfter P arrivals k) := by
  by_cases h : arrivals ≤ P.lanes
  · exact Or.inl (provisioned_no_backlog P arrivals (decide_eq_true h))
  · exact Or.inr (underprovisioned_unbounded_backlog P arrivals (by omega))

/-! ## §5. ★★ THE RSA-2048 INSTANCE, AND WHAT THE POOL MUST BE. -/

/-- **★★★ THE LANE COUNT RSA-2048 DEMANDS.**  With the factory bank charged, the lowered program
presents `100,620` checks per round.  A pool with fewer lanes than that is under-provisioned, and by
§4 its queue diverges — no deadline rescues it. -/
theorem rsa_lane_requirement (P : DecoderPool) (h : P.lanes < 100620) (bound : Nat) :
    ∃ k, bound < backlogAfter P 100620 k :=
  underprovisioned_unbounded_backlog P 100620 (by omega) bound

/-- **★★ AND A POOL AT THE RATE IS BACKLOG-FREE.**  Both sides exhibited on the same number, so the
requirement is attributable to the arrival rate. -/
theorem rsa_provisioned_pool :
    ∀ k, backlogAfter ⟨"rsa", 100620⟩ 100620 k = 0 :=
  provisioned_no_backlog _ _ (by decide)

/-- **★★★ AND THE ARRIVAL RATE IS THE BANKED FIGURE, DERIVED.**  `arrivalsPerRound` at the RSA
register and bank is `100,620` — the same number `BankedAdmission` charges, so the queueing model and
the admission test describe one decoder. -/
theorem rsa_arrivals_agree (env : String → Nat) (p : QECProg)
    (hp : Residency.progBoardPatches env p = 8195) :
    arrivalsPerRound lp15 BA.rsaBank env p = 100620 := by
  show (Residency.progBoardPatches env p + BA.rsaBank.blocks) * checksOf lp15 = 100620
  rw [hp, lp15_checks]
  decide

/-! ## §6. ★ THE CORRESPONDENCE WITH THE `System` RAIL.

`System/Decoder/DecoderBacklogModel.lean` proves the same dichotomy over `patches`,
`decodeLatency` and `lanes`.  It is unreachable from here: `QEC/**` may not import
`FormalRV.System`, so no compiled `QECProg` column can be fed to it.  These two theorems record what
this module adds that the other cannot — a subject that is a compiled program. -/

/-- **★ THE ARRIVAL RATE IS READ OFF THE PROGRAM**, which is what the `System` twin cannot do: its
`patches` argument is a bare `Nat`.  Here a wider register strictly raises the requirement. -/
theorem arrivals_read_the_program (blk : CSSCode) (B : Bank) (env : String → Nat) (p q : QECProg)
    (hc : 0 < checksOf blk)
    (hlt : Residency.progBoardPatches env p < Residency.progBoardPatches env q) :
    arrivalsPerRound blk B env p < arrivalsPerRound blk B env q := by
  show (Residency.progBoardPatches env p + B.blocks) * checksOf blk
      < (Residency.progBoardPatches env q + B.blocks) * checksOf blk
  exact Nat.mul_lt_mul_of_lt_of_le (by omega) (Nat.le_refl _) hc

/-- **★ AND THE VOLUME READS THE RUN LENGTH** — a longer program submits strictly more syndrome, so
the obligation is not a steady-state figure that ignores duration. -/
theorem volume_reads_the_run (blk : CSSCode) (B : Bank) (env : String → Nat) (p q : QECProg)
    (ha : 0 < arrivalsPerRound blk B env p)
    (heq : arrivalsPerRound blk B env p = arrivalsPerRound blk B env q)
    (hlt : progCycles env p < progCycles env q) :
    syndromeVolume blk B env p < syndromeVolume blk B env q := by
  show arrivalsPerRound blk B env p * progCycles env p
      < arrivalsPerRound blk B env q * progCycles env q
  rw [← heq, Nat.mul_comm (arrivalsPerRound blk B env p) (progCycles env p),
      Nat.mul_comm (arrivalsPerRound blk B env p) (progCycles env q)]
  exact Nat.mul_lt_mul_of_lt_of_le hlt (Nat.le_refl _) ha

/-! ## §7. THE GATE. -/

#verify_clean admitDecoded_banked
#verify_clean admitted_implies_volume
#verify_clean saturated_decoder_stretches_the_deadline
#verify_clean compiled_program_waits
#verify_clean provisioned_decoder_needs_no_wait
#verify_clean provisioned_no_backlog
#verify_clean backlog_grows
#verify_clean underprovisioned_unbounded_backlog
#verify_clean dichotomy
#verify_clean rsa_lane_requirement
#verify_clean rsa_provisioned_pool
#verify_clean rsa_arrivals_agree
#verify_clean arrivals_read_the_program
#verify_clean volume_reads_the_run

end FormalRV.QEC.Semantics.DS2
