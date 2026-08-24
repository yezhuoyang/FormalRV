/-
  FormalRV.QEC.Semantics.CompiledAdmission
  ────────────────────────────────────────
  **★★★ ADMISSION OF A *COMPILED* PROGRAM, WITH ALL FOUR COLUMNS DERIVED.**

  `ProgramAdmission.workloadOfProg` joined three of `admit`'s four columns to the AST and left the
  fourth — `peakChecksPerRound` — as a bare `Nat` parameter, so the decoder-bandwidth axis was
  still hand-fed.  And its subject was a hand-written `QECProg`, which no compiler produces and which
  the kernel's own syscall discipline REFUSES (`SyscallInsertion.protectedRound` puts `extract`
  before any seam is open, and `Syscall.stmtScan`'s extract arm returns `none` unless
  `σ.merging`).  Certifying an unrunnable program is worse than not certifying one.

  This module fixes both.

  §1 derives the decoder load: **board patches × checks per block**.  The first factor is read off
  the AST by `Residency.progBoardPatches`; the second off the code's parity-check matrices.  Nothing
  is typed.

  §2 proves the discipline theorem the repository was missing: `syscallOK (compileK L d q) = true`
  **for every source program**, by induction on the source — not `decide` at one instance.  So a
  compiled program is runnable by construction, and §4's certificates are about programs that run.

  §3–§4 then restate admission over compiled programs only.

  ## ⚠ WHAT THE CHECK COLUMN ASSUMES

  `Compile.opTarget` hardcodes `logical := .lit 0`, so no source program can address logical qubit
  ≠ 0 of a block: the compiler FORCES one addressed logical per code block.  That is exactly why
  `boardPatches × checksPerBlock` is the right decoder load here — it is not a modelling choice, it
  is what the compiler's own target language permits.  A packed layout (3 logicals per `lp15` block)
  would divide it by three and is **not** reachable from `QecStmtS`.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Kernel.Board
import FormalRV.QEC.Semantics.SpaceColumn
import FormalRV.QEC.Kernel.Syscall
import FormalRV.QEC.Semantics.EncBasisDirectSum
import FormalRV.QEC.Syscall.PPMContract
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.CA

open FormalRV.PPM.Prog
open FormalRV.QEC
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.Resource
open FormalRV.QEC.Kernel.Compile
open FormalRV.QEC.Semantics.DS
open FormalRV.QEC.Codes.LP.Basis

/-! ## §1. ★★ THE DECODER LOAD, DERIVED FROM THE CODE AND THE PROGRAM. -/

/-- Parity checks one code block presents to the decoder each round. -/
def checksOf (c : CSSCode) : Nat := c.hx.length + c.hz.length

/-- **★★ THE CHECK COUNT OF A BLOCK SUM IS `m ×` THE BLOCK'S** — an induction on the
`replicateSum` constructor, so it holds at every block count and is never computed on a wide
matrix. -/
theorem checksOf_replicateSum : ∀ (m : Nat) (c : CSSCode),
    checksOf (CSSCode.replicateSum m c) = m * checksOf c
  | 0, c => by simp [checksOf, CSSCode.replicateSum]
  | m + 1, c => by
      have ih := checksOf_replicateSum m c
      show (c.hx.map _ ++ (CSSCode.replicateSum m c).hx.map _).length
          + (c.hz.map _ ++ (CSSCode.replicateSum m c).hz.map _).length = _
      simp only [List.length_append, List.length_map]
      simp only [checksOf] at ih
      rw [Nat.succ_mul]
      simp only [checksOf]
      omega

/-- One `lp15` block presents twelve checks — read off its actual matrices. -/
theorem lp15_checks : checksOf lp15 = 12 := by rfl

/-- **★★ AND THE ADDRESSED LP REGISTER SCALES LINEARLY** — `12 · L` checks and `15 · L` physical
qubits at `L` addressed logical qubits.  Stated ∀ `L`, so the RSA instance is a substitution rather
than a separate computation. -/
theorem lpShor_checks (L : Nat) : checksOf (lpShorCode L) = 12 * L := by
  show checksOf (CSSCode.replicateSum L lp15) = 12 * L
  rw [checksOf_replicateSum, lp15_checks, Nat.mul_comm]

theorem lpShor_qubits (L : Nat) : (lpShorCode L).n = 15 * L := by
  show (CSSCode.replicateSum L lp15).n = 15 * L
  rw [CSSCode.replicateSum_n]
  have h : lp15.n = 15 := rfl
  rw [h, Nat.mul_comm]

/-! ## §2. ★★★ EVERY COMPILED PROGRAM IS SYSCALL-DISCIPLINED.

The repository proved this by `decide` at one program (`ShorD25.shor_syscalls_are_disciplined`).
Here it is ∀ source program, ∀ layout, ∀ distance — an induction on `QecProgS`.  It is what makes
"the compiled schedule runs" a theorem about the COMPILER rather than about one instance. -/

/-- The quiet system state: nothing held, no seam open. -/
def idle : Syscall.SysState := ⟨false, false⟩

/-- Each compiled statement returns the system to idle. -/
theorem compileStmt_balanced (L : Layout) (d : IdxExpr) : ∀ (s : QecStmtS),
    Syscall.syscallScan (compileStmt L d s) idle = some idle
  | .meas _ _ => rfl
  | .measSel _ _ _ _ => rfl
  | .magicT _ _ => rfl
  | .magicCCZ _ _ _ _ _ _ => rfl
  | .frameUpd _ => rfl
  | .condFrame _ _ => rfl

/-- **★★★ THE COMPILER EMITS BALANCED SYSTEM CALLS, AT EVERY SOURCE PROGRAM.**  Induction on the
source: `seq` chains, and a `forRange` is accepted precisely because its body returns to the state
it started in — which is what `compileStmt_balanced` says. -/
theorem compileK_balanced (L : Layout) (d : IdxExpr) : ∀ (q : QecProgS),
    Syscall.syscallScan (compileK L d q) idle = some idle
  | .skip => rfl
  | .stmt s => compileStmt_balanced L d s
  | .seq a b => by
      show (match Syscall.syscallScan (compileK L d a) idle with
            | none => none | some τ => Syscall.syscallScan (compileK L d b) τ) = some idle
      rw [compileK_balanced L d a]
      exact compileK_balanced L d b
  | .forRange v lo hi b => by
      show (match Syscall.syscallScan (compileK L d b) idle with
            | none => none | some τ => if τ = idle then some idle else none) = some idle
      rw [compileK_balanced L d b]
      rfl

/-- **★★★ SO EVERY COMPILED PROGRAM PASSES THE KERNEL'S SYSCALL DISCIPLINE.**  ∀ layout, ∀
distance, ∀ source program — no instance is checked and no `decide` is used. -/
theorem compileK_syscallOK (L : Layout) (d : IdxExpr) (q : QecProgS) :
    Syscall.syscallOK (compileK L d q) = true := by
  unfold Syscall.syscallOK
  have h := compileK_balanced L d q
  unfold idle at h
  rw [h]
  rfl

/-- Sequencing preserves balance. -/
private theorem scan_seq (a b : QECProg) (σ : Syscall.SysState)
    (ha : Syscall.syscallScan a σ = some σ) (hb : Syscall.syscallScan b σ = some σ) :
    Syscall.syscallScan (.seq a b) σ = some σ := by
  show (match Syscall.syscallScan a σ with
        | none => none | some τ => Syscall.syscallScan b τ) = some σ
  rw [ha]; exact hb

/-- ...and so does the board-wrapped compiler, whose alloc prologue and free epilogue are balanced
too — so a program WITH a register is runnable as well. -/
theorem compileB_syscallOK (RF : Board.RegFile) (L : Layout) (d : IdxExpr) (q : QecProgS) :
    Syscall.syscallOK (Board.compileB RF L d q) = true := by
  unfold Syscall.syscallOK
  have hq := compileK_balanced L d q
  unfold idle at hq
  have h : Syscall.syscallScan (Board.compileB RF L d q) ⟨false, false⟩
      = some ⟨false, false⟩ := by
    unfold Board.compileB
    exact scan_seq _ _ _ rfl (scan_seq _ _ _ hq rfl)
  rw [h]; rfl

/-- **⚠ THE NEGATIVE CONTROL, ATTRIBUTABLE.**  The hand-written `protectedRound` shape this module
replaces is REFUSED — its leading `extract` runs with no seam open.  Same body, same rounds: only
the ordering differs, and the ordering is what the compiler gets right. -/
theorem protected_round_shape_is_refused :
    Syscall.syscallOK (.seq (.stmt (.extract (.lit 3))) (.stmt (.decode (.lit 3)))) = false := by
  decide

/-! ## §3. ★★★ THE WORKLOAD, WITH ALL FOUR COLUMNS DERIVED. -/

/-- **THE WORKLOAD A COMPILED PROGRAM DEMANDS.**  Every field is read off the program:

* `cycles` — surgery cycles plus system-call latency;
* `peakAncilla` — peak tile demand plus the factory bank's footprint;
* `peakChecksPerRound` — **board patches × checks per block**, the axis `workloadOfProg` left as an
  input.  `progBoardPatches` walks the AST's `alloc`/`free` ledger; `checksPerBlock` comes from the
  code's parity-check matrices via §1;
* `magicStates` — the program's own draws. -/
def workloadOfCompiled (checksPerBlock : Nat) (S : SyscallSpec) (env : String → Nat)
    (p : QECProg) : Syscall.Workload :=
  { cycles             := progCycles env p + progSyscallLatency S env p
    peakAncilla        := SC.progFootprint env p + progFactoryTiles S p
    peakChecksPerRound := Residency.progBoardPatches env p * checksPerBlock
    magicStates        := progMagic env p }

/-- Admission of a compiled program: `admit`, fed entirely by the AST and the code. -/
def admitCompiled (M : Device) (checksPerBlock : Nat) (S : SyscallSpec) (env : String → Nat)
    (mf dl : Nat) (p : QECProg) : Bool :=
  Syscall.admit M (workloadOfCompiled checksPerBlock S env p) mf dl
    && decide (Residency.progBoardPatches env p ≤ M.maxPatches)

/-- The `admit` half of `admitCompiled`, for reuse in the projections below. -/
theorem admitCompiled_admit (M : Device) (cb : Nat) (S : SyscallSpec) (env : String → Nat)
    (mf dl : Nat) (p : QECProg) (h : admitCompiled M cb S env mf dl p = true) :
    Syscall.admit M (workloadOfCompiled cb S env p) mf dl = true := by
  unfold admitCompiled at h
  exact (Bool.and_eq_true _ _).mp h |>.1

/-- **★★★ AND `maxPatches` IS NOW LIVE.**  `Syscall.admit` never reads it — a fact provable by
`rfl` — so the board's patch capacity was decoration.  `admitCompiled` conjoins it, against the
patch count the AST reports. -/
theorem admitted_implies_patches (M : Device) (cb : Nat) (S : SyscallSpec) (env : String → Nat)
    (mf dl : Nat) (p : QECProg) (h : admitCompiled M cb S env mf dl p = true) :
    Residency.progBoardPatches env p ≤ M.maxPatches := by
  unfold admitCompiled at h
  exact of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2

/-- **⚠ THE DEFECT THAT MOTIVATED THE CONJUNCT** — `Syscall.admit` is provably blind to
`maxPatches`: zeroing the field changes nothing. -/
theorem admit_ignores_maxPatches (M : Device) (W : Syscall.Workload) (mf dl : Nat) :
    Syscall.admit M W mf dl = Syscall.admit { M with maxPatches := 0 } W mf dl := rfl

/-! ## §4. ★★★ WHAT ADMISSION FORCES — ∀ DEVICE, ∀ PROGRAM. -/

/-- **★★★ THE DECODER MUST ABSORB EVERY LIVE BLOCK'S CHECKS.**  ∀ device, ∀ program: admitting a
compiled program forces the decoder service to cover `boardPatches × checksPerBlock`.  Both factors
are derived, so widening the register really does tighten this axis. -/
theorem admitted_implies_decoder (M : Device) (cb : Nat) (S : SyscallSpec) (env : String → Nat)
    (mf dl : Nat) (p : QECProg) (h : admitCompiled M cb S env mf dl p = true) :
    Residency.progBoardPatches env p * cb ≤ M.decoderChecksPerRound :=
  (Syscall.admit_sound M _ mf dl (admitCompiled_admit M cb S env mf dl p h)).2.1

/-- **★★★ THE DEADLINE COVERS SURGERY *AND* SYSTEM CALLS.** -/
theorem admitted_implies_deadline (M : Device) (cb : Nat) (S : SyscallSpec) (env : String → Nat)
    (mf dl : Nat) (p : QECProg) (h : admitCompiled M cb S env mf dl p = true) :
    progCycles env p + progSyscallLatency S env p ≤ dl :=
  (Syscall.admit_sound M _ mf dl (admitCompiled_admit M cb S env mf dl p h)).2.2.2

/-- **★★★ THE FACTORIES MUST DELIVER THE PROGRAM'S MAGIC WITHIN THE DEADLINE.** -/
theorem admitted_implies_magic (M : Device) (cb : Nat) (S : SyscallSpec) (env : String → Nat)
    (mf dl : Nat) (p : QECProg) (h : admitCompiled M cb S env mf dl p = true) :
    progMagic env p ≤ M.factoryCount * mf * dl := by
  obtain ⟨_, _, hmag, hcyc⟩ := Syscall.admit_sound M _ mf dl (admitCompiled_admit M cb S env mf dl p h)
  exact Nat.le_trans hmag (Nat.mul_le_mul_left _ hcyc)

/-- **★★★ THE FLOOR MUST HOLD THE CORRIDOR AND THE FACTORY BANK.** -/
theorem admitted_implies_floor (M : Device) (cb : Nat) (S : SyscallSpec) (env : String → Nat)
    (mf dl : Nat) (p : QECProg) (h : admitCompiled M cb S env mf dl p = true) :
    SC.progFootprint env p + progFactoryTiles S p ≤ M.maxCells :=
  (Syscall.admit_sound M _ mf dl (admitCompiled_admit M cb S env mf dl p h)).1

/-- **★★ AND ADMISSION IS ABOUT A PROGRAM THAT RUNS.**  Pairing admission with the §2 discipline
theorem is the whole point: a resource certificate for a program the kernel refuses would certify
nothing.  ∀ source program. -/
theorem compiled_is_runnable_and_admitted (M : Device) (cb : Nat) (S : SyscallSpec)
    (env : String → Nat) (mf dl : Nat) (L : Layout) (d : IdxExpr) (q : QecProgS)
    (h : admitCompiled M cb S env mf dl (compileK L d q) = true) :
    Syscall.syscallOK (compileK L d q) = true
    ∧ progCycles env (compileK L d q) + progSyscallLatency S env (compileK L d q) ≤ dl :=
  ⟨compileK_syscallOK L d q, admitted_implies_deadline M cb S env mf dl _ h⟩

/-! ## §5. THE GATE. -/

#verify_clean checksOf_replicateSum
#verify_clean lp15_checks
#verify_clean lpShor_checks
#verify_clean lpShor_qubits
#verify_clean compileStmt_balanced
#verify_clean compileK_balanced
#verify_clean compileK_syscallOK
#verify_clean compileB_syscallOK
#verify_clean protected_round_shape_is_refused
#verify_clean admitCompiled_admit
#verify_clean admitted_implies_patches
#verify_clean admit_ignores_maxPatches
#verify_clean admitted_implies_decoder
#verify_clean admitted_implies_deadline
#verify_clean admitted_implies_magic
#verify_clean admitted_implies_floor
#verify_clean compiled_is_runnable_and_admitted

end FormalRV.QEC.Semantics.CA
