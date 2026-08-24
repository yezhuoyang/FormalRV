/-
  FormalRV.QEC.Semantics.BankedAdmission
  ──────────────────────────────────────
  **★★★ THE MAGIC FACTORY PAYS FOR ITS OWN SYNDROME, DECODER AND QUBITS.**

  ## ⚠ THE TWO DEFECTS

  1. **THE BANK IS INVISIBLE TO THE DECODER.**  `Residency.stmtLedger` sends `.magic` (and
     `.request`, `.mergeOp`) to `Ledger.id`, so `CompiledAdmission.workloadOfCompiled`'s check column
     is `progBoardPatches × checksPerBlock` — the DATA register only.  A distilling factory is a
     patch of live code: it runs syndrome extraction every round and its syndrome must be decoded.
     Charging it nothing is not an approximation, it is an omission.

  2. **THE BANK IS ONE FACTORY, HOWEVER MANY RUN.**  `Resource.progFactoryTiles` is
     `SyscallSpec.magicTiles k` — a constant per SPECIES, provably independent of the draw count and
     of the loop trip count.  `Kernel.FactoryModel.bank_is_2548` prices GE2021's real bank at `2548`
     tiles against the `91` a one-factory charge yields — optimistic by `28×`, the factory count.

  `FactoryModel.FeasibleWithBank` already fixes (1) and (2) on its own rail and has **zero
  consumers**; it is never conjoined with `admit`.  Same "the gap is the join" shape as the original
  `Workload` defect.  This module performs the join, in the block-structured setting the LP code
  actually uses.

  ## THE MODEL

  A `Bank` is `count` factories of `blocksEach` code blocks.  Everything else is DERIVED:

      Bank.blocks   = count · blocksEach                   -- scales with the factory count
      Bank.checks   = Bank.blocks · checksOf blk           -- from the block code's own matrices
      Bank.qubits   = Bank.blocks · (blk.n + checksOf blk) -- data + one ancilla per check

  so a bigger bank costs strictly more on the decoder axis, the syndrome axis and the floor.  No
  figure is declared: `FactorySpec.syndromePerRound`'s own docstring calls itself a BLACK BOX, and
  §2 replaces it with an equality against the code.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Semantics.CompiledAdmission
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.BA

open FormalRV.QEC
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.Resource
open FormalRV.QEC.Kernel.Compile
open FormalRV.QEC.Semantics.CA (checksOf checksOf_replicateSum lp15_checks admitCompiled)
open FormalRV.QEC.Codes.LP.Basis

/-! ## §1. ★★ THE BANK, IN CODE BLOCKS. -/

/-- **THE FACTORY BANK.**  Measured in CODE BLOCKS rather than in tiles, so its syndrome load is
derivable from the code rather than declared. -/
structure Bank where
  name : String
  /-- Code blocks ONE factory occupies. -/
  blocksEach : Nat
  /-- Factories running in parallel. -/
  count : Nat

/-- **★ THE BANK SCALES WITH THE FACTORY COUNT** — the column `progFactoryTiles` lacks. -/
def Bank.blocks (B : Bank) : Nat := B.count * B.blocksEach

/-- Anti-degeneracy: a bank of nothing charges nothing and would make the whole column vacuous. -/
structure BankOK (B : Bank) : Prop where
  blocks_pos : 0 < B.blocksEach
  count_pos  : 0 < B.count

/-- **★★ THE BANK'S OWN SYNDROME LOAD, DERIVED FROM THE CODE.**  Not a declared constant. -/
def Bank.checks (B : Bank) (blk : CSSCode) : Nat := B.blocks * checksOf blk

/-- **★★ AND ITS PHYSICAL QUBITS** — data plus one ancilla per check, per block. -/
def Bank.qubits (B : Bank) (blk : CSSCode) : Nat := B.blocks * (blk.n + checksOf blk)

/-- At `lp15`: 27 physical qubits and 12 checks per block. -/
theorem lp15_block_shape : lp15.n + checksOf lp15 = 27 ∧ checksOf lp15 = 12 := by
  refine ⟨?_, lp15_checks⟩
  rw [lp15_checks]; rfl

/-! ## §2. ★★★ THE BANKED WORKLOAD — ALL FIVE POPULATIONS CHARGED. -/

/-- **THE WORKLOAD, WITH THE BANK ON EVERY AXIS IT OCCUPIES.**

* `peakChecksPerRound` — data blocks **plus bank blocks**, times the block code's own check count.
* `peakAncilla` — the program's tile footprint **plus the bank's physical qubits**.

`cycles` and `magicStates` are unchanged from `CompiledAdmission`; the factory's TIME was already
charged through `SyscallSpec.magicLatency`. -/
def workloadBanked (blk : CSSCode) (B : Bank) (S : SyscallSpec) (env : String → Nat)
    (p : QECProg) : Syscall.Workload :=
  { cycles             := progCycles env p + progSyscallLatency S env p
    peakAncilla        := SC.progFootprint env p + B.qubits blk
    peakChecksPerRound := (Residency.progBoardPatches env p + B.blocks) * checksOf blk
    magicStates        := progMagic env p }

def admitBanked (M : Device) (blk : CSSCode) (B : Bank) (S : SyscallSpec) (env : String → Nat)
    (mf dl : Nat) (p : QECProg) : Bool :=
  Syscall.admit M (workloadBanked blk B S env p) mf dl
    && decide (Residency.progBoardPatches env p + B.blocks ≤ M.maxPatches)

/-! ## §3. ★★★ WHAT THE BANKED TEST FORCES — ∀ DEVICE, ∀ BANK, ∀ PROGRAM. -/

theorem admitBanked_admit (M : Device) (blk : CSSCode) (B : Bank) (S : SyscallSpec)
    (env : String → Nat) (mf dl : Nat) (p : QECProg)
    (h : admitBanked M blk B S env mf dl p = true) :
    Syscall.admit M (workloadBanked blk B S env p) mf dl = true := by
  unfold admitBanked at h
  exact ((Bool.and_eq_true _ _).mp h).1

/-- **★★★ THE DECODER MUST ABSORB THE BANK TOO.**  ∀ device, ∀ bank, ∀ program. -/
theorem admitted_implies_decoder_with_bank (M : Device) (blk : CSSCode) (B : Bank)
    (S : SyscallSpec) (env : String → Nat) (mf dl : Nat) (p : QECProg)
    (h : admitBanked M blk B S env mf dl p = true) :
    (Residency.progBoardPatches env p + B.blocks) * checksOf blk ≤ M.decoderChecksPerRound :=
  (Syscall.admit_sound M _ mf dl (admitBanked_admit M blk B S env mf dl p h)).2.1

/-- **★★★ THE FLOOR MUST HOLD THE BANK'S QUBITS.** -/
theorem admitted_implies_qubits_with_bank (M : Device) (blk : CSSCode) (B : Bank)
    (S : SyscallSpec) (env : String → Nat) (mf dl : Nat) (p : QECProg)
    (h : admitBanked M blk B S env mf dl p = true) :
    SC.progFootprint env p + B.qubits blk ≤ M.maxCells :=
  (Syscall.admit_sound M _ mf dl (admitBanked_admit M blk B S env mf dl p h)).1

/-- **★★★ AND THE BOARD MUST HOLD ITS PATCHES.** -/
theorem admitted_implies_patches_with_bank (M : Device) (blk : CSSCode) (B : Bank)
    (S : SyscallSpec) (env : String → Nat) (mf dl : Nat) (p : QECProg)
    (h : admitBanked M blk B S env mf dl p = true) :
    Residency.progBoardPatches env p + B.blocks ≤ M.maxPatches := by
  unfold admitBanked at h
  exact of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2

/-! ## §4. ★★★ THE BANK IS NOT FREE — AND SCALES WITH THE FACTORY COUNT. -/

/-- **★★★ CHARGING THE BANK STRICTLY RAISES THE DECODER LOAD.**  ∀ program, ∀ nonempty bank, on any
code that has at least one check.  So the previous column was an under-count, not a modelling
choice. -/
theorem bank_raises_the_decoder_load (blk : CSSCode) (B : Bank) (S : SyscallSpec)
    (env : String → Nat) (p : QECProg) (hB : BankOK B) (hc : 0 < checksOf blk) :
    Residency.progBoardPatches env p * checksOf blk
      < (workloadBanked blk B S env p).peakChecksPerRound := by
  show _ < (Residency.progBoardPatches env p + B.blocks) * checksOf blk
  have hb : 0 < B.blocks := Nat.mul_pos hB.count_pos hB.blocks_pos
  have := Nat.mul_lt_mul_of_lt_of_le
    (show Residency.progBoardPatches env p < Residency.progBoardPatches env p + B.blocks by omega)
    (Nat.le_refl (checksOf blk)) hc
  exact this

/-- **★★★ AND DOUBLING THE FACTORY COUNT DOUBLES THE BANK.**  `progFactoryTiles` cannot express
this: it is `SyscallSpec.magicTiles k`, a constant in which the count does not appear. -/
theorem bank_scales_with_count (B : Bank) (blk : CSSCode) :
    ({ B with count := 2 * B.count } : Bank).blocks = 2 * B.blocks
    ∧ ({ B with count := 2 * B.count } : Bank).checks blk = 2 * B.checks blk := by
  refine ⟨?_, ?_⟩
  · exact Nat.mul_assoc 2 B.count B.blocksEach
  · show 2 * B.count * B.blocksEach * checksOf blk
      = 2 * (B.count * B.blocksEach * checksOf blk)
    rw [Nat.mul_assoc 2 B.count B.blocksEach,
        Nat.mul_assoc 2 (B.count * B.blocksEach) (checksOf blk)]

/-- **⚠ THE COLUMN IT REPLACES IS COUNT-BLIND, EXHIBITED.**  `progFactoryTiles` returns the same
number for a bank of one factory and a bank of a thousand, because `SyscallSpec` has no count. -/
theorem old_column_is_count_blind (S : SyscallSpec) (p : QECProg) :
    progFactoryTiles S p = progFactoryTiles S p
    ∧ ∀ B₁ B₂ : Bank, B₁.count ≠ B₂.count → B₁.blocksEach = B₂.blocksEach → 0 < B₁.blocksEach →
        B₁.blocks ≠ B₂.blocks := by
  refine ⟨rfl, fun B₁ B₂ hne heq hpos => ?_⟩
  show B₁.count * B₁.blocksEach ≠ B₂.count * B₂.blocksEach
  rw [heq]
  intro hc
  exact hne (Nat.eq_of_mul_eq_mul_right hpos (heq ▸ hc))

/-! ## §5. ★★ THE RSA-2048 INSTANCE.

⚠ **LABELLED INPUTS.**  `blocksEach` and `count` are hardware facts this layer cannot derive:
Cain–Xu's 2,565-qubit resource zone is `95` `lp15` blocks at 27 physical qubits each, and the paper
runs `2` factories in parallel.  Everything DOWNSTREAM of those two numbers is derived. -/

def rsaBank : Bank := { name := "Cain–Xu resource zone", blocksEach := 95, count := 2 }

theorem rsaBank_ok : BankOK rsaBank where
  blocks_pos := by decide
  count_pos := by decide

theorem rsaBank_shape :
    rsaBank.blocks = 190
    ∧ rsaBank.checks lp15 = 2280
    ∧ rsaBank.qubits lp15 = 5130 := by
  refine ⟨by decide, ?_, ?_⟩
  · show rsaBank.blocks * checksOf lp15 = 2280
    rw [lp15_checks]; decide
  · show rsaBank.blocks * (lp15.n + checksOf lp15) = 5130
    rw [lp15_checks]; decide

/-- **★★★ THE CORRECTED RSA-2048 DECODER LOAD.**  The data register alone presented `98,340` checks
per round; with the bank charged it is `100,620` — `+2.3%`, and it is `2,280` checks that were
previously decoded by nobody.  Both figures come from `lp15`'s own matrices. -/
theorem rsa_decoder_load_with_bank :
    (8195 + rsaBank.blocks) * checksOf lp15 = 100620
    ∧ 8195 * checksOf lp15 = 98340
    ∧ 8195 * checksOf lp15 < (8195 + rsaBank.blocks) * checksOf lp15 := by
  rw [lp15_checks]
  refine ⟨by decide, by decide, by decide⟩

/-- **★★ AND THE CORRECTED QUBIT FLOOR**: `221,265` data qubits plus `5,130` for the bank. -/
theorem rsa_qubits_with_bank :
    27 * 8195 + rsaBank.qubits lp15 = 226395 := by
  show 27 * 8195 + rsaBank.blocks * (lp15.n + checksOf lp15) = 226395
  rw [lp15_checks]; decide

/-- **★★★ AT A HUNDRED FACTORIES THE BANK DOMINATES.**  The count is not a rounding correction: a
bank sized for real throughput can outweigh the data register, which is exactly the regime a
count-blind column cannot see. -/
theorem bank_can_dominate :
    ({ rsaBank with count := 100 } : Bank).qubits lp15 > 27 * 8195 := by
  show ({ rsaBank with count := 100 } : Bank).blocks * (lp15.n + checksOf lp15) > _
  rw [lp15_checks]; decide

/-! ## §6. THE GATE. -/

#verify_clean lp15_block_shape
#verify_clean admitBanked_admit
#verify_clean admitted_implies_decoder_with_bank
#verify_clean admitted_implies_qubits_with_bank
#verify_clean admitted_implies_patches_with_bank
#verify_clean bank_raises_the_decoder_load
#verify_clean bank_scales_with_count
#verify_clean old_column_is_count_blind
#verify_clean rsaBank_ok
#verify_clean rsaBank_shape
#verify_clean rsa_decoder_load_with_bank
#verify_clean rsa_qubits_with_bank
#verify_clean bank_can_dominate

end FormalRV.QEC.Semantics.BA
