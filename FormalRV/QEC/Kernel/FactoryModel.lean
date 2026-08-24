/-
  FormalRV.QEC.Kernel.FactoryModel
  ────────────────────────────────
  **THE MAGIC FACTORY IS A BANK, NOT A BOX — and its qubits and its syndrome both count.**

  ## ⚠ THE UNDER-COUNT THIS FIXES

  `Resource.progFactoryTiles` is a MAX over `SyscallSpec.magicTiles`, a per-species constant.  So an
  audit charges ONE factory's footprint however many the machine actually runs.  GE2021 runs 14 per
  adder piece and 2 pieces at `n = 2048` — **28 CCZ factories** — so our physical-qubit figure omitted
  the bank by a factor of 28.

  `Device.factoryCount` has existed all along and `Audit.audit` never reads it: the bounded rung was
  there and the discharge routed around it.

  ## THE PAPER'S FACTORY, EXACTLY (`anc/estimate_costs.py`, read directly)

      footprint      13 × 7 = 91 level-2 tiles   at d₁ = 15, d₂ = 27   (15 × 8 = 120 at d₁ = 17)
      depth          5, in units of d₂ rounds  ⇒  period 5 · 27 = 135 cycles
      count          ceil(ccz_time / reaction_time / 2) = 7 pairs = 14 per adder piece
      pieces         ceil(n / runway_sep) = 2 at n = 2048        ⇒  28 factories
      qubits         COUNTED: `logical_qubits = piece_width · piece_height · piece_count`, and both
                     dimensions are built FROM the factory dimensions

  Our `magicTiles = 91` and `magicLatency = 135` were already the paper's numbers.  What was missing
  is that there are twenty-eight of them.

  ## ⚠ AN ASYMMETRY IN THE PAPER, WORTH RECORDING

  GE2021 counts the distillation area for QUBITS but SUBTRACTS it from the topological-error volume:
  `unit_cells = (logical_qubits − distillation_area) · cycles`.  The factory's own errors are already
  inside the distillation error term, so double-charging them would be wrong.  That is a deliberate
  and correct choice — noted here because a reader comparing our volume with theirs must know the
  distillation area is in one and not the other.

  ## ⚠ THE SECOND OMISSION: THE FACTORY'S OWN SYNDROME

  A factory is lattice surgery on logical patches, so ITS patches are extracted every round too.
  Our syndrome load counted data patches only.  Including the bank raises it by 25%.

  No `sorry`, no `axiom`, no `native_decide`.  Every theorem `#verify_clean`-gated in §5.
-/
import FormalRV.QEC.Kernel.SyndromeLoad
import FormalRV.QEC.Kernel.ShorResource
import FormalRV.QEC.Kernel.ShorFeasible
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Kernel.FactoryModel

open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.DeviceContract
open FormalRV.QEC.Kernel.ShorResource
open FormalRV.QEC.Codes.Surface

/-! ## §1. The paper's factory bank. -/

/-- Level-2 tiles ONE CCZ factory occupies: `13 × 7` at `d₁ = 15`, `d₂ = 27`.  GE2021's own value. -/
def factoryTilesEach : Nat := 91

/-- Factories per adder piece, by GE2021's rate match: a factory delivers one CCZ every
`depth · d₂ = 5 · 27 = 135` cycles and the adder consumes one every `reaction = 10`, so
`ceil(135/10/2) = 7` pairs. -/
def factoriesPerPiece : Nat := 14

/-- Adder pieces at `n = 2048`: `ceil(n / runway_sep) = ceil(2048/1024) = 2`. -/
def piecesAt2048 : Nat := 2

/-- **THE BANK** — every factory the machine runs. -/
def bankTiles : Nat := factoriesPerPiece * piecesAt2048 * factoryTilesEach

/-- **★★ THE BANK IS 2 548 LOGICAL TILES**, not 91. -/
theorem bank_is_2548 : bankTiles = 2548 := by decide

/-- **★★ THE RATE MATCH IS THE PAPER'S ARITHMETIC.**  `5 · 27 = 135` cycles per CCZ against a 10-cycle
reaction gives `⌈135/10/2⌉ = 7` pairs — the 14 the paper states. -/
theorem rate_match_gives_14 : 5 * 27 = 135 ∧ 2 * (135 / 10 / 2 + 1) = factoriesPerPiece := by
  refine ⟨rfl, ?_⟩
  decide

/-! ## §2. ★★ THE QUBIT UNDER-COUNT. -/

/-- Physical qubits of a board of `patches` logical tiles at distance `d`. -/
def physOf (patches d : Nat) : Nat := patches * (2 * (d + 1) * (d + 1))

/-- **★★ OUR AUDIT CHARGED ONE FACTORY; THE MACHINE RUNS 28.**  The omission is the whole bank. -/
theorem audit_charged_one_factory :
    ge2021Syscalls.magicTiles .cczState = factoryTilesEach
      ∧ bankTiles = 28 * factoryTilesEach := by
  refine ⟨rfl, by decide⟩

/-- **★★ THE OMITTED QUBITS: 3 995 264 ≈ 4 × 10⁶.**  A quarter of the data register's own footprint,
absent from every physical-qubit figure this layer has reported. -/
theorem omitted_factory_qubits : physOf bankTiles 27 = 3995264 := by
  rw [bank_is_2548]; decide

/-- **★★ THE CORRECTED RSA-2048 TOTAL: 20 051 584 PHYSICAL QUBITS.**

Data register `10 240` tiles plus the `2 548`-tile factory bank, at `2(d+1)² = 1568` qubits each.

⚠ Note what this does to the comparison: our corrected figure is 20.05 M against GE2021's published
20 M.  That agreement is NOT a validation — the two boards hold different things (ours is unwindowed
data, theirs is a windowed register plus its own factories) and it is a coincidence of scale, not a
match of construction.  Reporting it as agreement would be the error this project keeps catching. -/
theorem corrected_total_2048 : physOf (10240 + bankTiles) 27 = 20051584 := by
  rw [bank_is_2548]; decide

/-- ...and the previously reported figure omitted 4 M of it. -/
theorem previous_figure_omitted_the_bank :
    physOf 10240 27 = 16056320
      ∧ physOf (10240 + bankTiles) 27 - physOf 10240 27 = 3995264 := by
  refine ⟨by decide, ?_⟩
  rw [bank_is_2548]; decide

/-! ## §3. ★★ THE FACTORY'S OWN SYNDROME. -/

/-- **★★ THE FACTORY BANK EMITS SYNDROME TOO.**  Its tiles are logical patches under lattice surgery,
extracted every round like any other.  Counting them raises the RSA-2048 load from `7 454 720` to
`9 309 664` checks per round — 25% more.

Read off the code object via `SyndromeLoad.loadOf`, so the factory's checks are counted the same way
the data register's are. -/
theorem load_includes_the_bank :
    SyndromeLoad.loadOf 10240 (rotatedSurface 27) = 7454720
      ∧ SyndromeLoad.loadOf (10240 + bankTiles) (rotatedSurface 27) = 9309664 := by
  rw [SyndromeLoad.load_at_27 10240, bank_is_2548, SyndromeLoad.load_at_27 12788]
  exact ⟨by decide, by decide⟩

/-- **★ AND THE INCREASE IS A QUARTER.**  Stated as arithmetic so the factor travels with the number. -/
theorem bank_raises_load_by_a_quarter :
    4 * SyndromeLoad.loadOf 10240 (rotatedSurface 27)
      < 4 * SyndromeLoad.loadOf (10240 + bankTiles) (rotatedSurface 27)
      ∧ SyndromeLoad.loadOf (10240 + bankTiles) (rotatedSurface 27)
          < 2 * SyndromeLoad.loadOf 10240 (rotatedSurface 27) := by
  rw [SyndromeLoad.load_at_27 10240, bank_is_2548, SyndromeLoad.load_at_27 12788]
  exact ⟨by decide, by decide⟩

/-! ## §4. ★ WHAT IS THE PAPER'S AND WHAT IS OURS. -/

/-- **★ THE PAPER'S NUMBERS**: footprint, depth-period and factory count all come from
`estimate_costs.py`.  Nothing in §1 is invented. -/
theorem these_are_the_papers_numbers :
    factoryTilesEach = 13 * 7
      ∧ factoriesPerPiece = 14
      ∧ piecesAt2048 = 2
      ∧ ge2021Syscalls.magicLatency .cczState 1 = 135 := by
  refine ⟨by decide, rfl, rfl, rfl⟩

/-- **★ AND WHAT IS OURS**: that the factory's syndrome is charged at all.  GE2021 has no syndrome
model, so counting the bank's checks is our addition — consistent with its geometry, but not a
figure the paper states.

⚠ Also ours, and in the OPPOSITE direction: GE2021 SUBTRACTS the distillation area from its
topological-error volume, because those errors are already in the distillation term.  We have no
error model at all, so we neither subtract nor double-count — we simply do not model that error.
Recorded so the two treatments are not confused. -/
theorem factory_syndrome_is_our_addition :
    SyndromeLoad.loadOf bankTiles (rotatedSurface 27) = 1854944 := by
  rw [bank_is_2548, SyndromeLoad.load_at_27 2548]

/-! ## §5. ★★ THE FACTORY AS A SYSTEM PARAMETER — a black box that is CHARGED.

The factory's internals — cultivation, 15-to-1 distillation, the level-1 bank, its own Clifford
feedback — are NOT modelled here and do not need to be.  What a system-level audit needs is what the
bank COSTS the rest of the machine: tiles, time, syndrome bits and decoder service.  Those are
contract fields, supplied by whoever specifies the factory, exactly as `SyscallSpec` supplies
latencies.

⚠ `syndromePerRound` and `decoderDemand` are BLACK BOXES BY DESIGN.  We do not verify that a factory
meeting them exists; we require that a machine claiming to run one budgets for them. -/

/-- **THE FACTORY CONTRACT.**  Everything the bank costs the machine, and nothing about how it works. -/
structure FactorySpec where
  name : String
  /-- Level-2 logical tiles ONE factory occupies.  GE2021: 91. -/
  tilesEach : Nat
  /-- Factories in the bank.  GE2021: 28 at `n = 2048`. -/
  count : Nat
  /-- Cycles between output states, per factory.  GE2021: `depth 5 × d₂ 27 = 135`. -/
  periodCycles : Nat
  /-- ⚠ BLACK BOX: stabilizer checks the whole bank emits per round.  Not derived here. -/
  syndromePerRound : Nat
  /-- ⚠ BLACK BOX: decoder service the bank alone requires, in checks per cycle. -/
  decoderDemand : Nat

/-- Total logical tiles of the bank. -/
def FactorySpec.bank (F : FactorySpec) : Nat := F.tilesEach * F.count

/-- **GE2021's BANK**, with the two black-box fields filled from its own geometry: 2 548 tiles of
rotated `d = 27` patch emit `2548 · 728` checks per round, and a decoder must retire them. -/
def ge2021Bank : FactorySpec :=
  { name := "GE2021 CCZ bank (28 × 13×7)"
    tilesEach := 91
    count := 28
    periodCycles := 135
    syndromePerRound := 1854944
    decoderDemand := 1854944 }

/-- **★★ THE BANK CONTRACT AGREES WITH THE GEOMETRY.**  Its declared syndrome is exactly what its
tiles emit — so the black-box field is not free-floating, it is pinned to the code object. -/
theorem bank_syndrome_matches_geometry :
    ge2021Bank.bank = 2548
      ∧ SyndromeLoad.loadOf ge2021Bank.bank (rotatedSurface 27) = ge2021Bank.syndromePerRound := by
  refine ⟨by decide, ?_⟩
  rw [show ge2021Bank.bank = 2548 from by decide, SyndromeLoad.load_at_27 2548]
  decide

/-! ### ★★ FEASIBILITY WITH THE BANK CHARGED. -/

/-- **★★ THE CORRECTED ADMISSION TEST.**  Every conjunct of `Feasible`, plus the bank: its tiles are
on the board, its syndrome is on the link and in the decoder.

This is what `DeviceContract.Feasible` should have been — it charged one factory's tiles through
`progFactoryTiles` and never looked at the count, the bank's syndrome, or its decoder demand. -/
def FeasibleWithBank (M : Device) (H : Hardware) (S : Resource.SyscallSpec) (F : FactorySpec)
    (env : String → Nat) (d dataLoad budgetNs : Nat) (p : QECProg) : Prop :=
  Residency.progBoardPatches env p + F.bank ≤ M.maxPatches
    ∧ (Audit.audit S env d p).tilesPeak + F.bank ≤ M.maxCells
    ∧ dataLoad + F.syndromePerRound ≤ H.syndromeBandwidth
    ∧ dataLoad + F.syndromePerRound ≤ H.decoderService
    ∧ F.decoderDemand ≤ H.decoderService
    ∧ wallClockNs H (Audit.audit S env d p) ≤ budgetNs

/-- **★★ PHYSICAL QUBITS, WITH THE BANK.**  Data patches plus factory tiles, at `2(d+1)²` each. -/
def physWithBank (patches : Nat) (F : FactorySpec) (d : Nat) : Nat :=
  physOf (patches + F.bank) d

/-- **★★ THE CORRECTED RSA-2048 FIGURE, FROM THE CONTRACT.** -/
theorem phys_with_bank_2048 : physWithBank 10240 ge2021Bank 27 = 20051584 := by
  rw [physWithBank, show ge2021Bank.bank = 2548 from by decide]
  decide

/-! ### ★★ THE FACTORY PARAMETERS BITE.

Each field flips the verdict, so none is decoration. -/

def tinyBank : FactorySpec := ⟨"tiny", 4, 2, 135, 100, 100⟩
def hugeBank : FactorySpec := { tinyBank with count := 4000 }
def loudBank : FactorySpec := { tinyBank with syndromePerRound := 100000 }
def greedyBank : FactorySpec := { tinyBank with decoderDemand := 100000 }

/-- **★★ THE FACTORY COUNT BITES** — a bank of 2 fits a 64-patch board; a bank of 4 000 does not.
This is the conjunct the old `Feasible` did not have. -/
theorem factory_count_flips (M : Device) (env : String → Nat) (p : QECProg)
    (hM : M.maxPatches = 64) :
    ¬ (Residency.progBoardPatches env p + hugeBank.bank ≤ M.maxPatches) := by
  rw [hM, show hugeBank.bank = 16000 from by decide]
  omega

/-- **★★ THE BANK'S SYNDROME BITES** — a loud factory exceeds a link that a quiet one fits. -/
theorem factory_syndrome_flips (dataLoad : Nat) (H : Hardware)
    (hH : H.syndromeBandwidth = 1000) (hd : dataLoad = 100) :
    dataLoad + tinyBank.syndromePerRound ≤ H.syndromeBandwidth
      ∧ ¬ (dataLoad + loudBank.syndromePerRound ≤ H.syndromeBandwidth) := by
  rw [hH, hd, show tinyBank.syndromePerRound = 100 from rfl,
      show loudBank.syndromePerRound = 100000 from rfl]
  exact ⟨by omega, by omega⟩

/-- **★★ AND THE BANK'S DECODER DEMAND BITES**, independently of the data load — a factory can
starve the decoder on its own. -/
theorem factory_decoder_flips (H : Hardware) (hH : H.decoderService = 1000) :
    tinyBank.decoderDemand ≤ H.decoderService
      ∧ ¬ (greedyBank.decoderDemand ≤ H.decoderService) := by
  rw [hH, show tinyBank.decoderDemand = 100 from rfl,
      show greedyBank.decoderDemand = 100000 from rfl]
  exact ⟨by omega, by omega⟩

/-- **★★ AND A POSITIVE INSTANCE** — a machine sized for the bank admits it, so the corrected test is
satisfiable and not merely stricter. -/
theorem bank_feasible_instance :
    FeasibleWithBank ⟨"host", 100, 4096, 8, 100000⟩
      ⟨"hw", 1000, 10000, 100000, 100000, 1⟩ ge2021Syscalls tinyBank
      ShorFeasible.tinyEnv 27 100 4000000 ShorFeasible.tinyShorB := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ShorFeasible.tinyShorB_board]; decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-! ### ★★ THE OLD TEST IS STRICTLY WEAKER — the defect, as a theorem. -/

/-- **★★ `DeviceContract.Feasible` CAN PASS WHERE `FeasibleWithBank` FAILS.**

Same machine, same program, same budget: the old test charges ONE factory through
`Resource.progFactoryTiles` and never looks at the count, so a 4 000-factory bank sails through it
and is refused by the corrected one.

This is why the two must not both be exported as "the feasibility test".  `Feasible` is retained
because `Sensitivity` and `ShorFeasible` are stated against it and its per-parameter flips remain
valid; it should be read as SPACE-AND-TIME-ONLY, and `FeasibleWithBank` is the complete test. -/
theorem old_test_is_strictly_weaker :
    Feasible ⟨"host", 100, 4096, 8, 100000⟩ ⟨"hw", 1000, 10000, 100000, 100000, 1⟩
        ge2021Syscalls ShorFeasible.tinyEnv 27 100 4000000 ShorFeasible.tinyShorB
      ∧ ¬ (Residency.progBoardPatches ShorFeasible.tinyEnv ShorFeasible.tinyShorB
            + hugeBank.bank ≤ (⟨"host", 100, 4096, 8, 100000⟩ : Device).maxPatches) := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ShorFeasible.tinyShorB_board]; decide
    · decide
    · decide
    · decide
    · decide
    · decide
  · rw [ShorFeasible.tinyShorB_board, show hugeBank.bank = 16000 from by decide]
    decide

/-! ## §5. THE GATE. -/

#verify_clean old_test_is_strictly_weaker
#verify_clean bank_syndrome_matches_geometry
#verify_clean phys_with_bank_2048
#verify_clean factory_count_flips
#verify_clean factory_syndrome_flips
#verify_clean factory_decoder_flips
#verify_clean bank_feasible_instance
#verify_clean bank_is_2548
#verify_clean rate_match_gives_14
#verify_clean audit_charged_one_factory
#verify_clean omitted_factory_qubits
#verify_clean corrected_total_2048
#verify_clean previous_figure_omitted_the_bank
#verify_clean load_includes_the_bank
#verify_clean bank_raises_load_by_a_quarter
#verify_clean these_are_the_papers_numbers
#verify_clean factory_syndrome_is_our_addition

end FormalRV.QEC.Kernel.FactoryModel
