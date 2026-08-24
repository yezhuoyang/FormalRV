/-
  FormalRV.QEC.Kernel.Sensitivity
  ───────────────────────────────
  **THE SYSTEM PARAMETERS ACTUALLY BITE — each one flips the verdict on a REAL COMPILED CIRCUIT.**

  A device contract whose fields are computed and never consulted is decoration.  This module proves
  the opposite for every system parameter: for each one, the SAME compiled program is admitted at one
  value and refused at another, with everything else held fixed.

  ## ⚠ WHY THE SUBJECT IS A COMPILED PROGRAM AND NOT A NUMBER

  Every theorem below is about

      compileK flatLayout (.lit 27) (ShorIndexed.toffoliAt …)

  — one Toffoli of the indexed parametric Vanilla Shor program, pushed through the real compiler into
  real `QECProg` text: eight `|T⟩` draws, eight corridor requests, eight seams, eight `27`-round
  extractions, eight releases, eight decodes.  The costs are read by the ordinary resource walks, not
  by a hand-written formula.  So a sensitivity result here is a statement about the circuit the
  compiler emits, not about arithmetic we chose.

  ## WHAT IS PROVED — one flip per parameter

      magic latency        (T-factory service time)   → runtime, hence the time budget
      decode latency       (decoder reaction)         → runtime
      request latency      (qubit routing setup)      → runtime
      factory tiles        (T-factory footprint)      → board area
      decoder service      (checks retired per cycle) → admission, directly
      syndrome bandwidth   (checks carried per cycle) → admission, directly
      cycle time           (hardware clock)           → wall clock, hence the budget
      board capacity       (maxCells / maxPatches)    → admission

  Each is a pair: `Feasible … = True` at one value, `¬ Feasible …` at the other.  If any parameter
  were vacuous, its pair would be unprovable.

  No `sorry`, no `axiom`, no `native_decide`.  Every theorem `#verify_clean`-gated in §5.
-/
import FormalRV.QEC.Kernel.DeviceContract
import FormalRV.QEC.Kernel.ShorIndexed
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Kernel.Sensitivity

open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.Audit
open FormalRV.QEC.Kernel.Resource
open FormalRV.QEC.Kernel.DeviceContract

/-! ## §1. The subject: one compiled Toffoli of the indexed Shor program. -/

/-- One Toffoli of `ShorIndexed`, compiled at `d = 27` through the real compiler. -/
def tof : QECProg :=
  Compile.compileK ShorD25.flatLayout (.lit 27)
    (ShorIndexed.toffoliAt (.lit 0) (.lit 1) (.lit 2))

/-- The environment.  Wire values are irrelevant to every cost column; bound anyway so nothing is
read through an unbound name. -/
def e : String → Nat := fun s => if s = "R" then 8 else if s = "N" then 4 else 0

/-! ### ★ WHAT THE COMPILER ACTUALLY EMITTED — read by the ordinary walks. -/

/-- **★★ EIGHT SEAMS, EIGHT MAGIC STATES, THIRTY-TWO SYSCALLS, 216 EXTRACTION CYCLES.**  Not
asserted — computed by `Resource`'s walks from the emitted `QECProg`. -/
theorem tof_columns :
    progMerges e tof = 8
      ∧ progMagic e tof = 8
      ∧ progSyscalls e tof = 32
      ∧ progCycles e tof = 216 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-! ## §2. The parameter families. -/

/-- A syscall spec with every latency and the factory footprint exposed. -/
def spec (reqL relL decL magL magT : Nat) : SyscallSpec :=
  { name := "sensitivity"
    requestLatency := reqL
    releaseLatency := relL
    decodeLatency := fun _ => decL
    magicLatency := fun _ n => magL * n
    magicTiles := fun _ => magT }

/-- GE2021-calibrated baseline: request 1, release 1, decode 10 (the 10 µs reaction), magic 135
(a CCZ factory period of `depth 5 × d 27`), factory 91 tiles (13 × 7). -/
def base : SyscallSpec := spec 1 1 10 135 91

/-- **★ THE BASELINE'S SYSCALL LATENCY IS 1176 CYCLES**, and its total runtime 1392 — extraction plus
syscall time, both read from the compiled program. -/
theorem base_totals :
    progSyscallLatency base e tof = 1176
      ∧ (audit base e 27 tof).totalCycles = 1392 := by
  refine ⟨rfl, rfl⟩

/-! ## §3. ★★ EVERY PARAMETER FLIPS THE VERDICT.

Each theorem holds everything fixed but one field, and exhibits a budget the program meets at one
value and misses at the other.  `1 400 000 ns` is the budget throughout: 1392 cycles × 1000 ns/cycle
just fits. -/

/-- The board and hardware used below: generous, so that only the parameter under test can bind. -/
def bigBoard : Device := ⟨"big", 1000, 100000, 100, 100000000⟩
def bigHW : Hardware := ⟨"big", 1000, 10000, 100000000, 100000000, 1⟩

/-- **★★ T-FACTORY LATENCY BITES.**  At a factory period of 135 cycles the Toffoli fits a 1.4 ms
budget; at 270 — a factory half as fast — it does not.  Everything else identical. -/
theorem magic_latency_flips :
    Feasible bigBoard bigHW base e 27 0 1400000 tof
      ∧ ¬ Feasible bigBoard bigHW (spec 1 1 10 270 91) e 27 0 1400000 tof := by
  constructor
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  · rintro ⟨-, -, -, -, -, hw⟩; exact absurd hw (by decide)

/-- **★★ DECODER LATENCY BITES.**  The reaction time enters the runtime through eight `decode`
syscalls: at 10 cycles the program fits, at 60 it does not. -/
theorem decode_latency_flips :
    Feasible bigBoard bigHW base e 27 0 1400000 tof
      ∧ ¬ Feasible bigBoard bigHW (spec 1 1 60 135 91) e 27 0 1400000 tof := by
  constructor
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  · rintro ⟨-, -, -, -, -, hw⟩; exact absurd hw (by decide)

/-- **★★ QUBIT-ROUTING SETUP TIME BITES.**  Eight corridor requests: at 1 cycle each the program
fits, at 30 it does not.  Routing is not free even when the OS supplies the corridor. -/
theorem request_latency_flips :
    Feasible bigBoard bigHW base e 27 0 1400000 tof
      ∧ ¬ Feasible bigBoard bigHW (spec 30 1 10 135 91) e 27 0 1400000 tof := by
  constructor
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  · rintro ⟨-, -, -, -, -, hw⟩; exact absurd hw (by decide)

/-- **★★ THE T-FACTORY FOOTPRINT BITES.**  A 91-tile factory fits a 100-cell board; a 20 000-tile
one does not.  This is the SPACE column, not the time column. -/
theorem factory_tiles_flips :
    Feasible ⟨"b", 1000, 100, 100, 100000000⟩ bigHW base e 27 0 1400000 tof
      ∧ ¬ Feasible ⟨"b", 1000, 100, 100, 100000000⟩ bigHW (spec 1 1 10 135 20000) e 27 0 1400000
            tof := by
  constructor
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  · rintro ⟨-, -, hfac, -, -, -⟩; exact absurd hfac (by decide)

/-- **★★ DECODER SERVICE BITES.**  At a syndrome load of 500 000 checks/cycle a machine servicing
1 000 000 admits the program and one servicing 400 000 refuses it. -/
theorem decoder_service_flips :
    Feasible bigBoard ⟨"fast", 1000, 10000, 1000000, 1000000, 1⟩ base e 27 500000 1400000 tof
      ∧ ¬ Feasible bigBoard ⟨"slow", 1000, 10000, 1000000, 400000, 1⟩ base e 27 500000 1400000
            tof := by
  constructor
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  · rintro ⟨-, -, -, -, hsvc, -⟩; exact absurd hsvc (by decide)

/-- **★★ SYNDROME BANDWIDTH BITES**, independently of the decoder: a link carrying 400 000 checks/
cycle refuses a 500 000-check load even when the decoder could keep up. -/
theorem syndrome_bandwidth_flips :
    Feasible bigBoard ⟨"wide", 1000, 10000, 1000000, 1000000, 1⟩ base e 27 500000 1400000 tof
      ∧ ¬ Feasible bigBoard ⟨"narrow", 1000, 10000, 400000, 1000000, 1⟩ base e 27 500000 1400000
            tof := by
  constructor
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  · rintro ⟨-, -, -, hband, -, -⟩; exact absurd hband (by decide)

/-- **★★ THE HARDWARE CLOCK BITES.**  The same 1392 cycles at 1 µs fit a 1.4 ms budget; at 2 µs they
do not.  The cycle time is not a cosmetic unit conversion. -/
theorem cycle_time_flips :
    Feasible bigBoard bigHW base e 27 0 1400000 tof
      ∧ ¬ Feasible bigBoard ⟨"slow-clock", 2000, 10000, 100000000, 100000000, 1⟩ base e 27 0
            1400000 tof := by
  constructor
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  · rintro ⟨-, -, -, -, -, hw⟩; exact absurd hw (by decide)

/-- **★★ BOARD CAPACITY BITES.**  A 100-cell board holds the corridor and the 91-tile factory; a
50-cell board does not. -/
theorem board_capacity_flips :
    Feasible ⟨"b", 1000, 100, 100, 100000000⟩ bigHW base e 27 0 1400000 tof
      ∧ ¬ Feasible ⟨"tiny", 1000, 50, 100, 100000000⟩ bigHW base e 27 0 1400000 tof := by
  constructor
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  · rintro ⟨-, -, hfac, -, -, -⟩; exact absurd hfac (by decide)

/-! ## §4. ★ AND THE SENSITIVITY IS TO THE CIRCUIT, NOT JUST THE PARAMETERS. -/

/-- **★★ A BIGGER CIRCUIT IS REFUSED WHERE A SMALLER ONE IS ADMITTED**, at fixed parameters — so the
admission test reads the compiled program too, not only the machine.

Two Toffolis cost twice the seams, twice the magic and twice the runtime; at the same 1.4 ms budget
the pair does not fit. -/
theorem circuit_size_flips :
    Feasible bigBoard bigHW base e 27 0 1400000 tof
      ∧ ¬ Feasible bigBoard bigHW base e 27 0 1400000 (.seq tof tof) := by
  constructor
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  · rintro ⟨-, -, -, -, -, hw⟩; exact absurd hw (by decide)

/-- **★ AND THE COLUMNS SCALE WITH IT** — two Toffolis really are twice the seams and twice the
magic, read off the compiled text. -/
theorem two_toffolis_double :
    progMerges e (.seq tof tof) = 16
      ∧ progMagic e (.seq tof tof) = 16
      ∧ progCycles e (.seq tof tof) = 432 := by
  refine ⟨rfl, rfl, rfl⟩

/-! ## §5. THE GATE. -/

#verify_clean tof_columns
#verify_clean base_totals
#verify_clean magic_latency_flips
#verify_clean decode_latency_flips
#verify_clean request_latency_flips
#verify_clean factory_tiles_flips
#verify_clean decoder_service_flips
#verify_clean syndrome_bandwidth_flips
#verify_clean cycle_time_flips
#verify_clean board_capacity_flips
#verify_clean circuit_size_flips
#verify_clean two_toffolis_double

end FormalRV.QEC.Kernel.Sensitivity
