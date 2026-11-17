import Mathlib.Tactic.NormNum
import FormalRV.Verifier.ProofGate

/-!
# Alice & Bob (arXiv:2610.37839): the paper's closed forms at RSA-2048

Pappalardo et al., "Shor's algorithm compiled on cat qubits: 22 593 qubits for RSA-2048 in 3.14
days" (arXiv:2610.37839v1), estimate a shot by summing, over the operations of their logical
circuit, a number of calls times a duration, and a chip by adding the zones of a layout. This
module writes those closed forms over `ℕ` and evaluates them at the paper's point: the operation
rows (`rows`, Tables `tab:operation_count_recap` and `tab:physical_cycle_breakdown` of the arXiv
source), the Toffoli and `|i⟩` counts (`toffoli_per_shot`, `i_states_per_shot`), the Toffoli
count with every phase correction applied (`toffoli_every_correction`), the physical
qubits of both architectures (`rep_physical_qubits`, `ldpc_physical_qubits`) and the cycles of a
shot (`rep_cycles_per_shot`, `ldpc_cycles_per_shot`), with the rational arithmetic of the headline
(`ldpc_hours_per_shot`, `ldpc_expected_days`, `ldpc_layer_expected_errors`).

These theorems are arithmetic on values the paper states. They are not a count of a compiled
circuit and no schedule is checked. `compiler/analysis/system_sensitivity/alicebob_model.ml`
evaluates the same forms, with the volumes and failure probabilities, and its test pins every
published figure. No `sorry`, no `axiom`, no `native_decide`.
-/

namespace FormalRV.Audit.AliceBob.PaperModel

/-- The algorithmic parameters of Table `tab:algo_parameter_value`; `lg` is `⌈log₂ n_e⌉`. -/
structure Instance where
  nE : ℕ
  primes : ℕ
  ell : ℕ
  kappa : ℕ
  w1 : ℕ
  w3 : ℕ
  w4 : ℕ
  lg : ℕ

/-- RSA-2048 with `s = 8`: `n_e = 1280`, 22 658 primes of 20 bits, a 33-bit accumulator and the
windows 6, 3 and 5. -/
def rsa2048 : Instance := ⟨1280, 22658, 20, 33, 6, 3, 5, 11⟩

/-- An operation of the cost tables. A comparison of size `m` is an adder of size `m + 1`. -/
inductive Op where
  | adder (m : ℕ)
  | lookup (w m : ℕ)
  | phaseup (w : ℕ)

/-- Toffoli gates of one call: `n − 1` per `n`-bit adder, `2^w − w − 1` per lookup and
`2^⌈w/2⌉ + 2^⌊w/2⌋ − w − 2` per phaseup. -/
def Op.toffoli : Op → ℕ
  | .adder m => m - 1
  | .lookup w _ => 2 ^ w - w - 1
  | .phaseup w => 2 ^ ((w + 1) / 2) + 2 ^ (w / 2) - w - 2

/-- `|i⟩` states of one call with three adder buffers and two lookup buffers, catalyst seeds
included; the phaseup's count is its average (Eq. `eq:phaseup_istates`). -/
def Op.iStates : Op → ℕ
  | .adder m => 4 * (m - 1) + 3
  | .lookup w _ => 2 * (2 ^ w - w - 1) + 2
  | .phaseup w => 3 * (2 ^ ((w + 1) / 2) + 2 ^ (w / 2) - w - 2) + 2 * (2 ^ (w / 2) - 1) + 2

/-- Cycles of one call at a surgery of `tSurg` cycles and a cadence of `tCad` (Eqs. `eq:Tadder`,
`eq:T-lookup-general`, `eq:phaseup_cost`). -/
def Op.cycles (tSurg tCad : ℕ) : Op → ℕ
  | .adder m => 2 * m * tCad
  | .lookup w _ => (2 ^ (w - 1) - w) * tCad + tSurg + (2 ^ (w - 1) - 1) * max (2 * tSurg) tCad
  | .phaseup w => (2 ^ ((w + 1) / 2) + 2 ^ (w / 2) - w - 2) * tCad + (2 ^ (w / 2) - 1) * tSurg

/-- The rows of Table `tab:physical_cycle_breakdown` as calls and operation, in its order:
ComputeExponent, ReduceExponent, ComputeResidue, AccumulateResidue, the two adjoints and the last
phaseups. -/
def rows (i : Instance) : List (ℕ × Op) :=
  let c := (i.ell + i.w3 - 1) / i.w3
  let a4 := (i.ell + i.w4 - 1) / i.w4
  let ce := (i.primes + 1) * ((i.nE + i.w1 - 1) / i.w1)
  let re := i.primes * i.lg
  let cr := i.primes * (c - 2) * c
  let ar := i.primes * a4
  [(ce, .lookup i.w1 (i.ell + i.lg)), (ce, .adder (i.ell + i.lg)),
   (re, .adder (i.ell + 1)), (re, .adder i.ell),
   (i.primes, .lookup (2 * i.w3) i.ell),
   (cr, .lookup (2 * i.w3) (i.ell + 1)), (cr, .adder (i.ell + 1)), (cr, .adder i.ell),
   (ar, .lookup i.w4 (i.kappa + 1)), (ar, .adder (i.kappa + 1)), (ar, .adder i.kappa),
   (ar / 2, .lookup i.w4 i.kappa), (ar / 2, .adder (i.kappa + 1)), (ar, .phaseup i.w4),
   (2 * cr, .lookup (2 * i.w3) (i.ell + 1)), (2 * cr, .adder (i.ell + 1)), (2 * cr, .adder i.ell),
   (cr, .lookup (2 * i.w3) i.ell), (cr, .adder (i.ell + 1)), (2 * cr, .phaseup (2 * i.w3)),
   (i.primes, .phaseup (2 * i.w3)),
   (re, .adder (i.ell + 1)), (re, .adder i.ell),
   ((i.nE + i.w1 - 1) / i.w1, .phaseup i.w1)]

/-- Toffoli gates of one shot. -/
def toffoliPerShot (i : Instance) : ℕ := ((rows i).map fun r => r.1 * r.2.toffoli).sum

/-- The rows of `rows` that are a phase correction of an underflow qubit, a lookup and a
comparison in AccumulateResidue and in the adjoint of ComputeResidue. Their calls in `rows` are
half the places where they stand: a correction is applied when its measurement asks for it. -/
def correctionRows (i : Instance) : List (ℕ × Op) :=
  let c := (i.ell + i.w3 - 1) / i.w3
  let cr := i.primes * (c - 2) * c
  let ar := i.primes * ((i.ell + i.w4 - 1) / i.w4)
  [(ar / 2, .lookup i.w4 i.kappa), (ar / 2, .adder (i.kappa + 1)),
   (cr, .lookup (2 * i.w3) i.ell), (cr, .adder (i.ell + 1))]

/-- Toffoli gates of one shot when every phase correction is applied: the rows of
`correctionRows` counted twice. -/
def toffoliEveryCorrection (i : Instance) : ℕ :=
  toffoliPerShot i + ((correctionRows i).map fun r => r.1 * r.2.toffoli).sum

/-- `|i⟩` states of one shot. -/
def iStatesPerShot (i : Instance) : ℕ := ((rows i).map fun r => r.1 * r.2.iStates).sum

/-- Cycles of the rows of one shot. -/
def rowCycles (i : Instance) (tSurg tCad : ℕ) : ℕ :=
  ((rows i).map fun r => r.1 * r.2.cycles tSurg tCad).sum

/-- Parity-CNOT gates of one shot (Eq. `eq:NCX`). -/
def nPcx (i : Instance) : ℕ :=
  let c := (i.ell + i.w3 - 1) / i.w3
  i.primes * (4 * i.lg + 6 * (c - 2) * c + 2 * ((i.ell + i.w4 - 1) / i.w4))

/-- Z-basis measurements of one shot (Eq. `eq:NMX`). -/
def nMz (i : Instance) : ℕ :=
  let c := (i.ell + i.w3 - 1) / i.w3
  (i.primes + 1) * ((i.nE + i.w1 - 1) / i.w1) + i.primes * (5 * (c - 2) * c + (c - 2))
    + 3 * i.primes * ((i.ell + i.w4 - 1) / i.w4) / 2

/-- `|+⟩` preparations of one shot (Eq. `eq:Nprep`). -/
def nPrep (i : Instance) : ℕ := i.primes * ((i.ell + i.w3 - 1) / i.w3 - 2)

/-- Peak number of logical qubits: the `3(κ+1)` slots of the subtraction of AccumulateResidue,
the residue, and the exponent, the quotient and the second `ℓ`-qubit register outside it
(Table `tab:logical_qubit_count`). -/
def logicalQubits (i : Instance) : ℕ := 3 * (i.kappa + 1) + i.ell + (i.nE + i.lg + i.ell)

/-- Physical qubits of the repetition-cat chip at distance `d` with three adder buffers, a factory
zone of `lFac` columns and `nFac` qubits under ten routing rows (Eq. `eq:ntotal`). -/
def repPhysicalQubits (i : Instance) (d lFac nFac : ℕ) : ℕ :=
  let work := 27 + (3 * (i.kappa + 1) + 1) + (2 * i.ell + i.lg)
  let lTot := (work + i.nE + 1) / 2
  2 * d * (2 * lTot) + 4 * (lTot - work) + 8 * work + 20 * lFac - lTot + nFac

/-- Cycles of one shot on the repetition-cat chip: the rows, a surgery per parity-CNOT gate and
one cycle per preparation and per Z-basis measurement (Eqs. `eq:Tshot`, `eq:Tother`). -/
def repCyclesPerShot (i : Instance) (d tCad : ℕ) : ℕ :=
  rowCycles i d tCad + nPcx i * d + nPrep i + nMz i

/-- Physical qubits of the LDPC-cat chip (Eq. `eq:ntotal-ldpc`) for a block of height `h` with
`delta` staircase qubits and a right end of width `eR`, repetition codes of distance `dRep`,
three adder buffers, and the factory zone of `repPhysicalQubits`. -/
def ldpcPhysicalQubits (i : Instance) (h delta eR dRep lFac nFac : ℕ) : ℕ :=
  let lWork := (2 * i.ell + i.lg + 1) / 2 + (3 * (i.kappa + 1) + 1) / 2
  let width := i.nE / 2 + lWork
  (2 * (h * width + delta) - 2 * width)
    + (2 * h * (width + eR) - (width + eR) + 2 * (lWork + 2) + delta)
    + 8 * (lWork + 2 + eR + 18) + 2 * dRep * 27 + (20 * lFac - (lFac - 27)) + nFac

/-- Cycles of a Z-basis measurement of `n` logical qubits of the LDPC layer that occupy one
column out of `k` (Eq. `eq:TMZ`). -/
def tMz (h tSurg n k : ℕ) : ℕ := min (2 * ((2 * h - 1 + k - 1) / k)) n * tSurg

/-- Cycles of a move of `n` such qubits over `lanes` parallel X-parities (Eq.
`eq:TReshuffle`). -/
def tMove (h tSurg n k lanes : ℕ) : ℕ := tMz h tSurg n k + (n + lanes - 1) / lanes * tSurg

/-- Cycles of the Z-basis measurements of one shot on the LDPC-cat chip (the `M_Z` rows of Table
`tab:ldpc-cycles`). -/
def ldpcMeasurementCycles (i : Instance) (h tSurg : ℕ) : ℕ :=
  let c := (i.ell + i.w3 - 1) / i.w3
  let ce := (i.primes + 1) * ((i.nE + i.w1 - 1) / i.w1)
  let cr := i.primes * (c - 2) * c
  let ar := i.primes * ((i.ell + i.w4 - 1) / i.w4)
  ce * tMz h tSurg (i.ell + i.lg) 3
    + cr * (tMz h tSurg (i.ell + 1) 3 + tMz h tSurg 1 1) + i.primes * (c - 2) * tMz h tSurg i.ell 3
    + ar * tMz h tSurg (i.kappa + 1) 3 + ar / 2 * tMz h tSurg i.kappa 3
    + 2 * cr * tMz h tSurg (i.ell + 1) 3 + cr * tMz h tSurg i.ell 3

/-- Cycles of the register moves within subroutines of one shot on the LDPC-cat chip (the
`Reshuffle` rows of Table `tab:ldpc-cycles`, Eq. `eq:T-moves-cr`): a drift compensation runs all
its X-parities at once, a move between zones uses ten lanes. -/
def ldpcMoveCycles (i : Instance) (h tSurg : ℕ) : ℕ :=
  let c := (i.ell + i.w3 - 1) / i.w3
  let ce := (i.primes + 1) * ((i.nE + i.w1 - 1) / i.w1)
  let nOut := i.primes * (c - 2)
  let drift (n : ℕ) := tMove h tSurg n 3 n
  ce * drift (i.ell + i.lg)
    + 2 * (i.primes * i.lg) * (drift (i.ell + 1) + tMove h tSurg 2 1 2)
    + nOut * ((c - 1) * drift i.ell + tMove h tSurg i.ell 3 10)
    + i.primes * ((i.ell + i.w4 - 1) / i.w4) * drift i.kappa
    + nOut * ((2 * c - 1) * drift i.ell + tMove h tSurg i.ell 3 10 + tMove h tSurg i.ell 1 10)

/-- Cycles of one shot on the LDPC-cat chip: the rows, the Z-basis measurements, the moves within
subroutines, and a surgery per parity-CNOT gate and per preparation (Eqs. `eq:Tshot-ldpc`,
`eq:Tother-ldpc`). -/
def ldpcCyclesPerShot (i : Instance) (h tSurg tCad : ℕ) : ℕ :=
  rowCycles i tSurg tCad + ldpcMeasurementCycles i h tSurg + ldpcMoveCycles i h tSurg
    + (nPcx i + nPrep i) * tSurg

/-- The paper's "1 433 logical qubits". -/
theorem logical_qubits : logicalQubits rsa2048 = 1433 := by decide

/-- One shot has 756 299 054 Toffoli gates, the paper's `7.56 × 10⁸`. -/
theorem toffoli_per_shot : toffoliPerShot rsa2048 = 756299054 := by decide

/-- With every phase correction applied one shot has 820 036 008 Toffoli gates: 36 191 a prime
and 20 330 for the last pass and its phaseups, where the expectation `toffoliPerShot` has 33 378
a prime. -/
theorem toffoli_every_correction :
    toffoliEveryCorrection rsa2048 = 820036008
      ∧ toffoliEveryCorrection rsa2048 = 36191 * rsa2048.primes + 20330
      ∧ toffoliPerShot rsa2048 = 33378 * rsa2048.primes + 20330 := by
  decide

/-- One shot consumes 2 165 507 424 `|i⟩` states on average, the paper's `2.17 × 10⁹`. -/
theorem i_states_per_shot : iStatesPerShot rsa2048 = 2165507424 := by decide

/-- The slices without a row: `262 |P|` parity-CNOT gates, `400 |P| + 214` Z-basis measurements
and `5 |P|` preparations. -/
theorem other_slices :
    nPcx rsa2048 = 262 * 22658 ∧ nMz rsa2048 = 400 * 22658 + 214 ∧ nPrep rsa2048 = 5 * 22658 := by
  decide

/-- The repetition-cat chip at distance 15 with one `|CxCxX⟩` factory and two `|i⟩` factories
(50 columns, 1 872 qubits) has 49 649 physical qubits. -/
theorem rep_physical_qubits : repPhysicalQubits rsa2048 15 50 1872 = 49649 := by decide

/-- One shot on the repetition-cat chip at distance 15 and cadence 21 lasts 24 926 790 112
cycles, the paper's `2.493 × 10¹⁰`. -/
theorem rep_cycles_per_shot : repCyclesPerShot rsa2048 15 21 = 24926790112 := by decide

/-- The LDPC-cat chip at distances `(13, 16)` (the block `[5045, 1434, 16]` of height 7 with 26
staircase qubits and a right end of width 5) has 22 593 physical qubits, the figure of the
paper's title. -/
theorem ldpc_physical_qubits : ldpcPhysicalQubits rsa2048 7 26 5 13 50 1872 = 22593 := by decide

/-- One shot on that chip, with surgeries of 16 cycles and a cadence of 21, lasts 28 227 082 456
cycles, the paper's `2.82 × 10¹⁰`. -/
theorem ldpc_cycles_per_shot : ldpcCyclesPerShot rsa2048 7 16 21 = 28227082456 := by decide

/-- At one microsecond per cycle that shot lasts between 7.84 and 7.85 hours. -/
theorem ldpc_hours_per_shot :
    (784 : ℚ) / 100 < 28227082456 / (3600 * 10 ^ 6) ∧
      (28227082456 : ℚ) / (3600 * 10 ^ 6) < 785 / 100 := by
  norm_num

/-- With the paper's 9.2 shots divided by `1 − ε` at its failure per shot `ε = 4.16 %`, the
expected runtime is between 3.13 and 3.14 days: the title's "3.14 days" is 3.136 rounded up. -/
theorem ldpc_expected_days :
    (313 : ℚ) / 100 < 92 / 10 / (1 - 416 / 10000) * (28227082456 / (86400 * 10 ^ 6)) ∧
      (92 : ℚ) / 10 / (1 - 416 / 10000) * (28227082456 / (86400 * 10 ^ 6)) < 314 / 100 := by
  norm_num

/-- The expected number of logical errors of the LDPC layer in one shot: the fit
`0.1 · 16 · (29.8 · 5·10⁻⁴)⁸` per logical qubit and per 16 cycles (Eq. `eq:plogical-ldpc`) times
the volume `1434 · T_shot / 16` (Eq. `eq:vol-eff-ldpc`) is between 0.0098 and 0.0099, the
paper's `9.8 × 10⁻³`. -/
theorem ldpc_layer_expected_errors :
    (98 : ℚ) / 10 ^ 4 <
        1 / 10 * 16 * (298 / 10 * (5 / 10 ^ 4)) ^ 8 * (1434 * (28227082456 / 16)) ∧
      (1 : ℚ) / 10 * 16 * (298 / 10 * (5 / 10 ^ 4)) ^ 8 * (1434 * (28227082456 / 16)) <
        99 / 10 ^ 4 := by
  norm_num

#verify_clean logical_qubits
#verify_clean toffoli_per_shot
#verify_clean toffoli_every_correction
#verify_clean i_states_per_shot
#verify_clean other_slices
#verify_clean rep_physical_qubits
#verify_clean rep_cycles_per_shot
#verify_clean ldpc_physical_qubits
#verify_clean ldpc_cycles_per_shot
#verify_clean ldpc_hours_per_shot
#verify_clean ldpc_expected_days
#verify_clean ldpc_layer_expected_errors

end FormalRV.Audit.AliceBob.PaperModel
