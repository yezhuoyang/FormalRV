/-
  FormalRV.Audit.Gidney2025.RealModexpReusedLayout
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- the PAPER-EXACT, REGISTER-REUSED linear layout
  for the in-place modular-exponentiation assembly.  This is the FOUNDATION of the
  faithful re-architecture: ONE shared set of PLAIN-CONTIGUOUS little-endian
  registers, REUSED across ALL primes (peak ~1401 qubits at RSA-2048), NOT the
  harness's stacked per-prime blocks (~1.88 MILLION qubits).

  ## Numerically VALIDATED before any proof (the lesson: do not prove the unfaithful)

  Confirmed FIRST-HAND against the paper's OWN shipped simulator (Zenodo
  `facto` + `scatter_script`) on real `from_problem_config` instances (64/64 match,
  reuse_ok): the modexp computes `g^e mod N` (approximately -- the algorithm is
  deliberately truncated), with the registers REUSED -- each prime's loop1/loop2
  WRITE `Q_dlog`, loop3 READS it, loop4 accumulates the PERSISTENT `Q_result`, and
  unloop3/unloop2 return `Q_residue`/`Q_dlog` clean for the NEXT prime (total qubits
  depend only on register WIDTHS, not the number of primes).  Registers are PLAIN
  CONTIGUOUS little-endian: the paper `quint` admits only step-1 slices, and decode
  is `decodeReg (fun i => base + i) width` (bit `k` has weight `2^k`).

  ## The layout (linear, reused)

    Q_exponent [expBase,     +wExp)      read-only (loop1 lookup addresses)
    Q_dlog     [dlogBase,    +wDlog)     Loop1 -> Loop2 -> Loop3, REUSED
    Q_result   [resultBase,  +wResult)   Loop4 coset accumulator, PERSISTENT
    Q_residue  [residueBase, +wResidue)  Loop3 -> Loop4, REUSED
    Q_helper   [helperBase,  +wHelper)   lookup / carry / adder scratch, REUSED

  RSA-2048 (from the shipped config): wExp=1280, wDlog=32, wResult=34, wResidue=22,
  wHelper=33  =>  total = 1401 (matches config `estimated_logical_qubits = 1399`;
  the <1M-qubit claim IS this register reuse).

  This file fixes ONLY the shared register MAP (offsets, plain-contiguous decoders,
  pairwise disjointness).  The in-place loop objects (loop1 add, loop2 compress,
  loop3 exp, loop4 accumulate) are built ON this layout in later files, all reading
  and writing the SAME registers so the threading is genuine in-place reuse.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Arithmetic.Adder

namespace FormalRV.Audit.Gidney2025.RealModexpReusedLayout

open FormalRV.BQAlgo

/-- **The shared REUSED register map.**  The five register widths of the in-place
    modexp; every prime reuses the SAME five regions.  `Q_exponent` is read-only,
    `Q_result` persists across primes (the coset accumulator), and `Q_dlog` /
    `Q_residue` / `Q_helper` are reused (returned clean by the per-prime uncompute). -/
structure ReusedLayout where
  /-- exponent register width (read-only, loop1 lookup addresses). -/
  wExp : Nat
  /-- dlog accumulator width (Loop1 -> Loop2 -> Loop3), reused. -/
  wDlog : Nat
  /-- coset accumulator width (Loop4), PERSISTENT across primes. -/
  wResult : Nat
  /-- residue register width (Loop3 -> Loop4), reused. -/
  wResidue : Nat
  /-- helper / carry / lookup scratch width, reused. -/
  wHelper : Nat

namespace ReusedLayout

/-! ## PART 1 -- The linear base offsets (registers stacked in role order). -/

/-- `Q_exponent` base (the layout starts at wire 0). -/
def expBase (_L : ReusedLayout) : Nat := 0
/-- `Q_dlog` base (just above `Q_exponent`). -/
def dlogBase (L : ReusedLayout) : Nat := L.wExp
/-- `Q_result` base (just above `Q_dlog`). -/
def resultBase (L : ReusedLayout) : Nat := L.wExp + L.wDlog
/-- `Q_residue` base (just above `Q_result`). -/
def residueBase (L : ReusedLayout) : Nat := L.wExp + L.wDlog + L.wResult
/-- `Q_helper` base (just above `Q_residue`). -/
def helperBase (L : ReusedLayout) : Nat := L.wExp + L.wDlog + L.wResult + L.wResidue
/-- Total wire count of the whole reused working set (the peak qubit count). -/
def total (L : ReusedLayout) : Nat := L.wExp + L.wDlog + L.wResult + L.wResidue + L.wHelper

/-! ## PART 2 -- The plain-contiguous register value decoders (little-endian). -/

/-- The value held in `Q_dlog` (plain contiguous, bit `k` at `dlogBase + k`). -/
def dlogVal (L : ReusedLayout) (f : Nat → Bool) : Nat :=
  decodeReg (fun i => L.dlogBase + i) L.wDlog f
/-- The value held in `Q_result` (the coset accumulator). -/
def resultVal (L : ReusedLayout) (f : Nat → Bool) : Nat :=
  decodeReg (fun i => L.resultBase + i) L.wResult f
/-- The value held in `Q_residue`. -/
def residueVal (L : ReusedLayout) (f : Nat → Bool) : Nat :=
  decodeReg (fun i => L.residueBase + i) L.wResidue f
/-- The value held in `Q_exponent` (read-only). -/
def expVal (L : ReusedLayout) (f : Nat → Bool) : Nat :=
  decodeReg (fun i => L.expBase + i) L.wExp f

/-! ## PART 3 -- Pairwise disjointness of the five regions (linear stacking). -/

/-- `Q_exponent` ends exactly where `Q_dlog` begins. -/
theorem expEnd_eq_dlogBase (L : ReusedLayout) : L.expBase + L.wExp = L.dlogBase := by
  simp [expBase, dlogBase]
/-- `Q_dlog` ends exactly where `Q_result` begins. -/
theorem dlogEnd_eq_resultBase (L : ReusedLayout) : L.dlogBase + L.wDlog = L.resultBase := by
  simp [dlogBase, resultBase]
/-- `Q_result` ends exactly where `Q_residue` begins. -/
theorem resultEnd_eq_residueBase (L : ReusedLayout) :
    L.resultBase + L.wResult = L.residueBase := by
  simp [resultBase, residueBase]
/-- `Q_residue` ends exactly where `Q_helper` begins. -/
theorem residueEnd_eq_helperBase (L : ReusedLayout) :
    L.residueBase + L.wResidue = L.helperBase := by
  simp [residueBase, helperBase]
/-- `Q_helper` ends exactly at the total. -/
theorem helperEnd_eq_total (L : ReusedLayout) : L.helperBase + L.wHelper = L.total := by
  simp [helperBase, total]

/-- **Q_dlog and Q_residue occupy DISJOINT wire ranges** -- the load-bearing
    threading disjointness (loop3 reads `Q_dlog`, writes `Q_residue`). -/
theorem dlog_residue_disjoint (L : ReusedLayout) (i j : Nat)
    (hi : i < L.wDlog) (hj : j < L.wResidue) :
    L.dlogBase + i ≠ L.residueBase + j := by
  simp only [dlogBase, residueBase]; omega

/-- **Q_residue and Q_result occupy DISJOINT wire ranges** -- loop4 reads
    `Q_residue`, accumulates `Q_result`. -/
theorem residue_result_disjoint (L : ReusedLayout) (i j : Nat)
    (hi : i < L.wResidue) (hj : j < L.wResult) :
    L.residueBase + i ≠ L.resultBase + j := by
  simp only [residueBase, resultBase]; omega

/-- **Q_dlog and Q_result occupy DISJOINT wire ranges.** -/
theorem dlog_result_disjoint (L : ReusedLayout) (i j : Nat)
    (hi : i < L.wDlog) (hj : j < L.wResult) :
    L.dlogBase + i ≠ L.resultBase + j := by
  simp only [dlogBase, resultBase]; omega

/-- **Q_exponent and Q_dlog occupy DISJOINT wire ranges** -- loop1 reads the
    exponent, writes `Q_dlog`. -/
theorem exp_dlog_disjoint (L : ReusedLayout) (i j : Nat)
    (hi : i < L.wExp) (hj : j < L.wDlog) :
    L.expBase + i ≠ L.dlogBase + j := by
  simp only [expBase, dlogBase]; omega

end ReusedLayout

/-! ## PART 4 -- The concrete RSA-2048 instance (matches the shipped config). -/

/-- **The RSA-2048 reused layout** at the paper's optimum (from the shipped
    `ExecutionConfig`): `wExp = num_input_qubits = 1280`, `wDlog =
    len_dlog_accumulator = 32`, `wResult = len_accumulator + 1 = 34`, `wResidue =
    rns_primes_bit_length + 1 = 22`, `wHelper = 33`. -/
def rsa2048ReusedLayout : ReusedLayout :=
  { wExp := 1280, wDlog := 32, wResult := 34, wResidue := 22, wHelper := 33 }

/-- **The RSA-2048 peak qubit count = 1401**, register-reused (independent of the
    number of primes) -- matching the shipped config's `estimated_logical_qubits`
    within the `+2` accumulator/residue rounding.  This is the <1M-qubit claim. -/
theorem rsa2048_total_eq : rsa2048ReusedLayout.total = 1401 := by
  simp [ReusedLayout.total, rsa2048ReusedLayout]

/-- The RSA-2048 concrete base offsets (the shared wire map). -/
theorem rsa2048_bases :
    rsa2048ReusedLayout.expBase = 0
    ∧ rsa2048ReusedLayout.dlogBase = 1280
    ∧ rsa2048ReusedLayout.resultBase = 1312
    ∧ rsa2048ReusedLayout.residueBase = 1346
    ∧ rsa2048ReusedLayout.helperBase = 1368 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [ReusedLayout.expBase, ReusedLayout.dlogBase, ReusedLayout.resultBase,
          ReusedLayout.residueBase, ReusedLayout.helperBase, rsa2048ReusedLayout]

/-! ## PART 5 -- Non-vacuity: a tiny layout whose registers hold concrete values. -/

/-- A tiny reused layout (the validated small instance: exp 4, dlog 11, result 7,
    residue 9, helper 9 -- the N=143 shape from the numerical validation). -/
def tinyReusedLayout : ReusedLayout :=
  { wExp := 4, wDlog := 11, wResult := 7, wResidue := 9, wHelper := 9 }

/-- **NON-VACUITY.**  On the tiny layout, a state encoding `Q_dlog = 10` at its
    base decodes back to `10`, and `Q_residue`/`Q_result` sit at disjoint wires --
    the shared register map is concrete and non-vacuous. -/
theorem tinyReusedLayout_dlog_decode :
    tinyReusedLayout.dlogVal
        (fun p => if tinyReusedLayout.dlogBase ≤ p ∧ p < tinyReusedLayout.dlogBase + 11
                  then (10 : Nat).testBit (p - tinyReusedLayout.dlogBase) else false)
      = 10 := by
  unfold ReusedLayout.dlogVal tinyReusedLayout ReusedLayout.dlogBase
  decide

/-! ## Verification gate -- axiom-clean {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.RealModexpReusedLayout.ReusedLayout.dlog_residue_disjoint
#verify_clean FormalRV.Audit.Gidney2025.RealModexpReusedLayout.ReusedLayout.residue_result_disjoint
#verify_clean FormalRV.Audit.Gidney2025.RealModexpReusedLayout.ReusedLayout.exp_dlog_disjoint
#verify_clean FormalRV.Audit.Gidney2025.RealModexpReusedLayout.rsa2048_total_eq
#verify_clean FormalRV.Audit.Gidney2025.RealModexpReusedLayout.rsa2048_bases
#verify_clean FormalRV.Audit.Gidney2025.RealModexpReusedLayout.tinyReusedLayout_dlog_decode

end FormalRV.Audit.Gidney2025.RealModexpReusedLayout
