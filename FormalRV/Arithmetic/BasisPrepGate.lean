/-
  FormalRV.Arithmetic.BasisPrepGate
  ─────────────────────────────────
  PREPARING A COMPUTATIONAL BASIS STATE FROM |0…0⟩, as an explicit gate.

  Several developments in this repo describe their input as a Boolean function
  `f : Nat → Bool` and then *hand that state to* the circuit — e.g. Gidney-2025's
  `selectTruncSeedInput` (`Shor/CFS/CoherentMaskedSelect.lean:88`), which is fed to
  `ehPeriodFindingCircuitBR_eff` through `f_to_vec`.  A handed-in state is not a circuit, so such a
  development cannot claim to run "from |0…0⟩" no matter how much is proved downstream.

  Gidney–Ekerå 2021 solved this for itself with a bespoke, heavily-parameterised init gate
  (`ehTwoBaseAtMulInitGateWithScratch`).  This module supplies the general fact instead: **any**
  computational basis state is prepared from all-zeros by X gates on exactly its set wires.  It is
  paper-agnostic, it is a new leaf module (so it touches nothing on the R9 high-fan-in allowlist),
  and it is the piece Gidney-2025 needs to have a circuit that starts where the paper starts.

  Everything here is about the reversible `Gate` IR and its Boolean semantics `Gate.applyNat`, so
  it is COMPUTABLE — the `#guard`s at the bottom are kernel-checked numerical tests, not `#eval`
  reports.
-/
import FormalRV.Arithmetic.Correctness
import FormalRV.Verifier.ProofGate

namespace FormalRV.BQAlgo

open FormalRV.Framework (Gate update)

/-! ## §1. The gate -/

/-- One fold step: append `X q` when wire `q` must end up set. -/
def prepStep (f : Nat → Bool) (acc : Gate) (q : Nat) : Gate :=
  if f q then Gate.seq acc (Gate.X q) else acc

/-- **`prepBasisGate dim f`** — X on every set wire of `f` below `dim`.

Left-folded, so the emitted term is `((I ; X q₀) ; X q₁) ; …`, matching how the repo's other
loop gadgets associate. -/
def prepBasisGate (dim : Nat) (f : Nat → Bool) : Gate :=
  (List.range dim).foldl (prepStep f) Gate.I

@[simp] theorem prepBasisGate_zero (f : Nat → Bool) : prepBasisGate 0 f = Gate.I := rfl

theorem prepBasisGate_succ (dim : Nat) (f : Nat → Bool) :
    prepBasisGate (dim + 1) f = prepStep f (prepBasisGate dim f) dim := by
  unfold prepBasisGate
  rw [List.range_succ, List.foldl_append]
  rfl

/-! ## §2. What it does — the general action

Stated for an ARBITRARY input state, because that is what makes the from-zero corollary a
consequence rather than a definition: each wire below `dim` is toggled exactly when `f` selects
it, and nothing else is touched. -/

/-- **The action of the prep gate on any state.**  Wire `q` is flipped iff `q < dim ∧ f q`. -/
theorem applyNat_prepBasisGate (dim : Nat) (f : Nat → Bool) (s : Nat → Bool) (q : Nat) :
    Gate.applyNat (prepBasisGate dim f) s q =
      if q < dim ∧ f q = true then !(s q) else s q := by
  induction dim with
  | zero => simp [prepBasisGate]
  | succ d ih =>
    rw [prepBasisGate_succ]
    unfold prepStep
    by_cases hf : f d
    · rw [if_pos hf]
      simp only [Gate.applyNat_seq, Gate.applyNat_X]
      by_cases hq : q = d
      · subst hq
        rw [update, if_pos rfl, ih]
        simp [hf]
      · rw [update, if_neg hq, ih]
        by_cases h1 : q < d
        · simp [h1, Nat.lt_succ_of_lt h1]
        · have : ¬ q < d + 1 := by omega
          simp [h1, this]
    · rw [if_neg hf, ih]
      by_cases h1 : q < d
      · simp [h1, Nat.lt_succ_of_lt h1]
      · have hqd : ¬ q < d + 1 ∨ q = d := by omega
        rcases hqd with h | h
        · simp [h1, h]
        · subst h; simp [hf]

/-- **★ FROM |0…0⟩.**  Started at all-zeros, the prep gate produces exactly the basis state `f`
truncated to the first `dim` wires.  This is the statement a "from |0…0⟩" claim needs. -/
theorem prepBasisGate_from_zero (dim : Nat) (f : Nat → Bool) (q : Nat) :
    Gate.applyNat (prepBasisGate dim f) (fun _ => false) q
      = (if q < dim then f q else false) := by
  rw [applyNat_prepBasisGate]
  by_cases h : q < dim <;> by_cases hf : f q <;> simp [h, hf]

/-- The from-zero action, as an equality of STATES for functions already supported below `dim`. -/
theorem prepBasisGate_from_zero_eq (dim : Nat) (f : Nat → Bool)
    (hsupp : ∀ q, dim ≤ q → f q = false) :
    Gate.applyNat (prepBasisGate dim f) (fun _ => false) = f := by
  funext q
  rw [prepBasisGate_from_zero]
  by_cases h : q < dim
  · rw [if_pos h]
  · rw [if_neg h, (hsupp q (by omega)).symm]

/-! ## §3. Typing and cost

Both are needed by any consumer: typing to lower the gate, cost so the prep stage appears in a
resource ledger instead of being silently free. -/

/-- Typing at a PARTIAL prefix: the first `d` steps are well-typed at any width that holds them.
Generalising over `d` and `dim` separately is what makes the induction go through — at `d = dim`
the induction hypothesis would otherwise be stated at the wrong width. -/
theorem prepBasisGate_wellTyped_le (dim : Nat) (f : Nat → Bool) (hd : 0 < dim) :
    ∀ d, d ≤ dim → Gate.WellTyped dim (prepBasisGate d f) := by
  intro d
  induction d with
  | zero => intro _; exact hd
  | succ k ih =>
    intro hk
    rw [prepBasisGate_succ]
    unfold prepStep
    have hkle : k ≤ dim := by omega
    have hklt : k < dim := by omega
    by_cases hf : f k
    · rw [if_pos hf]
      exact ⟨ih hkle, hklt⟩
    · rw [if_neg hf]
      exact ih hkle

/-- The prep gate is well-typed at `dim` (every X sits below `dim`). -/
theorem prepBasisGate_wellTyped (dim : Nat) (f : Nat → Bool) (hd : 0 < dim) :
    Gate.WellTyped dim (prepBasisGate dim f) :=
  prepBasisGate_wellTyped_le dim f hd dim (Nat.le_refl dim)

/-- **The prep gate is PURE CLIFFORD** — its T-count is zero.  So adding an honest state-prep
stage to a pipeline does not perturb the Toffoli/T ledger, which is exactly why a development can
afford to stop handing its input state in. -/
theorem prepBasisGate_tcount (dim : Nat) (f : Nat → Bool) :
    Gate.tcount (prepBasisGate dim f) = 0 := by
  induction dim with
  | zero => rfl
  | succ d ih =>
    rw [prepBasisGate_succ]
    unfold prepStep
    by_cases hf : f d <;> simp [hf, Gate.tcount, ih]

/-- Its gate count is the number of set wires — one X each, no waste. -/
theorem prepBasisGate_gcount (dim : Nat) (f : Nat → Bool) :
    Gate.gcount (prepBasisGate dim f) = ((List.range dim).filter (fun q => f q)).length := by
  induction dim with
  | zero => rfl
  | succ d ih =>
    rw [prepBasisGate_succ, List.range_succ, List.filter_append]
    unfold prepStep
    by_cases hf : f d <;> simp [hf, Gate.gcount, ih]

end FormalRV.BQAlgo

/-! ## §4. NUMERICAL TESTS (kernel-checked `#guard`, not `#eval` reports)

`Gate.applyNat` is computable on `Gate`, so these actually execute the prepared circuit and read
its output wires. -/

section NumericalTests
open FormalRV.BQAlgo FormalRV.Framework

/-- A concrete pattern: wires 0, 3, 4 set. -/
private def testF : Nat → Bool := fun q => q = 0 ∨ q = 3 ∨ q = 4

-- the prepared state matches the pattern on every wire below the width …
#guard Gate.applyNat (prepBasisGate 6 testF) (fun _ => false) 0 == true
#guard Gate.applyNat (prepBasisGate 6 testF) (fun _ => false) 1 == false
#guard Gate.applyNat (prepBasisGate 6 testF) (fun _ => false) 2 == false
#guard Gate.applyNat (prepBasisGate 6 testF) (fun _ => false) 3 == true
#guard Gate.applyNat (prepBasisGate 6 testF) (fun _ => false) 4 == true
#guard Gate.applyNat (prepBasisGate 6 testF) (fun _ => false) 5 == false

-- … and is FALSE above the width, even where the pattern is set (truncation is real)
#guard Gate.applyNat (prepBasisGate 3 testF) (fun _ => false) 3 == false
#guard Gate.applyNat (prepBasisGate 3 testF) (fun _ => false) 4 == false

-- FALSIFICATION: a wire the pattern does NOT set must not come out set.
#guard !(Gate.applyNat (prepBasisGate 6 testF) (fun _ => false) 2)

-- resource: Clifford-only, and exactly one X per set wire
#guard Gate.tcount (prepBasisGate 6 testF) == 0
#guard Gate.gcount (prepBasisGate 6 testF) == 3
#guard Gate.gcount (prepBasisGate 3 testF) == 1

end NumericalTests

#verify_clean FormalRV.BQAlgo.applyNat_prepBasisGate
#verify_clean FormalRV.BQAlgo.prepBasisGate_from_zero
#verify_clean FormalRV.BQAlgo.prepBasisGate_from_zero_eq
#verify_clean FormalRV.BQAlgo.prepBasisGate_wellTyped_le
#verify_clean FormalRV.BQAlgo.prepBasisGate_wellTyped
#verify_clean FormalRV.BQAlgo.prepBasisGate_tcount
#verify_clean FormalRV.BQAlgo.prepBasisGate_gcount
