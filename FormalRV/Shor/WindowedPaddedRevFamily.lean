/-
  FormalRV.Shor.WindowedPaddedRevFamily — the GENERIC padded reversible modular-multiplier family:
  the verified `windowedModNEncodeGate` computes `|x⟩|0⟩ ↦ |(c·x) % N⟩|0⟩` at ANY ancilla width
  `ancBig ≥ 2·w + 2·bits + 3`, giving an `EncodeRoundTripModMul` / `VerifiedModMulFamily` there.
  ════════════════════════════════════════════════════════════════════════════════════════════

  A single reusable padding API, factored out so the gcMul path (`gcRevEncode`, `gcAnc = 3·bits+w+7`)
  and the controlled/routed path (`cGcRevEncode`, `cGcAnc = 4·bits+w+9`) share ONE construction instead
  of two near-identical copies.  This module has NO `FormalRV.Audit.*` dependency (it sits below the
  Audit layer), so reusable Shor modules may depend on it.

  Exports:
    * `windowedModNEncodeGate_apply_anc` — the padded round-trip value theorem (extra anc wires are 0).
    * `windowedPaddedRevEncode  : EncodeRoundTripModMul N bits ancBig`   (`2w+2bits+3 ≤ ancBig`).
    * `windowedPaddedRevFamily  : VerifiedModMulFamily a N bits ancBig`  (via `.toVerifiedModMulFamily`).
    * `w_le_bits` — the reusable `numWin·w = bits ∧ 1 ≤ bits ⟹ w ≤ bits` helper.

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean`).
-/
import FormalRV.Shor.WindowedModNShor
import FormalRV.Shor.WindowedShorConnection.Obligation
import FormalRV.Shor.MultiplierInstances
import FormalRV.Verifier

namespace FormalRV.Shor.WindowedPaddedRevFamily

open FormalRV.Framework (Gate)
open FormalRV.SQIRPort
open FormalRV.BQAlgo
open FormalRV.BQAlgo.WindowedModNShor
open FormalRV.BQAlgo.WindowedShorConnection
open FormalRV.BQAlgo.MultiplierInstances
open VerifiedShor

/-- `w ≤ bits` from `numWin · w = bits` with `1 ≤ bits` (which forces `numWin ≥ 1`). -/
theorem w_le_bits {w bits numWin : Nat} (hbits : numWin * w = bits) (hb1 : 1 ≤ bits) : w ≤ bits := by
  have hnumWin : 1 ≤ numWin := by
    rcases Nat.eq_zero_or_pos numWin with h0 | hpos
    · rw [h0, Nat.zero_mul] at hbits; omega
    · exact hpos
  calc w = 1 * w := by rw [Nat.one_mul]
    _ ≤ numWin * w := Nat.mul_le_mul_right _ hnumWin
    _ = bits := hbits

/-- **Padded round-trip:** the verified `windowedModNEncodeGate` (native anc `2w+2bits+3`) computes
    `|x⟩|0⟩ ↦ |(c·x) % N⟩|0⟩` at ANY larger anc `ancbig` — the extra ancilla wires are untouched
    zeros.  Proven by `Gate.applyNat_congr` (the two encodings agree on the gate's typed region)
    plus `Gate.applyNat_oob` for the out-of-band wires. -/
theorem windowedModNEncodeGate_apply_anc
    (w bits numWin N c cinv x ancbig : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hb1 : 1 ≤ bits)
    (hN_pos : 0 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (hx : x < N) (hcinv : cinv < N) (hinv : c * cinv % N = 1)
    (hbig : 2 * w + 2 * bits + 3 ≤ ancbig) :
    Gate.applyNat (windowedModNEncodeGate w bits N numWin c cinv)
        (encodeDataZeroAnc bits ancbig x)
      = encodeDataZeroAnc bits ancbig (c * x % N) := by
  set nat := 2 * w + 2 * bits + 3 with hnat
  set nat_dim := bits + nat with hnatdim
  set g := windowedModNEncodeGate w bits N numWin c cinv with hg
  have the_wt : Gate.WellTyped nat_dim g :=
    windowedModNEncodeGate_wellTyped w bits N numWin c cinv hw hbits
  have hN_le : N ≤ 2 ^ bits := by omega
  have hx2 : x < 2 ^ bits := lt_of_lt_of_le hx hN_le
  have hcx2 : c * x % N < 2 ^ bits := lt_of_lt_of_le (Nat.mod_lt _ hN_pos) hN_le
  have hancbig_pos : 0 < ancbig := by omega
  have hnat_pos : 0 < nat := by omega
  have h_native : Gate.applyNat g (encodeDataZeroAnc bits nat x)
      = encodeDataZeroAnc bits nat (c * x % N) :=
    windowedModNEncodeGate_apply w bits numWin N c cinv x hw hbits hb1 hN_pos hN2 hx hcinv hinv
  have hagree : ∀ i, i < nat_dim →
      encodeDataZeroAnc bits ancbig x i = encodeDataZeroAnc bits nat x i := by
    intro i hi
    by_cases hib : i < bits
    · rw [encodeDataZeroAnc_data hx2 hib, encodeDataZeroAnc_data hx2 hib]
    · have hj : i - bits < nat := by omega
      have hjbig : i - bits < ancbig := by omega
      have hieq : i = bits + (i - bits) := by omega
      rw [hieq, encodeDataZeroAnc_anc hx2 hjbig, encodeDataZeroAnc_anc hx2 hj]
  have hcongr : ∀ p, p < nat_dim →
      Gate.applyNat g (encodeDataZeroAnc bits ancbig x) p
        = Gate.applyNat g (encodeDataZeroAnc bits nat x) p :=
    Gate.applyNat_congr the_wt _ _ hagree
  apply eq_encodeDataZeroAnc_of_data_anc_oob hancbig_pos hcx2
  · intro i hi
    have hi' : i < nat_dim := by omega
    rw [hcongr i hi', h_native, encodeDataZeroAnc_data hcx2 hi]
  · intro j hj
    by_cases hjn : j < nat
    · have hp : bits + j < nat_dim := by omega
      rw [hcongr (bits + j) hp, h_native, encodeDataZeroAnc_anc hcx2 hjn]
    · have hp : nat_dim ≤ bits + j := by omega
      rw [Gate.applyNat_oob the_wt _ hp]
      exact encodeDataZeroAnc_anc hx2 hj
  · intro i hi
    have hp : nat_dim ≤ i := by omega
    rw [Gate.applyNat_oob the_wt _ hp]
    exact encodeDataZeroAnc_oob hancbig_pos hi

/-- **The `encodeDataZeroAnc`-round-trip multiplier at ANY padded ancilla width `ancBig ≥ 2w+2bits+3`.**
    The single generic construction shared by the gcMul (`gcAnc`) and controlled (`cGcAnc`) paths. -/
noncomputable def windowedPaddedRevEncode (w bits numWin N ancBig : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hb1 : 1 ≤ bits)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits) (hpad : 2 * w + 2 * bits + 3 ≤ ancBig) :
    EncodeRoundTripModMul N bits ancBig where
  gate := fun c => windowedModNEncodeGate w bits N numWin (c % N) (modInv N c)
  wellTyped := fun c =>
    Gate.WellTyped.mono
      (windowedModNEncodeGate_wellTyped w bits N numWin (c % N) (modInv N c) hw hbits)
      (by omega)
  roundTrip := by
    intro c x hx hc
    have hN_pos : 0 < N := by omega
    obtain ⟨h_lt, h_inv⟩ := modInv_spec N c hN_pos hc
    have h_inv' : (c % N) * modInv N c % N = 1 := by rw [Nat.mod_mul_mod]; exact h_inv
    show Gate.applyNat (windowedModNEncodeGate w bits N numWin (c % N) (modInv N c))
        (encodeDataZeroAnc bits ancBig x)
      = encodeDataZeroAnc bits ancBig ((c * x) % N)
    rw [windowedModNEncodeGate_apply_anc w bits numWin N (c % N) (modInv N c) x
          ancBig hw hbits hb1 hN_pos hN2 hx h_lt h_inv' hpad, Nat.mod_mul_mod]

/-- **The verified reversible family at ANY padded ancilla width `ancBig ≥ 2w+2bits+3`** — carries the
    Shor success bound and supplies the arithmetic-derived `ModMulImpl`.  Concrete padded
    `windowedModNEncodeGate` — NO free oracle. -/
noncomputable def windowedPaddedRevFamily (w bits numWin N a ainv0 ancBig : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hb1 : 1 ≤ bits)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits) (h_inv0 : a * ainv0 % N = 1)
    (hpad : 2 * w + 2 * bits + 3 ≤ ancBig) :
    VerifiedShor.VerifiedModMulFamily a N bits ancBig :=
  (windowedPaddedRevEncode w bits numWin N ancBig hw hbits hb1 hN1 hN2 hpad).toVerifiedModMulFamily
    a (by omega) ainv0 hN1 h_inv0

end FormalRV.Shor.WindowedPaddedRevFamily

-- ✅ the GENERIC padded reversible ModMul family (shared by the gcMul + controlled/routed paths;
--    padded `windowedModNEncodeGate` via `EncodeRoundTripModMul.toVerifiedModMulFamily`; NO Audit
--    dependency, NO free oracle):
#verify_clean FormalRV.Shor.WindowedPaddedRevFamily.windowedModNEncodeGate_apply_anc
#verify_clean FormalRV.Shor.WindowedPaddedRevFamily.windowedPaddedRevEncode
#verify_clean FormalRV.Shor.WindowedPaddedRevFamily.windowedPaddedRevFamily
