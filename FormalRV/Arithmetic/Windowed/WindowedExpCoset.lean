/-
  FormalRV.Shor.WindowedCircuit — WindowedExpCoset: weld the EXPONENT-REGISTER-SELECTED mod-2^bits windowed
  modular-exponentiation circuit `windowedExpInPlaceQ` to the COSET representation (GE2021's optimized path;
  main.tex l.535–602, l.1007–1020: coset arithmetic + exponent qubits in the lookup address).

  Reuse-only bridge (no new arithmetic stack):
    • `windowedExpInPlaceQ_correct_cuccaro` — the ACTUAL syntactic gate `windowedExpInPlaceQ cuccaroAdder …`
      (built from per-window `expWindowInPlaceOf`, which reads the exponent register through the combined
      lookup address — the multiplier is NOT baked in) maps the clean input to
      `ExpReady … (g^e·y % 2^bits) e`.
    • `WindowedCoset.cosetRep_of_modProduct` — under no-wrap `g^e·y < 2^bits`, `(g^e·y) % 2^bits` is a coset
      representative of `g^e·y`; a one-line `Nat.mul_mod` congruence retargets it to `g^e·x` when `y` is a
      coset rep of `x`.

  This is the GE2021-faithful selected round-fold in the coset representation: exponent-register-selected,
  mod-2^bits (non-modular adders on the coset), with the mod-N value carried by the coset readout.  It does
  NOT bake `e` into the gate.  Kernel-clean: no sorry / new axioms / native_decide.
-/
import FormalRV.Arithmetic.Windowed.WindowedExpInPlaceQ
import FormalRV.Arithmetic.Windowed.WindowedCoset
import FormalRV.Arithmetic.Windowed.WindowedExpBounded
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.WindowedCircuit

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCoset (IsCosetRep cosetRep_of_modProduct)

/-- **★ Exponent-register-selected windowed modexp, welded to the coset representation.**  On the clean
    input encoding coset representative `y` (of `x` mod `N`) and classical exponent `e`, the ACTUAL gate
    `windowedExpInPlaceQ cuccaroAdder …` (exponent-register-selected; `e` is NOT baked in) returns
    `ExpReady … (g^e·y % 2^bits) e`, and that in-place y-value is a coset representative (mod `N`) of
    `g^e·x` — under the no-wrap budget `g^e·y < 2^bits`.

    Pure reuse: `windowedExpInPlaceQ_correct_cuccaro` (the mod-2^bits selected fold) + `cosetRep_of_modProduct`
    (the coset rep of the product) + a `Nat.mul_mod` coset-congruence retarget (`g^e·y ≡ g^e·x` since
    `y ≡ x` mod `N`). -/
theorem windowedExpInPlaceQ_coset_cuccaro
    (wE wM bits numWin numExpWin g ginv y e N x : Nat)
    (hwM : 0 < wM) (hbits : numWin * wM = bits) (hy : y < 2 ^ bits)
    (he : e < (2 ^ wE) ^ numExpWin) (hg : g * ginv % 2 ^ bits = 1)
    (hcoset : IsCosetRep bits N y x)
    (hnowrap : g ^ e * y < 2 ^ bits) :
    ExpReady cuccaroAdder wE wM bits numWin numExpWin (g ^ e * y % 2 ^ bits) e
        (Gate.applyNat
          (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin)
          (expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e))
      ∧ IsCosetRep bits N (g ^ e * y % 2 ^ bits) (g ^ e * x) := by
  refine ⟨windowedExpInPlaceQ_correct_cuccaro wE wM bits numWin numExpWin g ginv y e
    hwM hbits hy he hg, ?_⟩
  have hval : IsCosetRep bits N ((g ^ e * y) % 2 ^ bits) (g ^ e * y) :=
    cosetRep_of_modProduct bits N (g ^ e) y hnowrap
  have hcong : (g ^ e * y) % N = (g ^ e * x) % N := by
    rw [Nat.mul_mod, hcoset.1, ← Nat.mul_mod]
  exact ⟨hval.1.trans hcong, hval.2⟩

/-- **★ FRAMED coset-welded selected windowed modexp (Cuccaro).**  On ANY global state `F` agreeing with
    the canonical input `expMulInputOf … y e` on the footprint `[0, expTopIdx+1)` (with `y` a coset rep of
    `x`), applying the ACTUAL gate `windowedExpInPlaceQ cuccaroAdder …`:
      • below the footprint agrees with the canonical output;
      • at/above the footprint PRESERVES every wire (arbitrary external live registers survive, incl. a
        second exponent block);
      • the canonical output is `ExpReady … (g^e·y % 2^bits) e` whose y-value is a coset rep (mod `N`) of
        `g^e·x` (under no-wrap).
    Combines `windowedExpInPlaceQ_correct_framed_cuccaro` (locality/frame) with
    `windowedExpInPlaceQ_coset_cuccaro` (value + coset).  Still `Gate.applyNat`-level (not `uc_eval`). -/
theorem windowedExpInPlaceQ_coset_framed_cuccaro
    (wE wM bits numWin numExpWin g ginv y e N x : Nat)
    (hwM : 0 < wM) (hbits : numWin * wM = bits) (hb1 : 1 ≤ bits) (hy : y < 2 ^ bits)
    (he : e < (2 ^ wE) ^ numExpWin) (hg : g * ginv % 2 ^ bits = 1)
    (hcoset : IsCosetRep bits N y x) (hnowrap : g ^ e * y < 2 ^ bits)
    (F : Nat → Bool)
    (hagree : ∀ p, p < expTopIdx wE wM bits numWin numExpWin + 1 →
      F p = expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e p) :
    (∀ p, p < expTopIdx wE wM bits numWin numExpWin + 1 →
        Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin) F p
          = Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin)
              (expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e) p)
      ∧ (∀ p, expTopIdx wE wM bits numWin numExpWin + 1 ≤ p →
        Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin) F p = F p)
      ∧ ExpReady cuccaroAdder wE wM bits numWin numExpWin (g ^ e * y % 2 ^ bits) e
          (Gate.applyNat (windowedExpInPlaceQ cuccaroAdder wE wM bits numWin g ginv numExpWin)
            (expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e))
      ∧ IsCosetRep bits N (g ^ e * y % 2 ^ bits) (g ^ e * x) := by
  have hwEM : 1 ≤ wE + wM := by omega
  obtain ⟨hbelow, habove⟩ := windowedExpInPlaceQ_correct_framed_cuccaro wE wM bits numWin numExpWin
    g ginv y e hwEM hb1 hbits F hagree
  obtain ⟨hER, hCR⟩ := windowedExpInPlaceQ_coset_cuccaro wE wM bits numWin numExpWin g ginv y e N x
    hwM hbits hy he hg hcoset hnowrap
  exact ⟨hbelow, habove, hER, hCR⟩

#verify_clean FormalRV.Shor.WindowedCircuit.windowedExpInPlaceQ_coset_cuccaro
#verify_clean FormalRV.Shor.WindowedCircuit.windowedExpInPlaceQ_coset_framed_cuccaro

end FormalRV.Shor.WindowedCircuit
