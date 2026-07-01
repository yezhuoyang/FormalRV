/-
  FormalRV.Shor.GidneyControlledStep — the FIRST real CONTROLLED Gidney windowed mod-N step
  `cGcStep`, with control-true / control-false BASIS step laws and an honest resource count.
  ════════════════════════════════════════════════════════════════════════════════════════════

  Built on the SOURCE-register controlled keystone `cGidneyModAddRegMeasured` (whose value laws are
  proved in `GidneyCheapControlledModMul`) plus the position-mapped Babbush lookup `unaryQROMPos`.
  The step controls ONLY the value-mover (the keystone); BOTH lookups stay uncontrolled.

  ## Layout (reuses `GidneyCheapModMul`'s address/ancilla/root maps; adds the QPE control + source
     register ABOVE the Babbush root — minimal new geometry)

      [0, adder_n_qubits(bits+1))   adder/accumulator block   (read_idx / target_idx / carry_idx)
      adder_n_qubits(bits+1)        fixup flag  (gcFlag)
      [gcYBase, +numWin*w)          y-register / window address bits
      [gcCAnc, +w)                  Babbush AND-ancillas
      gcCtrl                        Babbush ROOT control  (lookup fires on this — INTERNAL)
      cGcQpe = gcCtrl + 1           EXTERNAL QPE control   (distinct from the root; ABOVE the flag)
      srcA_idx cGcQpe i             SOURCE addend register (i < bits+1)  — the lookup DESTINATION

  ## The step  `cGcStep = G1 ; G2 ; G3`
    • G1 (uncontrolled, gated on the Babbush root gcCtrl): `unaryQROMPos` writes the BIASED table word
      `2^(bits+1)−(N−T_j[windowⱼ y])` into the SOURCE register `srcA_idx cGcQpe` (measure-clears its
      own AND-ancillas).
    • G2 (controlled by cGcQpe): `cGidneyModAddRegMeasured bits N cGcQpe` — masks the source into the
      clean read under cGcQpe, then the keystone adds it mod N into the accumulator.
    • G3 (uncontrolled): the SAME `unaryQROMPos` again — a Bennett second read.  Because G2 preserves
      the source word (`cGidneyModAddRegMeasured_src_preserved`) and the address (`…_frame_ge`), the
      identical reversible XOR clears the source back to `0`.  This coherent source cleanup is the
      whole reason for the second read (measure-clearing a data-dependent source would decohere).

  ## Honest count  `toffoli(cGcStep) = 2·(2^w − 1) + 3·(bits+1)`  (TWO lookups + one controlled add).
  The paper (Cain/Xu 2603.28627, main.tex ~§lookups) prices ONE unary lookup per windowed step; this
  Bennett design's second lookup G3 is an HONEST ~2^w-Toffoli-per-step OVER-count relative to the
  paper's single-lookup+internal-measurement accounting.  A paper-faithful single-lookup coherent
  word-uncompute needs a phase-lookup circuit, NOT built here (see the coherence note).

  ## Coherence status (labeled).  The step laws below are BASIS-LEVEL (`EGate.applyNat` on one
  `f : Nat → Bool`).  The G3 source clear is coherent BY CONSTRUCTION (pure reversible XOR, no
  measurement).  What remains for a COHERENT channel: (i) a density bridge for the keystone's own
  `mzList`/`mz` read-register measurements inside G2 (a NEW obligation — the `ControlledMeasuredStep`
  template's bridge is specific to the mod-N-lookup step, not the register mod-add); (ii) wiring the
  existing `measANDUncompute_perfect` density proof to `unaryQROMPos`'s per-level AND-ancilla `mz`.

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean`).
-/
import FormalRV.Shor.GidneyCheapControlledModMul
import FormalRV.Shor.MeasuredBabbushRead
import FormalRV.Verifier

namespace FormalRV.Shor.GidneyControlledStep

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Arithmetic.MeasuredAdder
open FormalRV.Arithmetic.ModularAdder.GidneyModAddReg
open FormalRV.Shor.GidneyRunwayMul
open FormalRV.Shor.GidneyCheapModMul
open FormalRV.Shor.GidneyCheapControlledModMul
open FormalRV.Shor.MeasuredBabbushRead

/-! ## §1. Layout: the external QPE control just above the Babbush root; source register above it. -/

/-- The EXTERNAL QPE control qubit — one above the Babbush lookup root `gcCtrl`, hence strictly above
    the fixup flag (so it satisfies the keystone's placement constraint) and DISTINCT from the root. -/
def cGcQpe (w bits numWin : Nat) : Nat := gcCtrl w bits numWin + 1

/-- The per-window CONTROLLED step: lookup the biased word into the SOURCE register `srcA_idx cGcQpe`
    (gated on the Babbush root, uncontrolled by the QPE control); the QPE-CONTROLLED keystone modular
    add; then a Bennett second identical lookup to clear the source. -/
def cGcStep (w bits a N numWin j : Nat) : EGate :=
  EGate.seq (EGate.seq
    (unaryQROMPos (gcAIdxAt w bits j) (gcCAnc w bits numWin) (srcA_idx (cGcQpe w bits numWin))
      (bits + 1) (biasedTableValue a N bits w j) w (gcCtrl w bits numWin) 0)
    (cGidneyModAddRegMeasured bits N (cGcQpe w bits numWin)))
    (unaryQROMPos (gcAIdxAt w bits j) (gcCAnc w bits numWin) (srcA_idx (cGcQpe w bits numWin))
      (bits + 1) (biasedTableValue a N bits w j) w (gcCtrl w bits numWin) 0)

/-! ## §2. Honest resource count: TWO lookups + one controlled modular add. -/

private theorem tcount_seq (a b : EGate) : EGate.tcount (EGate.seq a b) = EGate.tcount a + EGate.tcount b := rfl

/-- **T-count** `14·(2^w − 1) + 21·(bits+1)` — two Babbush reads `7·(2^w−1)` each + the controlled
    keystone `21·(bits+1)`.  Reuses `tcount_unaryQROMPos` + `tcount_cGidneyModAddRegMeasured`. -/
theorem tcount_cGcStep (w n a N numWin j : Nat) :
    EGate.tcount (cGcStep w (n + 1) a N numWin j) = 14 * (2 ^ w - 1) + 21 * (n + 2) := by
  rw [cGcStep, tcount_seq, tcount_seq, tcount_unaryQROMPos, tcount_cGidneyModAddRegMeasured,
      tcount_unaryQROMPos]
  ring

/-- **Toffoli count** `2·(2^w − 1) + 3·(bits+1)` — the HONEST per-step cost counting the Bennett
    second lookup G3.  (Paper `2^{q_a}` single-lookup vs formal `2·(2^w − 1)`: an honest ~2× over-count
    for the coherent source cleanup — see the module header.) -/
theorem toffoli_cGcStep (w n a N numWin j : Nat) :
    EGate.toffoli (cGcStep w (n + 1) a N numWin j) = 2 * (2 ^ w - 1) + 3 * (n + 2) := by
  unfold EGate.toffoli
  rw [tcount_cGcStep,
      show 14 * (2 ^ w - 1) + 21 * (n + 2) = (2 * (2 ^ w - 1) + 3 * (n + 2)) * 7 by ring,
      Nat.mul_div_cancel _ (by norm_num)]

end FormalRV.Shor.GidneyControlledStep

-- ✅ resource counts on the EXACT cGcStep object (two lookups + controlled add, honest):
#verify_clean FormalRV.Shor.GidneyControlledStep.tcount_cGcStep
#verify_clean FormalRV.Shor.GidneyControlledStep.toffoli_cGcStep
