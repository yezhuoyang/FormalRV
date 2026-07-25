/-
  FormalRV.Shor.GidneyControlledRevFamily — the verified reversible modular-multiplier family at the
  CONTROLLED ancilla width `cGcAnc w bits = 4·bits + w + 9`.
  ════════════════════════════════════════════════════════════════════════════════════════════

  The routed QPE-controlled stage (`GidneyRoutedStage.routedStageAt`) works over a wider work register
  than the uncontrolled Gidney path — width `cGcAnc = 4·bits+w+9` (it hosts the local control + source
  register) instead of `gcAnc = 3·bits+w+7`.  A named measured-QPE factoring transport at that width
  needs a REVERSIBLE `VerifiedModMulFamily` there to supply the arithmetic-derived `ModMulImpl` (NOT a
  free oracle).  This module builds it by INSTANTIATING the shared generic padding API
  (`WindowedPaddedRevFamily`, an Audit-free module) at `ancBig := cGcAnc w bits`:

    `cGcRevEncode  : EncodeRoundTripModMul N bits (cGcAnc w bits)`   (`windowedPaddedRevEncode`)
    `cGcRevFamily  : VerifiedModMulFamily a N bits (cGcAnc w bits)`  (`windowedPaddedRevFamily`)

  The only anc-specific fact is the padding width bound `2·w + 2·bits + 3 ≤ cGcAnc w bits`, discharged
  from `numWin·w = bits ⟹ w ≤ bits` (the reusable `WindowedPaddedRevFamily.w_le_bits`).  NO free
  `ModMulImpl`, NO arbitrary oracle, NO `FormalRV.Audit.*` dependency — `cGcRevFamily.family` is the
  concrete padded `windowedModNEncodeGate`.

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean`).
-/
import FormalRV.Shor.WindowedPaddedRevFamily
import FormalRV.Shor.GidneyControlledAncWidth
import FormalRV.Verifier

namespace FormalRV.Shor.GidneyControlledRevFamily

open FormalRV.Framework (Gate)
open FormalRV.SQIRPort
open FormalRV.BQAlgo
open FormalRV.BQAlgo.WindowedShorConnection
open VerifiedShor
open FormalRV.Shor.WindowedPaddedRevFamily
open FormalRV.Shor.GidneyControlledInPlace

/-- The native padding budget `2w+2bits+3` fits inside the CONTROLLED width `cGcAnc = 4bits+w+9`
    (from `w ≤ bits`). -/
private theorem native_le_cGcAnc {w bits numWin : Nat} (hbits : numWin * w = bits) (hb1 : 1 ≤ bits) :
    2 * w + 2 * bits + 3 ≤ cGcAnc w bits := by
  have hwb := w_le_bits hbits hb1
  show 2 * w + 2 * bits + 3 ≤ 4 * bits + w + 9
  omega

/-- **The `encodeDataZeroAnc`-round-trip multiplier at the CONTROLLED ancilla width `cGcAnc w bits`.**
    The shared generic padding (`windowedPaddedRevEncode`) instantiated at `ancBig := cGcAnc w bits`. -/
noncomputable def cGcRevEncode (w bits numWin N : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hb1 : 1 ≤ bits)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits) :
    EncodeRoundTripModMul N bits (cGcAnc w bits) :=
  windowedPaddedRevEncode w bits numWin N (cGcAnc w bits) hw hbits hb1 hN1 hN2
    (native_le_cGcAnc hbits hb1)

/-- **★ THE VERIFIED REVERSIBLE FAMILY AT THE CONTROLLED WIDTH `cGcAnc w bits` ★** — carries the Shor
    success bound and supplies the arithmetic-derived `ModMulImpl` for a `cGcAnc`-width measured-QPE
    transport.  Concrete padded `windowedModNEncodeGate` — NO free oracle. -/
noncomputable def cGcRevFamily (w bits numWin N a ainv0 : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hb1 : 1 ≤ bits)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits) (h_inv0 : a * ainv0 % N = 1) :
    VerifiedShor.VerifiedModMulFamily a N bits (cGcAnc w bits) :=
  windowedPaddedRevFamily w bits numWin N a ainv0 (cGcAnc w bits) hw hbits hb1 hN1 hN2 h_inv0
    (native_le_cGcAnc hbits hb1)

end FormalRV.Shor.GidneyControlledRevFamily

-- ✅ the verified reversible ModMul family at the CONTROLLED ancilla width `cGcAnc w bits` — the shared
--    generic padding (`WindowedPaddedRevFamily`) instantiated at `cGcAnc`; NO Audit dependency, NO
--    free oracle:
#verify_clean FormalRV.Shor.GidneyControlledRevFamily.cGcRevEncode
#verify_clean FormalRV.Shor.GidneyControlledRevFamily.cGcRevFamily
