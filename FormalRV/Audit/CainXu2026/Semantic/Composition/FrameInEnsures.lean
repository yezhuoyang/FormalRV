import FormalRV.QParamSpec.QParam.QParamFromProg
import FormalRV.QParamSpec.QParam.QParamMeaning
import FormalRV.Verifier.ProofGate

/-!
# Frames in `ensures`: the parsed `cxModExp` block

This module binds the parsed `cxModExp` block of `CainXu2026.prog` as `cxModExpReq`. Its two sections (§1,
the blocks speak through their state columns only; §2, anti-vacuity) state no theorem in this module.

## The frame is a postcondition

`program cainxu2026` calls `cxModExp` and `cxIQFT`; a caller can compose through these calls only if each
carries a spec. A frame needs no new column: "this band is unchanged" is written by naming the band in both
`assumes` and `ensures`, joined to the rest of the block with `⊗`, for example

  assumes  {{ |0⟩_q[anzBase, …) ⊗ |0⟩_q[addrZone, …) }}
  ensures  {{ |0⟩_q[anzBase, …) ⊗ |0⟩_q[addrZone, …) }}

`cxIQFT` takes the extra parameter names that spell `anzBase`, with its body unchanged, so its spec can say
what it leaves alone. `specTriple` constrains the bands an `ensures` names and is silent about the rest, so
a partial postcondition is sound, only weaker. `spec cxModExp` is the exact two-pass recurrence
(`geModState`) over an arbitrary amplitude family, and `spec cxIQFT` is GE2021's coherent `gIdealIQFT` row;
the frame over `anzBase`/`addrZone` follows from the spectator slice `|z⟩_q[0, expWire)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.FrameInEnsures

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning (Assertion.asWriter)

qparmspec_def cxModExpReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "cxModExp"
/-! ## §1  BOTH BLOCKS EXIST, AND BOTH SPEAK THROUGH THE STATE COLUMNS ONLY. -/

/-! ## §2  ANTI-VACUITY — the frame is not the empty assertion, and the two blocks differ. -/

end FormalRV.Audit.CainXu2026.FrameInEnsures
