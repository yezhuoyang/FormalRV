import FormalRV.Arithmetic.BitReverseVal
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Preparation.Coset
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent
import FormalRV.QParamSpec.Congr.DefEnvCongr

/-!
# Full-state row of the `copyWindowTo` leaf: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Preparation.CopyWindow` that read no
program: `CWGeom`, `cwBinds`. CainXu2026 and GidneyEkera2021 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Preparation.CopyWindow` keeps the rows that read
`GE2021.prog`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## The `copyWindowTo` leaf under its full-state row

The leaf's `CX` trips copy window `j` of the exponent register onto the address register. Its row
keeps the source's recursive `copyWindow` define; the proposed table has the same text for the
five names it reaches, so its value is the canonical table's. -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang FormalRV.Arithmetic
open FormalRV.QParamSpec.QParamSpec.DefCongr (DefAgreeOn DefClosedOn evalF_defEnv_congr)
open FormalRV.QParam (elabAt unrollAsc)

/-! ### The leaf's word arithmetic -/

structure CWGeom (dim w yBase j addrBase : Nat) : Prop where
  hw : 0 < w
  hdisj : ∀ i, i < w → ∀ i2, i2 < w → yBase + j * w + i ≠ addrBase + i2
  hsrc : yBase + j * w + w ≤ dim
  htgt : addrBase + w ≤ dim

/-! ### The row -/

abbrev cwBinds (dim w yBase j addrBase : Nat) : List (String × Nat) :=
  [("dim", dim), ("w", w), ("yBase", yBase), ("j", j), ("addrBase", addrBase)]

end GEFullStatePilot
