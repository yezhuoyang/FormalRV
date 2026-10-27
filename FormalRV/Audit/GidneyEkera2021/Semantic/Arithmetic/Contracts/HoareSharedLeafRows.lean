import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Multiplication.MulConst
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.CxCascade
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeFamily
import FormalRV.QParamSpec.Hoare.Basis.BasisToCoherent
import FormalRV.QParamSpec.Hoare.ActionOfCellStep
import FormalRV.QParamSpec.Hoare.Cells
import FormalRV.QParamSpec.GateLocality

/-! GE2021's SHARED-FILE COHERENT LEAF ROWS FROM THEIR GATES.  `GE2021.shared.prog` states its
arithmetic rows coherently, `Σ x < 2^n . Σ y < 2^n . α(x + 2^n·y) * (|x⟩ ⊗ |y⟩ …)`, with a packed
amplitude; none of them is statement-identical to the proved Gidney2025 or CainXu2026 twins, so
each is proved here from the classical action of its lowered gate through the reverse bridge
(`coherent_blockAt_of_gate_vectors`).  This module holds the LEAF rows (no callees):
`cPrepConst` (an X fold) and `cxCascade` (a CNOT cascade at any strides). -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace FormalRV.Audit.GidneyEkera2021.SharedLeafRows

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisCascade
open FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisForget
open FormalRV.Shor.Program.GateLang FormalRV.Framework FormalRV.Arithmetic
open FormalRV.QParam (elabAt)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geDefs geGadgets cPrepConst_lower
  cxCascade_lower)
open FormalRV.Audit.Gidney2025.SemanticProof (ccEnc ccEnc_step)
open FormalRV.Audit.Gidney2025.HoareCascadeFamily (packed packed_values)

/-! ## §1 `cPrepConst`: the X fold and its classical action -/

/-! ## §2 `cPrepConst`: the parsed row, its wires, the fold's action on its basis states -/

/-! ## §3 `cxCascade`: the parsed row at any strides, from the cascade's classical action -/

/-- the row's geometry -/
structure CCGeom (dim n cB cS tB tS : Nat) : Prop where
  cS_pos : 0 < cS
  tS_pos : 0 < tS
  fit : ∀ i, i < n → cB + cS * i < dim ∧ tB + tS * i < dim
  sep : ∀ i j, i < n → j < n → cB + cS * i ≠ tB + tS * j

end FormalRV.Audit.GidneyEkera2021.SharedLeafRows
