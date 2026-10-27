import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Contracts.HoareSharedLeafRows
import FormalRV.QParamSpec.Hoare.Coherent.CoherentCells
import FormalRV.QParamSpec.Hoare.FiniteFamilyWriter

/-!
# Context bindings for the shared GE2021 `accYSwapG` row

This module is organised to read GE2021's `accYSwapG` row from its `cxCascade` row: GE2021's shared file
states both rows as double Σ-kets over `x, y < 2^n`, so neither `HoareSwapContracts.block_of_chain` nor
the Gidney2025 and CainXu2026 cascade readings apply. It defines `SWCtx`, the binding of the swap row's
parameter names (`dim`, `bits`, `aBase`, `aStride`, `yBase`, `yStride`) in a context, kept under a new
amplitude by `SWCtx.amps`, and `SharedLeafRows.CCGeom.symm`, which exchanges the two registers of a
cascade geometry.

## Scope

The sections for the cascade row at a Dirac amplitude, the cascade's classical action, the swap's
composition (§1–§5) and the parsed swap row and call (§7) hold no declarations in this module.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace FormalRV.Audit.GidneyEkera2021.SharedSwapRow

open scoped BigOperators
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisCascade
open FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisForget
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (sum_toVec)
open FormalRV.Shor.Program.GateLang FormalRV.Framework FormalRV.Arithmetic
open FormalRV.QParam (elabAt)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geDefs geGadgets accYSwapG_lower)
open FormalRV.Audit.GidneyEkera2021.SharedLeafRows

/-! ## §1 The GE2021 cascade row at a Dirac amplitude: the pair `(x, y)` -/

/-! ## §2 Cells, the state on them, and the row's wires -/

theorem _root_.FormalRV.Audit.GidneyEkera2021.SharedLeafRows.CCGeom.symm
    {dim n cB cS tB tS : Nat} (G : CCGeom dim n cB cS tB tS) :
    CCGeom dim n tB tS cB cS :=
  ⟨G.tS_pos, G.cS_pos, fun i hi => ⟨(G.fit i hi).2, (G.fit i hi).1⟩,
    fun i j hi hj he => G.sep j i hj hi he.symm⟩

/-! ## §3 The GE2021 cascade ROW read at the basis input `(x, y)` -/

/-! ## §4 The cascade's classical action, FROM the row's cell step -/

/-! ## §5 The swap gate and its action, from three cascade rows -/

/-! ## §6 The parsed GE2021 `accYSwapG` row: pins, context, geometry, states -/

structure SWCtx (c : Ctx) (dim bits aB aS yB yS : Nat) : Prop where
  dim : c.lookupVar "dim" = (dim : ℂ)
  bits : c.lookupVar "bits" = (bits : ℂ)
  aB : c.lookupVar "aBase" = (aB : ℂ)
  aS : c.lookupVar "aStride" = (aS : ℂ)
  yB : c.lookupVar "yBase" = (yB : ℂ)
  yS : c.lookupVar "yStride" = (yS : ℂ)

theorem SWCtx.amps {c : Ctx} {dim bits aB aS yB yS : Nat} (h : SWCtx c dim bits aB aS yB yS)
    (g : ℕ → ℂ) : SWCtx { c with amps := ("α", g) :: c.amps } dim bits aB aS yB yS :=
  ⟨h.dim, h.bits, h.aB, h.aS, h.yB, h.yS⟩

/-! ## §7 The GE2021 `accYSwapG` row and its parsed call -/

end FormalRV.Audit.GidneyEkera2021.SharedSwapRow
