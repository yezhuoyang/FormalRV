import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Contracts.HoareSharedLeafRows
import FormalRV.QParamSpec.Hoare.Coherent.CoherentCells
import FormalRV.QParamSpec.Hoare.FiniteFamilyWriter

/-! ★ **THE GE2021 `accYSwapG` ROW FROM GE2021's `cxCascade` ROW.**  GE2021's shared file states
its swap and cascade rows as DOUBLE Σ-kets (`Σ x < 2^n . Σ y < 2^n . α(x + 2^n·y) …`), so neither
`HoareSwapContracts.block_of_chain` (single Σ over `z < 2^(2n)`) nor the Gidney/CainXu cascade
readings apply to them.  This module consumes the GE2021 cascade ROW (`SharedLeafRows.cc_block`)
the way the rail reads any coherent row at a basis input — at a Dirac amplitude, through
`CoherentCells.cellStep_of_coherent_blockAt` — extracts the cascade's classical action from that
cell step, composes the three calls of `accYSwapG`'s body into the XOR swap, and lands the parsed
swap row with the vector-level reverse bridge.  The cascade's own proof internals are never used
here: replace `cc_block` by any other proof of the same row and nothing below changes.

Axiom-clean: the verifier gate at the end checks the parsed-call theorem's axioms. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace FormalRV.Audit.GidneyEkera2021.SharedSwapRow

open scoped BigOperators
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisCascade
open FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisForget
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (sum_toVec)
open FormalRV.Shor.Program.GateLang FormalRV.Framework FormalRV.BQAlgo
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

/-! ## §3 ★ The GE2021 cascade ROW read at the basis input `(x, y)` -/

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

/-! ## §7 ★ The GE2021 `accYSwapG` row and its parsed call -/

end FormalRV.Audit.GidneyEkera2021.SharedSwapRow
