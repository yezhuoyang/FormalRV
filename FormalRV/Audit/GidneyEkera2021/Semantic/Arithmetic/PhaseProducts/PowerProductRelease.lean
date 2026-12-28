import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.PowerProduct
import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Chain
import FormalRV.Examples.Lookup.SegCohLowering
import FormalRV.QParamSpec.Basis.CZBasis
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.PowerProductRelease

/-!
# The `powerProductRelease` block: lowering, word and parse

The block `powerProductRelease` of `GE2021.prog`, over the gadget with record band
`c: cb + 2^k - k - 1`, uncomputes `powerProduct`: the `2^k`-wide power-product tree is measured away
and the address band comes back untouched, at the cost of `2^k - k - 1` uniform record bits. Its
`assumes` is not a state the caller prepares from `|0⟩` but the tree `powerProduct` left behind.
This module proves that GE2021's parse of the body is the shared body `ppRelBody`
(`pprBody_eq_ppRelBody`), whose lowering is in
`SharedGadgets/Semantic/Arithmetic/PhaseProducts/PPReleaseLowering`, and that the parsed `assumes`
expression evaluates to the power-product word `ppWordN` of
`SharedGadgets/Semantic/Arithmetic/PhaseProducts/PowerProductRelease` (`ppr_word_value`).

## The block

    spec powerProductRelease:
      ∀ a < 2^k .
        requires  addrBase + k ≤ ppBase  ∧  ppBase + 2^k ≤ dim
                  ∧  ppBase + 2^k ≤ cb
        assumes   {{ |a⟩_q[addrBase, addrBase + k)
                     ⊗ |(Σ S < 2^k . ppSpec(k, a, S)*2^S)⟩_q[ppBase, ppBase + 2^k) }}
        ensures   {{ |a⟩_q[addrBase, addrBase + k)
                     ⊗ |0⟩_q[ppBase, ppBase + 2^k) }}
        outcomes  none
        resource  { toffoli: 0, t: 0, clifford: cliffPPRelease(k),
                    rot: 0, meas: measPPRelease(k) }

## No `0 < k` in the `requires`

The `requires` carries no `0 < k` on purpose: the circuit is correct at `k = 0` (both loops are
empty and the trailing `X` clears the single wire holding the empty product), and the caller
`ge2021Unlookup` cannot discharge `0 < halfLo(w)` at `w = 1`. So the release's action on the product
band is `relAct_clears_pp_at_every_k` rather than Gidney2025's `relAct_clears_pp`, which assumes
`0 < a`.

## Scope

The sections for the row itself (§R4), its anti-vacuity witness (§R5) and the `resource` line (§R6)
hold no declarations in this module. §R6 records that `powerProductRelease_elab_cost` prices the
artifact's own call at `ppReleaseCost k`.

Its declarations that read no program are in
`FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.PowerProductRelease`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open FormalRV.QParamSpec
open FormalRV.QParamSpec.Meaning
open FormalRV.QParam.GateLang

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.Audit.SharedGadgets.SemanticProof
open FormalRV.Core
open FormalRV.Core.BaseCom
open FormalRV.QParam (elabAt)
open FormalRV.Audit.GidneyEkera2021.ResourceProof (pprBody)
open FormalRV.Audit.SharedGadgets.PPRelease (ppRelBody relCellCirc relInnerCirc relOuterCirc
  relUndoCirc ancE slotE czCtlE czTgtE relInnerCell relInnerBlk relMeasPhase relUndo ppReleaseCom
  wsum relW lamCZ slot_spelling toBaseCom_unrollAsc_lt MxLC_ppRelease relBandWidth relInnerAct
  relUndoAll relUndoAct)
open FormalRV.Audit.Shared.PPRelease (actFold)
open FormalRV.Examples.Lookup.SegCohLowering
  (toBaseCom_seq_some toBaseCom_CX toBaseCom_H toBaseCom_X toBaseCom_measure toBaseCom_cif)
open FormalRV.QParamSpec.BasisCZ (toBaseCom_cz)
open FormalRV.QParamSpec.BasisRail (toBaseCom_unrollAsc)

/-! ## §R0 The block, bound — the artifact, never a draft and never a hand-built `SpecBlock` -/

/-- GE2021's parse of the body (`pprBody`, pinned in
`FormalRV/Audit/GidneyEkera2021/Resource/Logical/Gadgets/Chain.lean`) is the shared body
`ppRelBody`, so the shared lowering `rel_body_lower` applies to it. -/
theorem pprBody_eq_ppRelBody (K A P CB : GExpr) : pprBody K A P CB = ppRelBody K A P CB := rfl

/-! ## §R3 The parse, pinned -/

open FormalRV.QParamSpec.BasisRail (pureOf)
open FormalRV.QParamSpec.BasisRail
  (valN_var valN_pow valN_sub valN_toN valN_sum writer_proj_support writerCells strideWires
  wires_range_q writeBits_stride_at writeBits_stride_off)
open FormalRV.Audit.SharedGadgets.LookupPP (relAct FixesOn_relAct relAct_clears_pp update_read_eq
  writerCells_rangeAt_mem writerCells_rangeConst_mem notMem_strideWires)
open FormalRV.Examples.MeasAdder (specTriple_of_basis_mixture bandMix_support bandMix_conjT)
open FormalRV.Examples.MeasAdder.Spec (bandMix)

/-- the `assumes` expression, evaluated. -/
theorem ppr_word_value (F : Nat) (cx : Ctx) (k a : Nat)
    (hkl : cx.lookupVar "k" = ((k : Nat) : ℂ))
    (hal : cx.lookupVar "a" = ((a : Nat) : ℂ)) :
    SExpr.evalF geDefs (F + 2) cx pprWordE = ((ppWordN a k : Nat) : ℂ) :=
  pprWord_value geDefs ge_bit_lookup ge_ppSpec_lookup F cx k a hkl hal

open FormalRV.Audit.GidneyEkera2021.ResourceProof
  (ppReleaseCost powerProductRelease_elab_cost cliffPPRelease_value_gen measPPRelease_value_gen)

end FormalRV.Audit.GidneyEkera2021.SemanticProof

#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.pprBody_eq_ppRelBody
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_word_value
#verify_clean FormalRV.Audit.SharedGadgets.SemanticProof.relAct_clears_pp_at_every_k
