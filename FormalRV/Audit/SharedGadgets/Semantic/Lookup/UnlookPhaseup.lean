import FormalRV.Audit.Semantic.Shared.Readout.Outcomes.DeterministicOutcomes
import FormalRV.Audit.SharedGadgets.Resource.Logical.Gadgets.Chain
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.MaskedPhaseFlips
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.PPReleaseCell

/-!
# `ge2021UnlookPhaseup`'s parsed body, and the masked-phase helpers other papers share: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.UnlookPhaseup` that read no program:
`phCell`, `phLoop`, `posOf`, `tripOff`. Beverland2022, CainXu2026, GidneyEkera2021 and Zhou2025 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.UnlookPhaseup` keeps the rows that read `GE2021.prog`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCZ
open FormalRV.QParamSpec.BasisAsc
open FormalRV.QParam (elabAt)
open FormalRV.Examples.MeasAdder (MxLC)
open FormalRV.Examples.MeasAdder.Spec (bandMix mxInto_chan_mixture Frames)
open FormalRV.Audit.Gidney2025.PPRelease (actFold Frames_update_false)
open FormalRV.QParamSpec.MeasFrame (trace_bandMix)
open Matrix

/-! ## §2 One trip, as an `MxLC`. -/

noncomputable def phCell (dim : Nat) (msk : Nat → Nat → Bool)
    (q ppLow ppHigh nL nH r : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H q))
    (Com.useq (Com.meas q (Com.embedU (BaseUCom.X r)) Com.cskip)
      (Com.meas r (Com.useq (mpfCom dim msk ppLow ppHigh nL nH) (Com.embedU (BaseUCom.X q)))
        Com.cskip))

/-! ## §3 The loop — one record bit per trip, the position wire cleared. -/

noncomputable def phLoop (dim : Nat) (msk : Nat → Nat → Nat → Bool) (pos : Nat → Nat)
    (ppLow ppHigh nL nH cb W : Nat) : BaseCom dim :=
  (List.range W).foldl
    (fun acc i => Com.useq acc (phCell dim (msk i) (pos i) ppLow ppHigh nL nH (cb + i)))
    Com.cskip

open FormalRV.Examples.Lookup.SegCohLowering
  (toBaseCom_seq_some toBaseCom_H toBaseCom_X toBaseCom_measure toBaseCom_cif)

/-! ## §5 The phaseup body, as parsed -/

/-- the position wire of trip `i` — the file's own `posWire(...)`. -/
def posOf (pb ps sl ss : Nat) (i : Nat) : Nat := pb + ss * (i / sl) + ps * (i % sl)

/-- the mask offset of trip `i` — the call's third argument, verbatim. -/
def tripOff (Wv kL tv : Nat) (i : Nat) : Nat := tv * (Wv * 2 ^ kL) + i * 2 ^ kL

end FormalRV.Audit.GidneyEkera2021.SemanticProof
