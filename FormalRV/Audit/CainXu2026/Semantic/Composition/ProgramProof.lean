import FormalRV.QParamSpec.Basis.Rail
import FormalRV.QParamSpec.QParam.QParamFromProg
import FormalRV.QParamSpec.FromProg

/-!
# Checked source bindings for the Cain–Xu program

This module binds `CainXu2026.prog` and its declared specification blocks in
`FormalRV.Audit.CainXu2026.ProgramProof`: `cxGadgets` (the gadget environment, by `prog_env`), `cxProgC`
(the program body, by `prog_def`), `cxDefs` (the `define` table) and one `qparmspec_def` constant per spec
block, from the top row `cxTopReq` through the QCLA family to the GE2021 scaffolding the program keeps.
These constants are parsed data, not semantic correctness certificates. The resource lane and the Hoare
program target import this module.

## Refreshing the parse

Lake does not track the elaborators' reads of the `.prog` source. After changing it, run
`python3 scripts/build/build_hoare.py` from the repository root; the Hoare program target imports this
module, so the refresh covers this binding and its consumers.
-/

namespace FormalRV.Audit.CainXu2026.ProgramProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail

/-! ## §1 The program and spec halves, from the file -/

prog_env cxGadgets from "FormalRV/Audit/CainXu2026/CainXu2026.prog"
prog_def cxProgC from "FormalRV/Audit/CainXu2026/CainXu2026.prog"
qparmspec_defs cxDefs from "FormalRV/Audit/CainXu2026/CainXu2026.prog"

/-! ## §2 THE BLOCKS — the program, then the QCLA family, then the GE2021 scaffolding it keeps -/

qparmspec_def cxTopReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "cainxu2026"

qparmspec_def cxInitGReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "qclaInitG"
qparmspec_def cxInitPReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "qclaInitP"
qparmspec_def cxCarryReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "qclaCarry"
qparmspec_def cxCarryInvReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "qclaCarryInv"
qparmspec_def cxSumOutReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "qclaSumOut"
qparmspec_def cxSumInReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "qclaSumIn"
qparmspec_def cxNotBReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "qclaNotB"
qparmspec_def cxComputeReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "qclaCompute"
qparmspec_def cxComputeInvReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "qclaComputeInv"
qparmspec_def cxOutOfPlaceReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "qclaOutOfPlace"
qparmspec_def cxInPlaceReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "qclaInPlace"
qparmspec_def cxInPlaceStdReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "qclaInPlaceStd"
qparmspec_def cxOutOfPlaceStdReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "qclaOutOfPlaceStd"
qparmspec_def cxPieceAddReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "qclaPieceAdd"
qparmspec_def cxRunwayAddReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "qclaRunwayAdd"
qparmspec_def cxPieceAddCReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "qclaPieceAddC"
qparmspec_def cxRunwayAddCReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "qclaRunwayAddC"

qparmspec_def cxHadamardsReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "hadamards"
qparmspec_def cxMAJReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "cuccaroMAJ"
qparmspec_def cxUMAReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "cuccaroUMA"
qparmspec_def cxRelocAdderReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "relocAdder"
qparmspec_def cxPrepMaskedReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "cPrepMasked"
qparmspec_def cxPrepConstReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "cPrepConst"
qparmspec_def cxMulInPlaceConstReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "mulInPlaceConst"
qparmspec_def cxCosetPrepReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "cosetPrepFromZero"
qparmspec_def cxExpMeasureReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "cxExpMeasure"

/-! ## §3 The pins

These are `rfl` against the PARSE, so a drifting `.prog` moves them.  That is the point: the
alternative is a Lean file that keeps compiling while the program it claims to be about has
changed underneath it. -/

end FormalRV.Audit.CainXu2026.ProgramProof

-- reparse-2026-08-29
