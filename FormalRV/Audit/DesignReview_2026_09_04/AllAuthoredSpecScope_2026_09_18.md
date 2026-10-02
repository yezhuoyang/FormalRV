## Correction to census scope, 2026-09-18

The maintained parsers find 152 authored spec rows across the three audited sources,
including their `use` dependencies. The earlier 134-row census was restricted to
the designated programs' call graphs. Its implementation and consumption counts must
not be described as covering every authored spec. No row is removed from the goal.

The strict audit now lists all 152 rows. The 18 additional declarations
have unknown implementation/closure status pending the full census; this is not a claim
that their existing proofs are absent or false. This is an audit-scope correction, not
a paper defect, source transcription change or new proof milestone. Exact closure
counts remain uncertified, and no complete paper proof is closed.

Additional rows:

- GE2021: `mulInPlaceConst`, `holdCtrl`.

- CainXu2026: `qclaSumOut`, `qclaCompute`, `qclaOutOfPlace`, `qclaFanout`, `qclaFanoutInv`, `qclaMask`, `qclaCtrlInPlace`, `qclaInPlaceStd`, `qclaOutOfPlaceStd`, `qclaCtrlInPlaceStd`, `qclaPieceAdd`, `qclaRunwayAdd`, `mulInPlaceConst`.

- Gidney2025: `gidneyMeasReverse`, `gidneyMeasLastRev`, `gidneyModAddBack`.

Evidence: `tmp/all-authored-specs-20260918.json`; strict audit JSON and Markdown.
