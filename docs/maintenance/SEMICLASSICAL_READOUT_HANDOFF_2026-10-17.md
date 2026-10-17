# Semiclassical readout for GE2021 and Cain–Xu: prototype and hand-off (2026-10-17)

Status: **prototype compiled, not installed.** The audit programs under
`FormalRV/Audit/{GidneyEkera2021,CainXu2026}` are unchanged. Installing needs the
owners listed at the end and the proofs listed below.

## Why

Both programs read the exponent registers out with a coherent windowed inverse QFT
(`gIdealIQFT`/`gIdealIQFTRead`, `cxIQFT`/`cxIQFTRead`): every controlled-phase rung
lowers to three synthesized rotations, `tSynth[d]` |T> states each. The QEC programs
therefore request 25,606,545 (GE2021) and 22,843,467 (Cain–Xu) |T> states for the
readout alone. A System listing walks the certified synthesis words instead of the declared
`tSynth`, which for Cain–Xu's paper point are not the words' counts: its listing walks
25,606,545, as GE2021's does (`docs/design/QEC_TO_SYS_PASSES.md` F83). At Cain–Xu's published |T> rate, 2·10⁻⁶, that is a location budget of
45.7: the printed shots line `E[N] <= 1/(exp(-Λ)·b)` then bounds the expected attempts by
about 4·10²¹ at the checked logical runtime, whatever the schedule
(ResourceVC Table III; `compiler/analysis/system_sensitivity/shot_count.ml`). Gidney–Ekerå
2021 itself uses a semiclassical inverse QFT (Sec. 2.3).

## The prototype

Gidney 2025 already reads its registers out semiclassically with a phase-gradient
register (`gQftMeasure`, `gGradientPrep`): the phase each bit needs from the bits
measured before it is added into a prepared gradient state by one adder, so the readout
costs Toffolis, and |T> states only for preparing the gradient once. The prototype
reuses that mechanism unchanged and adds one gadget per program, in the programs' own
index convention and record layout:

- `geSemiclassicalIQFT(base, wA, wB, gradBase, gb, cb)` (GE2021) and
  `cxSemiclassicalIQFT(base, recBase, wA, wB, gradBase, gb, cb)` (Cain–Xu): for each of the
  two IQFT windows (nA = 2026 and ehL = 1003 bits), bit p receives, from the bits measured
  before it in its window, record-guarded CNOTs into the gradient adder's input, one
  `gidneyAddNoCarry(gb)` into the gradient, the CNOTs again, then H, `measure ↦ c[cb + p]`
  and a record-guarded reset (Cain–Xu also copies a measured 1 into `recBase + p`, as
  `cxExpMeasure` does). The bits land in the records the recovery event reads; the adders'
  scratch records follow them, and the next records' base moves past the scratch.
- Copied from `Gidney2025.prog`: `gGradientPrep` (width renamed `gb`, since both programs
  have a parameter `g`), `gidneyAddNoCarry` and its callees (`finalCxCascade`,
  `gidneyForwardProp`, `gidneyFirst`, `gidneyInterior`, `gidneyMeasFirstRev`,
  `gidneyMeasInteriorRev`); `map shift(b)(i) = b + i`.
- `main`: a 96-qubit gradient register after the data register (`gb = 32`, the depth at
  which `tSynth` already truncates), `gGradientPrep(32, …)`, the new gadget in place of the
  coherent IQFT and the separate measurement.

Both prototypes compile through the production compilers. The same drivers reproduce the
installed artifacts byte for byte (`GE2021.qppm`, `GE2021.qec`, `CainXu2026.qppm`,
`CainXu2026.qec`), with the recorded `prepare_qec` options of
`GidneyEkera2021/Resource/Reports/GAP_AND_SENSITIVITY_2026_10_02.md` and
`CainXu2026/Resource/System/Full/README.md`.

| States at the paper point | GE2021 installed | GE2021 prototype | Cain–Xu installed | Cain–Xu prototype |
|---|---:|---:|---:|---:|
| `.qec` |T> requests | 25,606,545 | 2,849 | 22,843,467 | 2,539 |
| `.qec` CCZ-type requests | 2,714,641,288 | 2,714,735,125 | 11,078,678,128 | 11,078,771,965 |
| `.qppm` printed N_T | 9,250,335,097 | 9,224,843,400 | 11,154,714,595 | 11,131,985,666 |

At the published rates and the checked logical runtime, Cain–Xu's budget falls from
Λ ≈ 49.7 to ≈ 4.0 (about 57 expected attempts instead of 4·10²¹), and at the PPM-request
row from ≈ 52.7 to ≈ 7.0 (about 1,160 attempts); what remains is memory at 10⁻¹¹ per
block-cycle over months. GE2021's changes by less than 0.002.

## What installing needs

1. **The phase convention and bit order.** The prototype follows `gQftMeasure`'s mechanism
   with the programs' increasing bit order. That its records have the distribution of the
   coherent `giqftMat`-then-measure readout is a deferred-measurement statement, not yet
   checked: the bridge is `FormalRV/QParamSpec/Basis/AdaptiveReadout.lean` (`kern`,
   `kern_dist`, `fourierK`), or the deleted `FormalRV/QFT/SemiClassical/*` (recoverable from
   `d76de297^`, older semantics). With it, the recover-bound theorems
   (`TopRwRecover.rw_pure_selected_ge_recoverable`, Cain–Xu `HoareStraddledRecoverBound`)
   apply unchanged.
2. **Spec rows** (`.spec.prog`) for the new gadgets and the copied adder family (Gidney
   2025's rows carry over), the readout row replacing `gIdealIQFT`/`cxIQFT`, and the top
   composition (`rw_top_semantic`, Cain–Xu `FullState/Top`); `readBound`/`BitReadoutBudget`
   becomes the gradient preparation's synthesis budget plus the truncation at depth `gb`.
3. **Every stage regenerated** (`.qppm`, `.qec`, `.sysprog`) and the System listings
   compiled and VM-validated again; GE2021's paper point and its `StochasticSuccess.lean`
   counts move with them.

## Reproduce

Scratch, under the shot-count claim in `docs/codemap/owners.json`:
`compiler/_scratch/shot-count-20261017/{proto,proto_cx}` (sources, artifacts) and
`proto/driver/progc_proto.ml` (calls `Progc.compile_path` with the unit's own selection
rules). Counts: `export_hierarchy --state-counts ARTIFACT INPUTS`.

## Owners to agree

- formalrv-17: sole agent on `FormalRV/Audit/CainXu2026/**`.
- formalrv-53: `{GidneyEkera2021,CainXu2026}/Semantic/Compilation/**`, the `.prog → .qppm`
  compiler (`progc`, `ppmc`, `noise_count`).
- formalrv-47: GE2021/Cain–Xu `FullState` statements.
- The GE2021 sensitivity lane: `GE2021.sysprog`, `StochasticSuccess.lean`.
- Gidney 2025's readout rows are reused, not changed (formalrv-e1/cd/3d).
