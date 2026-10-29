# Semiclassical readout for GE2021 and Cain–Xu: prototype and hand-off (2026-10-17)

Status: **not to be installed (owner decision, 2026-10-17).** "I don't think we should implement
semi classical QFT, because author use coherent QFT to analyze, and this should be a gap we determine."
GE2021 and Cain–Xu keep their coherent inverse QFT (`gIdealIQFT`/`gIdealIQFTRead`, `cxIQFT`/`cxIQFTRead`);
its |T> requests (25,606,545 for GE2021; 22,843,467 declared and 25,606,545 walked for Cain–Xu) and their
share of the location budget are a determined gap, reported as such. The prototype below only measures
how much of that gap the readout choice explains. Of the installation plan, phase 1 is installed and
stays (`6dc9ea16`: the shared `use` libraries, through which Pinnacle now gets the Gidney 2025 gadgets
it borrowed, with an identical Gidney 2025 verdict); phases 2–4 are not to be done.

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
   checked: the bridge is `FormalRV/QParamSpec/Basis/Readout/AdaptiveReadout.lean` (`kern`,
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

## Installation plan (2026-10-17)

No gadget is copied. The prototype copied eight Gidney 2025 gadgets into each program and wrote
two near-identical readout gadgets; the installed version shares them through `use` libraries.
`use` splices a library ahead of the using file (`Progc.expand_uses`, Lean
`Core/SourceLoad.expandUses`), so the library's gadgets come first in every user's gadget
environment and a proof stated over the library's environment applies to every user by
definitional equality: the pattern of `CorpusArithResourceModAddChain` §0 for `gidney.prog`.

1. **Libraries, Gidney 2025 unchanged in behaviour** (installed 2026-10-17).
   - `FormalRV/Arithmetic/MeasuredAdder/measured_adder.prog`: Gidney 2025's measured no-carry adder
     (`gidneyAddNoCarry`, `gidneyForward`, `gidneyForwardProp`, `gidneyFirst`, `gidneyInterior`,
     `gidneyLast`, `finalCxCascade`, `gidneyMeasInteriorRev`, `gidneyMeasFirstRev`, with their specs) and
     the header block they need (`map id`, `bit`, `cliffAdd`, `flip` … `relCls`), moved unchanged.
     `Gidney2025.prog` keeps `gidneyAddMeasured`, `gidneyMeasReverse`, `gidneyMeasLastRev` and the
     `vMLast`, `vRevSeg` their specs use: the library is exactly the subset Pinnacle borrows.
   - `FormalRV/Arithmetic/PhaseGradient/phase_gradient.prog`: `use`s the adder library; `params top`,
     `map shift`, `gGradientPrep`, `gQftStage`, `gQftMeasure` and the definitions their specs use,
     moved unchanged.
   - `use` lines name repository-root paths (`use FormalRV/Arithmetic/PhaseGradient/phase_gradient.prog`):
     both readers try the path beside the file, then from the root, and Pinnacle includes
     `Gidney2025.prog`'s header member, where a path relative to the stage would not resolve.
   - `Gidney2025.prog` `use`s `phase_gradient.prog`. Its `.qppm` keeps every gadget and spec block byte for
     byte; the order of blocks, of the derived `NL_`/`NT_` definitions and of `params` moves, and in the cold
     `.qec` the generated parameter names and the order of summands. The cold `.qec` (`c537e62f`) and the
     listing (`435ce8a5`), regenerated by their recorded commands, get the same VM verdict
     (574,585,943,241,604 ns, 1,053,667 qubits, the same location counts and compiler-check counts),
     checked on a mirror before installing; the root `.qec` and `Resource/Inputs/Paper/gadgets.sysspec`
     (the same 58 contracts, reordered) follow.
   - Pinnacle (owner's ruling 2026-10-17): its 24 includes of the moved members go (they come through
     `Gidney2025.prog`'s header, which becomes the last header it includes: `Progc.expand_uses` splits the
     joined text once, at its first body line, so a header after the libraries' gadgets would land in the
     body). Its gadget set is unchanged; `Pinnacle.qppm`, regenerated by the committed
     `prepare_mapped_qppm`, differs only in the order of `params` and in the names of generated loop
     variables (every block equal after renaming `mapLocal*`); `Resource/Reports/ArtifactIdentity.json`
     follows. `Resource/QEC/LogicalPaulis.json` (in flight, untracked) still names the old `.qppm` md5.
   - The Lean rows read gadgets by name through `Core/SourceLoad.expandUses`; the bindings of the Gidney
     2025 and Pinnacle targets are refreshed (`scripts/build/build_hoare.py`) and rebuilt.
2. **No new readout gadget.** GE2021 and Cain–Xu read their two exponent windows the way Gidney 2025
   reads its two registers: `gGradientPrep`, then `gQftMeasure` once per window, the second window's
   records after the first window's adder scratch. The prototype's per-program gadgets are not
   installed. The rows of the library gadgets are not proved again: they are moved from Gidney 2025's
   checked rows by `QParamSpec/Hoare/DefinitionTransport` (`parsedCall_transport`), as Cain–Xu
   already moves fifteen GE2021 rows (`CainXu2026/Semantic/FullState/Shared/Transport.lean`). The
   readout's distance to the exact Fourier transform is Gidney 2025's
   `Readout/Fourier/QftReadPhaseBanded` (`readout_fourier_distLe`, `two_readout_dist`, generic in the
   widths); the top composition follows `Gidney2025/Semantic/Composition/Success/TopReadoutGap`
   (`readoutGap_of_top`, `AdaptiveReadout.sqrt_classMass_sub_le`): the root of the success mass
   loses at most `2π(nA + ehL)/2^g`, about `4.4·10⁻⁶` at `g = 32`.
3. **GE2021 and Cain–Xu use it.** `GE2021.shared.prog` and `CainXu2026.prog` `use`
   `phase_gradient.prog` (their own `map id` and `bit` then come from the library, and they set
   `top`), and lose `gIdealIQFT`/`gIdealIQFTRead` and `cxIQFT`/`cxIQFTRead`; `gExpAllMeasure`,
   `cxExpMeasure` and the success event stay. Bit order: GE2021's register holds the exponent `e`
   (`physT`), and its ideal readout's kernel is `ω(-rev(e)·v, 2^w)` (`ChainIdealIQFT` §6), which is
   `gQftMeasure`'s kernel on the bit-reversed register. Each window is therefore read as
   `gQftMeasure(...) @ rev(expWire, w)`, with a reversing index map in the library header,
   `map rev(b, w)(i) = if i < b then i else if i < b + w then 2*b + w - 1 - i else i` (conditional
   maps exist: `Examples/Pinnacle`'s `pnPair`). The callee reads `rev(e)`, and its register ends
   holding the frequency word in the caller's natural order, which the kept measurement records. The
   kernel's sign gives `-v` for `v`; the event is symmetric under negating both words (`Recoverable`
   bounds `|arg|`, and `L_j`, `L_{-j}` are reflections of each other). Their `.qppm`/`.qec` are
   regenerated; the Lean files that name the coherent readout (32 GE2021, 16 Cain–Xu) move to the
   transported rows and the top compositions.
4. **System.** GE2021's paper point recompiled and VM-validated; Cain–Xu's listing recompiled and
   VM-validated alone (about 4 h, 30 GB); `StochasticSuccess.lean` counts, the ResourceVC tables.

Not in scope and recorded: `FormalRV/Examples/MeasAdder/{MeasAdder,MeasAdderLegacy}.prog` keep
their own copies of the measured adder, and `RippleCarryAdder/gidney.prog`'s `gidFirst`,
`gidInterior`, `gidForwardProp` equal the library's forward part.

## Reproduce

The prototype scratch was deleted once the owner decided (2026-10-17). It is the edit described in
*The prototype*: `gGradientPrep` and the semiclassical readout gadget in place of the coherent inverse QFT
and the separate measurement, compiled by `progc` and `prepare_qec` with the recorded options. Counts:
`export_hierarchy --state-counts ARTIFACT INPUTS`.

## Owners

No installation, so no agreement is needed. The shared libraries of phase 1 are recorded in
`docs/codemap/areas.json` (Adders; Phase-gradient readout library).
