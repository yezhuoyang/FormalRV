# Figures of the root README

[FormalRV](../../README.md) · [Documentation guide](../README.md) · [MeasureReset example](../../FormalRV/Examples/MeasureReset/README.md)

The root README's figures, drawn in LaTeX with the paper's notation: structure and assertion words in blue,
gates and system calls in teal, registers in purple, proved checks in green and open items in red. The
rendered files are committed so that GitHub shows them; `build.sh` regenerates all of them from `src/`.

| File | Shows | Source |
|---|---|---|
| `pipeline.gif` | The measure-and-reset gadget through the four layers, the proof or check at each step, then the audits | `src/pipeline.tex` |
| `design.svg` | The four languages, the compiler, Lean, the explicit machine and the VM | `src/design.tex` |
| `results.svg` | Each audited paper's claim against FormalRV's System-level bound | `src/results.tex` |
| `layer-1-prog.svg` … `layer-4-sysprog.svg` | One page per layer: the text, a circuit of it, and what checks it | `src/layers.tex` |
| `logo.svg` | The FormalRV mark | The mark of [formalrv.org](https://formalrv.org) (`assets/mark.svg`) |
| `film-q-day.jpg`, `film-get-involved.jpg` | The two home-page films, linked from the README | Each film's poster frame on formalrv.org at 960 px, with a play mark and the film's length |

`src/frvkit.tex` holds the colours, the listing language and the circuit primitives; `src/frvlayers.tex`
the page parts and the four diagrams that `layers.tex` and `pipeline.tex` share.

## Where the content comes from

- Program text (`src/code/`): `mz-prog.txt`, `mz-spec-prog.txt`, `mz-qppm.txt` and `mz-spec-qppm.txt` are
  the members of [`primer.prog`](../../FormalRV/Examples/Primer/primer.prog) and
  [`primer.qppm`](../../FormalRV/Examples/Primer/primer.qppm), with line breaks added and three outcome
  bounds of the `.qppm` specification elided. `reset-qec-*.txt` and `reset-sysprog.txt` are the compiler's
  output on [`MeasureReset/reset.prog`](../../FormalRV/Examples/MeasureReset/reset.prog) (commands in that
  folder's README), with one line broken and the gadget `surfaceRound`, the machine and a zero-trip
  maintenance loop elided. The timeline in `layer-4-sysprog.svg` is drawn to scale from that listing, and
  the VM figures are its `RESOURCE_VALIDATED` report.
- Theorem names: `mz_correct` (`FormalRV/Examples/Primer/Proof/LadderAndReleaseRows.lean`),
  `mz_specCostOK` (`Primer/Resource.lean`), `artifact_is_compilation` (`Primer/MzCompilerCertificate.lean`),
  `mz_transport` (`Primer/SpecTargets.lean`), `mz_ppmSpecSat_at_cb_succ` (`Primer/MzPPMSpecSat.lean`),
  `surgeryBlock_measures` (`FormalRV/Compile/Passes/SurgeryTemplate.lean`).
- Audit figures (`results.svg`, the last animation frame): the System-level expected-time bounds of record
  of the FormalRV paper (Table I), the same values as the
  [audit index](../../FormalRV/Audit/README.md). When a value of record changes, edit `src/results.tex`
  and the last frame of `src/pipeline.tex`, then rebuild.

## Rebuild

Needs TeX Live (`latex`, `pdflatex`, `dvisvgm`), Ghostscript and ImageMagick 7 (`magick`):

```sh
docs/readme-figures/build.sh
```

The script works in a temporary directory and writes only the seven files above. To look at an SVG the
way a browser draws it on macOS: `qlmanage -t -s 1600 -o /tmp docs/readme-figures/design.svg`.
