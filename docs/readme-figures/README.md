# Figures of the root README

[FormalRV](../../README.md) · [Documentation guide](../README.md) · [MeasureReset example](../../FormalRV/Examples/MeasureReset/README.md)

The figures show what [formalrv.org](https://formalrv.org) shows: `build.mjs` opens the website in Chrome and
renders its drawings into this folder. The live views come from the documentation, or from a build of it
at the address `DOCS`. The rendered files are committed so that GitHub shows them.

| File | Shows | Taken from |
|---|---|---|
| `pipeline.gif` | The measure-and-reset example at each layer, what checks it, and the VM's verdict | The website's stored compilation of [`reset.prog`](../../FormalRV/Examples/MeasureReset/reset.prog) and its drawing code, laid out by `src/pipeline.html` |
| `design.png` | The four languages, their inputs and what checks each | The home page |
| `results.png` | The time of one run at each layer, for every audited paper | The [Gap page](https://formalrv.org/gap/) |
| `proof.gif` | The proof of teleportation, in Hoare logic and in Dirac notation | The [guide to proofs](https://yezhuoyang.github.io/FormalRV/guide/proofs.html) |
| `view-layers.png`, `view-compile.png`, `view-noise.png` | A `.qec` program, a compile step by step, and the places of faults | The [interactive views](https://yezhuoyang.github.io/FormalRV/start/views.html) |
| `view-agent.png` | An AI agent answers beside the noise view | A screenshot of JupyterLab with `formalrv` 0.2.0 |
| `logo-light.svg`, `logo-dark.svg` | The FormalRV wordmark, for a light and a dark page | The mark of the website with its name in Manrope, as outlines |
| `film-q-day.jpg`, `film-get-involved.jpg` | The two home-page films | Each film's poster frame at 960 px, with a play mark and the film's length |

## Rebuild

Needs Node 22 or later, Chrome and `ffmpeg`:

```sh
node docs/readme-figures/build.mjs            # all of them, or name one: pipeline, design, results, views
```

Run it after the website's drawings or results change. The green line under each layer of `pipeline.gif` is
written in `src/pipeline.html` and states what the [example's page](../../FormalRV/Examples/MeasureReset/README.md#what-checks-it)
lists as proved or checked. The audit values follow the [audit index](../../FormalRV/Audit/README.md).

## Files the paper reads

The paper's figure scripts read two parts of `src/`, so they keep their names:

- `src/code/`: `mz-*.txt` are the members of [`primer.prog`](../../FormalRV/Examples/Primer/primer.prog) and
  [`primer.qppm`](../../FormalRV/Examples/Primer/primer.qppm), with line breaks added and three outcome bounds of
  the `.qppm` specification elided. `reset-*.txt` are excerpts of the compiler's output on `reset.prog`, with one
  line broken and the gadget `surfaceRound`, the machine and a zero-trip maintenance loop elided.
- `src/frvkit.tex`: the colours and keyword classes of FormalRV listings, also those of the website and the
  Python package.
