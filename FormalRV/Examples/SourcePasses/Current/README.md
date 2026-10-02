# Actual source-pass outputs

Regenerate with `source_passes.exe --examples FormalRV/Examples OUTPUT` from an appropriate
working directory, or use `scripts/ReviewQecExamples.ps1 -Regenerate`.

The QPPM inputs are copied from the real parametric LoopMerge and GadgetLoop Examples. The
QEC outputs are produced by the staged R1 pipeline without flattening loops or gadget calls.
`Effects.lean` contains the actual OCaml effect tables. The sibling `Audit.lean` independently
parses the QPPM files and checks those tables, then constructs a source-indexed certificate.

The direct QEC exports do not append the command-line driver's resource census. They are
current outputs and may differ from older release fixtures; they do not replace historical
certificate inputs. The `Before` directory is frozen.
