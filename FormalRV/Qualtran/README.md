# Qualtran data bridge

This folder mirrors selected external parameter and signature data in Lean. It is a data adapter, not a semantic verification of Qualtran or an independent hardware model.

## A small example

The stored value `cycle_time_us_tenths = 4` means 0.4 µs = 400 ns. A proof that a record contains 4 checks the transcription, not whether that latency describes an actual device.

The presets below are repository assumptions. They do not describe the current capabilities or defaults of every external Qualtran release.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [Bridge.lean](Bridge.lean)
