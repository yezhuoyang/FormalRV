# Textbook Shor: the inputs of the resource study

[Resource findings](../README.md) · [Paper guide](../../README.md)

Two inputs decide every figure of the study: the execution point (which number is factored) and the
machine. Both are files; nothing is built into the compiler or the VM.

## The execution point: `rsa2048.inputs`

| Name | Value | Why |
|---|---|---|
| `N` | the 2,048-bit RSA challenge modulus | the same `N` as Gidney–Ekerå's [`execution.inputs`](../../../GidneyEkera2021/Resource/Inputs/RuntimeGap/execution.inputs) |
| `m` | 4,096 | the program's precondition `BasicSetting` asks N² < 2^m ≤ 2·N² |
| `bits` | 2,049 | the precondition `CircuitSizing` asks 2·N ≤ 2^bits |
| `a`, `ainv` | 3 and 3⁻¹ mod N | Gidney–Ekerå's `g` and `gInv`; `a·ainv mod N = 1` and `a mod N ≠ 1` as the precondition asks |
| `rec` | 12,295 | the least value the precondition allows, m + 4·bits + 3 |
| `tSynth`, `synthAnc`, `synthBits` | Gidney–Ekerå's three rotation tables, extended with zeros to 4,100 entries | the cost of each synthesized rotation of the inverse Fourier transform; entries past depth 32 are zero in both studies (the synthesis pass leaves deeper rotations empty) |

The program's register is `m + rec` = 16,391 logical qubits. Of these, at most 12,299 are touched: the
4,096 exponent qubits, the 8,199 qubits of the modular multiplier (4·bits + 3) and 4 scratch qubits of the
controlled gates. The other 4,092 are the band the source reserves for measurement records. They are
declared as data, so the compiler keeps them alive like the rest. That excess is a choice of our source,
not a requirement of the algorithm.

## The machines

**The paper's title machine** is Gidney–Ekerå's
[`paper_title.machine`](../../../GidneyEkera2021/Resource/Inputs/RuntimeGap/paper_title.machine), used here
unchanged and not copied: 12,276 tiles of the distance-27 surface code, 19,248,768 qubits, 28 factories.

**`register_tiles.machine`** is the title machine with one more tile for each logical qubit that Textbook
Shor keeps beyond Gidney–Ekerå's 9,493: 16,391 − 9,493 = 6,898 tiles. Every added tile brings what a tile of
the title machine has. Nothing else changes: the factories, every time, the reaction time, the decoder
model and the routing rows are the title machine's.

| Field | Per tile | Title machine | `register_tiles.machine` |
|---|---:|---:|---:|
| Tiles | | 12,276 | 19,174 |
| Qubits | 1,568 | 19,248,768 | 30,064,832 |
| Decoders | 1 | 12,276 | 19,174 |
| Gates in flight | 728 | 8,936,928 | 13,958,672 |
| Classical bandwidth, bits/µs | 1,456 | 17,873,856 | 27,917,344 |
| Ancilla bandwidth, qubits/µs | 2,912 | 35,747,712 | 55,834,688 |
| Routing bandwidth, qubits/µs | | 1,862,784 | 1,862,784 |
| Factories | | 28 | 28 |

Why this rule. Keeping one idle logical qubit alive takes one decoder, 704 gates in flight, 1,456 bits/µs
and 2,912 ancilla qubits/µs of the machine. A tile supplies at least that. So after the register is paid
for, the program on `register_tiles.machine` has the spare capacity that Gidney–Ekerå's program has on the
title machine, and a difference in run time between the two is a difference between the algorithms, not
between the machines. The rule is ours; another rule is another machine file.

## Checks on these inputs

| Check | Result |
|---|---|
| The carried preconditions of the code-level stage at this point (`check_qec_requires Textbook.qec --inputs rsa2048.inputs`) | 101 hold, 0 fail, 6 not decidable by the tool: they bound the proof model's dimension `dim`, which no input binds |
| md5 of `rsa2048.inputs` | `12bf2b8b36906c8b3089c809b2589e06` |
| md5 of `register_tiles.machine` | `2bad79222db8db9c0a135e2c9b710952` |
| md5 of the title machine | `74ad0daf8d61e82952a965770563eca9` |
