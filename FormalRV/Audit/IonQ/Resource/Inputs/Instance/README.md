# The secp256k1 instance of `IonQ.prog`

[Machine inputs](../README.md) · [Resource findings](../../README.md) · [Paper guide](../../../README.md)

`secp256k1.inputs` (md5 `0ffdadec9dbdd21a8dd05297da9c93ad`) binds the program's parameters at the paper's
point. It is the `--point` of `prepare_qec` and of the staged compiler. `spec.args` (md5
`11c6f6ada683da471debeb47b29c5d12`) holds the same scalars as the `--specialize` arguments the stages
are specialised at.

## The point

| Parameter | Value | From |
|---|---:|---|
| `nb` | 256 | the field's bits |
| `cc`; `tcD0..4`, `tcE0..4` | `2^32 + 977`; 32, 10, 6, 4, 0 and signs 0, 0, 1, 0, 0 | `p = 2^256 − c` of secp256k1, `c` as signed binary digits `2^32 + 2^10 − 2^6 + 2^4 + 2^0` |
| `kappa`, `delta`, `rho`, `tauz` | 65, 32, 32, 32 | the approximate modular arithmetic's widths (paper, Appendix "Algorithms") |
| `gwid`, `hwid` | 65, 33 | the square-subtract's widths |
| `gG`, `gPad`, `gTr`, `gM`, `gFix` | 134, 37, 77, 346, 37 | the binary GCD: `3·gG = 402` steps, registers `min(258, 295 − ⌊1000k/1413⌋)` bits at step `k`, comparisons on the top 77 bits, the shared registers 346 qubits, the zero/`p` swap on the first 37 steps |
| `w0`, `wWin`, `nWin` | 18, 16, 28 | a first lookup of `2^18` entries, then 28 point additions with windows of 16 bits |
| `bSq`, `bRec`, `bRpl`, `bAff` | 196,608, 134,927, 180,096, 1,822,081 | the record budgets at the least values the top `requires` admits |
| `dlog`, `pGoodNum/pGoodDen` | 1, 553/1000 | the outcome clause: a good pair with the paper's mean probability before errors |

`tSynth`, `synthAnc` and `synthBits` are the tables of the certified Clifford+T words of a rotation of depth
`d` (Gidney2025's instance, `FormalRV/Audit/Gidney2025/Resource/Inputs/Instance/rsa2048.inputs`), padded
with zeros to 258 entries: the readout reads depth `d + 1` for `d ≤ nb`, and the certified tables are zero
beyond depth 32. The printed counts of `IonQ.qppm` read them.

## Reproduce

```sh
dune build --root compiler ./analysis/ionq_source/ionq_source_cases.exe
compiler/_build/default/analysis/ionq_source/ionq_source_cases.exe --point-inputs \
  FormalRV/Audit/Gidney2025/Resource/Inputs/Instance/rsa2048.inputs > OUT.inputs
compiler/_build/default/analysis/ionq_source/ionq_source_cases.exe --spec-args > OUT.args
cmp OUT.inputs FormalRV/Audit/IonQ/Resource/Inputs/Instance/secp256k1.inputs
cmp OUT.args FormalRV/Audit/IonQ/Resource/Inputs/Instance/spec.args
```

The same runner checks every conjunct of the program's top `requires` at these values (48 clauses,
[Validation](../../Reports/Validation.md)).
