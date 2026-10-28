# GE2021 execution-input and initial-data audit

This is a historical negative test of the saved source/layout and inputs. Later source repairs and the paper-root listing have different contracts; the failures below are not a current whole-paper verdict.

[Current GE2021 findings](../../../../GidneyEkera2021/Resource/README.md) · [Input history](../README.md)

<details>
<summary>Recorded experiment and reproduction details</summary>

**Result: the selected paper values do not satisfy the authored entry contract,
and the complete compiled SysProg fails its initial-data capacity check.**
This is a negative result about the current transcription/layout. It is not a
refutation of the paper, a complete execution, or a formal proof.

The [machine-readable audit](../../../../GidneyEkera2021/Resource/Reports/EXECUTION_INPUT_AUDIT.json)
binds the paper's original ancillary estimator, current authored source,
historical complete compilation, explicit partial inputs and independent OCaml
VM by hashes. The generated program files are unchanged.

## The missing inputs cannot simply be filled in

The paper's `eh_rsa` function gives `ehM=1023`, `ehL=1003`, and 3029 exponent
bits for RSA-2048. Its first exponent register therefore has 2026 bits. The
existing selected profile uses windows of five, padding 38, runway separation
1024, and piece length 1062. Checking these against `spec ge2021Ideal` finds:

| Authored requirement | Selected values | Result |
|---|---|---|
| `gSep = bits` | 1024 versus 2048 | False |
| `pieceLen = bits` | 1062 versus 2048 | False |
| `nA % wExp = 0` | 2026 % 5 = 1 | False |
| `numMults*wExp - nA = ehL` | 606*5 - 2026 = 1004, versus 1003 | False |
| `N*2^cm <= 2^bits` | Every 2048-bit N gives a product at least 2^2085, exceeding 2^2048 | False |

The source uses `bits` in both storage and arithmetic contracts; calling a
2010-bit modulus an RSA-2048 input would not resolve this. Rounding the exponent
register split also changes the algorithm's inputs and requires justification.
The conditional logical theorem does not establish that this paper point meets
its preconditions.

## Complete SysProg capacity rejection

The source's `ge2021Layout` inequalities determine these minimum placements at
the existing profile, starting at the smallest natural base, zero:

| Region/base | Minimum logical position |
|---|---:|
| pBase | 0 |
| wBase | 4,250 |
| addrZone | 8,500 |
| accBase | 44,200 |
| addBase | 46,248 |
| expWire | 48,297 |
| recBase | 51,327 |
| ctrl | 54,357 |

Each address zone occupies 84 logical positions, and the current source reserves
425 separate zones. The complete generated SysProg declares initial data width
`(ctrl + 1)*729`. At this minimum placement, the independent VM reports:

```text
QUBIT_CAPACITY: initial data qubits 39626982 exceed machine capacity 20000000
```

This is **19,626,982 data qubits over capacity**, before ancillas and factory
workspace. It is stronger than the earlier single-path 25,967,709-qubit necessary
bound because it uses all the authored layout inequalities. Neither number is
a full-program peak upper bound or runtime result.

[`minimum_layout.inputs`](minimum_layout.inputs) is deliberately partial. It
contains only the existing scale parameters and these derived layout values;
it supplies no guessed modulus, group generator, lookup table or synthesis
table. It is **not an admitted execution witness**: the entry-contract conflicts
above remain. The VM may reject a known over-capacity initial register with
partial inputs, but it still requires every declared scalar before admitting
any execution. Unknown widths, bad bindings and in-capacity partial inputs
retain witness refusal.

The program used here is the unchanged 681,075,103-byte historical public OCaml
SysProg, SHA-256 `b91a5716f665bb52869764acf8e193859a74f1a391a7de758dc100da09fa3286`.
Its QEC remains the same repeatable distance-27 candidate. System compilation
was not rerun for this necessary rejection; the receipt identifies the original
compiler. The VM parsed that complete artifact and rejected initial data before
executing its body. No quantum or classical outcome semantics were validated.

## Reproduction and next repair

The checker that wrote these receipts,
`FormalRV/Audit/GidneyEkera2021/Resource/Tools/check_execution_inputs.py`, ran once and is no longer
in the tree; `git show
565dc7fad:FormalRV/Audit/GidneyEkera2021/Resource/Tools/check_execution_inputs.py` recovers it.

The next repair is the authored paper instance: separate modulus and padded
storage widths, justify window boundaries, and implement the paper's reused
lookup workspace with corresponding contracts. Only after those changes should
the full lookup/synthesis inputs and downstream compilation be regenerated.
Merely supplying the remaining scalar values cannot fix this result.

</details>
