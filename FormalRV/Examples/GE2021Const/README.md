# GE2021Const: loading a constant into distance-27 blocks

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

`cPrepConst` is a gadget of the [GE2021](../../Audit/GidneyEkera2021/README.md) program. It XORs a classical
constant into a register, that is, it flips the qubits where the constant has a 1:

```
for 0 <= i < n:
  for 0 <= rv_g0 < cst/2^i%2:
    frame X[LogicData[rv_database + addBase + i][0]]
  for 0 <= rv_e0 < 1 - cst/2^i%2:
    skip
```

The inner loops run once or not at all: they are the "if" and the "else" for bit `i`. The code is the
distance-27 surface code with 27 × 27 = 729 physical qubits per block, where a logical X acts on 27 qubits. The
machine is [`input.machine`](../../Audit/Resource/PaperInputs/components/GE2021Surface27/input.machine) of the
paper inputs, with 40 ns for a frame update.

## The result by hand

The witness is `addBase=0, cst=5, n=3, dataBlocks=3`.

- **Qubits.** Three data blocks take 3 × 729 = 2,187 qubits. The gadget allocates none.
- **Time.** The constant 5 is 101 in binary. Bits 0 and 2 give frame updates at 0 ns and 80 ns, and the last
  ends at 120 ns.

| Peak | Completion |
| ---: | ---: |
| 2,187 qubits | 120 ns |

The schedule is not claimed to be the shortest.

## Check

The two VMs disagree on this listing:

```sh
python3 -m ftq_vm run-sysprog FormalRV/Examples/GE2021Const/cPrepConst.sysprog
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/GE2021Const/cPrepConst.sysprog --json --validate-resources
```

The Python VM admits it with the figures above. The resource VM refuses it with `GADGET_BUDGET`. It charges a
gadget the whole range of data qubits between the first and the last one it touches, `data[0]` to `data[2160]`,
which is 2,161 qubits. The contract of `cPrepConst` declares only the qubits that a frame acts on,
`n * 27 = 81`.

No Lean module checks the files of this folder. Other gadgets of the same program are in
[GE2021Readout](../GE2021Readout/README.md) and [GE2021Masked](../GE2021Masked/README.md).
[RoutingLadder](../RoutingLadder/README.md) and [SizedDecode](../SizedDecode/README.md) show routing and
decoding within the limits of the machine.
