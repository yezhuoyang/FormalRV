# Zhou 2025: machine and parameter inputs

[Back to resource findings](../README.md)

These inputs are the system listing's point for the paper's RSA-2048 estimate (Table II, Sec. IV.2),
[PaperPoint](../Reports/PaperPoint/)
([Validation.md](../Reports/Validation.md#system-listing-and-vm-verdict)):
the transversal architecture at `d = 27`, `w_exp = 3`, `w_mul = 4`, `r_sep = 96`, `r_pad = 43`, up
to 192 CCZ factories. The listing is compiled from the encoded stage with transversal logical
gates ([docs/design/TRANSVERSAL_GATES.md](../../../../../docs/design/TRANSVERSAL_GATES.md)). Atom
movement is not modelled: a move is the `route` system call, at a constant latency (owner decision
2026-10-18).

## `paper.inputs`

The parameter point of [Zhou2025.prog](../../Zhou2025.prog/sources), from its spec's `requires`
(`main.spec.prog`):

- `bits = 2048`, `cm = 43` (`r_pad`), `gSep = 96` (`r_sep`), `pieceLen = 139`, `wExp = 3`,
  `wMul = 4`, `W = 2048`, `tSize = 128`.
- `ehM = 1023`, `ehL = 1003`, `nA = 2026`: the Ekerå–Håstad exponent split of GE2021
  (`n_e = 3029`). The paper names the variant but not its exponent length (finding Z1).
- `numMults = numWin = 1010`, `numWinMul = 544`; `windowRecords = 2,382,720`,
  `readBase = 2,406,547,200`, `recSlots = 2,406,550,229`.
- The register bases `pBase = 0`, `wBase = 3080`, `outBase = 6160`, `addBase = 8251`,
  `addrZone = 9240`, `expWire = 9278`, `ctrl = 10,343`: 10,344 logical qubits.
- `N`, `g`, `gInv` and the rotation-synthesis tables are GE2021's execution inputs (the RSA-2048
  challenge modulus); `Ninv = N⁻¹ mod 2^(bits + cm)`.
- The lookup tables are declared by their bounds only (`T = bound[140,656,640, 0, N − 1]`,
  `Tbar = bound[2,304,517,488,640, 0, 65,535]`), as for GE2021: the VM checks resources, not table
  values.

## `paper.machine`

| Field | Value | Source |
|---|---|---|
| `gate1q_ns` | 1,000 | Table I: 1 µs gate time |
| `gate2q_ns` | 100,000 | **Assumption.** Sec. IV.2: the gates of a QEC cycle take "around 400 µs", movement-limited. Spread over the round's four CNOT layers, 100 µs each; Table I's 1 µs is the gate itself. A transversal CNOT is charged the same, after its route |
| `measure_ns` | 500,000 | Table I: 500 µs |
| `reset_ns` | 1,000 | **Assumption**: one gate time; not stated |
| `route_latency_ns` | 500,000 | Sec. IV.2: moving a code patch across one logical qubit takes "around 500 µs" (Eq. 1 gives 485 µs at 5,500 m/s²) |
| `decoder_latency_ns` | 1,000,000 | Sec. IV.2: 1 ms reaction time (Table I: 500 µs decoding) |
| `factories` | 192 | Table II: maximum factory number |
| `spec factory_ccz` | output 2,187 qubits (3 patches), workspace 29,160, latency 34 ms | **Assumption.** Sec. III.6 states the 8T→CCZ protocol, the cultivation volume (1.5 × 10⁴ qubit rounds per T) and that 8 cultivation copies fit in a 12d × 1d row, not a footprint or a latency. Workspace: the 12d × 1d row and 8 patches for the [[8,3,2]] stage, each d² data and d² ancilla qubits. Latency: about 7 rounds of cultivation and d rounds to bring the output to distance d, at about 1 ms a round |
| `spec factory_autoccz` | output 6,561 qubits (9 patches), workspace 37,908, latency 34 ms | **Assumption.** Each Toffoli takes one auto-corrected CCZ state (Sec. III.7: the CCZ measurements decide which of three conditional CZ gates run on extra ancilla qubits, citing Gidney–Fowler's AutoCCZ), the `.qppm`'s `|AutoCCZ>` (S-ACCX). The state is the CCZ factory's output plus six patches for the corrections, as GE2021's 9-site state; the workspace adds those six patches' data and ancilla qubits, gates and bandwidths scale with it, the latency is the CCZ factory's |
| `spec factory` (`|T⟩`) | output 729, workspace 2,187, latency 7 ms | **Assumption.** The paper costs no `|T⟩` states (the semi-classical QFT's rotations are neglected); one cultivation copy |
| `qubits` | 100,000,000 | **Non-binding.** The paper's 19 M atoms is compared with the VM's peak, not imposed, so that the verdict reports a runtime either way |
| `decoders`, bandwidths, `max_parallel_gates`, `decoder_window_rounds`, `pauli_frame_update_ns` | 100,000; 10⁸; 5 × 10⁷; 10; 40 ns | **Non-binding** (the paper has no such limits), as for Jacinto2026; 10 and 40 ns are GE2021's paper machine |

Not inputs: the storage QEC round every 8 ms (the VM maintains every idle block each round), the
correlated decoding the paper assumes (the listing decodes each round's window), and the paper's
pipelined measurement.

## `Closure_idle/`

The paper machine with the 8-ms storage cadence declared (`idle_period`, Sec. V.B: "a QEC round for storage qubits every 8 ms"), for the VM's idle cadence (feature F30). No stored row reads it; see its [README](Closure_idle/README.md).

## `Closure_premise/`

The paper machine with the paper's premises declared, for the premise layer (`qec_sys_staged --opt premise=NAME`):

- `spec premise.one_round_prep` (main.tex:507–509, F18);
- `spec premise.pipelined_round` (main.tex:640, 706–708; no lowering yet).

A figure that uses one is conditional on it, and no stored row reads this machine. Its [README](Closure_premise/README.md) holds the inventory of the paper's premises for the gap attribution.
