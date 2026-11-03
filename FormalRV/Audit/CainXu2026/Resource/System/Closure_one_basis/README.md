# Cain–Xu machine with one check basis (feature closure, CX26 F22)

[Cain–Xu resource folder](../../README.md)

`CainXu2026.machine` is the committed machine `../Full/CainXu2026.machine` with one addition, a `spec inputs.maintenance` block that declares `check_bases: 1 total`. The staged compiler reads it as the one-basis model: one ancilla set measures LP24's 1,911 X checks in one round and its 1,911 Z checks in the next, so a full syndrome takes two rounds (`Code.with_basis_phases`, `Sysc_machine.check_bases`). No stored row reads this file.

The resource VM does not accept the field yet. The rule that charges the two rounds' shared measure qubits once is a draft awaiting the owner's approval (`docs/design/VM_ONE_BASIS_DRAFT.md`, round-5 VM patch), so a listing compiled on this machine has no verdict of record.

| Value | Source | Status |
|---|---|---|
| One basis of check qubits | the paper's count (the feature guide's CX26 F22: "the paper counts one basis of check qubits") | the paper's model; it does not say how both bases fit its 1 ms cycle on one ancilla set |
| X round, then Z round, alternating | ours: the order in which LP24 declares its checks | ours |
| Round times | derived by the compiler from the committed machine's gate and measurement times: 791 µs (X) and 781 µs (Z), against 951 µs for both bases in one round, at the paper point | ours, from the committed machine |
| Logical error per full syndrome | LP24's per-block-round rate in the shot count, 10⁻¹¹ (`compiler/analysis/system_sensitivity/shot_count.ml`, `cainxu`), read per full syndrome | the stored rate; the paper gives none per half-round. The shot count is not changed by this input |
| Freed factory qubits for the operation zone | the paper states only the total, about 102,000 qubits | the paper's premise. On the committed machine a factory's qubits count only over its requests' windows, so they are free between them; how the paper places the operation zone in the factory region is not given |

## Measured

`cuccaroMAJ(0, 1, 2)` at the paper point, the stored recipe with `zone-to-use` (scratch `compiler/_scratch/r5-cx22-2026-11-02/`):

| Machine | VM | Runtime | Qubits |
|---|---|---:|---:|
| committed | `RESOURCE_VALIDATED` | 1,000.847 ms | 185,570 |
| this one | draft rule 5, `RESOURCE_VALIDATED` | 1,000.847 ms | 149,261 |

The program's own merges still measure both bases in one round with their own ancillas; only the maintenance rounds of its blocks alternate.
