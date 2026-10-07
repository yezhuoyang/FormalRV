# Vanilla Shor: resource reference

[Semantic reference](../Semantic/README.md) · [Three paper audits](../../README.md)

The Vanilla branch provides logical/system-bound scaffolding for a textbook Shor program. Its counts are not the optimized resource estimates of GE2021, Gidney2025 or Cain–Xu.

| Layer | What it describes |
|---|---|
| [Logical and system bounds](Logical/SystemBounds/README.md) | Source operations, layers and parameterized cost bounds |
| [System obligations](System/README.md) | The system-level proof boundary |

For example, a bound of `n*c` logical operations for `n` calls does not imply `n*c` nanoseconds. That requires a physical implementation, an explicit machine and a checked schedule. The [shared inputs](../../Resource/PaperInputs/README.md) demonstrate such components separately.
