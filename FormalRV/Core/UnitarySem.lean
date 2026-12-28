import FormalRV.Core.UnitarySem.MatrixFoundations
import FormalRV.Core.UnitarySem.GateMatricesAndPadding
import FormalRV.Core.UnitarySem.UnitarySemantics
import FormalRV.Core.UnitarySem.CircuitEquivalences
import FormalRV.Core.UnitarySem.SkipIdEquivalences
import FormalRV.Core.UnitarySem.PadCtrlAndCongruence

/-!
# Matrix semantics for unitary circuits

This module is the Lean translation of SQIR's `UnitarySem.v`: it maps a syntactic `BaseUCom dim` to its meaning
as a `2^dim × 2^dim` complex matrix through `uc_eval`. It gathers the `UnitarySem/` submodules:
`MatrixFoundations` (identity and Kronecker reindexing helpers, single-qubit gate matrices and Pauli algebra),
`GateMatricesAndPadding` (T, S, CNOT and H matrices, `pad_u`, which embeds a one-qubit matrix at qubit `n` through
Kronecker products and a reindex, `pad_ctrl`, built from the projector decomposition, and `pad_u_mul_pad_u`),
`UnitarySemantics` (disjoint-qubit commutation of padded gates, `uc_eval` and circuit equivalence `UCom.equiv`),
`CircuitEquivalences` (single-qubit circuit identities after SQIR's `Equivalences.v`), `SkipIdEquivalences`
(skip and ID laws, `pad_u_id` and padded powers) and `PadCtrlAndCongruence` (`pad_ctrl` identities and
congruence of sequencing). Resource counts use the gate-level `Framework.Gate` instead; this matrix layer serves
algorithm-correctness proofs.
-/
