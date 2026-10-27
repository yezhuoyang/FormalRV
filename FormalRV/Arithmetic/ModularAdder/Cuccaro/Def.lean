import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRDirtyFlag.CuccaroModularAddDefinitions

/-!
# Definitions of the Cuccaro/SQIR-style modular adder

This module re-exports the gates of the Cuccaro/SQIR-style modular adder `(x + c) mod N` from
`Cuccaro.CuccaroSQIRDirtyFlag.CuccaroModularAddDefinitions`, where they are built on the Cuccaro MAJ/UMA
adder and imported by `ModMult/`: `sqir_style_modAddConst_clean_gate bits N c` (uncontrolled, clean) and
`sqir_style_controlledModAddConst_gate bits q_start N c controlIdx flagPos` (controlled; at the SQIR layout
`q_start = 2`, `flagPos = 1` it is the gate `ModMult.modmult_step_gate` calls). The construction is the
textbook pipeline of the Gidney adder: add `c`, compare with `N` by a forward-MAJ-only comparator that
copies `decide (N ≤ x + c)` into a flag qubit, conditionally subtract `N`, and uncompute the flag, with the
Cuccaro adder `cuccaro_n_bit_adder_full` in the add slot. Correctness and the qubit budget are stated in
`Cuccaro/Correctness.lean` and `Cuccaro/Resource.lean`.
-/
