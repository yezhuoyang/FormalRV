# Pinnacle: source and semantic status

[Paper audit index](../../README.md)

The authored [Pinnacle source](../Pinnacle.prog) implements the paper's serial `ρ = 1` algorithm: input preparation, discrete-log delta lookups, reduction, residue exponentiation, truncated accumulation, reverse residue arithmetic, final merged input-phase corrections, and semiclassical readout. It uses the existing language only. This is a parameterized source implementation with outstanding correctness obligations, not a completed factoring or physical-resource certificate. The [Resource guide](../Resource/README.md) distinguishes its other evidence.

The implementation imports 29 existing Gidney arithmetic, phase-product, measurement and readout gadgets by their stage member paths, excluding that paper's main program. New orchestration implements compact register reuse and keeps lookup-output phase records until the matching reverse step or final input vent. It does not substitute the existing Gidney program entry or its larger permanent product workspace.

For this first serial slice, `W = D = ell + len(m)`. Logical IDs first contain the `m` input qubits, then accumulator `f`, discrete log `D`, residue `ell`, two auxiliary banks of `D`, and one Jones ancilla. The working width is exactly `f + 3D + ell + 1`, equal to the paper's `κ` in this slice. Source preconditions require `D ≥ f+3`, `D ≤ 2ell+2`, `2D ≥ 3ell+4`, and `D ≥ ell+4w3`, together with phase-product and window bounds. These constraints make overflow, comparison flags, carry rails, copied addresses and temporary products disjoint in each phase. For example, the width values `m=3072, f=24, ell=18, D=30, w1=8, w3=3, w4=3` satisfy the layout conditions. This is not a claim that those values reproduce the paper's optimized Table 5 point.

The [shared compact lookup](../../../Arithmetic/PowerProductLookup/README.md) uses `w-1` live stack qubits and `2^w-w-1` Toffolis. Its 10,240 signed measurement-branch checks establish only the tested finite cases. The older [four-lane reduction example](../../../Examples/Pinnacle/README.md) remains a separate component regression; its ordinary modular representation does not implement Pinnacle's parallel accumulator protocol.

The [source bindings](Bindings/README.md) identify parsed source objects and exact reuse of existing gadget bodies. The new orchestration currently states layout and table preconditions; it has no proved top-level output distribution or factoring success bound. Fermat equalities in those preconditions do not establish primality, distinctness, generator validity, discrete-log table correctness, CRT reconstruction, or the approximation error bound. Concrete RSA inputs, prime sets, ANF tables and those number-theory obligations still need evidence.

The generated [QPPM stage](../Pinnacle.qppm) uses the opt-in existing-map normalization driver. The ordinary lowering treats general source maps as shifts, so the driver first substitutes each mapped callee's existing AST into its caller, freshening bound names and preserving record indices. Its regression evidence is separate from a Lean semantic proof; this new normalization has no Lean correctness certificate yet. No new source syntax or default compiler behavior is introduced. The current QPPM replaces every source Toffoli by the generated `jonesFourT` helper. It uses exactly four T states, explicitly prepares and resets its scratch ancilla, and keeps all internal outcomes in scoped `m` records. [JonesToffoli.lean](../../../Shor/JonesToffoli.lean) proves the exact mathematical primitive for arbitrary finite coherent inputs and spectators. The OCaml source-call rewriting and ancilla/record relocation have bounded regression checks, not a Lean compiler certificate. The original source still reserves a Jones slot; this helper uses a separately allocated ancilla, so the installed lowering does not establish the paper's exact working-qubit footprint.

To regenerate and check the current source, with the repository OCaml and Lean environments available:

```text
compiler/_build_pinnacle_20261017/default/analysis/system_sensitivity/prepare_mapped_qppm.exe FormalRV/Audit/Pinnacle/Pinnacle.prog --jones -o FormalRV/Audit/Pinnacle/Pinnacle.qppm
python3 scripts/build/build_hoare.py --target FormalRV.Targets.Pinnacle --source-directory FormalRV/Audit/Pinnacle
```

The driver itself is built from `compiler/analysis/system_sensitivity/prepare_mapped_qppm.ml`; its build directory is disposable. After source edits, use the repository's source-aware Lean build helper rather than relying on cached parser bindings.

Remaining work includes coherent composition for the new orchestration and deferred vents, a general compact-lookup theorem, correctness of the map normalization, concrete input/table validation, source-to-resource contracts, and the downstream qLDPC execution and machine proof. Parallel batching, accumulator aggregation and Clifford-frame cleaning at `ρ > 1` are not implemented by this serial slice. Neither QPPM generation nor shared-body equalities discharge those obligations.

An older overview is retained locally as ignored historical material. Its references to modules absent from this checkout are not current proof evidence. Neither that overview nor the presence of this directory establishes completed audit coverage.
