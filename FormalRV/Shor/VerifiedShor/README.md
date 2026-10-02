# FormalRV/Shor/VerifiedShor — the axiom-clean textbook Shor pipeline (verified SQIR modular multiplier)

## Purpose

This subsystem assembles the **standard (textbook) Shor order-finding pipeline** on top of a
**verified SQIR modular multiplier**, replacing SQIR's placeholder `f_modmult_circuit` axioms with a
concrete `Gate`-IR family (`f_modmult_circuit_verified_bits` → `modmult_MCP_gate`) whose axiom
dependency is exactly the standard kernel `[propext, Classical.choice, Quot.sound]`. It proves both
that this circuit drives order-finding to success probability `≥ κ/(log₂N)⁴` **and** what its exact
T-count is — on **one** syntactic object. Alongside the pipeline it carries a **worked example**
(a concrete `windowSize=2` CCX-based reference backend) and the layered layout adapters that bridge
the internal multiplier register to the Shor-MCP-facing (`MultiplyCircuitProperty`) interface.

## Canonical entry points

Read these first (all in [ModExpWelded.lean](ModExpWelded.lean), namespace `FormalRV.BQAlgo`):

- `FormalRV.BQAlgo.shor_resource_welded_one_object` — **★ the headline weld**: success bound AND
  exact total T-count `m·112·bits²` stated about the SAME per-iterate syntactic gate
  `shorModExpGate`. `#verify_clean`.
- `FormalRV.BQAlgo.shor_resource_welded` — same weld, success + count as a conjunction (two typed
  terms). `#verify_clean`.
- `FormalRV.BQAlgo.shor_modexp_welded` / `tcount_verified_modexp_chain` — the welded family and its
  resource chain. `#verify_clean`.

The correctness half is `FormalRV.BQAlgo.Shor_correct_verified_no_modmult_axioms` (alias for
`Shor_correct_with_sqir_verified_modmult_canonical_bits`) in
[VerifiedShorTheorem.lean](VerifiedShorTheorem.lean), whose docstring documents **which Shor theorem
to cite** and why the legacy `Shor_correct`/`Shor_correct_var` (placeholder-axiom) results must not
be cited as the verified result.

## Map

- [ModExpWelded.lean](ModExpWelded.lean) — **the capstone**: success + resource welded on one gate.
- [VerifiedShorTheorem.lean](VerifiedShorTheorem.lean) — the axiom-free Shor correctness theorem + citation guidance.
- `ShorFromVerifiedModMulFamily.lean`, `VerifiedModMulFamilyCorrectness.lean`, `SqirModMulFamilyInstance.lean` — the verified `ModMulImpl` family (Route B: verified parallel dimension).
- `RelaxedSetting.lean` / `RelaxedBasicSetting.lean` / `ShorSettingLemmas.lean` / `ShorSettingCircuitSizing.lean` / `CanonicalBitWidth.lean` — `BasicSettingRelaxed`, sizing, and register-width bookkeeping.
- `RelaxedQPE_MMI.lean`, `ShorSuccessProbabilityTheorems.lean` — the QPE / success-probability layer.
- `ControlledModAddLayer.lean` → `MultiplierStepLayerIntro.lean` → `McpAdapterLayerIntro.lean`/`ReservedExtensionSlot.lean` — the Level-1→2→3 layout adapters (`ControlledModAddLayout` → `MultiplierStepLayout` → `MCPAdapterLayout`) mapping the internal register to the MCP encoding.
- `ToyWindow2Case3StateEquality/` — the **load-bearing worked example**: a concrete `windowSize=2` selected-add backend (`toyWindow2Case3Gate`, correctness `toyWindow2Case3Gate_correct`), a CCX-based reference instantiation of the `Window2LookupCase3Spec` layer-1 contract.
- `WindowedMultiplyAddSpecification/`, `WindowedCaseUnifiedStateEq/`, `ToyWindow2CaseNoOpHelper/`, `WindowedLoaderBitExtraction/`, `WindowedSwapLoaderWithDataClear/` — the windowed-multiplier state-equality proofs built around that toy backend.
- `ShorAPIDeprecationCompat.lean` — historical/deprecated-alias compatibility shim.

## Naming

Load-bearing audit vocabulary (`Real`/`Faithful`/`Measured`/`Weld`/…) is in the repo-root
[GLOSSARY.md](../../../docs/reference/GLOSSARY.md). Folder-specific: **`MCP` = `MultiplyCircuitProperty`** (the
SQIR-Shor multiplier interface, `Arithmetic/MCPBridge.lean`) — *not* Model Context Protocol. Two
namespaces coexist here: the top-level pipeline is `FormalRV.BQAlgo`; the worked-example / windowed
material is `VerifiedShor.Windowed` (with `VerifiedShor.MultiplierStep`, `VerifiedShor.MCPAdapter`,
`ControlledModAdd` for the layout layers). Many files are **re-export shims** that split a module
into role subfolders under the same namespace — importers see one flat surface.

## Related

- `../../Arithmetic/ModMult`, `../../Arithmetic/MCPBridge`, `../../Arithmetic/Cuccaro` — the verified modular-arithmetic gates this pipeline consumes.
- **`FormalRV.SQIRPort`** namespace — the ported Coq SQIR `Shor.lean` results (`probability_of_success`, `κ`) and the placeholder `f_modmult_circuit` axioms this folder retires. There is no `SQIRPort/` directory (the namespace persists from the original port); the files live under [../MainAlgorithm/](../MainAlgorithm).
- `../CFS/` — the residue-arithmetic (Gidney2025/CFS) semantic core; a sibling algorithm layer with its own gap map.
