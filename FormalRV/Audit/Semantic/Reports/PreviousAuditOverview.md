# `FormalRV/Audit/` — per-paper audit, reader-verifiable, one folder per paper

Program artifacts must use the selected paper's actual code families. The old
distance-3 full-paper surrogates, incomplete Cain–Xu architecture exercises and
retired compiler experiments were removed; see `REMOVED_ARTIFACTS.json`.
Actual-code physical components are indexed in `SystemPaperInputs/README.md`.
Missing full implementations remain missing, rather than being filled by stand-ins.
Keep explanations in Markdown: `.prog`, `.qppm`, `.qec` and `.sysprog` files have
no `#` comments.

Each paper has its **own folder** with the **same uniform structure**. **All general / reusable code
lives in the framework folders** (`Arithmetic`, `Codegen`, `Core`, `LatticeSurgery`, `QEC`, `PPM`,
`Shor`, `System`, `Framework`, `Qualtran`, `Verifier`) — the surgery gadgets, the Shor/surface
pipeline, the resource/decoder/zone models, the claim constants, the verifiers. A paper folder holds
**only that paper's specific implementation + scheduling**, and may import **only** general framework
folders — never another `Audit/<Paper2>/`. (There is no `Audit/Common/`.)

```
Audit/
  <Paper>/                    -- CainXu2026 · GidneyEkera2021 · Gidney2025 · Pinnacle · Babbush2026 · Xu2024 · Peng2022
    Hardware.lean             -- physical assumptions (error, cycle, reaction)
    SystemZones.lean          -- the paper's zoned architecture + invariant checks (or a documented GAP)
    L1_Algorithm.lean         -- the ShorAlgorithm instance + the shared success bound
    L2_Arithmetic.lean        -- the paper's arithmetic results (or GAP)
    L3_PPM.lean               -- the paper's Pauli-product-measurement results (or GAP)
    L4_Code.lean              -- the paper's QEC code + k derived from matrices (or GAP)
    Verifier.lean             -- the end-to-end obligation + #verify_clean (the anti-cheat gate)
    README.md                 -- claim · settings-to-check · approach · gap · still-unsolved
    <paper-specific .lean>    -- this paper's own implementation/bridge/scheduling files
  <Paper>.lean                -- the folder index (imports the folder's files)
```

Each paper folder imports its general dependencies from the framework folders (e.g. the success bound
from `Shor`/`StandardShor`, surgery gadgets from `LatticeSurgery`, `derivedK` from `QEC`, resource
models from `System`); a paper's *own* bridge/instantiation files (e.g. cain-xu's `Qianxu*`,
`ShorOnLPBridge`) live inside its folder.

## The rigor / anti-cheating contract (enforced on build)

`Verifier.lean` (and each layer file) runs **`#verify_clean`** — it ACCEPTS a theorem only if its
transitive axioms ⊆ `{propext, Classical.choice, Quot.sound}`; a `sorry` or a native-tainted axiom
makes the **build fail**. So a folder cannot pass by "counting numbers". Every layer is exactly one of:

- ✅ **verified** — a semantic-correctness theorem the gate ACCEPTS, or
- ➗ **arithmetic-only** — a `decide`/`native_decide` numeric bound, labelled as *not* semantic, or
- ⬜ **GAP** — a documented note with **no** theorem (never a number passed off as a proof).

## How to verify one paper

```bash
lake build FormalRV.Audit.CainXu2026      # or any folder below
```

## THE headline ledger (start here)

All paper headline capstones are enumerated and re-`#verify_clean`-gated in one build-checked file:
[`HEADLINES.lean`](HEADLINES.lean) (imported directly, so a rename/move/detach fails the build). Open
it first for the exact theorem names and files; each paper's README carries its per-claim routing and
assumption ledger.

## Index (✅ verify-clean · ➗ arithmetic-only · ⬜ recorded/GAP)

| Folder | Paper | Status in one line |
|---|---|---|
| [`Vanilla`](../../Vanilla) | *(reference proof lane, not a paper)* — textbook Shor input in `../../../Examples/Shor/Shor.prog` | the REFERENCE lane, moved here 2026-08-31 from `QParamSpec/Corpus/Shor/`: plain order-finding carried as the one example whose semantics AND resource columns are both meant to close, so the paper rows above can be read against it. ⚠ its declarations still live in the `FormalRV.QParamSpec.CorpusShor*` namespaces — path and namespace disagree on purpose |
| [`Peng2022`](../../Peng2022) | peng-2022 ([2204.07112](https://arxiv.org/abs/2204.07112)) | ✅ **the cross-cutting bound** — order finding ≥ κ/(log₂N)⁴, N-parametric; the rest is honest GAP (algorithm-level paper) |
| [`Gidney2025`](../../Gidney2025) | gidney-2025 ([2505.15917](https://arxiv.org/abs/2505.15917)) | ✅ CFS residue engine axiom-clean; ❌ **no end-to-end correctness claim** — `gidney25_welded_EH_end_to_end_unconditional` WITHDRAWN 2026-07-25 as vacuous, and 7 further gated theorems (incl. the A2 endpoint) carry the same unsatisfiable bundle, proved in `CFS.MaskVacuity`; efficient oracle factors ∧ costs exact Toffoli (`…claim2_ledger_unified`); ⬜ deferred-measurement schedule + Assumption 1/2 named |
| [`GidneyEkera2021`](../../GidneyEkera2021) | GE-2021 ([1905.09749](https://arxiv.org/abs/1905.09749)) | ✅ from-\|0…0⟩ factors at paper Toffoli count (`ge2021_measuredUnaryPCSC_fused_factors_at_paper_count`) + end-to-end (`ge2021_from_zero_end_to_end`, rests on `EHNoWrap`); ✅ finite-zone invariants |
| [`CainXu2026`](../../CainXu2026) | cain-xu-2026 ([2603.28627](https://arxiv.org/abs/2603.28627)) | ✅ modexp-on-LP code-preservation + LP surgery + verified resource bounds; ➗ k derived; ⬜ optimisation gaps sized |
| [`Pinnacle`](../../Pinnacle) | webster-2026 ([2602.11457](https://arxiv.org/abs/2602.11457)) | ➗ GB code k derived; ✅ RSA instance recorded; ⬜ gadget/engine/<100k bound (roadmap) |
| [`Babbush2026`](../../Babbush2026) | babbush-2026 ([2603.28846](https://arxiv.org/abs/2603.28846)) | ✅ shared bound (modulus-agnostic); ➗ magic-state floor; ⬜ first non-RSA, end-to-end open |
| [`Xu2024`](../../Xu2024) | xu-2024 ([2308.08648](https://arxiv.org/abs/2308.08648)) | ➗ 24,000× cycle-time outlier; ⬜ tuple (the arch the neutral-atom demo realizes) |

The two Gidney papers + cain-xu have substantial ✅ stacks; the LDPC-Shor/neutral-atom papers
(Pinnacle, Babbush2026, Xu2024) have open problems, each named under *STILL UNSOLVED* in its folder.
