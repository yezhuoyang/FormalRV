# FormalRV Glossary & Naming Conventions

This file is the **single source of truth for the project's controlled vocabulary**. Many
declaration- and file-name tokens in this repo look informal at first glance (`Real`, `Faithful`,
`Measured`, `Weld`, `Clean`, …) but are in fact **load-bearing audit vocabulary** — they encode the
distinction between *the paper's actual circuit* and *the proxy objects we use to reason about it*,
which is the entire point of a resource-estimation audit.

**Rules of the road**

- Before coining a new name, check the *Controlled vocabulary* table below. Use the **canonical
  term** for a concept; do not invent a synonym.
- Do **not** "clean up" a load-bearing token (`Real`, `Faithful`, `Measured`, `Phys`, `Coherent`,
  `Ideal`, `Rev`) by renaming — you would erase an audit distinction. Document, don't rename.
- Genuinely informal names (`our*`, `hstage''`, `_v2`, post-verification `candidate`) **are** slated
  for renaming — see *Migration pattern* (always additive, never a bare rename).

---

## 1. Paper keys

Each audited paper has a short key used in namespaces, folder names, and file prefixes.

| Key | Paper | Reference | Home |
|-----|-------|-----------|------|
| **CFS** | Chevignard–Fouque–Schrottenloher — approximate residue-arithmetic factoring (the arithmetic engine streamlined by Gidney 2025) | IACR ePrint 2024/222 | `Shor/CFS/` (semantics), `Audit/Gidney2025/` (resource) |
| **Gidney2025 / g25** | Gidney — factoring RSA-2048 in under a million noisy qubits | arXiv:2505.15917 | `Audit/Gidney2025/`, `Shor/CFS/` |
| **GE2021 / GidneyEkera2021** | Gidney–Ekerå — how to factor 2048-bit RSA in 8 hours | arXiv:1905.09749 | `Audit/GidneyEkera2021/`, `QEC/Gidney21/` |
| **EH / eh** | Ekerå–Håstad — two-register period finding / short-discrete-log factoring | — | `Shor/EkeraHastad/`, `Shor/CFS/` |
| **Babbush** | unary-iteration / QROM lookup addressing | — | `Arithmetic/BabbushQROM/` |
| **Cuccaro** | ripple-carry adder | — | `Arithmetic/Cuccaro/` |
| **CainXu2026, Pinnacle, Babbush2026, Xu2024, Peng2022** | other corpus papers | see each `Audit/<Paper>/README.md` | `Audit/<Paper>/` |

---

## 2. Circuit-twin axis — the core audit distinction

A resource claim is only meaningful on the circuit the paper *actually* runs. But that circuit is
measured (irreversible), so we reason about its correctness through reversible/coherent **proxy
twins** and glue the two together with value-bridge lemmas. Every token below marks a position on
that axis and is **never dropped in a rename**.

| Token | Meaning | Role | Anchor |
|-------|---------|------|--------|
| **Real** | the paper's *actual gadget composition* and its honest gate/Toffoli count | canonical for **resource counting** | `gidney2025RealModexp` — `Audit/Gidney2025/Modexp/Assembly/RealModexpCircuit.lean` |
| **Measured** | a circuit using measurement (`EGate.mz`) / measured uncompute | the physically-run, count-canonical object | `gidneyAdderMeasured`; `EHMeasuredUnary*` |
| **Faithful** | *property/proof* that a circuit matches the paper's construction | correctness bridge | `ehFaithfulModexp*` — `Audit/GidneyEkera2021/Capstone/SemanticLedger.lean` |
| **Rev / FullRev** | reversible twin (no measurement) | **correctness proxy only** — value-bridged to the measured object, never counted | `perPrimeBodyFullRev`; `unaryQROMAtRev` |
| **Coherent** | coherent/unitary oracle twin (no measurement, no collapse) | correctness proxy only | `ehCoherentModexpOracle` — `Audit/Gidney2025/Recovery/EHEffOracleMarginalCongr.lean` |
| **Phys** | the literal physical circuit from \|0…0⟩ incl. scratch preparation | closes the "P is abstract" gap | `EHResourceRealCircuitPhys` |
| **Ideal** | success analysis on the *ideal* QFT / ideal distribution (as the papers do) | paper-faithful success analysis | `EHWeldedEndToEndIdeal`; `ehCircuitMeasProbPlus` |
| **Weld / Welded** | the gluing of a measured object to a proxy twin via value/marginal bridges | end-to-end composition | `gidney25_welded_EH_end_to_end_*` |

> **Hard rule** (from prior audits): resource counts are taken on the **Real/Measured** object;
> **Rev/Coherent/Ideal** objects are correctness proxies only, connected by value-bridge lemmas.
> Never count a proxy; never delete one side of a measured↔reversible twin.

---

## 3. Status & quality terms

| Token | Meaning |
|-------|---------|
| **kernel-clean** | `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`; no `sorry`, no `native_decide`. Enforced by the `#verify_clean` gate (see `Verifier/`) and, for every theorem of a target, by `scripts/lean_checks/CheckAxioms.lean`. |
| **scratch-clean** / **Clean** | ancilla / scratch qubits provably returned to \|0…0⟩ (fully uncomputed), not just value-correct. `Clean*` files (Gidney2025) are the scratch-clean capstone family. |
| **Capstone** | a top-level bundling theorem composing a subsystem's results into a headline claim. |
| **Honest** | a count/bound taken on the real object with no proxy substitution or hidden assumption (e.g. `*HonestTCount`). |
| **Uncond(itional)** | a capstone with a previously-named assumption discharged (e.g. `…_unconditional` = `hA2` discharged). |
| **Bennett** | Bennett compute–copy–uncompute reversible construction. |
| **Gray** | Gray-code walk addressing for a Babbush/QROM lookup. |
| **NoWrap** | the modular no-wraparound side condition (`EHNoWrap`) — `Audit/Gidney2025/Capstone/CleanEHEndToEnd.lean`. |

---

## 4. Prefix & object-naming conventions

- **`eh*`** — an Ekerå–Håstad-side object. **`g25*`** — its Gidney2025-side mirror.
  *(Historical `our*` names mean "the g25-side mirror of an `eh*` object" and are being migrated to
  `g25*` — see §6.)*
- **Short aliases for pipeline objects.** Some objects accreted one name token per pipeline stage
  (e.g. `ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC`). Any object whose name
  exceeds ~28 chars or concatenates ≥3 stage tokens should get a **short `abbrev` alias** defined in
  its home file, so theorems *about* it read cleanly:

  | Long object | Short alias |
  |-------------|-------------|
  | `ehTwoBaseWindowedInPlaceReducedFoldAtMul` | `ge2021Oracle` |
  | `ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC` | `ge2021MeasuredOracle` |
  | `sqir_style_controlledModAddConst_candidate` | `sqirCModAdd` |

  Then `ge2021MeasuredOracle_comRVecCU_toffoli` (38 chars) replaces the 78-char chained name. The
  long name stays as the definition; the alias is **additive** — zero breakage.

---

## 5. Controlled vocabulary — one term per concept

Use the canonical term. The "avoid" column lists synonyms that must **not** be coined.

| Concept | Canonical | Avoid |
|---------|-----------|-------|
| paper's actual gadget object | `Real` | Actual, True, Genuine, Concrete |
| matches-paper property/proof | `Faithful` | PaperFaithful, Correct, Exact |
| measurement-based circuit | `Measured` | Meas, Collapsed |
| reversible proxy twin | `Rev` / `FullRev` | Reversible, Unmeasured |
| coherent/unitary proxy | `Coherent` | Unitary, Pure |
| physical from-\|0…0⟩ circuit | `Phys` | Physical, Concrete |
| ideal-QFT analysis | `Ideal` | Perfect, Exact |
| measured↔proxy gluing | `Weld` | Bridge (reserved for lemma names), Join |
| g25-side mirror of `eh*` | `g25*` | `our*`, `my*` |

---

## 6. Naming standard (forward-looking)

1. **Objects** (circuits/states/perms/counts): `lowerCamelCase`. **Prop-valued defs**:
   `UpperCamelCase` (precedent: `EHNoWrap`). **Bool checkers**: `lowerCamelCase`.
2. **Theorems**: `snake_case` grammar `<object>_<property>[_of_<hyp>]` with Mathlib vocabulary
   (`_eq _le _lt _pos _ne _iff _comm _mono _of_`); the `<object>` token is the def's canonical
   (aliased) name.
3. **Length budget**: soft cap ~45 chars, hard cap ~60 — resolved by (i) namespace, (ii) object
   alias, (iii) a hypothesis-bundle `structure` — **never** by vowel-dropped abbreviation soup.
4. **Variant discipline**: ≥3 ladder variants sharing ≥8 hypotheses ⇒ introduce a
   `structure <X>Regime` hypothesis bundle (precedent: `EHWeldSetting`) + one base name in a
   namespace; variants become `_of_<bundle>`, not a suffix chain.
5. **Semantic prefixes are load-bearing** (§2): never dropped or abbreviated in a rename/alias.
6. **Namespaces scope families** (`GE2021.Adapter`, `SQIRModAdd`); do not prefix-stuff the family
   name into every member.
7. **Banned in final names**: history/status words — `candidate` (once verified), `patched`,
   `matches_old`, `_new`, `_tmp`, `_v2`, `_fixed`, `_wip`, and hypothesis-style names (`h…`, double
   primes) promoted to top-level theorems. `helper`/`scratch` are allowed **only** as paper register
   vocabulary. Semantic digits (`lowBits3` = 3 bits) are fine; "second version" digits are not.
8. **`_aux` lemmas** are allowed but should be `private` or namespaced under their parent.

## 7. Migration pattern (how to rename safely)

Kernel-clean capstones are cited by fully-qualified name in gap-map docs, `#verify_clean` gates, and
project memory. Therefore **renames are additive, never destructive**:

- Theorems: keep the old name as `theorem oldName := newName` (or `@[deprecated newName] alias
  oldName := newName`) in the same file.
- Defs: `abbrev oldName := newName` (preserves definitional equality).
- Update the citing gap-map `.md` and the memory topic file **in the same commit**.
- Never remove a cited name; never change a theorem's *statement*; keep namespaces stable (renaming
  a namespace breaks `open` clauses).
