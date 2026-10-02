# Shor/CFS — Chevignard–Fouque–Schrottenloher residue-arithmetic core

**CFS** = **Chevignard–Fouque–Schrottenloher**, the approximate residue-arithmetic factoring
algorithm (IACR ePrint **2024/222**) that **Gidney 2025** (arXiv:2505.15917) streamlines. This
folder is the **semantic foundation** of that algorithm: it proves, bottom-up and each layer
`#verify_clean`, that the circuits actually compute `g^e mod N` — *before* any resource count is
taken. (Design rationale "semantic proof BEFORE resource proof", recorded in `CFS.lean`.)

## Placement

CFS lives under `Shor/` (a **library / algorithm layer**), not under `Audit/Gidney2025/`, because it
is reusable algorithm mathematics — the paper-specific *resource* claims live in `Audit/Gidney2025/`.
This is the standard rule: *layer folders own reusable technique code; `Audit/<Paper>/` owns
paper-claim documents and paper-specific implementation.*

## Namespace convention

Every file uses the **flat namespace `FormalRV.CFS`** — the module path `FormalRV.Shor.CFS.*` is the
on-disk location only. Renaming the folder or namespace would break 90 downstream `open FormalRV.CFS`
clauses, so both are stable by design.

## Where to look

This README is an **index only**; the authoritative documents are:

- **`../CFS.lean`** — folder map and the per-file result table (what each module proves).
- **`PROOF_DEPENDENCIES.md`** — paper citations (ePrint 2024/222 + arXiv:2505.15917) and the proof
  dependency graph.
- **`GIDNEY25_GAP_MAP.md`** — the **canonical status** of the Gidney2025 semantic/modexp closure
  (defer to this for what is closed vs. open; do not duplicate status here).
- **`GIDNEY25_MODEXP_AUDIT.md`** — the modexp-layer audit and the current end-to-end banner.
- **`PAPER_AUDIT.md`** — claim-vs-verified audit of the CFS/Gidney2025 paper pair.

## Related folders

- **`../EkeraHastad/`** — general (paper-independent) Ekerå–Håstad two-register material.
- **`../../Audit/Gidney2025/`** — the Gidney2025 *resource* audit (tallies, gap map, capstones).

> Naming note: `Real`, `Faithful`, `Measured`, `Coherent`, `Ideal`, `Weld` in this folder are
> load-bearing audit vocabulary — see the repo-root [`GLOSSARY.md`](../../../docs/reference/GLOSSARY.md).
