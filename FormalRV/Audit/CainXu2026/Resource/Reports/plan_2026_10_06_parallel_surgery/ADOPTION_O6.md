# Adopting the LP24 orbit basis (option O6), Z side first: design for approval

Date 2026-10-07. Owner decision of the same day: "Adopt O6, Z side first", after `phase0/Y5_orbit_basis.md`.
This document is the design that decision asks for. Nothing below is started. Every step that edits a shared
file (the LP24 component, the Lean basis import, the `.prog`, the `.qec` grammar, the staged compiler) waits for
your approval of this design.

## 1. What changes, in one paragraph

The declared LP24 basis is replaced by the orbit basis of Y5:

- logZ[16 s + o] = sigma^s(zseed_o) and logX[16 s + o] = sigma^s(xseed_o) for o < 16, s < 91, with the light
  Z seeds (strategy A); logZ/X[1456 + f] are the 24 fixed pairs;
- sigma is the lift shift q -> 91 (q // 91) + (q % 91 + 1) % 91.

The whole CainXu pipeline is regenerated on it, first with no windows (a new serial baseline), then with
whole-orbit Z windows written as shift families. X windows stay serial until a lighter X side exists.
Bridged (cross-block) windows enter in the same family form.

## 2. Where the basis lives today

| Place | What it holds | Changes under O6 |
|---|---|---|
| `FormalRV/QEC/Codes/LiftedProduct/LP24BasisImport.lean` | the basis as bitset data, no certificate theorem (owner ruling of 2026-08-25); numerically checked when it was written | regenerated from the orbit basis, same form, same checks |
| `FormalRV/Audit/Resource/PaperInputs/components/CainXu2026Codes/LP24/` (`extraction.qec`, `extraction.sysprog`, `repeated.sysprog`, `AUDIT.json` with the basis hash) | the code declaration R1 reads (`prepare_qec --codes-from`), and the extraction component | regenerated |
| `FormalRV/Audit/CainXu2026/CainXu2026.qec` header, every gadget that names a logical row, `.sysprog`, the VM figures | derived from the above | regenerated (full compile) |
| `scripts/vm_audits/audit_cainxu_code_blocks.py`, `scripts/validation/legacy/validate_cainxu_lp_codes.py`, `scripts/probes/ProbeRegistry*.lean` | read the basis | checked; fixed if they read it by row content |

The `.prog` and its Lean proofs name logical qubits only by index; they do not read the rows, so they do not
change with the basis. They change only with the layout of section 3, step 4.

## 3. Steps

| Step | Content | Lane | Gate | Estimate |
|---|---|---|---|---|
| 1. Basis | Move the construction of `phase0/Y5_orbit_basis.py` to `scripts/generators/` (a production generator, with the four numerical checks of the Lean file's header). Regenerate the Lean import and the LP24 component; record the new hash in `AUDIT.json`. One targeted lake build of the import. | mine | the four checks; the code's 3,822 checks unchanged byte for byte | 1 day |
| 2. Serial baseline (M8) | Regenerate `CainXu2026.qec` (R1, options unchanged) and compile the whole program with the staged compiler, then the VM. No windows. | mine; compile slot | every checker accepts; VM verdict | 0.5 day + compile (about 1 h) + VM |
| 3. Family grammar | (a) A `symmetry` declaration on a code: the qubit permutation, its order, and its action on labels. The action is checked: every check is mapped to a check, and every orbit row is the shift of its seed as an operator. (b) A family prefix `ALL s < m .` on part rows (`new`, `deform`, `gives`, `by`, logical checks) and on system rows (products, bridges, `by`). (c) The certificate checks a family part equivariantly: seed rows against all rows. That divides A-S2 by up to 91; the X-orbit window took 85 minutes literal. (d) The generator prints families; its symmetry mode is built. | mine (syntax, admission, generator) | toy codes with a symmetry (a cyclic code), LP24 whole-orbit windows; planted defects (a non-automorphism, a wrong seed, a missing orbit row) | 1.5 days |
| 4. Layout | Registers and carry-tree levels placed so that the adder's stride-1 to 16 layers cover whole orbits. Each register tail and each carry-tree level starts at index 0 of its own blocks, and the unused logicals of a block are measured alone as padding (X7 2.4 (c)). Done through the `.prog`'s layout parameters at the paper point where possible; a `.prog` edit with Lean re-proof where not, as for S2. | mine | the program's specs unchanged; the paper point's block count stated (more blocks: a cost, charged) | 1 to 2 days (more if a Lean re-proof is needed) |
| 5. R1 pass `surgery-windows` | Replaces a loop of single-row Z products whose index set is a union of whole orbits by one surgery window. The pass proves the index set from the layout facts, carried as `requires`; otherwise it does not fire. Bridged windows for cross-block Z products. Off by default; general, not a CainXu pass. | mine | soundness: the window measures exactly the loop's products (certificate) and the trips' order is free (the products commute: same letter); the `.qec` with windows certified | 2 to 3 days |
| 6. Lowering of family windows | Family helpers (one seed helper per row orbit), form B', the bands of A-T3. | formalrv-89 | 89's checkers; the OCaml VM | 89's estimate |
| 7. Full compile with windows (M9), VM, report | One full compile; the report gets the serial (M8) and window (M9) figures with their labels. | mine | VM verdict | 1 day + compile + VM |

Total on my side: about 7 to 10 working days. Step 6 runs in parallel from step 3.

## 4. What I need you to decide

| # | Decision | Recommendation |
|---|---|---|
| A1 | Replace the LP24 basis in place: one basis in the repository, not a second one beside it. | yes; the old basis is superseded and is deleted in the same change (repository rule) |
| A2 | Compile the serial baseline M8 on the new basis before any window. The basis alone changes the program figure: merges get cheaper on Z rows and dearer on X rows. | yes; M8 is the reference for the window gain |
| A3 | The `symmetry` declaration and `ALL s < m .` family rows in the `.qec` grammar, with an equivariant certificate. | yes |
| A4 | The layout of step 4, with its extra blocks charged. A `.prog` edit and its Lean re-proof if the parameters alone cannot do it. | yes; I report first whether parameters suffice |
| A5 | X windows stay serial; the X side waits for a generator change over GF(2)[Z_91] (an open study, not scheduled). | yes |

## 5. Risks

- The X side: with light Z seeds the X rows are heavier than the header's (sum x2.65). Serial X merges in M8
  cost more than in M7. M8 shows how much; if the cost is large, the seed choice (Y5 1.1, strategy C) is the
  fallback.
- The layout adds blocks and therefore qubits. The window gain must be read against them.
- Certification time of large windows (85 minutes for one X orbit, literal) is a compile-time cost. Step 3 (c)
  addresses it.
- Step 5 needs index-set facts that hold for every trip. If the layout facts cannot be stated as `requires`,
  the pass fires only where indices fold to literals, and the program figure stays close to M8.
