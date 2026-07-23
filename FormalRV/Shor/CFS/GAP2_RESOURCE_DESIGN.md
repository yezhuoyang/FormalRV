# GAP 2 — resource-faithful dlog loop1: design & reframed target

**Status:** kickoff (2026-07-12). Companion to [`GIDNEY25_GAP_MAP.md`](GIDNEY25_GAP_MAP.md) (Layer R = OPEN).
**Goal:** replace the direct controlled-modmult residue stage with the paper's **discrete-log windowed
lookup-add loop1**, proving it (V) computes the *same* value the GAP-1 bridge already uses and (R) has the
paper's windowed Toffoli cost — both on the **same** gate object — so the ~6.5×10⁹ Toffoli figure becomes a
theorem structure rather than a comment.

---

## The correction to the auditor's framing (why the first attempt was retired)

The auditor framed GAP 2 as "build loop1 and prove it equals **this direct oracle's value**." Taken
literally that is **false**, and it is exactly why the earlier dlog skeleton was retired
(`EHEfficientModexpOracle.lean:21` — "its residue-stage equality was false at `numP ≥ 1`").

Two distinct residues are in play:
- **True residue** `g^E mod p_j` — dlog table keyed to the *true* multiplier `g^{2^k}`.
- **Pseudo-residue** `modexpProd g N M E % p_j = (∏_k (g^{2^k} mod N)^{e_k}) mod p_j` — multipliers
  **pre-reduced mod N** (`Mconst g N k = g^{2^k} mod N`, `ResidueArith.lean:44`). This is what `residueFold`
  and the GAP-1 bridge compute (`residueConst g N pj e k = Mconst g N k ^ bit e k % pj`, `ResidueGate.lean:33`).

These differ because `p_j ∤ N` (the RNS primes are **not** factors of N). The retired skeleton keyed its dlog
table to `g^E` (true residue) → didn't match the pseudo-residue.

**Key finding — the pseudo-residue is PAPER-FAITHFUL, not a formalization artifact.** The paper (§2,
`main.tex:246,251,259`) explicitly does **not** reduce mod N (factors unknown); it keeps the product in the
residue system mod `L = ∏ p_j` with `L ≥ N^m`. Its residue is `V_p = ∏_{k} M_k^{e_k} mod p` (`main.tex:884`),
`M_k` = the multiplier. With `M_k = Mconst g N k` this is **exactly** `modexpProd mod p` = the pseudo-residue.
The paper's dlog eq `g_p^{D_{p,k}} mod p = M_k mod p` (`main.tex:890`) keys `D` to `M_k mod p`. So:

> **The paper's loop1 computes the pseudo-residue precisely when `D_{p,k}` is keyed to `Mconst g N k mod p_j`
> (= `residueConst`'s base), not to `g^{2^k} mod p_j`.** This is the one change from the retired skeleton.

---

## The reframed, honest GAP-2 target

Build `dlogLoop1 : Gate` (windowed lookup-add + windowed exponentiation, per prime), parameterized by a
**classically-precomputed** dlog table `D : Nat → Nat → Nat` carrying the paper-faithful contract, and prove:

- **(V) Value** — `Gate.applyNat dlogLoop1 (residue init) reads out modexpProd g N M E % p_j` for each j
  (the same pseudo-residue as `residueFold`). Consequence: `dlogLoop1` is a **drop-in** for the direct
  residue stage inside `ehResidueStage`/`selectTruncEHModexpOf_seed_eq_gidney25`, so the GAP-1 bridge
  transports unchanged.
- **(R) Resource** — `tcount dlogLoop1 =` the paper's windowed formula built from the three primitives
  (`main.tex:991-998`): addition `n−1`, lookup `2^n−n−1`, phaseup `√(2^n)`; per prime `⌈m/w₁⌉` lookup-adds of
  a `2^{w₁}`-entry table + one windowed exponentiation; summed over `numP` primes. Evaluated at the paper's
  parameters (ℓ∈[18,25], w₁∈[2,8], `main.tex:1008`) this reproduces the paper's tally **structure** (the exact
  6.5×10⁹ is a grid-scan optimizer output — we target the **symbolic formula** matching `tbl:subroutine-tallies`,
  evaluated, and state honestly that the headline is an optimized point on that formula).
- **(Same-object)** (V) and (R) hold on the **same** `dlogLoop1` (the discipline of `residueGate_verified`,
  which already couples value+count on one gate — reuse that pattern).

---

## The dlog value heart (Milestone 1 — the de-risking lemma)

The precise fact the retired skeleton got wrong; prove it first, standalone:

```
-- D is the classically precomputed table (paper: "precomputed before starting the quantum computation",
-- main.tex:914). Model it as a parameter with its defining contract — this is the honest model of a
-- classical precomputation, NOT an abstract quantum oracle.
--   gp        : a multiplicative generator mod pj  (exists since pj prime; ord(gp) = pj − 1)
--   hD  k     : gp ^ (D j k) % pj = Mconst g N k % pj          (paper eq main.tex:890)
--   hprime    : pj prime ;  hgen : orderOf (gp : ZMod pj)ˣ = pj − 1
--   hcond k   : Mconst g N k % pj ≠ 0                          (eq:primecondition, main.tex:899)
-- THEN:
--   gp ^ ((∑ k<m, D j k * bit e k) % (pj − 1)) % pj = modexpProd g N m e % pj   (= residueConst product)
```
Proof spine: `gp^S = gp^(Σ D_{p,k} e_k) = ∏_k (gp^{D_{p,k}})^{e_k} = ∏_k (M_k mod p)^{e_k} (mod p)`; the
`mod (p−1)` compression is valid because `ord(gp) = p−1` (`main.tex:922-926`, Fermat). This is pure modular
arithmetic — no circuit yet — and it is the exact point of divergence from the retired attempt.

---

## Reuse map (do NOT rebuild)

- **Value target & bridge:** `modexpProd`/`Mconst` (`ResidueArith.lean`), `residueConst`/`residueFold`
  (`ResidueGate.lean`/`ResidueFold.lean`), and the collapse `selectTruncEHModexpOf_seed_eq_gidney25`
  (`EHEfficientModexpOracle.lean:45`) — `dlogLoop1` plugs in where `residueFold`'s stage sits.
- **Counted primitives (shared, verified):** windowed lookup-add / Gray lookup with proven closed tcount
  (`grayLookupAddAtOf` + `tcount_grayLookupAddAtOf`), the CDKM/Cuccaro adder counts
  (`tcount_controlledModAddConstGate`), `loop4Routed_tcount`, `residueFold_toffoli`,
  `tcount_shiftGate`. Use the shared `Resource`/`tcount` API — no paper-local count framework
  (per the resource-infrastructure rule).
- **Value+count-on-one-object pattern:** `residueGate_verified` (`ResidueGate.lean:55`).

---

## Milestones (each: axiom-clean, `lake build FormalRV.Shor.CFS` green, no sorry/native_decide)

1. **dlog value heart** — the standalone modular-arithmetic lemma above (precomputed-table model). *De-risks
   the whole gap; directly resolves the retired-skeleton failure.*
2. **windowed dlog table** — batch `w₁` exponent bits: `D̂ : window → dlog of combined product`; prove the
   windowed sum equals the per-bit sum (so Milestone 1 lifts to windows). Paper `main.tex:931-934`.
3. **`dlogLoop1` circuit + (V)** — assemble lookup-add (`⌈m/w₁⌉` iters) → `mod (p−1)` reduce → windowed
   exponentiation lookup; prove `applyNat` reads out `modexpProd % p_j`. Reuse `grayLookupAddAtOf`.
4. **(R) resource** — `tcount dlogLoop1` = symbolic windowed formula; couple with (V) on one object.
5. **fold over primes + bridge transport** — `numP` primes (reuse the `residueFold`/`shiftGate` fold shape),
   swap `dlogLoop1` into the GAP-1 bridge, evaluate the formula at paper parameters.

**Deferred / honest scope:** the per-prime uncompute-merge (opt. 3, `main.tex:947`), deferred-phase merging
(opt. 4), and the subtraction-flip 2.5n adder (opt. 5) are *cost-reducing* refinements — Milestones target the
un-merged windowed cost first; merged-cost refinements are a later pass. The exact 6.5×10⁹ is a grid-scan
optimizer output; we prove the symbolic formula + evaluate, not a magic constant.

*Grounded in `main.tex:864-1002` (loop1 dlog method + the three cost primitives) and the residue defs in
`ResidueArith.lean`/`ResidueGate.lean`/`ResidueFold.lean`, 2026-07-12.*
