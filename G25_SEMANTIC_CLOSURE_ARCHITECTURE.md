# Gidney-2025 semantic closure — THE CONSOLIDATED SPECIFICATION

**2026-08-03, revision 2.** Supersedes the planning half of `HANDOFF_G25_SEMANTIC_CLOSURE.md` and
revision 1 of this file. Marked **[V]** = verified by me from source, **[N]** = established
numerically by `.recycle_design/validate_g25_frozen_weld.py` (exit 0), **[I]** = inferred.

Revision 1 made a claim this revision **retracts**: that the chain's factoring endpoint is proved.
It is not. See §1.1.

---

## §0. THE PRINCIPLE THIS REVISION IS BUILT ON

*If something is load-bearing, it belongs in the SPEC, before the proof.*

Applying that to the classical `Nat` arithmetic — the part revision 1 identified as load-bearing —
immediately produced **three defects that every existing guard is blind to** (§1). None of them is
a proof failure. All three are things the specification never said, and could not say, because the
G25 spec layer contains no arithmetic at all.

**The measurement:** `Gidney2025/Direct/Spec.lean` is 3767 lines, 12 structures, 8 `Valid`
predicates. Every clause is `base` / `count` / `stride` / `Disj` / `hi` / `span` / `footprint` /
`window`. **[V]** It never mentions `N`, the prime set `P`, the generator `g`, the truncation `t`,
or any computed value. Even `LoopPerPrimeCfg` — the most consolidated config, added specifically to
state cross-loop sharing — carries only widths and 21 disjointness clauses. (Every apparent
"residue" hit in the file is `w % r.stride`, a *wire-index* residue. The word collides.)

⇒ **The spec specifies where the registers sit. It never specifies what the circuit computes.**

---

## §1. DEFECTS FOUND BY LIFTING THE ARITHMETIC INTO THE SPEC

### 1.1 ⚠ RETRACTION — the chain does **not** reach "factors N" **[V]**

Revision 1 said the endpoint was *"deterministic, proven"*. That was wrong, and I took it from a
doc rather than from source.

```lean
theorem ekera_hastad_recovery (p q d N : ℕ) (hd : d = p + q - 2) (hN : N = p * q)
    (hp : 2 ≤ p) (hq : 2 ≤ q) :
    p * (d - p + 2) = N ∧ p * p + N = (d + 2) * p          -- EkeraHastad.lean:53-55
```

**`p` and `q` are universally quantified INPUTS.** The theorem does not produce a factor from
`(d, N)`; it certifies identities about a factorisation you already hold. Its proof is
`subst hN; rw [hq2]; exact ⟨rfl, …⟩`. The docstring's *"Solving the quadratic for `p` recovers the
prime factors"* is **not formalized anywhere**. Nor is any primality hypothesis used.

Two arrows are therefore missing from the chain, and exist nowhere in the tree:
* **(A)** τ-good pair + t-balanced lattice ⇒ lattice enumeration returns `d` (Ekerå-2023 Thm 1).
* **(B)** from `(d, N)` alone, solve `X² − (d+2)X + N` and return a nontrivial divisor.

And `ekera_success_to_factors` (`EkeraSuccess.lean:247`) is `A ∧ B` where `A` (about a record `S`)
and `B` (about `p,q,d,N`) **share no variable** — glued by `And.intro`.
⇒ `hd : d = p + q - 2` is a **load-bearing assumption carried in every capstone**.

### 1.2 ⚠⚠ LIVE DEFECT — the accumulator modulus disagrees with the constants' modulus **[V][N]**

`lookup4Val` (`Gidney2025Direct.lean:560-569`) **hardwires** the toy instance and reduces every
constant mod `M = Residue.N >>> Residue.t = 730295`. The circuit then **accumulates mod the
environment variable `trunc`** (`lookup4`/`biasTo` :571, `pyLoop4` :2196).

For the paper's arithmetic these must be the same modulus. **In neither shipped environment are
they:** `smallD` has `trunc = 733` (:1620); `rsaD` has `trunc = 2³³−5` (:1720); `M = 730295`.

Measured cost at the validated instance:

| base | deviation at `Q = M` (correct) | deviation at shipped `Q = 733` | allowance |
|---|---|---|---|
| 2 | 8 | 476053496 | 210325198 |
| 5 | 1048451 | 442498947 | 210325198 |
| 17 | 4189391 | 629140687 | 210325198 |

⇒ **`smallD`'s loop4 does not compute the paper's arithmetic.** Addends run to 730294 into a
mod-733 accumulator. Worse, `smallD`'s `f = 10` gives an 11-bit accumulator while `M` needs 20 —
**`smallD` cannot represent this instance's arithmetic at any `trunc`.**

**Why no guard catches it:** the end-to-end `#guard` (:3005) compares the circuit against
`pyApproxModexp`, which accumulates mod `trunc` **too**. The oracle restates the input — the shape
`guard-oracle-must-not-restate-input` warns about.

**Fix:** `lookup4Val` must take the instance as a parameter instead of hardwiring
`Residue.N/L/t`, and the spec must carry `hTruncIsM : trunc = N >>> t` and `hAccFits : N >>> t ≤ 2^f`.

### 1.3 ⚠⚠ INTERFACE DEFECT — CFS's chain is stated on an exponent the frozen program never forms **[V][N]**

CFS handles Ekerå–Håstad by *combining*: `E = combinedExp nx d e = x + d·y` with `d = N−1`, then
running single-base `modexpProd g N M E`. The frozen program **never combines** — it carries two
dlog tables (`dTable` over `g`, `dTableH` over `h`) selected per exponent bit by `dAtEH`.

These are different unreduced integers, and the difference is fatal:

| exponent (y ≠ 0) | `prodEH < L` | `prodC < L` | frozen route correct | CFS route correct |
|---|---|---|---|---|
| 4096, 4097, 8192, 4099, 12288, 20480, 4352, 6144 | **True** (8/8) | **False** (0/8) | **8/8** | **0/8** |

Because `E = x + d·y` with `d = N−1` is ~40 bits, `modexpProd` multiplies ~20 factors and needs
`L ≥ N⁴⁰`. The instance has `L ≥ N²`. **Welding to `residue_modexp_via_crt` would put the entire
chain under an unsatisfiable hypothesis — true, green, and empty.**

⇒ The frozen program's two-base route is the *better* one (fewer factors). What is needed is a
**two-base exactness lemma**, with the premise written **directly** as `modexpProdEH … < L`, never
as `N^m ≤ L`.
★ Reuse: `residue_no_wraparound (V N L) (h : V < L) : V % L % N = V % N` (`ResidueArith.lean:35`)
is base-agnostic and carries over verbatim. Only `modexpProd_modEq` needs a twin. **[V]**

### 1.4 Other spec holes confirmed **[V]**

* `trunc`, `ell`, `cl`, `f` are **never linked to the instance**. `Layout.lean:1016` admits one:
  *"⚠ AND NO GUARD IN THE PROGRAM ASSERTS IT"* — nothing ties `ell`/`cl` to `bitLen (pAt i)`.
* Window coverage is unguarded: `W3a·w3 ≥ cl`, `W3b·w3 ≥ ell`, `W4·w4 ≥ ell+1` are stated in
  comments (`Gidney2025Direct.lean:2372`) and enforced nowhere. At `smallD`, `W3b·w3 = 8` and
  `W4·w4 = 9` against `ell = 16` — **both short by about half**.
* `W1·w1 = 1284 > m = 1280` at `rsaD`: the address cascade reads **4 wires past `Q_exponent`**,
  into `Q_dlog`. Pinned by the file's own guard (:2058-2063) as a fact, not rejected.
* `maskBits` is completely unconstrained — nothing ties `2^maskBits` to any deviation or to `S`.
* **No `runAt` ↔ `denote` theorem exists** (`GateLang.lean:855` vs `:926`). Every `#guard` lives on
  `runAt`; every proof would live on `denote`.
* **No `Circ` → `Gate` faithful route exists.** `Circ.toGate?` returns `none` on `H`/`Rz`/`measure`/
  `cif` (`GateLang.lean:994`); the total `Circ.toGate` maps all four to `.I` (:290-293). So a
  `Gate`-level weld would be an **erasure** of the mask, the releases and the vent phases.
  ⇒ **The weld must live at the `Nat` layer, not the `Gate` layer.**

---

## §2. THE CHAIN, CORRECTED

```
frozen Circ  gShor / gApproxModexp / gOnePrime            (Gidney2025Direct.lean:2797/1332/1315)
  |  [V] #guard, on Circ.runAt, at ONE parameter set, vs the program's own model
  |      (!) blind to defect 1.2 -- the model shares the defect
  v
pyApproxModexp = loop1 . loop2 . loop3 . loop4                            (:2981)
  |  ##########  THE GAP: G2 (arrow M2), G3, G4  ##########
  |  [N] M2 validated 102/102 ; domain obligation exact 17/17
  v
Nat-level CFS: modexpProdEH / crtBasis(=contribOf) / residue_no_wraparound
  |  [V] axiom-clean; ⚠ needs the TWO-BASE twin (1.3), NOT residue_modexp_via_crt
  v
g^x h^y mod N, deviation <= A*Delta_N(L) + A*2^t
  |  [V] proved on a CFS Gate object -- a DIFFERENT circuit from the frozen one (1.4)
  v
approx_periodic  ->  Ekera-Hastad
  |  ⚠⚠ (A) lattice enumeration -> d : DOES NOT EXIST
  |  ⚠⚠ (B) (d,N) -> a divisor   : DOES NOT EXIST  (1.1)
  v
FACTORS OF N   -- NOT REACHED. `d = p+q-2` is assumed in every capstone.
```

---

## §3. THE CONSOLIDATED SPEC — five layers, everything lifted

Each layer is independently statable and independently checkable. **The circuit is a FIELD**;
every anti-vacuity condition is a **count or an exhibited witness**, never a shape test.

### Layer I — `G25Instance` : the arithmetic instance (pure number theory, no circuit, no layout)

```lean
structure G25Instance where
  N g f t : Nat
  P       : List Nat
  hN      : 2 ≤ N
  hPrime  : ∀ p ∈ P, Nat.Prime p
  hCop    : P.Pairwise Nat.Coprime
  ht      : t = bitLen N - f                    -- ties the truncation to the modulus
  hL2     : N ^ 2 ≤ P.prod                      -- eq:bound-L at the shipped instance
  hDeltaL : P.prod % N < N >>> f                -- ASSUMPTION 1, carried explicitly
  hMfits  : N >>> t ≤ 2 ^ f                     -- ⚠ NEW (defect 1.2): the accumulator must hold M
```
Non-vacuity, in the same increment: the `Pbad` negative control (`35597 → 35603`) satisfies every
structural clause and **violates `hDeltaL`**, and the approximation then collapses. **[N]**

### Layer II — `G25Layout` : the link Spec.lean never states

Extends the existing `LoopPerPrimeCfg` (reuse it; do not re-derive the 21 `Disj` clauses) with the
**instance links**, all currently absent:

```lean
structure G25Layout extends LoopPerPrimeCfg where
  inst      : G25Instance
  hEll      : ell = maxBitLen inst.P            -- Layout.lean:1016 admits this is unasserted
  hCl       : cl = ell                          -- py:47 compressed_len = p.bit_length()
  hTruncIsM : trunc = inst.N >>> inst.t         -- ⚠ DEFECT 1.2 — violated by BOTH environments
  hCover3a  : cl   ≤ numWin3a * w3              -- ⚠ unguarded today
  hCover3b  : ell  ≤ numWin3b * w3              -- ⚠ violated at smallD (8 < 16)
  hCover4   : ell + 1 ≤ numWin4 * w4            -- ⚠ violated at smallD (9 < 17)
  hCover1   : m ≤ numWin1 * w1                  -- and NO overrun: rsaD has 1284 > 1280
  hNoOverrun : numWin1 * w1 ≤ m                 -- ⚠ FAILS at rsaD — reads into Q_dlog
  hLoop2Dom : ∀ p ∈ inst.P, ∀ x, x < (p-1) * 2 ^ (dlogW - cl)   -- loop2's own documented premise
```

### Layer III — `G25ValueSpec` : what the program computes (entirely absent today)

```lean
structure G25ValueSpec where
  lay        : G25Layout
  body       : Circ
  hFrozen    : body = Gidney2025Direct.gApproxModexp                        -- rfl anchor
  -- G1a  the silent seam: runAt (where every #guard lives) vs denote (where proofs live)
  hRunDenote : ∀ s, readOf (Circ.runAt env aenv 0 body (arrOf s))
                     = (Circ.denote env aenv body s).1
  -- G1   circuit -> model   (today a #guard at ONE parameter set; must become a theorem)
  hModel     : ∀ E, readAcc (Circ.denote env aenv body (seed E)) = (pyApproxModexp … E).2
  -- G2   ARROW M2 — validated 102/102, unproved
  hM2        : ∀ i < lay.inst.P.length, ∀ x y,
                 pyLoop3 … i (pyLoop2 … (pyLoop1 … i 0 (x,y)))
                   = modexpProdEH lay.inst x y lay.mx % lay.inst.P.get i
  -- G3   residue -> truncated CRT accumulation
  hM1        : (pyApproxModexp … E).2 = cosetSum … % (lay.inst.N >>> lay.inst.t)
  -- G4   THE DOMAIN OBLIGATION — stated DIRECTLY, never as N^m ≤ L  (defect 1.3)
  hNoWrap    : modexpProdEH lay.inst x y lay.mx < lay.inst.P.prod
  -- G5   ancilla cleanliness — the state must factorise
  hClean     : ∀ E, readDlog (…) = 0 ∧ readHelp (…) = 0 ∧ readRes (…) = 0
  -- G6   anti-vacuity, as COUNTS and WITNESSES
  hOps       : 0 < comOps (lowerOf body)
  hVaries    : ∃ E₁ E₂, readAcc … E₁ ≠ readAcc … E₂
  hAllPrimes : ∀ i < lay.inst.P.length, cosetOf … i ≠ 0
```

### Layer IV — `G25PhaseSpec` : the obligation bit-value work provably cannot reach

`powerProductRelease` (`GidneyPrograms.lean:439-452`) is `H ; measure ; cif (CZ ; X)` — an
**X-basis** measurement with a CZ fixup. **[V]** `pureOf`/`denote` is provably blind to the sign,
and `dSem_cannot_see_phase` (`DensityParametric.lean:4403`) proves `dSem (Rz q k) = dSem skip` by
`rfl`. So this layer needs a **value map AND a sign map** — `SignedBasisAction` is the carrier.
Obligation: the outcome-conditioned corrections **cancel**. Status: numerically spiked, unproved.

### Layer V — `G25LiftSpec` : basis states ⇒ the scattered superposition

Consumes Layers III + IV. The lift machinery already exists (~8 lemmas, 3–6 lines each from
`Matrix.mul_sum`). **Linearity is not the bottleneck and never was.** Must also constrain
`maskBits`, which is free today (§1.4).

---

## §4. REUSE LEDGER — build only what is genuinely missing

| need | reuse | build |
|---|---|---|
| no-wraparound step | ✅ `residue_no_wraparound` — base-agnostic, verbatim | — |
| CRT reconstruction | ✅ `reconstruction`, `crtBasis_delta` (`crtBasis` = `contribOf`) | — |
| exactness | — | **two-base `modexpProdEH_modEq` twin** (1.3) |
| layout validity | ✅ `LoopPerPrimeCfg` + its 21 `Disj` clauses | the **instance links** (Layer II) |
| deviation algebra | ✅ `modDev_*`, `modDev_apprAccM` | its non-triviality side condition |
| linearity lift | ✅ ~8 existing lemmas | a consumer |
| factoring endpoint | ❌ nothing usable | arrows (A) and (B) — **new mathematics** (1.1) |

---

## §5. NUMERICS — `.recycle_design/validate_g25_frozen_weld.py`, exit 0

A: transcription reproduces the repo's published numbers exactly · B: **arrow M2 holds 102/102** ·
C: `modexpProd < L` ⟺ exact ⟺ within bound, **17/17 no exceptions** · D: negative control fires ·
E: the two-base vs combined-exponent interface split (8/8 vs 0/8) · F: **defect 1.2 measured**.

---

## §5b. WHAT LANDED IN LEAN (2026-08-03) — 21 theorems, 12 `#guard`, 19 `#verify_clean`

All three modules elaborate with **zero errors**, **0 `sorry`**, **0 `native_decide`**, **0
tactic-position `decide`**, and are imported from `FormalRV.lean`.
✅ **`lake build` VERIFIED.** The six modules built as explicit targets (3738 jobs, exit 0) *and*
the **ROOT build is GREEN**: `Build completed successfully (10353 jobs)`, **0 errors, 0 `sorry`
warnings**, with all **49** `#verify_clean` in these modules accepting inside the root build. The
only REJECT in either log is `ProofGate`'s own deliberate self-test fixture.
⚠ This also SUPERSEDES the standing note that the root build is red — it was, on 2026-07-31; it is
not now. Do not inherit either colour: run it.

### `FormalRV/Shor/CFS/EHFactorRecovery.lean` — **DEFECT 1.1 RESOLVED: arrow (B) now exists**
`ehFactor` / `ehCofactor` **compute** a factorisation from `(d, N)` alone. The keystone is
`eh_recovers_a_nontrivial_divisor : ehFactor d N ∣ N ∧ 1 < ehFactor d N ∧ ehFactor d N < N` —
`p` and `q` occur only in the hypotheses, so the conclusion is about public data. That is the
statement `ekera_hastad_recovery` could not make. Plus `eh_recovery_is_a_factorisation`
(`ehFactor · ehCofactor = N`) and `ehDisc_eq` (the discriminant is the perfect square `(q−p)²`).
Guards at 3599 = 59·61, 15 = 3·5, 303 = 3·101, with a **negative control** (a wrong `d` yields no
divisor).
⚠ A control I first wrote was itself defective: at the *balanced* 3599, `Nat.sqrt 3599 = 59` equals
the answer, so "not secretly `Nat.sqrt`" needs an **unbalanced** instance. Now uses 303.
⚠ Scope: arrow **(A)** — that the quantum shots deliver `d` — remains open and assumed.

### `FormalRV/Shor/CFS/ResidueArithTwoBase.lean` — **DEFECT 1.3 RESOLVED**
`modexpProdEH` + `residue_modexp_exact_two_base`, with the premise written **directly** as
`modexpProdEH … < L`. `residue_no_wraparound` reused verbatim; the only new content is
`modexpProdEH_modEq`, one `Nat.ModEq.mul` of two single-base instances. Anti-vacuity is a
**discriminating pair**: the premise is satisfiable (`two_base_premise_is_satisfiable`) *and* a real
restriction (a guard where the product exceeds the bound), plus a guard showing the two-base and
combined-exponent products really are different integers.

### `Gidney2025/Direct/InstanceSpec.lean` — **LAYER I SETTLED; DEFECT 1.2 PINNED**
`G25Instance` with all eight obligations as fields, including the two that existed nowhere:
`hMfits` (new) and `hDeltaL` (Assumption 1, now explicit). Inhabited by `validated` at the repo's
own instance — primality by `norm_num`, coprimality by `rfl` on `Nat.gcd`, no `decide`.
Defect 1.2 is now **theorems**: `smallD_trunc_is_not_the_instance_modulus`,
`rsaD_trunc_is_not_the_instance_modulus`, and
`smallD_cannot_represent_the_instance_modulus` — `smallD`'s `f = 10` gives an 11-bit accumulator and
`M = 730295` needs 20, so **no choice of `trunc` repairs `smallD`**.
`hMfits_discriminates` shows the field accepts the good instance and rejects the bad one.
Negative control: the perturbed prime set satisfies every structural clause and **fails**
`hDeltaL`.

### `ProgramAdapters/CircRunAtDenote.lean` — **★★★★★ G1a CLOSED** (17 theorems)
The `runAt`↔`denote` seam had no theorem and — the reason why — `rd`/`wr`/`growTo` had **no lemmas
at all**. Now they do: `rd_push`, `rd_growTo` (read-transparency), `size_growTo`, and **`rd_wr`**,
the write law that makes an `Array Bool` read at a `false` default provably a total function and
`wr` the pointwise update.

`RunAtDenoteAgree` names G1a with three conjuncts (payload above the offset / classical register,
unshifted on both sides / frame below the offset), and **`runAt_denote_agree` discharges it at all
18 constructors** by structural induction universal in the variable environment — the loop arms
rebind it, so a fixed-`env` statement could not carry its own IH. One `foldl_agree` serves all
three loop forms. The headline corollaries `runAt_eq_denote_at_zero` and
`..._classical_at_zero` are at `off = 0`, the form every frozen-program `#guard` is stated at.

⇒ **The `#guard` evidence on `runAt`/`runOn` is now transferable to a `denote`-based proof.** That
transfer *was* the obligation.

★ Where each conjunct earned its keep: `embed` is the only case with real content — where `runAt`'s
accumulating `off` meets `denote`'s state-window shift — and its below-`d` branch is discharged by
**conjunct 3 and nothing else**. `measure`/`cif` are where **conjunct 2** matters: neither semantics
offsets the classical slot, which is exactly the convention `toBaseCom` breaks.

⚠ **Scope pinned as theorems, not prose** (§3d): `offset_is_load_bearing` shows the two semantics
are *not* the same function on the nose, so the bridge is a real reconciliation;
`h_and_rz_are_identity_on_both_rails` and `call_and_prim_are_identity_on_both_rails` show those
arms are trivial *because both semantics agree they carry no bit-value meaning*. So the bridge
transfers **bit values only** — nothing about the scatter mask, the vent's phase, or an un-expanded
`call`.

### `Gidney2025/Direct/Loop4Modulus.lean` — **DEFECT 1.2: characterised, and the repair PROVED**
Three parts, none of which edits the frozen program:
1. **The hardwiring is now visible and parametric.** `lookup4ValAt` takes the instance as arguments,
   and `lookup4Val_eq_lookup4ValAt` proves **by `rfl`** that the shipped function IS that general one
   at `(Residue.N, Residue.L, Residue.t)`. A spec can now quantify over instances.
2. **The coherence condition is proved SUFFICIENT.**
   `addends_fit_when_trunc_is_the_table_modulus`: when `trunc = N >>> t` — exactly the spec field
   `G25Instance.hTruncIsM` — every loop4 addend is `< trunc`, so the accumulation never wraps on a
   single add. *That is the repair, as a theorem.*
3. **It is proved NECESSARY on the real table data.** `#guard`s exhibit actual constants exceeding
   `smallD`'s `trunc = 733`, with an attributable control showing the *same* constants fit under
   `730295` — so the failure is attributable to `trunc`, not to the table. And
   `smallD_accumulator_cannot_hold_the_table_modulus` shows `smallD`'s 11-bit accumulator cannot
   hold a 20-bit modulus at **any** `trunc`.

⇒ The defect is now a **characterisation**: the arithmetic is coherent **iff** `hTruncIsM` holds,
and the shipped environments provably fail it.

⚠ **What remains, stated plainly.** `lookup4Val` is still not re-pointed at `trunc`, and the shipped
environments are unchanged. Both are in the FROZEN program layer; the change alters the table DATA
every `#guard` in that file depends on, and it cannot be validated without a build. It is now a
one-line substitution whose correctness is already proved (part 2) — but it is an **owner's call**,
not something to land unverified while other builds are reading that file.

### `Gidney2025/Direct/WindowDecomposition.lean` — **the coverage obligations, promoted from comments**
Every loop of the frozen program reads a register in `w`-bit windows, and
`Gidney2025Direct.lean:2372` states the coverage conditions **in prose only** — no `Valid` clause,
no guard, no theorem.

* **`sum_windows_eq_mod` is UNCONDITIONAL**: the windowed sum is `x % 2^(W*w)` for every `x`. Stated
  this way deliberately — an unconditional law cannot be vacuous, and it makes the LOSS explicit
  rather than hiding it behind a side condition. `sum_windows_eq` is then the corollary under
  coverage.
* `Covers w W len` names the obligation (with a `Decidable` instance so call sites discharge it by
  evaluation), and `sum_windows_eq_of_covers` is the form the loops need.
* `windows_lose_data_without_coverage` proves the loss is real: below coverage the windowed value is
  **strictly smaller**.
* ⚠ **`smallD` violates all three.** `smallD_loop3_windows_cannot_cover_the_residue` is a theorem;
  guards pin `W3b·w3 = 8` against `bitLen (pAt 0) = 16`, `W3a·w3 = 8` against `cl = 16`, and
  `W4·w4 = 9` against `ell+1 = 17` — with a **satisfiability control** (`W3a = W3b = 8` works), so
  these are real failures rather than an unmeetable clause.

⇒ Together with D1 this is the second reason the end-to-end `#guard` at `Gidney2025Direct.lean:3005`
exercises the program's **plumbing** and not this instance's arithmetic.

## §6. STATUS AND ORDER OF WORK

**No Lean written or built this session.** Builds not mine were running for most of it; the machine
is free as of this writing but the spec had to be settled first — which is the point of the
exercise, and which is what found §1.2 and §1.3.

**Done:** ~~(1) `G1a`~~ **CLOSED**. ~~(2) the two-base exactness twin (1.3)~~ **CLOSED**.
~~arrow (B), the factoring endpoint (1.1)~~ **CLOSED**. ~~Layer I~~ **SETTLED**, with 1.2 pinned.

**Remaining order:** (0) fix defect 1.2 in the *program* — parameterise `lookup4Val`; everything
downstream of loop4 is meaningless until the accumulator modulus and the constants' modulus are the
same. (3) `G2`/M2 — pure `Nat`, numerically known true (102/102), but it needs the `dTable` entries
proved to be discrete logs, which is a real induction over `dlogsOf`. (4) `G1` — promote the
end-to-end `#guard` to a theorem, now that G1a makes the rail transferable. (5) Layers IV (phase)
and V (superposition). (6) **a root `lake build`.**

**Do not** weld at the `Gate` layer (it erases the mask, releases and phases), **do not** target
`residue_modexp_via_crt` (unsatisfiable premise), and **do not** describe the chain as reaching
"factors N" (§1.1).
