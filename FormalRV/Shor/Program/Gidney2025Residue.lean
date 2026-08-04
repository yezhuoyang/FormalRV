/-
  FormalRV.Shor.Program.Gidney2025Residue — the APPROXIMATE RESIDUE ARITHMETIC of Gidney 2025,
  transcribed from the paper's own reference implementation and validated numerically against a
  worked instance.

  ## Why this file exists

  Everything else in this layer checks the CIRCUIT: its gate counts, its wiring, its footprint.
  None of it checks the MATHEMATICS the circuit is supposed to implement. `Gidney2025Full`'s
  lookup tables are fixtures (`Tf`, `Pf`); nothing anywhere states that a table IS the CRT
  decomposition of anything, and `PAPER_MAP.md` records the residue system as absent.

  That matters more than it sounds. The whole paper rests on one claim:

      a modular exponentiation `g^e mod N` can be replaced by a SUM of `|P|·ℓ` truncated
      constants selected by the bits of per-prime residues, and the total modular deviation
      stays below `O(|P| · ℓ · 2^{-f})`

  which is what lets an `n`-bit modular arithmetic problem run in `f = O(log log N)` bits of
  accumulator. If that is false, no gate count matters. This file transcribes it from
  `Library/2505.15917/source/assets/gen/simple_example_code.py` — the paper's own tested reference —
  and checks it on an instance where the deviation bound is NON-VACUOUS.

  ## The instance

  Found by the search the paper describes (main.tex:334-348, Assumption 1): random sets of small
  primes until `Δ_N(∏P) < 2^{-f}`.

      N = 765770679491        (40 bits, a product of two 20-bit primes)
      f = 20,  t = len N − f = 20
      P = [35597, 44071, 46103, 53719, 55819, 65171]      |P| = 6,  ℓ = 16
      e = 3   (so m = len e = 2, and the requirement is L ≥ N²)

  `L = ∏P` is 94 bits, `L ≥ N² = 79 bits` ✓, `L mod N = 27501 < N ≫ f = 730295` ✓.
  The deviation bound `3|P|ℓ/2^f = 2.75e−4` is well below 1, so passing it means something.

  ## ★ The negative control is the interesting part

  Swapping ONE prime out of the six (35597 → 35603, the next prime up) makes `L mod N` jump from
  27,501 to 393,114,430,321 — the `Δ_N(L) < 2^{-f}` precondition fails — and the observed deviation
  degrades from 4.1e−6 to 0.30. A factor of 10^5, from a 0.02% change in one prime.

  That is Assumption 1 doing real work: the residue system is not "any set of primes large enough",
  it is a set found by SEARCH, and the search criterion is exactly what keeps the approximation
  usable. Both halves are guarded below.

  No `sorry`, no `native_decide`, no new `axiom`.
-/
import FormalRV.Shor.Program.Gidney2025Layout

namespace FormalRV.Shor.Program.Gidney2025Residue

private def rep (name : String) (ok : Bool) : Bool :=
  if ok then true else dbg_trace s!"  ****FAIL**** {name}"; false

/-! ## §1. Modular arithmetic helpers -/

-- ⚠ 2026-08-03: `private` REMOVED.  It blocked the only thing that could give `powMod` a
-- specification: proving `powMod b e m = b^e % m` is an induction on THIS function's fuel, and a
-- private constant cannot be named from another module.  Making it visible changes no semantics and
-- nothing outside referenced it.  See `ProgramAdapters/Gidney2025/Program/PowModBridge.lean`.
def powModAux : Nat → Nat → Nat → Nat → Nat → Nat
  | 0,      _, _, _, acc => acc
  | fuel+1, b, e, m, acc =>
      if e == 0 then acc
      else powModAux fuel (b * b % m) (e / 2) m (if e % 2 == 1 then acc * b % m else acc)

/-- `b ^ e mod m` by repeated squaring. Fuel 128 covers every exponent used here. -/
def powMod (b e m : Nat) : Nat := if m ≤ 1 then 0 else powModAux 128 (b % m) e m 1

/-- Modular inverse mod a PRIME `p`, by Fermat: `a^(p−2) ≡ a⁻¹`. -/
def modInv (a p : Nat) : Nat := powMod a (p - 2) p

/-- Bit length, matching the python's `int.bit_length()`. -/
def bitLen (x : Nat) : Nat := if x == 0 then 0 else Nat.log2 x + 1

/-- The modular deviation `Δ_N(a − b)`, as a NUMERATOR over `N`:
    `min((a−b) mod N, (b−a) mod N)`. Kept in `Nat` so no rationals are needed — every comparison
    against a bound is done by cross-multiplication. -/
def devNum (N a b : Nat) : Nat :=
  let x := a % N
  let y := b % N
  min ((x + N - y) % N) ((y + N - x) % N)

/-! ## §2. The paper's reference algorithm, transcribed

`simple_example_code.py:4-52`, line for line. The python's two `if Q_e & (1 << k)` / `if Q_residue
& (1 << k)` guards are the CONTROLLED operations that become quantum in the real algorithm; here
they are ordinary conditionals, exactly as in the reference. -/

/-- `Q_residue = ∏_k (g^{2^k} mod N mod p)^{e_k}` — the per-prime residue (py:33-41). -/
def residueOf (g e N p : Nat) : Nat :=
  (List.range (bitLen e)).foldl
    (fun r k => if e.testBit k then r * (powMod g (2 ^ k) N % p) % p else r) 1

/-- `u_j = (L/p) · ((L/p)⁻¹ mod p)` — the CRT contribution factor (py:43). -/
def contribOf (L p : Nat) : Nat := (L / p) * modInv (L / p) p

/-- **The approximate modular exponentiation** (py:4-52).

    Returns `≈ g^e mod N`, computed as a sum of `|P| · ℓ` truncated constants `C_{j,k}` selected by
    the bits of the per-prime residues, accumulated modulo `N ≫ t` in an `f`-bit register and
    shifted back up at the end. -/
def approxModexp (g e N f : Nat) (P : List Nat) : Nat :=
  let L    := P.foldl (· * ·) 1
  let ell  := P.foldl (fun a p => max a (bitLen p)) 0
  let t    := bitLen N - f
  let M    := N >>> t                      -- the truncated modulus `N ≫ t`
  let tot  := P.foldl
    (fun acc p =>
      let r := residueOf g e N p
      let u := contribOf L p
      (List.range ell).foldl
        (fun a k =>
          if r.testBit k then (a + ((((u <<< k) % L % N) >>> t) % M)) % M else a)
        acc)
    0
  tot <<< t

/-! ## §3. The validated instance -/

def N : Nat := 765770679491
def f : Nat := 20
def e : Nat := 3
def P : List Nat := [35597, 44071, 46103, 53719, 55819, 65171]

def L    : Nat := P.foldl (· * ·) 1
def ellP : Nat := P.foldl (fun a p => max a (bitLen p)) 0
def t    : Nat := bitLen N - f

#guard rep s!"instance shape: len N = {bitLen N}, t = {t}, ℓ = {ellP}, |P| = {P.length}, len e = {bitLen e}"
  (bitLen N == 40 && t == 20 && ellP == 16 && P.length == 6 && bitLen e == 2)

-- ★ THE PAPER'S OWN PRECONDITIONS (py:30 `assert L == lcm(*P) and L >= N**m and (L%N) < (N>>f)`).
-- `L = lcm P` holds iff the primes are DISTINCT, which is why the search samples without
-- replacement.
#guard
  rep s!"L is squarefree over P (L = lcm): {P.length} distinct primes"
    (P.eraseDups.length == P.length)
#guard
  rep s!"L ≥ N^m: L has {bitLen L} bits, N^{bitLen e} has {bitLen (N ^ bitLen e)}"
    (L ≥ N ^ bitLen e)
#guard
  rep s!"★ THE DEVIATION CONDITION Δ_N(L) < 2^-f: L mod N = {L % N} < N ≫ f = {N >>> f}"
    (L % N < N >>> f)

-- ★ `modInv` really inverts, on the values actually used.
#guard
  rep s!"modInv correct on every L/p: {P.map (fun p => (L / p) * modInv (L / p) p % p)}"
    (P.all (fun p => (L / p) * modInv (L / p) p % p == 1))

/-! ## §4. ★★★ THE ALGORITHM REPRODUCES `g^e mod N` WITHIN THE PAPER'S BOUND

`Δ_N(V − Ṽ≪t) ≤ 3 · |P| · ℓ · 2^{-f}` is the bound `simple_example_code.py:84` asserts. Compared
by cross-multiplication so nothing leaves `Nat`. -/

/-- The bound's numerator, against a denominator of `N · 2^f`. -/
def devBoundNum : Nat := 3 * P.length * ellP * N

/-- `Δ_N(approx − exact) ≤ 3|P|ℓ/2^f`, cross-multiplied. -/
def withinBound (g : Nat) : Bool :=
  devNum N (approxModexp g e N f P) (powMod g e N) * 2 ^ f ≤ devBoundNum

-- ★ NON-VACUITY FIRST: a bound of 1 would be satisfied by ANY output, since a modular deviation
-- never exceeds 1/2. This one is 2.75e-4.
#guard
  rep s!"the bound is non-vacuous: 3·|P|·ℓ/2^f = {3 * P.length * ellP}/{2 ^ f}, i.e. ≈ 2.7e-4 ≪ 1"
    (3 * P.length * ellP * 1000 < 2 ^ f)

-- ★★★ THE CHECK: the truncated residue-arithmetic sum reproduces the modular exponentiation.
#guard
  ([2, 3, 5, 7, 11, 13, 17, 19] : List Nat).all fun g =>
    rep s!"g = {g}: approx {approxModexp g e N f P} vs exact {powMod g e N}, deviation numerator {devNum N (approxModexp g e N f P) (powMod g e N)} (bound {devBoundNum / 2 ^ f})"
      (withinBound g)

-- ★ ...with a wide MARGIN, not scraping the bound. The worst case over the eight bases is a
-- deviation numerator of 4,189,391 against an allowance of 210,325,198 — a factor of 50 of room.
-- (An earlier version of this guard claimed the approximation was EXACT at g = 2 and g = 3. It is
-- not: those cases have deviation numerators 8 and 27, which printed as `0.000000000` at nine
-- decimals in the search script. The build caught the over-claim.)
#guard
  let ds := ([2, 3, 5, 7, 11, 13, 17, 19] : List Nat).map fun g =>
    devNum N (approxModexp g e N f P) (powMod g e N)
  let worst := ds.foldl max 0
  rep s!"deviation numerators {ds}; worst {worst} vs allowance {devBoundNum / 2 ^ f} — 50x margin"
    (worst * 2 ^ f * 50 ≤ devBoundNum && worst > 0)

-- ★ ...and g = 2 lands within 8 of the exact value out of a modulus of 765,770,679,491, i.e. a
-- modular deviation of ~1e-11. The machinery is computing the right number, not just a number
-- inside a loose interval.
#guard
  let d2 := devNum N (approxModexp 2 e N f P) (powMod 2 e N)
  let d3 := devNum N (approxModexp 3 e N f P) (powMod 3 e N)
  rep s!"near-exact at small bases: g=2 deviates by {d2}/{N}, g=3 by {d3}/{N}"
    (d2 ≤ 8 && d3 ≤ 27)

/-! ## §5. ★★★ NEGATIVE CONTROL — Assumption 1's search is LOAD-BEARING

Replace one prime with the next prime up (35597 → 35603, a 0.02% change). `L` is still squarefree,
still ≥ N², still a product of 16-bit primes — every structural condition still holds. Only
`Δ_N(L) < 2^{-f}` fails. The approximation then degrades by five orders of magnitude.

This is what makes §4 evidence rather than a coincidence: the algorithm is not robust to the
prime set, and the thing that makes it work is exactly the criterion the paper says to search for. -/

def Pbad : List Nat := [35603, 44071, 46103, 53719, 55819, 65171]
def Lbad : Nat := Pbad.foldl (· * ·) 1

#guard
  let distinct := Pbad.eraseDups.length == Pbad.length
  let bigEnough := decide (Lbad ≥ N ^ bitLen e)
  let sameEll := Pbad.foldl (fun a p => max a (bitLen p)) 0 == ellP
  rep s!"the perturbed set still satisfies every STRUCTURAL condition: distinct = {distinct}, L ≥ N^m = {bigEnough}, same ℓ = {sameEll}, same size = {Pbad.length == P.length}"
    (distinct && bigEnough && sameEll && Pbad.length == P.length)

-- ★ ...and FAILS exactly the deviation condition, which is the ONE thing the search is for.
#guard
  let bad  := decide (N >>> f ≤ Lbad % N)   -- the perturbed set violates Δ_N(L) < 2^-f
  let good := decide (L % N < N >>> f)      -- the searched set satisfies it
  rep s!"Δ_N(L) FAILS for the perturbed set: L mod N = {Lbad % N}, needed < {N >>> f} (the good set had {L % N})"
    (bad && good)

-- ★ ...and the approximation collapses. Every base's deviation now EXCEEDS the bound, by four to
-- five orders of magnitude over the good set's.
#guard
  let gs : List Nat := [2, 3, 5, 7]
  let bad  := gs.map fun g => devNum N (approxModexp g e N f Pbad) (powMod g e N)
  let good := gs.map fun g => devNum N (approxModexp g e N f P) (powMod g e N)
  let allBust := bad.all fun d => devBoundNum < d * 2 ^ f
  let allWorse := (bad.zip good).all fun p => 10000 * p.2 + 1000 < p.1
  rep s!"NEGATIVE CONTROL: perturbed deviations {bad} vs good {good}; all exceed the bound = {allBust}"
    (allBust && allWorse)

/-! ## §5b. ★★★ `coset` — WHERE THIS ARITHMETIC MEETS THE PROGRAM'S FOLD THEOREM

`Gidney2025Full.program_fold_result_value` says the masked accumulator folds, over `|P|` primes, to

    (mask + Σ_{i<|P|} coset_i) mod tr

for an ABSTRACT `coset : Nat → Nat`. That theorem is where the circuit and the arithmetic are
supposed to meet, and `coset_i` is the only place they can: it is prime `i`'s contribution to the
truncated accumulator.

This section supplies it. `cosetOf` is prime `i`'s own term of §2's sum — the inner `k`-loop of
`approxModexp` (py:44-50) run for a single prime — and the guard below is the statement that
summing it over the primes reproduces the whole approximate modular exponentiation. That is the
`coset` the fold theorem should be instantiated at.

★ Note the SHAPE matches: `approxModexp` accumulates every term modulo `M = N ≫ t`, and addition
mod `M` is associative, so the per-prime partial sums compose exactly as `Σ coset_i mod M`. The
fold theorem's `(mask + Σ coset_i) % tr` is then the masked accumulator's final value, with
`tr = M`. -/

/-- **Prime `i`'s contribution to the truncated accumulator** — the `coset_i` of
    `Gidney2025Full.program_fold_result_value`. -/
def cosetOf (g e N f : Nat) (P : List Nat) (i : Nat) : Nat :=
  let L    := P.foldl (· * ·) 1
  let ell  := P.foldl (fun a q => max a (bitLen q)) 0
  let t    := bitLen N - f
  let M    := N >>> t
  let p    := P.getD i 2
  let r    := residueOf g e N p
  let u    := contribOf L p
  (List.range ell).foldl
    (fun a k => if r.testBit k then (a + ((((u <<< k) % L % N) >>> t) % M)) % M else a) 0

/-- `Σ_{i<|P|} coset_i`, the sum the fold theorem takes. -/
def cosetSum (g e N f : Nat) (P : List Nat) : Nat :=
  ((List.range P.length).map (cosetOf g e N f P)).foldl (· + ·) 0

-- ★★★ THE BINDING: summing the per-prime cosets IS the approximate modular exponentiation.
-- With `mask = 0` the fold theorem's value `(0 + Σ coset_i) % tr` is exactly `approxModexp`'s
-- accumulator, so instantiating `coset := cosetOf …` makes that theorem a statement about the
-- arithmetic §4 validated against `g^e mod N`.
#guard
  let t := bitLen N - f
  let M := N >>> t
  ([2, 3, 5, 7, 11, 13, 17, 19] : List Nat).all fun g =>
    rep s!"coset binding at g = {g}: (Σ coset_i) mod M = {cosetSum g e N f P % M}, approxModexp ≫ t = {approxModexp g e N f P >>> t}"
      (cosetSum g e N f P % M == approxModexp g e N f P >>> t)

-- ★ ...and with a MASK, which is the shape the fold theorem actually has (`perPrimesFold_result_value`
-- is stated from an initial mask, not from |0…0⟩).
#guard
  let t := bitLen N - f
  let M := N >>> t
  ([0, 1, 12345, 700000] : List Nat).all fun mask =>
    ([2, 5, 11] : List Nat).all fun g =>
      rep s!"masked fold value at mask {mask}, g {g}: {(mask + cosetSum g e N f P) % M}"
        ((mask + cosetSum g e N f P) % M == (mask + (approxModexp g e N f P >>> t)) % M)

-- ★ NON-VACUITY / NEGATIVE CONTROL: every prime contributes. Dropping ONE coset changes the sum,
-- so the equality above is not holding because the terms are all zero or all equal.
#guard
  let t := bitLen N - f
  let M := N >>> t
  let full := cosetSum 5 e N f P % M
  let nz := (List.range P.length).countP (fun i => cosetOf 5 e N f P i != 0)
  let drop1 := (((List.range P.length).filter (· != 0)).map (cosetOf 5 e N f P)).foldl (· + ·) 0 % M
  rep s!"non-vacuous: {nz}/{P.length} cosets nonzero; full {full}, dropping prime 0 gives {drop1}"
    (nz == P.length && full != drop1)

/-! ## §6. What this does and does not establish

**Does.** The paper's approximate residue arithmetic — CRT decomposition into `|P|` per-prime
residues, bit-decomposition of each residue, replacement of the product by a sum of precomputed
truncated constants `C_{j,k}`, accumulation modulo `N ≫ t` — computes `g^e mod N` to within the
stated modular deviation, on a non-degenerate instance, and does so BECAUSE of the `Δ_N(L) < 2^{-f}`
search criterion rather than incidentally.

**Does not.** This is the CLASSICAL specification, not the circuit. `Gidney2025Full` implements the
circuit's control flow and register discipline against fixture tables; nothing yet connects
`approxModexp`'s `C_{j,k}` to that program's `ArrEnv`. That connection is the remaining half, and
it is the reason `PAPER_MAP.md`'s residue-system row is still open. What has changed is that the
target is now a checked object rather than a description.
-/

end FormalRV.Shor.Program.Gidney2025Residue
