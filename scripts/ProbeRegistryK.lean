/-  **OFF PATH, ON DEMAND — WHAT `CodeRegistry` ASSERTS, RECOMPUTED.**

    §0d lets `FormalRV/QParamQEC/CodeRegistry.lean` supply a logical basis where a `.qec` stays
    silent.  Two things it states are NOT checked on the parse path, deliberately and for measured
    reasons, and this script is what keeps them honest:

    * **`k`.**  `parseCodeType` checks a registry code's declared `k` against `lxBits.length`, not
      against `derivedK c = n − rank Hx − rank Hz`.  MEASURED: `rank lp20.hx` ALONE is 222 s, so
      `derivedK lp20` is ~7.5 min and `derivedK lp24` ~13 min — a cost every parse of every file
      naming the code would pay, on every build.  Below it is paid ONCE, here.
    * **`n`.**  Likewise checked against the registry's recorded `n` rather than by forcing the
      construction (~15 s for `lp20`).  Below it is forced and compared.
    * **the symplectic δᵢⱼ pairing** — `stabOK`'s last clause, which does not run on the registry
      path.  A BOUNDED part of it is recomputed here, on the masks.

    ## ⚠ RUN THIS WHEN A `BasisImport` IS REGENERATED.  NOTHING IN THE BUILD ENFORCES IT.

    That is the honest residual risk of the whole lane: if a `BasisImport` is regenerated with a
    truncated list, the registry's `k` moves with it and the `.qec` `k`-check follows silently.
    This script is the only thing that ties `k` back to the matrices.

    ## ⚠ WHY THE δ-SWEEP IS BOUNDED, AND WHY THAT IS NOT THE `PauliW` COST

    A FULL `k²` δ-sweep on `lp20` is 1224² = 1.5M parities.  In `File.commutes`' `PauliW`
    representation — `a.filter (fun f => b.any …)`, O(|a|·|b|) list scans at logZ mean weight 711 —
    that is ~505k element comparisons PER PAIR and the whole sweep is the ~20 h figure this lane
    kept quoting.  On MASKS it is one `&&&` and one parity per pair, MEASURED at ~72 ms for one
    index against the whole basis with the byte-folding parity below.  So the 20 h was the
    REPRESENTATION, not the mathematics.  The bound here is a time budget for a probe, not a limit
    of the method: raise `sweepK` to `k` and a full `lp20` sweep is ~90 s.

    ## ⚠ TIMING TRAP, RECORDED SO IT IS NOT REPEATED

    Two Lean timing harnesses in this lane's history reported `0 ms` for multi-second work: one
    evaluated the argument's pure `let`s BEFORE the clock started, the other left the result
    unforced until AFTER the clock stopped.  Every measurement below prints the VALUE between the
    two clock reads, and the `burn` phase must NOT read 0 ms. -/
import FormalRV.QParamQEC.File

open FormalRV.QEC FormalRV.QParamQEC

/-- Parity of a value that already fits in 64 bits — XOR-fold, six steps, no table. -/
def par64 (w : Nat) : Bool :=
  let x := w ^^^ (w >>> 32)
  let x := x ^^^ (x >>> 16)
  let x := x ^^^ (x >>> 8)
  let x := x ^^^ (x >>> 4)
  let x := x ^^^ (x >>> 2)
  let x := x ^^^ (x >>> 1)
  x % 2 == 1

/-- Parity of the population count, SIXTY-FOUR BITS AT A TIME.

⚠ `File.popPar` is one bit per step, so at width 4350 it is 4350 steps per pair; this is 68.  That
ratio is the whole reason the `k²` sweep looked infeasible. -/
def parNat : Nat → Nat → Bool
  | 0, _ => false
  | _ + 1, 0 => false
  | f + 1, x => Bool.xor (par64 (x % 18446744073709551616)) (parNat f (x / 18446744073709551616))

/-! ★ AND IT AGREES WITH `File.popPar`, WHICH IS THE ONE THE PARSER USES.  A faster parity that
disagreed would turn every δ-check below into a fiction. -/
#guard [0, 1, 3, 7, 255, 256, 0xdeadbeef, 0x1234567890abcdef, (1 <<< 200) ||| 0xff].all
  (fun x => parNat 400 x == File.popPar 400 x)

/-- A `CSSCode` row as a bitmask. -/
def rowMask (v : List Bool) : Nat :=
  v.zipIdx.foldl (fun acc p => if p.1 then acc ||| (1 <<< p.2) else acc) 0

structure Row where
  nm     : String
  /-- how many logical indices the bounded sweeps cover -/
  sweepK : Nat
  /-- run the (expensive) `derivedK` for this code -/
  doK    : Bool
  /-- run clause (e) — every swept logical against every generator -/
  doE    : Bool

/-- ⚠ `lp20` and `lp24` skip clause (e): it needs every generator as a mask, and forcing
`lp24.hx ++ lp24.hz` is ~3600 rows × 5278 `Bool`s.  `lpproc` and `lpTiny` carry it, and the
`LPRingCss.lean` theorems (`lp20_css_condition` &c.) are what covers the generators pairwise. -/
def rows : List Row :=
  [⟨"LPTiny", 3,  true, true⟩,
   ⟨"LPProc", 64, true, true⟩,
   ⟨"LP16",   64, true, false⟩,
   ⟨"LP20",   64, true, false⟩,
   ⟨"LP24",   64, true, false⟩]

def main : IO Unit := do
  let out ← IO.getStdout
  let mut pass := 0
  let mut total := 0

  -- ★ the harness must not read 0 ms for real work
  let b0 ← IO.monoMsNow
  let burn := (List.range 400000).foldl (fun a b => a + b) 0
  IO.println s!"burn = {burn}"
  let b1 ← IO.monoMsNow
  IO.println s!"[harness] burn {b1 - b0} ms — MUST NOT be 0"
  out.flush

  for r in rows do
    IO.println s!"── {r.nm}"
    out.flush
    let some (rn, rk) := CodeRegistry.nk? r.nm | do IO.println "  ✗ no nk? entry"; continue
    let some (lx, lz) := CodeRegistry.bits? r.nm | do IO.println "  ✗ no bits? entry"; continue

    -- (b)/(c): the basis lengths ARE the registry's k
    total := total + 1
    if lx.length == rk && lz.length == rk then
      IO.println s!"  ✔ basis lengths = registry k = {rk}"; pass := pass + 1
    else
      IO.println s!"  ✗ basis lengths {lx.length}/{lz.length} ≠ registry k {rk}"

    -- (a): no support bit at or above n
    let t0 ← IO.monoMsNow
    let aOK := (lx ++ lz).all (fun m => (m >>> rn) == 0)
    IO.println s!"  supports < n : {aOK}"
    let t1 ← IO.monoMsNow
    total := total + 1
    if aOK then IO.println s!"  ✔ clause (a) — {t1 - t0} ms"; pass := pass + 1
    else IO.println "  ✗ clause (a): a basis vector names a qubit ≥ n"
    out.flush

    -- n, against the CONSTRUCTION
    let t2 ← IO.monoMsNow
    let some c := CodeRegistry.code? r.nm | do IO.println "  ✗ no code? entry"; continue
    let cn := c.n
    IO.println s!"  code.n = {cn}"
    let t3 ← IO.monoMsNow
    total := total + 1
    if cn == rn then IO.println s!"  ✔ registry n = code.n = {rn} — forced in {t3 - t2} ms"; pass := pass + 1
    else IO.println s!"  ✗ registry n {rn} ≠ code.n {cn}"
    out.flush

    -- (f): the δ pairing, for the FIRST `sweepK` logX indices against the FULL logZ basis
    let sk := min r.sweepK rk
    let fuel := rn / 64 + 2
    let t4 ← IO.monoMsNow
    let bad := (List.range sk).filter (fun j =>
      let xj := lx.getD j 0
      (List.range rk).any (fun i => parNat fuel (xj &&& lz.getD i 0) != (i == j)))
    IO.println s!"  δ-pairing failures among logX[0..{sk}) × all {rk} logZ: {bad.length}"
    let t5 ← IO.monoMsNow
    total := total + 1
    if bad.isEmpty then
      IO.println s!"  ✔ clause (f), BOUNDED to {sk} of {rk} indices — {t5 - t4} ms"; pass := pass + 1
    else IO.println s!"  ✗ clause (f) FAILS at logX{bad.take 5}"
    out.flush

    -- (e): every swept logical commutes with every generator.  CSS ⇒ logX vs hz, logZ vs hx.
    if r.doE then
      let t6 ← IO.monoMsNow
      let hxm := c.hx.map rowMask
      let hzm := c.hz.map rowMask
      let eBad := (List.range sk).filter (fun j =>
        hzm.any (fun g => parNat fuel (lx.getD j 0 &&& g))
        || hxm.any (fun g => parNat fuel (lz.getD j 0 &&& g)))
      IO.println s!"  logicals anticommuting with a generator, among {sk}: {eBad.length}"
      let t7 ← IO.monoMsNow
      total := total + 1
      if eBad.isEmpty then
        IO.println s!"  ✔ clause (e), BOUNDED to {sk} indices × {hxm.length + hzm.length} generators — {t7 - t6} ms"
        pass := pass + 1
      else IO.println s!"  ✗ clause (e) FAILS at index {eBad.take 5}"
      out.flush
    else
      IO.println "  · clause (e) SKIPPED here — see `rows`"

    -- k, against the matrices.  THE EXPENSIVE ONE.
    if r.doK then
      let t8 ← IO.monoMsNow
      let dk := FormalRV.QEC.derivedK c
      IO.println s!"  derivedK = {dk}"
      let t9 ← IO.monoMsNow
      total := total + 1
      if dk == rk then
        IO.println s!"  ✔ derivedK = registry k = {rk} — {t9 - t8} ms"; pass := pass + 1
      else
        IO.println s!"  ✗ derivedK {dk} ≠ registry k {rk} — ⚠ THE REGISTRY IS WRONG"
      out.flush

  IO.println s!"--- {pass}/{total} ---"
  if pass != total then throw (IO.userError "ProbeRegistryK: not all controls passed")
