/-  **§0d — THE REGISTRY MAY SUPPLY A LOGICAL BASIS THE FILE DOES NOT WRITE, AND IT IS PINNED
    BOTH WAYS.**

    Since §0c a register-backing `codes:` type must state its stabilizer group and logical basis in
    the file, because C11 (`obBatchDisjoint`) reads the PHYSICAL support of `P[b][j]` off it.  For
    the four Cain–Xu lifted-product codes that rule is unobeyable: `lp20`'s basis is ~11 MB of
    `.qec` text and `stabOK` on a block that size is ~20 h.  §0d relaxes it to

        the file stays SILENT  ⇒  `FormalRV/QParamQEC/CodeRegistry.lean` may supply the basis

    and NOT to "the name is known ⇒ stop checking".  That distinction is the whole safety argument,
    so it is the first thing pinned below.

    ## ⚠ WHY `LPTiny` IS THE FIXTURE AND `LP20` IS NOT

    `LPTiny` (`Algebraic.lpTiny`, `[[15,3,·]]`) is the ONLY registry entry whose basis carries a
    KERNEL-CHECKED certificate in this tree (`LPTinyBasisFullCert.lean`).  So the MECHANISM is
    pinned against a PROVED basis, while the paper-scale entries reuse the same mechanism with
    accepted-not-proved data.  Its `derivedK` is also 3 — computed here, not asserted — so the
    registry's `k` is verified for the fixture on the spot.

    ## ★★ THE DISCRIMINATING EXPERIMENT

    Two files that differ in ONE Pauli, on the same one-block program, with the same `n`, the same
    `k`, the same syndrome width and the same ancilla band, so nothing earlier can fire:

        X̄₀ & Z̄₁   supports {2,3} and {0,7}  →  DISJOINT  →  ACCEPT
        X̄₀ & Z̄₀   supports {2,3} and {2,6}  →  share 2   →  REFUSE

    Neither answer is computable without the basis, and the basis is nowhere in the text.  This is
    what makes the ACCEPT non-vacuous: a registry that returned an empty basis would fail the
    accept (`no operator on that axis`), and one that returned garbage would fail the refusal.

    ## ⚠ THE TRAP THIS FIXTURE IS SHAPED TO AVOID

    `ProbeBatchDisjoint.lean`'s header records it: two perturbations that both duplicate a target
    die on `obMergedN` (`merged block declared n = …`) and never reach disjointness, so they look
    like passing controls and test nothing.  Every refusal here is therefore asserted by its
    MESSAGE, and the `intra` device — one block, only the operators differ — is reused for the same
    reason it was invented.

    ## ⚠ AND ONE PAPER-SCALE FINDING, NOT A DEFECT

    On `LPProc` (`[[1122,148,·]]`, Cain–Xu's processing block) `X̄₀` and `Z̄₁` OVERLAP physically —
    `X̄₀ ∧ Z̄₁ ≠ 0`.  That is not a bug in the basis: on a high-rate LDPC block distinct logicals
    overlap BY CONSTRUCTION, which is exactly why C11 is on PHYSICAL support and not on
    `LPauli.sameSite`'s logical-address equality.  A width-2 seam on ONE `lpproc` block is refused;
    the same seam across TWO blocks is accepted.  Both are pinned. -/
import FormalRV.QParamQEC.Render

open FormalRV.QParamQEC

/-! ### The fixtures. -/

/-- ONE `LPTiny` block, no `stab` block anywhere in the file — the basis can only come from the
registry.  `Σ k = 3`, `t = 2` ⇒ the merged block holds `1`; one distinct patch ⇒ `n = 15`;
`checkCount lpTiny = 12`. -/
def tiny (t0 t1 : String) : String :=
  "codes:\n  LPTiny [[15,3,?]]\n  mTiny [[15,1,?]]\n\n" ++
  "program[q: 3, c: 12, anc: 2] (LPTiny[1] P):\n  alloc anc[0,2)\n" ++
  "  mTiny T0 = mergeBatch " ++ t0 ++ " & " ++ t1 ++ " with anc[0,2)\n" ++
  "  extract T0[0][0] rounds=1 -> c[0,12)\n" ++
  "  " ++ t0 ++ " " ++ t1 ++ " = split T0\n" ++
  "  decode rounds=1 c[0,12)\n"

/-- The same file with the `codes:` line rewritten — for the `[[n,k,d]]` perturbations, and for the
"a registry name with a WRITTEN block is still checked" control. -/
def tinyWith (codeLine : String) : String :=
  "codes:\n" ++ codeLine ++ "\n  mTiny [[15,1,?]]\n\n" ++
  "program[q: 3, c: 12, anc: 2] (LPTiny[1] P):\n  alloc anc[0,2)\n" ++
  "  mTiny T0 = mergeBatch X[P[0][0]] & Z[P[0][1]] with anc[0,2)\n" ++
  "  extract T0[0][0] rounds=1 -> c[0,12)\n" ++
  "  X[P[0][0]] Z[P[0][1]] = split T0\n" ++
  "  decode rounds=1 c[0,12)\n"

/-- A one-product `merge` on `LPTiny`, for the ROUND TRIP.  ⚠ NOT a `mergeBatch`: `QECStmt.mergeBatch`
carries no `MergedBlk`, so `Render` cannot print a line either reader accepts — a KNOWN, documented,
pre-existing gap (`Render.lean:362-368`, and `ProbeQecRoundTrip.lean`'s header, which omits
`21_merge_batch.qec` for the same reason).  Using it here would report a failure this lane cannot
close.  `t = 1` ⇒ merged `k = 3 − 1 = 2`. -/
def tinyMerge : String :=
  "codes:\n  LPTiny [[15,3,?]]\n  mTiny [[15,2,?]]\n\n" ++
  "program[q: 3, c: 12, anc: 2] (LPTiny[1] P):\n  alloc anc[0,2)\n" ++
  "  mTiny T0 = merge Z[P[0][0]] Z[P[0][1]] with anc[0,2)\n" ++
  "  extract T0[0][0] rounds=1 -> c[0,12)\n" ++
  "  Z[P[0][0]] Z[P[0][1]] = split T0\n" ++
  "  decode rounds=1 c[0,12)\n"

/-- A type the registry BUILDS but has NO basis for.  ★ This is the pin that keeps the two registry
TIERS apart: construction alone does not lift §0c's rule, only a BASIS does.

⚠ ITS BODY IS DELIBERATELY NOT VALID `.qec`, and that costs nothing: `resolveRegs` runs from the
`program[…]` HEADER, before `readBlockAt` ever sees a statement.  Every use below is a REFUSAL
asserted by message, so a file that got past the signature would fail the message test loudly. -/
def silentType (ty : String) (n k : Nat) (d : String) (checks : Nat) : String :=
  "codes:\n  " ++ ty ++ s!" [[{n},{k},{d}]]\n  mX [[{n},{k},{d}]]\n\n" ++
  s!"program[q: {k}, c: {checks}, anc: 2] ({ty}[1] P):\n  alloc anc[0,2)\n" ++
  s!"  mX T0 = merge Z[P[0][0]] -> c[0,{checks})\n" ++
  s!"  decode rounds=1 c[0,{checks})\n"

/-- `lpTiny`'s group as `declOfCode` computes it — the block a file would have to WRITE.  ★ Every
generator is Lean's, so `declMatchesCode` cannot fire and the experiment is about the BASIS alone.
`lx0` is `logX[0]`'s representative and is the ONLY thing that varies. -/
def tinyWritten (lx0 : String) : String :=
  "  LPTiny [[15,3,?]]:\n" ++
  "    stab    X[0]X[7]X[12]\n    stab    X[1]X[8]X[13]\n    stab    X[2]X[6]X[14]\n" ++
  "    stab    X[3]X[10]X[14]\n    stab    X[4]X[11]X[12]\n    stab    X[5]X[9]X[13]\n" ++
  "    stab    Z[0]Z[4]Z[12]\n    stab    Z[1]Z[5]Z[13]\n    stab    Z[2]Z[3]Z[14]\n" ++
  "    stab    Z[6]Z[10]Z[14]\n    stab    Z[7]Z[11]Z[12]\n    stab    Z[8]Z[9]Z[13]\n" ++
  "    logX[0] " ++ lx0 ++ "\n    logX[1] X[0]X[4]\n    logX[2] X[1]X[5]\n" ++
  "    logZ[0] Z[2]Z[6]\n    logZ[1] Z[0]Z[7]\n    logZ[2] Z[1]Z[8]\n"

/-- `lpproc` — Cain–Xu's PROCESSING block, at full size, straight out of `CodeRegistry`.
`checkCount lpproc = 990`.  TWO blocks: `Σ k = 296`, `t = 2` ⇒ merged `k = 294`, `n = 2244`. -/
def procTwo (t0 t1 : String) : String :=
  "codes:\n  LPProc [[1122,148,?]]\n  mProc [[2244,294,?]]\n\n" ++
  "program[q: 296, c: 1980, anc: 2] (LPProc[2] P):\n  alloc anc[0,2)\n" ++
  "  mProc T0 = mergeBatch " ++ t0 ++ " & " ++ t1 ++ " with anc[0,2)\n" ++
  "  extract T0[0][0] rounds=1 -> c[0,1980)\n" ++
  "  " ++ t0 ++ " " ++ t1 ++ " = split T0\n" ++
  "  decode rounds=1 c[0,1980)\n"

/-- `lpproc`, ONE block: `Σ k = 148`, `t = 2` ⇒ merged `k = 146`, `n = 1122`, checks `990`. -/
def procOne (t0 t1 : String) : String :=
  "codes:\n  LPProc [[1122,148,?]]\n  mProc [[1122,146,?]]\n\n" ++
  "program[q: 148, c: 990, anc: 2] (LPProc[1] P):\n  alloc anc[0,2)\n" ++
  "  mProc T0 = mergeBatch " ++ t0 ++ " & " ++ t1 ++ " with anc[0,2)\n" ++
  "  extract T0[0][0] rounds=1 -> c[0,990)\n" ++
  "  " ++ t0 ++ " " ++ t1 ++ " = split T0\n" ++
  "  decode rounds=1 c[0,990)\n"

/-! ### The harness — REFUSALS ARE ASSERTED BY MESSAGE, never by the accept/reject bit. -/

def has (e n : String) : Bool := (e.splitOn n).length != 1

def wantOK (label src : String) : IO Bool := do
  match File.parseQecSource src with
  | .ok _ => IO.println s!"  ✔ {label}: ACCEPTED"; return true
  | .error e => IO.println s!"  ✗ {label}: expected ACCEPT, got REFUSE — {e.take 240}"; return false

def wantNo (label needle src : String) : IO Bool := do
  match File.parseQecSource src with
  | .ok _ => IO.println s!"  ✗ {label}: expected REFUSE, got ACCEPT"; return false
  | .error e =>
      if has e needle then
        IO.println s!"  ✔ {label}: REFUSED, and the message says `{needle}`"
        return true
      else
        IO.println s!"  ✗ {label}: refused, but NOT on that clause — {e.take 240}"
        return false

def main : IO Unit := do
  let mut pass := 0
  let mut total := 0
  let out ← IO.getStdout

  IO.println "── THE FIXTURE'S OWN NUMBERS, COMPUTED (not asserted)"
  let regK := ((CodeRegistry.nk? "LPTiny").map Prod.snd).getD 0
  IO.println s!"  derivedK lpTiny         = {FormalRV.QEC.derivedK FormalRV.QEC.Algebraic.lpTiny} (registry says {regK})"
  IO.println s!"  lpTiny.n                = {FormalRV.QEC.Algebraic.lpTiny.n}"
  let bmT := (File.registryMasks? "LPTiny").getD {}
  IO.println s!"  LPTiny logX masks       = {bmT.x}"
  IO.println s!"  LPTiny logZ masks       = {bmT.z}"
  IO.println s!"  X̄₀ ∧ Z̄₁ = {12 &&& 129}   (disjoint)     X̄₀ ∧ Z̄₀ = {12 &&& 68}   (share qubit 2)"
  out.flush

  IO.println "── ACCEPT, AND THE BASIS IS ACTUALLY USED: one `LPTiny` block, no `stab` block"
  total := total + 1
  if ← wantOK "LPTiny [[15,3,?]] backs a register with NO written group"
       (tiny "X[P[0][0]]" "Z[P[0][1]]") then pass := pass + 1
  out.flush

  IO.println "── THE DISCRIMINATING NEGATIVE — one Pauli apart, same n/k/bands/syndrome width"
  total := total + 1
  if ← wantNo "X̄₀ & Z̄₀ — supports {2,3} and {2,6} SHARE qubit 2"
       "overlaps target" (tiny "X[P[0][0]]" "Z[P[0][0]]") then pass := pass + 1
  total := total + 1
  if ← wantNo "…and the message names the QUBIT, which only the basis knows"
       "physical data qubit 2" (tiny "X[P[0][0]]" "Z[P[0][0]]") then pass := pass + 1
  out.flush

  IO.println "── REFUSE — a type NOTHING declares and the registry has NO BASIS for"
  total := total + 1
  if ← wantNo "NotACode: neither constructible nor declared"
       "declares NO stabilizer group" (silentType "NotACode" 9 1 "3" 8) then pass := pass + 1
  out.flush

  IO.println "── ⚠ REFUSE — CONSTRUCTIBLE, BUT NO BASIS ENTRY.  This pins the two TIERS apart."
  total := total + 1
  if ← wantNo "Surface [[9,1,3]] with no block — `codeOfName` builds it, `codeRegistry` has no basis"
       "declares NO stabilizer group" (silentType "Surface" 9 1 "3" 8) then pass := pass + 1
  total := total + 1
  if ← wantNo "…and the message NAMES the codes that would have worked"
       "LP16, LP20, LP24, LPProc, LPTiny" (silentType "Surface" 9 1 "3" 8) then pass := pass + 1
  out.flush

  IO.println "── REFUSE, WRONG [[n,k,d]] ON A REGISTRY TYPE — and the two die in DIFFERENT clauses"
  total := total + 1
  if ← wantNo "LPTiny [[15,4,?]] — the k clause" "has k = 3"
       (tinyWith "  LPTiny [[15,4,?]]") then pass := pass + 1
  total := total + 1
  if ← wantNo "LPTiny [[16,3,?]] — the n clause" "has n = 15"
       (tinyWith "  LPTiny [[16,3,?]]") then pass := pass + 1
  out.flush

  IO.println "── ⚠⚠ REFUSE — A REGISTRY NAME **WITH** A WRITTEN BLOCK IS STILL CHECKED"
  IO.println "     (this is the pin that the relaxation did NOT become `known name ⇒ no checks`)"
  total := total + 1
  if ← wantNo "LPTiny [[15,3,?]]: with one bogus `stab` line" "GF(2) rank"
       (tinyWith "  LPTiny [[15,3,?]]:\n    stab    X[0]X[1]") then pass := pass + 1
  out.flush

  IO.println "── ★★ DECLARED WINS.  The ORACLE PAIR: same file, same batch, only the WRITTEN basis moves."
  IO.println "     `declOfCode lpTiny` and the imported basis agree EXACTLY (printed above vs below),"
  IO.println "     so `logX[0] X[2]X[3]` is the registry's own answer written out — and it is ACCEPTED."
  IO.println "     Multiplying it by the stabilizer X[0]X[7]X[12] gives another LEGAL representative"
  IO.println "     of the same logical, support {0,2,3,7,12}, which now MEETS Z̄₁ = {0,7}."
  IO.println "     If the registry silently overrode a written block, the second file would ACCEPT."
  let dcl := (File.declOfCode FormalRV.QEC.Algebraic.lpTiny).getD {}
  let dclM := File.BasisMasks.ofDecl dcl
  IO.println s!"  declOfCode lpTiny logX  = {dclM.x}   (registry: {bmT.x})"
  IO.println s!"  declOfCode lpTiny logZ  = {dclM.z}   (registry: {bmT.z})"
  total := total + 1
  if dclM.x == bmT.x && dclM.z == bmT.z then
    IO.println "  ✔ the IMPORTED LPTiny basis is REPRODUCED by `declOfCode` — an independent Lean computation"
    pass := pass + 1
  else
    IO.println "  ✗ `declOfCode` disagrees with the imported basis"
  total := total + 1
  if ← wantOK "written block, logX[0] X[2]X[3] — the registry's own representative"
       (tinyWith (tinyWritten "X[2]X[3]")) then pass := pass + 1
  total := total + 1
  if ← wantNo "written block, logX[0] X[0]X[2]X[3]X[7]X[12] — a stabilizer multiple, now meets Z̄₁"
       "physical data qubit 7" (tinyWith (tinyWritten "X[0]X[2]X[3]X[7]X[12]")) then pass := pass + 1
  out.flush

  IO.println "── PAPER SCALE: `lpproc [[1122,148,?]]`, the Cain–Xu PROCESSING block"
  total := total + 1
  if ← wantOK "TWO blocks, X̄₀ on block 0 and Z̄₁ on block 1 — different blocks, disjoint"
       (procTwo "X[P[0][0]]" "Z[P[1][1]]") then pass := pass + 1
  total := total + 1
  if ← wantNo "ONE block, X̄₀ & Z̄₀ — a high-rate LDPC basis OVERLAPS, and C11 says so"
       "overlaps target" (procOne "X[P[0][0]]" "Z[P[0][0]]") then pass := pass + 1
  total := total + 1
  if ← wantNo "…and X̄₀ & Z̄₁ on ONE block overlaps too — NOT a defect, see the header"
       "overlaps target" (procOne "X[P[0][0]]" "Z[P[0][1]]") then pass := pass + 1
  out.flush

  IO.println "── ⚠⚠ THE ROUND TRIP: a registry basis must NOT reach `CodeType.stab`"
  IO.println "     `Render.codeTypeLines` prints a `stab` block for every type whose `CodeType.stab`"
  IO.println "     is `some`.  §0d puts the registry basis in `FamilyE.masks` and NOWHERE ELSE, so"
  IO.println "     `LPTiny [[15,3,?]]` prints back as itself.  If a future change fills"
  IO.println "     `CodeType.stab` from the registry instead, `lp20` starts emitting ~11 MB per file"
  IO.println "     and this pin is what says so."
  total := total + 1
  match File.parseQecFile tinyMerge with
  | .error e => IO.println s!"  ✗ round-trip fixture no longer parses — {e.take 200}"
  | .ok f =>
    let txt := renderFile f
    let hasBlock := has txt "stab    "
    let hasLine  := has txt "LPTiny [[15,3,?]]"
    if hasLine && !hasBlock then
      IO.println "  ✔ renders back as `LPTiny [[15,3,?]]` with NO stab block"
      pass := pass + 1
      -- and it still parses, so the SILENCE round-trips: the emitter's output is readable
      total := total + 1
      if ← wantOK "…and the rendered text re-parses (the silence round-trips)" txt then
        pass := pass + 1
    else
      IO.println s!"  ✗ codes line = {hasLine}, emitted a stab block = {hasBlock}"

  IO.println s!"--- {pass}/{total} ---"
  if pass != total then throw (IO.userError "ProbeRegistryBasis: not all controls passed")
