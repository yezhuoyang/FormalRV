/-  **THE TWO GADGET HOLES IN THE PARALLEL SEAM'S NON-INTERFERENCE CHECK, IN BOTH DIRECTIONS.**

    `obBatchDisjoint` (C11) decides a `mergeBatch` by PHYSICAL support, keyed by
    `BlockKey = (family, block)`.  Inside a GADGET the family is the register FORMAL's name and the
    basis comes from the GADGET's own signature, so two facts C11 relies on are facts about the
    CALL and are invisible where the body is written:

      HOLE A — REGISTER ALIASING.  `gadget seam(…, FourTwoTwo[1] P, FourTwoTwo[1] Q)` keys
        `Z[P[0][0]]` and `Z[Q[0][1]]` differently no matter what the caller passed, so
        `seam(…, P, P)` read as a two-block seam.  MEASURED before the fix: ACCEPTED, while the
        resolved program puts both targets on ONE block with supports `{1,3}` and `{2,3}`.

      HOLE B — TYPE SUBSTITUTION.  The gadget may declare a DIFFERENT `codes:` type for the
        register it is handed.  `FourTwoTwo` and `FourTwoTwoAlt` below are THE SAME CODE — same
        stabilizers, both a legal symplectic basis — differing only in `logX[0]`'s representative,
        which is multiplied by the stabilizer `XXXX`.  So `X̄₀` supports `{0,1}` in one and `{2,3}`
        in the other, and ONE TOKEN in the gadget's signature moved the seam from refused to
        accepted with the program, the body and the batch all byte-identical.  MEASURED: ACCEPTED.

    ## ⚠⚠ WHY EVERY CONTROL HERE ASSERTS A MESSAGE

    My first HOLE A file died on

        line 14: syndrome range holds 2 bits but 1 rounds x 4 checks needs 4

    — the aliased and the honest call are refused ALIKE by `obExtract`, because a two-block merged
    operand has twice the checks.  It looked like a working control and tested nothing.  That is the
    same trap `ProbeBatchDisjoint` opens with, met again on the first try.  So each refusal names
    its clause, and each hole ships with the ACCEPT that shows the clause is not just refusing
    everything.

    ## ⚠ WHAT THIS DOES NOT SHOW

    The refusals are SYNTACTIC, at the call site.  They make C11's block key faithful; they do not
    make a width-`t` seam a verified physical operation — no `t > 1` same-block surgery gadget is
    constructed here or in the paper (`ProbeBatchDisjoint.lean`'s header, and
    `Semantics/BatchSurgery.lean:48-51`). -/
import FormalRV.QParamQEC.File
import FormalRV.Descent.CoherentPPM
import FormalRV.QParamSpec.Core.ProgramSource

open FormalRV.QParamQEC

/-- `[[4,2,2]]`: `X̄₀ = X[0]X[1]` ({0,1}), `Z̄₁ = Z[2]Z[3]` ({2,3}) — DISJOINT. -/
def ty422 : String :=
  "  FourTwoTwo [[4,2,2]]:\n" ++
  "    stab    X[0]X[1]X[2]X[3]\n    stab    Z[0]Z[1]Z[2]Z[3]\n" ++
  "    logX[0] X[0]X[1]\n    logZ[0] Z[1]Z[3]\n" ++
  "    logX[1] X[0]X[2]\n    logZ[1] Z[2]Z[3]\n"

/-- ★ THE SAME CODE, A DIFFERENT DECLARED BASIS.  `logX[0]` is `X[0]X[1]·XXXX = X[2]X[3]`, so it
now OVERLAPS `Z̄₁` on `{2,3}`.  The δᵢⱼ pairing still holds, so `stabOK` accepts it — this is a legal
declaration, not a junk one, which is what makes the substitution a real hazard. -/
def ty422alt : String :=
  "  FourTwoTwoAlt [[4,2,2]]:\n" ++
  "    stab    X[0]X[1]X[2]X[3]\n    stab    Z[0]Z[1]Z[2]Z[3]\n" ++
  "    logX[0] X[2]X[3]\n    logZ[0] Z[1]Z[3]\n" ++
  "    logX[1] X[0]X[2]\n    logZ[1] Z[2]Z[3]\n"

/-- HOLE A's fixture: a gadget owning TWO registers, and the caller chooses what fills them.
⚠ `c[…, …+4)` because the merged operand spans two patches and `obExtract` counts `2 × 2` checks —
get this wrong and BOTH calls are refused by the syndrome width instead. -/
def aliasSrc (arg2 : String) : String :=
  "codes:\n" ++ ty422 ++ "  m422 [[8,2,2]]\n\n" ++
  "gadget seam(abase, cbase, FourTwoTwo[1] P, FourTwoTwo[1] Q):\n" ++
  "  alloc anc[abase, abase+2)\n" ++
  "  m422 T0 = mergeBatch Z[P[0][0]] & Z[Q[0][1]] with anc[abase, abase+2)\n" ++
  "  extract T0[0][0] rounds=1 -> c[cbase, cbase+4)\n" ++
  "  Z[P[0][0]] Z[Q[0][1]] = split T0\n" ++
  "  decode rounds=1 c[cbase, cbase+4)\n\n" ++
  "program[q: 4, c: 4, anc: 2] (FourTwoTwo[1] P, FourTwoTwo[1] Q):\n" ++
  "  seam(0, 0, P, " ++ arg2 ++ ")\n"

/-- HOLE B's fixture: `pTy` is the PROGRAM's type for `P`, `gTy` the GADGET's declaration of the
same register.  The batch is `X̄₀ & Z̄₁` on ONE block — disjoint under `FourTwoTwo`, overlapping
under `FourTwoTwoAlt`. -/
def substSrc (pTy gTy : String) : String :=
  "codes:\n" ++ ty422 ++ ty422alt ++ "  m422 [[4,0,2]]\n\n" ++
  "gadget seam(abase, cbase, " ++ gTy ++ "[1] P):\n" ++
  "  alloc anc[abase, abase+2)\n" ++
  "  m422 T0 = mergeBatch X[P[0][0]] & Z[P[0][1]] with anc[abase, abase+2)\n" ++
  "  extract T0[0][0] rounds=1 -> c[cbase, cbase+2)\n" ++
  "  X[P[0][0]] Z[P[0][1]] = split T0\n" ++
  "  decode rounds=1 c[cbase, cbase+2)\n\n" ++
  "program[q: 2, c: 2, anc: 2] (" ++ pTy ++ "[1] P):\n" ++
  "  seam(0, 0, P)\n"

/-- The SAME batch written straight into the program — no gadget, so the program's own type is the
only basis in play.  This is the ORACLE the substituted file is measured against. -/
def flatSrc (pTy : String) : String :=
  "codes:\n" ++ ty422 ++ ty422alt ++ "  m422 [[4,0,2]]\n\n" ++
  "program[q: 2, c: 2, anc: 2] (" ++ pTy ++ "[1] P):\n" ++
  "  alloc anc[0,2)\n" ++
  "  m422 T0 = mergeBatch X[P[0][0]] & Z[P[0][1]] with anc[0,2)\n" ++
  "  extract T0[0][0] rounds=1 -> c[0,2)\n" ++
  "  X[P[0][0]] Z[P[0][1]] = split T0\n" ++
  "  decode rounds=1 c[0,2)\n"

/-- A gadget calling a gadget: `outer` holds the registers, `inner` owns the batch.  ★ The check is
at EVERY call site, so distinctness composes by induction on call depth. -/
def nestSrc (a1 a2 : String) : String :=
  "codes:\n" ++ ty422 ++ "  m422 [[8,2,2]]\n\n" ++
  "gadget inner(abase, cbase, FourTwoTwo[1] R, FourTwoTwo[1] S):\n" ++
  "  alloc anc[abase, abase+2)\n" ++
  "  m422 T0 = mergeBatch Z[R[0][0]] & Z[S[0][1]] with anc[abase, abase+2)\n" ++
  "  extract T0[0][0] rounds=1 -> c[cbase, cbase+4)\n" ++
  "  Z[R[0][0]] Z[S[0][1]] = split T0\n" ++
  "  decode rounds=1 c[cbase, cbase+4)\n\n" ++
  "gadget outer(abase, cbase, FourTwoTwo[1] R, FourTwoTwo[1] S):\n" ++
  "  inner(abase, cbase, " ++ a1 ++ ", " ++ a2 ++ ")\n\n" ++
  "program[q: 4, c: 4, anc: 2] (FourTwoTwo[1] R, FourTwoTwo[1] S):\n" ++
  "  outer(0, 0, R, S)\n"

def has (e n : String) : Bool := (e.splitOn n).length != 1

def wantOK (label src : String) : IO Bool := do
  match File.parseQecSource src with
  | .ok _ => IO.println s!"  ✔ {label}: ACCEPTED"; return true
  | .error e => IO.println s!"  ✗ {label}: expected ACCEPT, got REFUSE — {e.take 200}"; return false

/-- REFUSE **AND ON THE NAMED CLAUSE**.  A refusal on the syndrome width, on `n`, or on `k` is
indistinguishable from a working control in a pass/fail column — and was, on the first attempt. -/
def wantNo (label needle src : String) : IO Bool := do
  match File.parseQecSource src with
  | .ok _ => IO.println s!"  ✗ {label}: expected REFUSE, got ACCEPT"; return false
  | .error e =>
      if has e needle then
        IO.println s!"  ✔ {label}: REFUSED, and the message says `{needle}`"
        return true
      else
        IO.println s!"  ✗ {label}: refused, but NOT on that clause — {e.take 220}"
        return false

def main : IO Unit := do
  let mut pass := 0
  let mut total := 0
  let out ← IO.getStdout

  IO.println "── THE ORACLE: the same batch flat in the program, under each of the two bases"
  total := total + 1
  if ← wantOK "flat, FourTwoTwo — X̄₀ {0,1} vs Z̄₁ {2,3}" (flatSrc "FourTwoTwo") then pass := pass + 1
  total := total + 1
  if ← wantNo "flat, FourTwoTwoAlt — X̄₀ {2,3} vs Z̄₁ {2,3}" "overlaps target"
       (flatSrc "FourTwoTwoAlt") then pass := pass + 1
  out.flush

  IO.println "── HOLE B: the gadget declares a DIFFERENT type for the register it is handed"
  total := total + 1
  if ← wantOK "program FourTwoTwo / gadget FourTwoTwo — MATCHING, and the batch is legal"
       (substSrc "FourTwoTwo" "FourTwoTwo") then pass := pass + 1
  total := total + 1
  if ← wantNo "program FourTwoTwoAlt / gadget FourTwoTwoAlt — MATCHING, and the batch is not"
       "overlaps target" (substSrc "FourTwoTwoAlt" "FourTwoTwoAlt") then pass := pass + 1
  -- ★★ THE HOLE ITSELF.  Same program as the line above, same body, same batch; the gadget's
  --    signature says `FourTwoTwo` instead of `FourTwoTwoAlt`.  It used to be ACCEPTED.
  total := total + 1
  if ← wantNo "program FourTwoTwoAlt / gadget FourTwoTwo — SUBSTITUTED"
       "declares its register parameter" (substSrc "FourTwoTwoAlt" "FourTwoTwo") then pass := pass + 1
  out.flush

  IO.println "── HOLE A: one register passed for BOTH of a gadget's register parameters"
  total := total + 1
  if ← wantOK "seam(0, 0, P, Q) — two blocks, genuinely disjoint" (aliasSrc "Q") then pass := pass + 1
  total := total + 1
  if ← wantNo "seam(0, 0, P, P) — ALIASED" "for TWO of its register parameters"
       (aliasSrc "P") then pass := pass + 1
  -- ★ A REGISTER IS PASSED BY NAME.  `0` used to fill `Qbase` with a base no register stands behind.
  total := total + 1
  if ← wantNo "seam(0, 0, P, 0) — an index expression in a register position"
       "passed BY NAME" (aliasSrc "0") then pass := pass + 1
  out.flush

  IO.println "── AND IT COMPOSES: the check is at EVERY call site, not only the program's"
  total := total + 1
  if ← wantOK "outer calls inner(R, S)" (nestSrc "R" "S") then pass := pass + 1
  total := total + 1
  if ← wantNo "outer calls inner(R, R) — aliased ONE LEVEL DOWN"
       "for TWO of its register parameters" (nestSrc "R" "R") then pass := pass + 1
  out.flush

  IO.println "── THE REAL CORPUS: a cross-block PROGRAM batch, and the one shipped register call"
  let batch ← FormalRV.ProgramSource.readText "FormalRV/QEC/Examples/merge_batch.qec"
  total := total + 1
  if ← wantOK "merge_batch.qec — a legitimate cross-block batch in a PROGRAM" batch then
    pass := pass + 1
  let gcall ← FormalRV.ProgramSource.readText "FormalRV/QEC/Examples/gadget_call.qec"
  total := total + 1
  if ← wantOK "gadget_call.qec — the corpus's only register argument" gcall then pass := pass + 1
  out.flush

  IO.println s!"--- {pass}/{total} ---"
  if pass != total then throw (IO.userError "ProbeGadgetRegisterArgs: not all controls passed")
