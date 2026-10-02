/-  **THE PARALLEL SEAM'S NON-INTERFERENCE CONDITION, EXERCISED IN BOTH DIRECTIONS.**

    `QECStmt.mergeBatch` is Cain–Xu 2026 App. C.1: ONE gadget measuring `t` logical products at
    once, served by "a union of DISJOINT, graph-based ancilla systems" — one graph per measured
    product, built on that product's PHYSICAL support.  Before `File.lean` §9a existed the reader
    checked nothing about the targets, so a `.qec` naming the SAME operator twice parsed and
    reported a width-2 seam: a 2× speedup manufactured out of text.

    ## ⚠⚠ WHY THIS PROBE EXISTS AND A `#guard` LIST WOULD NOT DO

    A refusal is not evidence.  My first two negative controls on `merge_batch.qec` were
    perturbations that DUPLICATED a target — and both died on

        merged block declared n = 36 but its operands hold 18 data qubits

    because collapsing two targets onto the same blocks changes the DISTINCT-PATCH count, so
    `obMergedN` fires first and disjointness is never reached.  They looked like passing controls
    and tested nothing.  So every refusal below is checked by its MESSAGE, and the discriminating
    experiment is `intra`: one `[[4,2,2]]` block where the accepted and refused files differ ONLY
    in which two logical operators the seam names — same `n`, same `k`, same bands, same syndrome
    width.

    ## ⚠ WHAT THIS DOES NOT SHOW

    Nothing here makes a width-`t` seam a verified physical operation.  No `t > 1` same-block
    surgery gadget is constructed in this repository or in the paper
    (`Semantics/BatchSurgery.lean:48-51`, `Syscall/PPMContract.lean:220-223`).  The criterion is
    also stated on the DECLARED representatives `logX[j]`/`logZ[j]`: a logical operator is a coset
    `P̄·S`, and no search over stabilizer multiples is done, so a refusal here is necessary-and-
    conservative and is nowhere proved sufficient. -/
import FormalRV.QParamQEC.File
import FormalRV.QParamSpec.Core.ProgramSource

open FormalRV.QParamQEC

/-- `[[4,2,2]]`, one block, two logicals.  ★ THE ENTIRE EXPERIMENT is which two operators the seam
names: `X̄₀` supports `{0,1}`, `Z̄₀` supports `{1,3}`, `Z̄₁` supports `{2,3}`. -/
def intra (t0 t1 : String) : String :=
  "codes:\n  FourTwoTwo [[4,2,2]]:\n" ++
  "    stab    X[0]X[1]X[2]X[3]\n    stab    Z[0]Z[1]Z[2]Z[3]\n" ++
  "    logX[0] X[0]X[1]\n    logZ[0] Z[1]Z[3]\n" ++
  "    logX[1] X[0]X[2]\n    logZ[1] Z[2]Z[3]\n" ++
  "  m422 [[4,0,2]]\n\n" ++
  "program[q: 2, c: 2, anc: 2] (FourTwoTwo[1] P):\n  alloc anc[0,2)\n" ++
  "  m422 T0 = mergeBatch " ++ t0 ++ " & " ++ t1 ++ " with anc[0,2)\n" ++
  "  extract T0[0][0] rounds=1 -> c[0,2)\n" ++
  "  " ++ t0 ++ " " ++ t1 ++ " = split T0\n" ++
  "  decode rounds=1 c[0,2)\n"

/-- The FABRICATED SPEEDUP at two blocks, with `n` and `k` BOTH made consistent so the refusal
cannot come from `obMergedN` or `obMergedK`: two patches ⇒ `n = 18`, and `t = 2` on `Σ k = 2`
⇒ `k = 0`. -/
def dup2 : String :=
  "codes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n" ++
  "    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n" ++
  "    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n" ++
  "    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  dup2 [[18,0,3]]\n\n" ++
  "program[q: 2, c: 48, anc: 10] (Surface[2] P):\n  alloc anc[0,10)\n" ++
  "  dup2 T0 = mergeBatch Z[P[0][0]] Z[P[1][0]] & Z[P[0][0]] Z[P[1][0]] with anc[0,10)\n" ++
  "  extract T0[0][0] rounds=3 -> c[0,48)\n" ++
  "  Z[P[0][0]] Z[P[1][0]] Z[P[0][0]] Z[P[1][0]] = split T0\n" ++
  "  decode rounds=3 c[0,48)\n"

/-- A single target whose two factors CANCEL.  `t = 1`, so `k = 2 − 1 = 1` and `obMergedK` is
satisfied; C11 accepts it too, because the union mask cannot see cancellation.  Only C12 refuses. -/
def cancel : String :=
  "codes:\n  FourTwoTwo [[4,2,2]]:\n" ++
  "    stab    X[0]X[1]X[2]X[3]\n    stab    Z[0]Z[1]Z[2]Z[3]\n" ++
  "    logX[0] X[0]X[1]\n    logZ[0] Z[1]Z[3]\n" ++
  "    logX[1] X[0]X[2]\n    logZ[1] Z[2]Z[3]\n" ++
  "  m422 [[4,1,2]]\n\n" ++
  "program[q: 2, c: 2, anc: 2] (FourTwoTwo[1] P):\n  alloc anc[0,2)\n" ++
  "  m422 T0 = mergeBatch Z[P[0][0]] Z[P[0][0]] with anc[0,2)\n" ++
  "  extract T0[0][0] rounds=1 -> c[0,2)\n" ++
  "  Z[P[0][0]] Z[P[0][0]] = split T0\n" ++
  "  decode rounds=1 c[0,2)\n"

def has (e n : String) : Bool := (e.splitOn n).length != 1

/-- ACCEPT, or report why not. -/
def wantOK (label src : String) : IO Bool := do
  match File.parseQecSource src with
  | .ok _ => IO.println s!"  ✔ {label}: ACCEPTED"; return true
  | .error e => IO.println s!"  ✗ {label}: expected ACCEPT, got REFUSE — {e.take 200}"; return false

/-- REFUSE **AND THE MESSAGE MUST NAME THE CLAUSE**.  A refusal that fires on `n`, on `k`, or on a
stray space is indistinguishable from a working control in a pass/fail column. -/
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

  IO.println "── THE DISCRIMINATING PAIR: one [[4,2,2]] block, only the operators differ"
  total := total + 1
  if ← wantOK "X̄₀ & Z̄₁ — supports {0,1} and {2,3}, DISJOINT"
       (intra "X[P[0][0]]" "Z[P[0][1]]") then pass := pass + 1
  total := total + 1
  if ← wantNo "Z̄₀ & Z̄₁ — supports {1,3} and {2,3}, SHARE qubit 3"
       "overlaps target" (intra "Z[P[0][0]]" "Z[P[0][1]]") then pass := pass + 1
  out.flush

  IO.println "── ⚠ AND THE REFUSED PAIR **COMMUTES** — so it was refused by DISJOINTNESS alone."
  IO.println s!"  commutes Z̄₀ Z̄₁ = {File.commutes [(FormalRV.PPM.Prog.PKind.z,1),(FormalRV.PPM.Prog.PKind.z,3)] [(FormalRV.PPM.Prog.PKind.z,2),(FormalRV.PPM.Prog.PKind.z,3)]}"
  IO.println "  `LPauli.sameSite` (logical-ADDRESS equality) calls this pair parallel; no"
  IO.println "  union-of-disjoint-ancilla gadget can serve it.  That is why the criterion is"
  IO.println "  PHYSICAL support, per LPParallelPPM.lean:105-115."
  out.flush

  IO.println "── THE FABRICATED SPEEDUP, with n and k made consistent so nothing else can fire"
  total := total + 1
  if ← wantNo "the SAME product twice" "overlaps target" dup2 then pass := pass + 1
  out.flush

  IO.println "── AND THE GAP DISJOINTNESS CANNOT SEE — a target that cancels to the identity"
  total := total + 1
  if ← wantNo "mergeBatch Z̄₀Z̄₀" "measures the IDENTITY" cancel then pass := pass + 1
  out.flush

  IO.println "── THE CORPUS FILE, and its resource columns"
  let src ← FormalRV.ProgramSource.readText "FormalRV/QEC/Examples/merge_batch.qec"
  total := total + 1
  if ← wantOK "merge_batch.qec as it ships" src then pass := pass + 1
  -- ★ ONE SEAM, TWO PRODUCTS: the two columns must DISAGREE here, or the width is invisible again.
  let sub : String → String → String → String :=
    fun a b s => String.intercalate b (s.splitOn a)
  total := total + 1
  if ← wantNo "claiming merges: 2 (inflating the seam count)" "merges"
       (sub "merges: 1" "merges: 2" src) then pass := pass + 1
  total := total + 1
  if ← wantNo "claiming ppms: 1 (understating the width)" "ppms"
       (sub "ppms: 2" "ppms: 1" src) then pass := pass + 1
  total := total + 1
  if ← wantNo "claiming ppmrank: 1" "ppmrank"
       (sub "ppmrank: 2" "ppmrank: 1" src) then pass := pass + 1
  total := total + 1
  if ← wantNo "an unknown key stays refused" "not a counted column"
       (sub "merges: 1," "merges: 1, widgets: 3," src) then pass := pass + 1
  total := total + 1
  if ← wantNo "the OLD width-blind k = Σk − 1 = 3" "seam measures 2 product"
       (sub "batched2 [[36,2,3]]" "batched2 [[36,3,3]]" src) then pass := pass + 1
  out.flush

  IO.println s!"--- {pass}/{total} ---"
  if pass != total then throw (IO.userError "ProbeBatchDisjoint: not all controls passed")
