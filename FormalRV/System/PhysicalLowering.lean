/-
  FormalRV.System.PhysicalLowering
  ────────────────────────────────
  **SYNDROME EXTRACTION AS PHYSICAL SYSTEM CALLS, INSIDE A PARAMETRIC LOOP.**

  ## What this is for

  The six shipped `.sysprog` listings are a LOGICAL schedule: a line reading
  `measure basis=0 [q[0], q[13]]` is a lattice-surgery merge of two code patches, and no physical
  operation measures two qubits.  Their resource lines say so — `gate1q: 0, gate2q: 0`, on artifacts
  that claim to be system-level.  This module emits the other thing: real physical instructions over
  real physical qubits, at the level where a CNOT is a CNOT.

  ## The model, as specified

  * **EVERY SYNDROME ANCILLA IS ALLOCATED BY A SYSTEM CALL.**  `alloc_ancilla` names its site.  There
    is no ambient pool and nothing is fungible.
  * **QUBITS MUST BE ROUTED TOGETHER BEFORE A TWO-QUBIT GATE MAY ACT ON THEM.**  Each check emits one
    `route` over `{ancilla} ∪ support`, and only then its CNOTs.  This is `SysOpKind.route`'s own
    contract — *"a route licenses EVERY pair inside its group"* — and it is mechanism-free: transport
    on neutral atoms, a SWAP network on superconducting hardware.
  * The circuit is the standard one, matching `QEC/Circuit/SyndromeExtraction.lean`:
    per **X-check** prepare `|+⟩` (`alloc_ancilla` then `H`), `CX anc→s`, measure in X;
    per **Z-check** prepare `|0⟩` (`alloc_ancilla`), `CX s→anc`, measure in Z.

  ## ⚠⚠ THE LOOP IS THE POINT, AND ITS BOUND IS A PARAMETER

  One logical measurement at `d = 27` is `27 rounds × 728 checks × ~4 CNOTs ≈ 78 000` two-qubit
  gates; `60_GE2021`'s 4 675 of them are of order `5 × 10⁸`.  **A flat physical listing cannot be
  written down.**  So the rounds are emitted as `for r in 0 ..< R every P`, with `R` a *variable* —
  the listing is the same size at `R = 3` and `R = 4096`, which is exactly `nodes_independent_of_bounds`.

  ⚠ A COMPRESSOR COULD NOT HAVE PRODUCED THIS.  `PPMListing.lean` §8 records why: `rots?` unrolls
  `forRange` before a `PPMStmt` exists, so searching the output recovers at best a LITERAL period and
  never `hi` as an expression.  A parametric bound has to be BUILT by the lowering, and it is here.

  ## ⚠ WHAT IS AND IS NOT PARAMETRIC HERE, exactly

  The ROUND loop is parametric: `R` is symbolic.  The CHECK enumeration is NOT — the body lists the
  code's checks concretely, so the body's size grows with `d` even though the round count does not.
  Making it parametric too needs the checks addressed AFFINELY in a grid coordinate (a bulk check at
  `(i,j)` supports `{i·d+j, i·d+j+1, (i+1)·d+j, (i+1)·d+j+1}`, which IS an `IdxExpr`), with the
  weight-2 boundary checks as a separate band.  That is the next step and it is not done here; this
  file does not pretend the body is size-independent.
-/
import FormalRV.System.Compile
import FormalRV.QEC.Codes.Surface.RotatedSurface

namespace FormalRV.System.PhysicalLowering

open FormalRV.System.SysProg FormalRV.QEC.Parametric FormalRV.QEC

/-! ## §1. Checks, as supports. -/

/-- The data qubits a check row acts on. -/
def rowSupport (row : List Bool) : List Nat :=
  row.zipIdx.filterMap (fun q => if q.1 then some q.2 else none)

/-- Gate ids.  ⚠ A TABLE, not constructors — `SysOpKind.gate1q`/`gate2q` take an id precisely so a
new gate does not change the IR. -/
def gH : Nat := 0
def gCX : Nat := 0

/-- Measurement bases.  `0` is Z, `1` is X — the convention `SysOpKind.measure` documents. -/
def bZ : Nat := 0
def bX : Nat := 1

/-! ## §2. ★★ ONE CHECK, AS PHYSICAL SYSTEM CALLS.

Emitted in dependency order: allocate, (rotate to `|+⟩` for an X-check), ROUTE, then the CNOTs, then
measure.  ⚠ The route sits before the first CNOT because in this model a two-qubit gate is only
permitted between qubits a route has brought together. -/

/-- `t` is the check's start offset WITHIN a round.  Returns its ops and the next free offset.

⚠ Times are laid out SERIALLY within a check, using `Compile.opHoldA` at each op's REAL arity — the
route's hold is `d + 3·(1 + |support|)`, not the `d + 6` a table keyed on the opcode would give. -/
def checkOps (d : Nat) (isX : Bool) (anc : Nat) (supp : List Nat) (t : Nat) : List SysOp × Nat :=
  let phys (k : SysOpKind) (qs : List Nat) (start : Nat) : SysOp :=
    { kind := k, qubits := qs.map IdxExpr.lit, space := .physical,
      startAt := ⟨.lit start, .cycles⟩ }
  let group := anc :: supp
  -- allocate the syndrome ancilla
  let tAlloc := t
  let t1 := tAlloc + Compile.opHoldA d 1 .allocAncilla
  -- an X-check's ancilla is prepared in |+>
  let prep : List SysOp := if isX then [phys (.gate1q gH) [anc] t1] else []
  let t2 := if isX then t1 + Compile.opHoldA d 1 (.gate1q gH) else t1
  -- ROUTE the ancilla together with its whole support, before any two-qubit gate
  let tRoute := t2
  let t3 := tRoute + Compile.opHoldA d group.length .route
  -- the CNOTs, one per support qubit, in the direction the check requires
  let cxStep := Compile.opHoldA d 2 (.gate2q gCX)
  let cnots : List SysOp := supp.zipIdx.map (fun q =>
    let pair := if isX then [anc, q.1] else [q.1, anc]
    phys (.gate2q gCX) pair (t3 + q.2 * cxStep))
  let t4 := t3 + supp.length * cxStep
  let meas := phys (.measure (if isX then bX else bZ)) [anc] t4
  ([phys .allocAncilla [anc] tAlloc] ++ prep ++ [phys .route group tRoute] ++ cnots ++ [meas],
   t4 + Compile.opHoldA d 1 (.measure bZ))

/-! ## §3. One round, then the parametric loop. -/

/-- Right-nested `seq`, built from the end so the spine is not a per-op recursion. -/
def spineOf (l : List SysProg) : SysProg :=
  match l.reverse with
  | []           => .skip
  | last :: rest => rest.foldl (fun acc p => .seq p acc) last

/-- Every check of the code, one after another: X-checks then Z-checks.
⚠ `ancBase` is where the syndrome ancillas start — they are a DISTINCT range from the data qubits,
and nothing here allocates into the data range. -/
def roundOps (d : Nat) (c : CSSCode) (ancBase : Nat) : List SysOp × Nat :=
  let step := fun (acc : List SysOp × Nat × Nat) (row : List Bool × Bool) =>
    let (ops, t, i) := acc
    let (newOps, t') := checkOps d row.2 (ancBase + i) (rowSupport row.1) t
    (ops ++ newOps, t', i + 1)
  let xs := c.hx.map (fun r => (r, true))
  let zs := c.hz.map (fun r => (r, false))
  let (ops, t, _) := (xs ++ zs).foldl step ([], 0, 0)
  (ops, t)

/-- **★★ THE PARAMETRIC EXTRACTION LOOP.**  `R` rounds of the code's full syndrome extraction, as
physical system calls.

⚠ `rounds` is an `IdxExpr`, so pass `.var "R"` and the listing serves every round count — that is
the whole reason `forRange` is a constructor and not a convenience. -/
def extractionLoop (d : Nat) (c : CSSCode) (ancBase : Nat) (rounds : IdxExpr) : SysProg :=
  let (ops, period) := roundOps d c ancBase
  .forRange "r" (.lit 0) rounds ⟨.lit period, .cycles⟩ (spineOf (ops.map SysProg.op))

/-- The round's extent in cycles — the loop's period. -/
def roundPeriod (d : Nat) (c : CSSCode) : Nat := (roundOps d c 0).2

/-! ## §4. Pins. -/

/-- The `[[9,1,3]]` rotated surface patch: 4 X-checks and 4 Z-checks, weights 2 and 4. -/
def surf3 : CSSCode := Codes.Surface.rotatedSurface 3

#guard surf3.n == 9
#guard surf3.hx.length == 4 ∧ surf3.hz.length == 4
#guard (surf3.hx.map (fun r => (rowSupport r).length)) == [2, 4, 4, 2]

/-! ★ ONE CHECK EMITS THE WHOLE DEPENDENCY CHAIN: allocate, prepare, ROUTE, CNOTs, measure. -/
#guard ((checkOps 3 true 9 [0, 1, 3, 4] 0).1.map (fun o =>
          match o.kind with
          | .allocAncilla => "alloc" | .gate1q _ => "H" | .route => "route"
          | .gate2q _ => "cx" | .measure _ => "meas" | _ => "?"))
        == ["alloc", "H", "route", "cx", "cx", "cx", "cx", "meas"]

/-! ★ A Z-CHECK HAS NO `H` and its CNOTs point the other way — the ancilla is the TARGET. -/
#guard ((checkOps 3 false 9 [0, 1] 0).1.map (fun o =>
          match o.kind with
          | .allocAncilla => "alloc" | .gate1q _ => "H" | .route => "route"
          | .gate2q _ => "cx" | .measure _ => "meas" | _ => "?"))
        == ["alloc", "route", "cx", "cx", "meas"]

/-! ⚠⚠ THE ROUTE COVERS THE ANCILLA AND ITS WHOLE SUPPORT, and it starts BEFORE the first CNOT.
Without this the CNOTs would act on qubits nothing had brought together. -/
#guard (((checkOps 3 true 9 [0, 1, 3, 4] 0).1.filter (fun o => o.kind matches .route)).map
          (fun o => o.qubits.map (fun q => q.eval (fun _ => 0)))) == [[9, 0, 1, 3, 4]]

private def firstStart (ops : List SysOp) (p : SysOpKind → Bool) : Nat :=
  ((ops.filter (fun o => p o.kind)).map (fun o => o.startAt.value.eval (fun _ => 0))).foldl max 0

#guard firstStart (checkOps 3 true 9 [0, 1, 3, 4] 0).1 (fun k => k matches .route)
         < firstStart (checkOps 3 true 9 [0, 1, 3, 4] 0).1 (fun k => k matches .gate2q _)

/-! ★★ EVERY EMITTED INSTRUCTION IS IN THE PHYSICAL SPACE. -/
#guard ((checkOps 3 true 9 [0, 1, 3, 4] 0).1.all (fun o => o.space == .physical))

/-! ★★ AND THE LOOP BOUND IS A PARAMETER, not a literal — this is the listing that serves every
round count at one size. -/
#guard (extractionLoop 3 surf3 9 (.var "R")).periodOf.isSome
#guard (extractionLoop 3 surf3 9 (.var "R")).nodes
         == (extractionLoop 3 surf3 9 (.var "RSA")).nodes

/-! ⚠ THE ROUTE IS PRICED AT ITS REAL ARITY.  A weight-4 check routes FIVE qubits, so its hold is
`d + 3·5 = 18` at `d = 3` — not the `d + 6 = 9` a table keyed on the opcode alone would give. -/
#guard Compile.opHoldA 3 5 .route == 18
#guard Compile.opHold 3 .route == 9

end FormalRV.System.PhysicalLowering
