import FormalRV.System.Compile
import FormalRV.QEC.Codes.Surface.RotatedSurface

/-!
# Syndrome extraction as physical system calls in a parametric loop

This module emits syndrome extraction as physical instructions over physical qubits. Each check
(`checkOps`) allocates its ancilla by a system call, routes the ancilla together with its support
before any two-qubit gate, and only then applies its CNOTs; `roundOps` gives one round and
`extractionLoop` repeats it in a parametric loop with period `roundPeriodOf`. The pins check the
construction on the distance-3 surface code `surf3`.

This is the physical level, where a CNOT is a CNOT, unlike a logical `.sysprog` listing, in which
one `measure` over two qubits is a lattice-surgery merge of two code patches. The model:

* every syndrome ancilla is allocated by a system call (`SysOpKind.requestAncilla`) that names its
  site; there is no ambient pool;
* qubits must be routed together before a two-qubit gate acts on them: each check emits one `route`
  over the ancilla and its support, then its CNOTs. A `SysOpKind.route` licenses every pair inside
  its group and is mechanism-free (transport on neutral atoms, a SWAP network on superconducting
  hardware);
* the circuit is the standard one of `QEC/Circuit/SyndromeExtraction.lean`: an X-check prepares
  `|+⟩` (allocate, then `H`), applies `CX anc→s` and measures in X; a Z-check prepares `|0⟩`,
  applies `CX s→anc` and measures in Z.

The round count is a parameter: the rounds are emitted as a `forRange` whose bound `R` is an
`IdxExpr`, so the listing has the same size at every `R` (`nodes_independent_of_bounds`). One
logical measurement at `d = 27` is 27 rounds of 728 checks with up to 4 CNOTs each, about 78,000
two-qubit gates, so a flat physical listing of a whole algorithm cannot be written down. The check
enumeration is not parametric: the loop body lists the code's checks concretely, so its size grows
with `d` even though it does not grow with the round count.
-/

namespace FormalRV.System.PhysicalLowering

open FormalRV.System.SysProg FormalRV.QEC.Parametric FormalRV.QEC

/-! ## §1. Checks, as supports. -/

/-- The data qubits a check row acts on. -/
def rowSupport (row : List Bool) : List Nat :=
  row.zipIdx.filterMap (fun q => if q.1 then some q.2 else none)

/-- Gate ids.  A table, not constructors — `SysOpKind.gate1q`/`gate2q` take an id precisely so a
new gate does not change the IR. -/
def gH : Nat := 0
def gCX : Nat := 0

/-- Measurement bases.  `0` is Z, `1` is X — the convention `SysOpKind.measure` documents. -/
def bZ : Nat := 0
def bX : Nat := 1

/-! ## §2. One check, as physical system calls.

Emitted in dependency order: allocate, (rotate to `|+⟩` for an X-check), route, then the CNOTs, then
measure.  The route sits before the first CNOT because in this model a two-qubit gate is only
permitted between qubits a route has brought together. -/

/-- `t` is the check's start offset within a round.  Returns its ops and the next free offset.

Times are laid out serially within a check, using `Compile.opHoldA` at each op's real arity — the
route's hold is `d + 3·(1 + |support|)`, not the `d + 6` a table keyed on the opcode would give. -/
def checkOps (d : Nat) (isX : Bool) (anc : IdxExpr) (supp : List Nat) (t : IdxExpr)
    : List SysOp × IdxExpr :=
  -- Constant-folded so a body time reads `r*252 + 30`, not `r*252 + 26 + 4`.  An unnormalised
  --   offset is still correct and still round-trips; it is simply unreadable, and these listings
  --   exist to be read.
  let addLit : IdxExpr → Nat → IdxExpr := fun b k =>
    if k == 0 then b else
    match b with
    | .add x (.lit m) => .add x (.lit (m + k))
    | .lit m => .lit (m + k)
    | _ => .add b (.lit k)
  let tAt (base : IdxExpr) (k : Nat) : Time := ⟨addLit base k, .us⟩
  let op (kind : SysOpKind) (qs : List Site) (k : Nat) : SysOp :=
    { kind := kind, qubits := qs, startAt := tAt t k }
  let a : Site := Site.ancAt anc
  let ds : List Site := supp.map (fun q => Site.dataAt (.lit q))
  let k1 := Compile.opHoldA d 1 (.requestAncilla (.lit 1))
  let k2 := if isX then k1 + Compile.opHoldA d 1 (.gate1q gH) else k1
  let k3 := k2 + Compile.opHoldA d (1 + supp.length) .route
  let cxStep := Compile.opHoldA d 2 (.gate2q gCX)
  let prep : List SysOp := if isX then [op (.gate1q gH) [a] k1] else []
  let cnots : List SysOp := ds.zipIdx.map (fun q =>
    op (.gate2q gCX) (if isX then [a, q.1] else [q.1, a]) (k3 + q.2 * cxStep))
  let kM := k3 + supp.length * cxStep
  ([op (.requestAncilla (.lit 1)) [a] 0] ++ prep ++ [op .route (a :: ds) k2] ++ cnots
     ++ [op (.measure (if isX then bX else bZ)) [a] kM],
   addLit t (kM + Compile.opHoldA d 1 (.measure bZ)))

/-! ## §3. One round, then the parametric loop. -/

/-- Right-nested `seq`, built from the end so the spine is not a per-op recursion. -/
def spineOf (l : List SysProg) : SysProg :=
  match l.reverse with
  | []           => .skip
  | last :: rest => rest.foldl (fun acc p => .seq p acc) last

/-- Every check of the code, one after another: X-checks then Z-checks.
`ancBase` is where the syndrome ancillas start — they are a distinct range from the data qubits,
and nothing here allocates into the data range. -/
def roundOps (d : Nat) (c : CSSCode) (t0 : IdxExpr) : List SysOp × IdxExpr :=
  let step := fun (acc : List SysOp × IdxExpr × Nat) (row : List Bool × Bool) =>
    let (ops, t, i) := acc
    -- The ancilla is `a[i]` — its own 0-based register.  It is not `n + i` in the data range:
    --   `a[0]` and `d[0]` are different qubits, and a reader can see which is which.
    let (newOps, t') := checkOps d row.2 (.lit i) (rowSupport row.1) t
    (ops ++ newOps, t', i + 1)
  let xs := c.hx.map (fun r => (r, true))
  let zs := c.hz.map (fun r => (r, false))
  let (ops, t, _) := (xs ++ zs).foldl step ([], t0, 0)
  (ops, t)

/-- The round's extent in cycles — the loop's period.  Computed at `t0 = 0`, where the running time
is a literal. -/
def roundPeriodOf (d : Nat) (c : CSSCode) : Nat :=
  ((roundOps d c (.lit 0)).2).eval (fun (_ : String) => 0)


/-- **The parametric extraction loop.**  `R` rounds of the code's full syndrome extraction, as
physical system calls.

`rounds` is an `IdxExpr`, so pass `.var "R"` and the listing serves every round count — that is
the whole reason `forRange` is a constructor and not a convenience. -/
def extractionLoop (d : Nat) (c : CSSCode) (rounds : IdxExpr) : SysProg :=
  let period := roundPeriodOf d c
  -- The body's times are parametric in the loop variable: trip `r` starts at `r*period`, so
  --   every instruction inside says `@(r*P + k)cy` and the listing states its absolute schedule
  --   rather than leaving a reader to add the trip offset.
  let (ops, _) := roundOps d c (.mul (.var "r") (.lit period))
  .forRange "r" (.lit 0) rounds ⟨.lit period, .us⟩ (spineOf (ops.map SysProg.op))


/-! ## §4. Pins. -/

/-- The `[[9,1,3]]` rotated surface patch: 4 X-checks and 4 Z-checks, weights 2 and 4. -/
def surf3 : CSSCode := Codes.Surface.rotatedSurface 3

#guard surf3.n == 9
#guard surf3.hx.length == 4 ∧ surf3.hz.length == 4
#guard (surf3.hx.map (fun r => (rowSupport r).length)) == [2, 4, 4, 2]

/-! One check emits the whole dependency chain: allocate, prepare, route, CNOTs, measure. -/
#guard ((checkOps 3 true (.lit 0) [0, 1, 3, 4] (.lit 0)).1.map (fun o =>
          match o.kind with
          | .requestAncilla _ => "alloc" | .gate1q _ => "H" | .route => "route"
          | .gate2q _ => "cx" | .measure _ => "meas" | _ => "?"))
        == ["alloc", "H", "route", "cx", "cx", "cx", "cx", "meas"]

/-! A Z-check has no `H` and its CNOTs point the other way — the ancilla is the target. -/
#guard ((checkOps 3 false (.lit 0) [0, 1] (.lit 0)).1.map (fun o =>
          match o.kind with
          | .requestAncilla _ => "alloc" | .gate1q _ => "H" | .route => "route"
          | .gate2q _ => "cx" | .measure _ => "meas" | _ => "?"))
        == ["alloc", "route", "cx", "cx", "meas"]

/-! The route covers the ancilla and its whole support, and it starts before the first CNOT.
Without this the CNOTs would act on qubits nothing had brought together. -/
#guard (((checkOps 3 true (.lit 0) [0, 1, 3, 4] (.lit 0)).1.filter
  (fun o => o.kind matches .route)).map
          (fun o => o.qubits.map (fun q => (q.reg, q.idx.eval (fun (_ : String) => 0))))) ==
          [[(Reg.anc, 0), (Reg.data, 0), (Reg.data, 1), (Reg.data, 3), (Reg.data, 4)]]

private def firstStart (ops : List SysOp) (p : SysOpKind → Bool) : Nat :=
  ((ops.filter (fun o => p o.kind)).map
    (fun o => o.startAt.value.eval (fun (_ : String) => 0))).foldl max 0

#guard firstStart (checkOps 3 true (.lit 0) [0, 1, 3, 4] (.lit 0)).1 (fun k => k matches .route)
         < firstStart (checkOps 3 true (.lit 0) [0, 1, 3, 4] (.lit 0)).1
         (fun k => k matches .gate2q _)

/-! Every emitted instruction is in the physical space. -/
#guard ((checkOps 3 true (.lit 0) [0, 1, 3, 4] (.lit 0)).1.all
          (fun o => o.qubits.all Site.isPhysical))

/-! And the loop bound is a parameter, not a literal — this is the listing that serves every
round count at one size. -/
#guard (extractionLoop 3 surf3 (.var "R")).periodOf.isSome
#guard (extractionLoop 3 surf3 (.var "R")).nodes
         == (extractionLoop 3 surf3 (.var "RSA")).nodes

/-! The route is priced at its real arity.  A weight-4 check routes five qubits, so its hold is
`d + 3·5 = 18` at `d = 3` — not the `d + 6 = 9` a table keyed on the opcode alone would give. -/
#guard Compile.opHoldA 3 5 .route == 18
#guard Compile.opHold 3 .route == 9

end FormalRV.System.PhysicalLowering
