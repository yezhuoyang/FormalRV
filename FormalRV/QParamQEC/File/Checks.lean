import FormalRV.QParamQEC.File.Addresses

/-!
# The parametric `.qec` reader: checks at the witness points

Every arithmetic check is an obligation (`Oblig`) with a line number and its binder stack,
evaluated at the witness points and unrolled over the loops (`checkAt`, `runObligs`, `obAddr`,
`obRange`). Physical support and the parallel seam's non-interference criterion: the targets of a
merge batch have disjoint physical support and independent logical products (`targetSupport`,
`obBatchDisjoint`, `obBatchLogicalDisjoint`, `obBatchIndep`), and the seam's width, extraction,
decode and coverage checks (`obMergedK`, `obExtract`, `obDecode`, `obCovered`).
-/

namespace FormalRV.QParamQEC.File

open FormalRV.QEC FormalRV.QEC.Parametric FormalRV.QEC.Kernel FormalRV.QParamQEC QecDecl
open FormalRV.PPM.Prog FormalRV.QParamQEC.Parser

/-! ## §9. The arithmetic checks are deferred to the witness points — and unrolled.

Normalising two `IdxExpr`s to compare them is unsound (`.sub` is monus, so `IdxExpr` is not a ring
and `(a-b)+b ≠ a`).  So every arithmetic check is an obligation: a line number, the binder stack it
was written under, the `alloc` scopes live where it was written, and a decision procedure.  At a
witness point the binder stack is unrolled — `for 0 <= i < n` at `n = 2` yields `i ∈ {0,1}` — and
the procedure runs at every resulting environment.

An obligation under a loop with no trips holds vacuously at that point. An `if` arm is such a loop
when its guard is false (§3). A branch that is false at every declared point is therefore not
checked at all, and a file should declare enough witness points to reach each branch. -/

/-- `live → decl-at-the-point → tables → environment → the named refusal, if any`. -/
abbrev ObTest := List RangeE → QecDecl → Core.Symbolic.ArrEnv → (String → Nat) → Option String

/-- One deferred arithmetic check. -/
structure Oblig where
  line    : Nat
  binders : List (String × IdxExpr × IdxExpr) := []
  live    : List RangeE := []
  test    : ObTest

/-- A half-open upper bound the header must cover, under its binders. -/
structure Extent where
  line    : Nat
  binders : List (String × IdxExpr × IdxExpr)
  hi      : IdxExpr

/-- **A witness point may not be unrolled without a bound.**  `for 0 <= i < n` nested three deep
at `n = 1000` is `10⁹` environments; building them would hang the elaborator with no message at all.
So the enumeration is capped and a point past the cap is refused by name, never skipped — a skipped
check is a check that passed for the wrong reason. -/
def envCap : Nat := 4096

/-- Environments a binder stack produces, outermost binder first.  `none` = past the cap.

The width is summed **before** the level is built.  Testing the built list's length instead would
mean building it, which is the blow-up this cap exists to prevent. -/
def envsUnder (aenv : FormalRV.Core.Symbolic.ArrEnv) :
    List (String × IdxExpr × IdxExpr) → List (String → Nat) → Option (List (String → Nat))
  | [], envs => some envs
  | (v, lo, hi) :: rest, envs =>
      let ws := envs.map (fun env => hi.eval env aenv - lo.eval env aenv)
      if ws.sum > envCap then none
      else
        let step := (envs.zip ws).flatMap (fun p =>
          (List.range p.2).map (fun k => Core.Symbolic.Env.update p.1 v (lo.eval p.1 aenv + k)))
        envsUnder aenv rest step

/-- One obligation at one point. -/
def checkAt (fs : List FamilyE) (p : WPoint) (o : Oblig) : Option String :=
  match envsUnder p.aenv o.binders [p.env] with
  | none =>
      some s!"line {o.line}: witness `{p.pretty}` unrolls past {envCap} environments — the arithmetic checks cannot be run there; declare a smaller point"
  | some envs =>
      (firstSome (fun env => o.test o.live (declAt fs p.env p.aenv) p.aenv env) envs).map
        (fun r => s!"line {o.line}: {r}   [at witness `{p.pretty}`]")

def runObligs (fs : List FamilyE) (pts : List WPoint) (obs : List Oblig) : Except String Unit :=
  match firstSome (fun p => firstSome (fun o => checkAt fs p o) obs) pts with
  | some e => .error e
  | none   => .ok ()

/-- The largest upper bound a list of extents reaches at one point. -/
def extMaxAt (p : WPoint) (es : List Extent) : Except String Nat :=
  es.foldl
    (fun acc e =>
      match acc with
      | .error x => .error x
      | .ok m =>
        match envsUnder p.aenv e.binders [p.env] with
        | none =>
            .error s!"line {e.line}: witness `{p.pretty}` unrolls past {envCap} environments"
        | some envs => .ok (envs.foldl (fun m' env => max m' (e.hi.eval env p.aenv)) m))
    (.ok 0)

/-! ### The individual checks, each one a named refusal. -/

/-- **C1** — an address names a declared family, `block < count`, `logical < k`. -/
def obAddr (ln : Nat) (bs : List (String × IdxExpr × IdxExpr)) (what : String) (ad : AddrE) :
    Oblig :=
  { line := ln, binders := bs,
    test := fun _ D aenv env =>
      let a : Addr := ⟨ad.family, ad.block.eval env aenv, ad.logical.eval env aenv⟩
      if addrOK D a then none
      else some s!"{what} names `{a.family}[{a.block}][{a.logical}]`, which is not a declared family or is out of range" }

/-- A range is non-empty and not inverted. -/
def obRange (ln : Nat) (bs : List (String × IdxExpr × IdxExpr)) (tag : String) (r : RangeE) :
    Oblig :=
  { line := ln, binders := bs,
    test := fun _ _ aenv env =>
      let lo := r.lo.eval env aenv
      let hi := r.hi.eval env aenv
      if lo < hi then none
      else some s!"`{tag}[{lo},{hi})` is empty or inverted" }

/-- The distinct `(family, block)` pairs a list of addresses names, grounded. -/
def groundPatches (aenv : FormalRV.Core.Symbolic.ArrEnv) (env : String → Nat) (as : List AddrE) :
    List (String × Nat) :=
  (as.map (fun a => (a.family, a.block.eval env aenv))).eraseDups

/-! ## §9a. Physical support — the parallel seam's non-interference criterion.

`QECStmt.mergeBatch` (`QECStmt` in `FormalRV/QEC/Kernel/Syntax.lean`) is Cain–Xu 2026 App. C.1: one
gadget measuring `t` logical products at once, served by an ancilla system that is *"a union of
**disjoint**, graph-based ancilla systems"* — one graph per measured product, built on that
product's physical support.  Two products sharing a data qubit cannot be given disjoint ancilla
graphs.

The physical support of a logical operator is read from the declared `logX[j]`/`logZ[j]` lines
(§0c).

Disjoint logical addresses are not enough. On a high-rate code distinct logicals of one block can
overlap on physical qubits: in the `[[4,2,2]]` fixture of §16d, `Z̄₀ = Z[1]Z[3]` and
`Z̄₁ = Z[2]Z[3]` have different addresses (`LPauli.sameSite` is `false`) and share physical qubit 3.

No commutation check is registered, because Paulis with disjoint physical support commute. The masks
over-approximate each support, so disjoint masks imply disjoint supports. The converse fails: the
pair above commutes and is refused. -/

-- `suppMask` is defined in §0c, and the representative of a logical operator is `BasisMasks.rep`.

/-- `family[block]` as one key, grounded.

There is no physical-qubit offset. A `stab`/`logX`/`logZ` index is a physical qubit inside one
block, and the key names the block, so supports are compared per block.

Nor is it an index into the patches of the whole program. For a gadget every register's base is the
formal `.var "Pbase"`, which `IdxExpr.eval` reads as `0`, so all registers of a gadget would fall on
one block, and `runObligs` evaluates every obligation against the program's `QecDecl`, whose
register list is not the gadget's.

The key is faithful only because a call may not pass one register for two register parameters
(§0b′). Inside a gadget the `family` component is the name of a register formal, so with
`seam(…, P, P)` two targets on one block would get different keys.

The supports are read in the unit's own basis, so the call also refuses a register whose `codes:`
type differs from the one the gadget declares. -/
abbrev BlockKey := String × Nat

/-- One target's physical support: `(family, block) ↦ mask`, masks OR-ed per block. -/
def targetSupport (fs : List FamilyE) (aenv : FormalRV.Core.Symbolic.ArrEnv) (env : String → Nat)
    (t : List (PKind × AddrE)) : Except String (List (BlockKey × Nat)) :=
  t.foldl (fun acc ka =>
    match acc with
    | .error e => .error e
    | .ok m =>
      let b := ka.2.block.eval env aenv
      let j := ka.2.logical.eval env aenv
      match fs.find? (fun f => f.name == ka.2.family) with
      | none =>
          .error s!"`mergeBatch` names register `{ka.2.family}`, which this unit does not declare"
      | some f =>
        -- **This arm is why the §0d registry relaxation is safe.**  `FamilyE.masks` is the only
        --   thing this file reads out of a register's logical basis, and a missing basis is an
        --   `.error` — the obligation fires.  So a bug in the registry lookup produces a refusal,
        --   never a silent acceptance: the check fails closed.  Do not turn this into a `getD ⟨⟩`.
        match f.masks with
        | none =>
            .error s!"`mergeBatch` reads `{ka.2.family}`, whose code type declares no stabilizer group — a parallel seam needs the PHYSICAL support of each measured operator"
        | some bm =>
          match bm.rep ka.1 j with
          | none =>
              .error s!"`mergeBatch` names `{ka.2.family}[{b}][{j}]`, for which the declared basis has no operator on that axis"
          | some msk =>
            let key : BlockKey := (ka.2.family, b)
            .ok (if m.any (fun p => p.1 == key)
                 then m.map (fun p => if p.1 == key then (p.1, p.2 ||| msk) else p)
                 else m ++ [(key, msk)])) (.ok [])

/-- First target colliding with an earlier one: `(i, blockKey, qubit)`.

Linear, and it decides the pairwise predicate: a family of sets is pairwise disjoint **iff** each
is disjoint from the union of its predecessors.  So this decides pairwise disjointness without the
`t²` set-vs-set intersections — which matters at Cain–Xu's width, where the naive form is `O(t²·w²)`
element comparisons. -/
def firstOverlap (sups : List (List (BlockKey × Nat))) : Option (Nat × BlockKey × Nat) :=
  (sups.zipIdx.foldl (fun (st : List (BlockKey × Nat) × Option (Nat × BlockKey × Nat)) s =>
      match st.2 with
      | some _ => st
      | none =>
        match s.1.findSome? (fun p =>
                match st.1.find? (fun q => q.1 == p.1) with
                | some q =>
                    if (q.2 &&& p.2) != 0 then some (s.2, p.1, Nat.log2 (q.2 &&& p.2)) else none
                | none => none) with
        | some hit => (st.1, some hit)
        | none =>
          (s.1.foldl (fun seen p =>
              if seen.any (fun q => q.1 == p.1)
              then seen.map (fun q => if q.1 == p.1 then (q.1, q.2 ||| p.2) else q)
              else seen ++ [p]) st.1, none))
    ([], none)).2

/-- Which earlier target owns the colliding qubit — one extra `O(t)` pass, on the failure path
only, so the message can name both sides of the collision. -/
def overlapPartner (sups : List (List (BlockKey × Nat))) (i : Nat) (blk : BlockKey) (qb : Nat) :
    Option Nat :=
  ((sups.take i).zipIdx.find? (fun s => s.1.any (fun r => r.1 == blk && r.2.testBit qb))).map
    Prod.snd

/-- **C11 — A `mergeBatch`'S targets have pairwise-disjoint physical support.**

The criterion is on the **declared representatives**, and that is a real limitation, stated: a
logical operator is a coset `P̄·S`, and a batch refused here might be servable after multiplying one
target by a stabilizer to move its support.  No such search is done.  It is defensible because
Cain–Xu's gadget builds its ancilla graph on the chosen representative's support — so
representative-dependence is a property of the gadget, not an artifact of the check — but it means
C11 is necessary-and-conservative and is nowhere proved sufficient.  It also means a declared
basis decides which batches are expressible: a high-weight, heavily overlapping basis refuses
batches a better-conditioned one would accept. -/
def obBatchDisjoint (ln : Nat) (bs : List (String × IdxExpr × IdxExpr)) (fs : List FamilyE)
    (tgts : List (List (PKind × AddrE))) : Oblig :=
  { line := ln, binders := bs,
    test := fun _ _ aenv env =>
      match tgts.mapM (targetSupport fs aenv env) with
      | .error e => some e
      | .ok sups =>
        match firstOverlap sups with
        | none => none
        | some (i, blk, qb) =>
          let j := (overlapPartner sups i blk qb).getD 0
          some s!"`mergeBatch` target #{i} overlaps target #{j} on physical data qubit {qb} of block `{blk.1}[{blk.2}]` — Cain-Xu App. C.1 serves a width-{tgts.length} seam with a UNION OF DISJOINT ancilla systems, one graph per measured product, so two products sharing a data qubit cannot be measured in one window.  ⚠ They may well COMMUTE: commutation is IMPLIED by disjointness and is not the criterion" }

/-- **C11′**: the targets of a `mergeBatchHR` name pairwise disjoint logical qubits.

Cain–Xu 2026 App. C.1 gives two forms of the ancilla system of a high-rate gadget: a union of
disjoint graphs, which `obBatchDisjoint` checks, or a hypergraph. The hypergraph form allows
physical overlap and only needs logically disjoint support, with `Õ(kω)` ancillas for `ω` the
largest physical weight measured. It is needed for wide batches, because disjoint physical supports
limit the width by `t · min-weight ≤ n`. For the bases in this repository `n / min-weight` is 87
(lp20), 51 (lpproc), 43 (lp16) and 41 (lp24), while the paper uses `P = 1160`.

The `Õ(kω)` bound is not checked, only that the ancilla band is at least as wide as the heaviest
operator measured. The paper says that no construction is known that measures an arbitrary set of
logically disjoint operators with a guaranteed low overhead, so a `mergeBatchHR` that parses
satisfies the paper's precondition and does not show that a gadget exists. -/
def obBatchLogicalDisjoint (ln : Nat) (bs : List (String × IdxExpr × IdxExpr)) (fs : List FamilyE)
    (ar : RangeE) (tgts : List (List (PKind × AddrE))) : Oblig :=
  { line := ln, binders := bs,
    test := fun _ _ aenv env =>
      -- the logical sites each target touches: (family, block, index)
      let sites := tgts.map (fun t =>
        t.map (fun ka => (ka.2.family, ka.2.block.eval env aenv, ka.2.logical.eval env aenv)))
      let dup := (sites.zipIdx.findSome? (fun a =>
        (sites.zipIdx.findSome? (fun b =>
          if b.2 < a.2 then
            (a.1.findSome? (fun s => if b.1.contains s then some (a.2, b.2, s) else none))
          else none))))
      match dup with
      | some (i, j, (fam, blk, idx)) =>
          some s!"`mergeBatchHR` target #{i} and target #{j} both name logical qubit `{fam}[{blk}][{idx}]` — the hypergraph gadget (main.tex:439) needs LOGICALLY disjoint support, so one logical qubit may appear in at most one product of a batch"
      | none =>
        -- the necessary floor on the ancilla band: it must hold the heaviest operator measured
        match tgts.mapM (targetSupport fs aenv env) with
        | .error e => some e
        | .ok sups =>
          let widest := sups.foldl (fun acc m =>
            let w := m.foldl (fun a p => a + popCountN (p.2.log2 + 2) p.2) 0
            if w > acc then w else acc) 0
          let band := ar.hi.eval env aenv - ar.lo.eval env aenv
          if band < widest then
            some s!"`mergeBatchHR` measures an operator of physical weight {widest} into an ancilla band of {band} qubits — Cowtan's bound is Õ(kω) with ω the heaviest operator, and a band narrower than ω cannot carry even one of them.  ⚠ Only this FLOOR is checked; the Õ(kω) bound itself is not derived here"
          else none }

/-- **C12 — the `t` targets are independent, so the seam really yields `t` bits.**

C11 alone does not give this. A target whose two factors cancel (`Z̄₀Z̄₀`) still reports the union
`{1,3}` as its support, so disjointness accepts it although it measures nothing, and the `Σ k − t`
of `obMergedK` would then be false.

The check is sound only if the δᵢⱼ pairing holds.  With a genuine symplectic basis, a nonempty
product of distinct basis elements is never in the stabilizer group, so GF(2) independence of the
logical vectors is independence modulo `S` — which is the statement `Σ k − t` needs.

Where that premise comes from depends on which path supplied the basis (§0d):

* A written block — `stabOK`'s last clause (the `logX.find?` over `logZ` above) computes the
  pairing at parse time, on the exact operators the file wrote.
* A `CodeRegistry` basis (`LP16`/`LP20`/`LP24`/`LPProc`/`LPTiny`) — `stabOK` does not run: there
  are no `stabs` to run it on, and the k² sweep would be ~20 h in the `PauliW` representation.
  The pairing is accepted, not proved: `scripts/validation/find_logicals.py` checks it before it
  writes a `*BasisImport.lean` file.  `LPTiny` is the exception, and the fixture for that reason:
  the kernel checks its basis (`lpTinyImportedBasis_valid` in `LPTinyBasisImport.lean`).

So C12 is a real check on both paths, but it rests on a computation on one and on recorded
external data on the other.

The coordinates are the batch's own distinct `(family, block, logical)` sites, in the order met —
the same device `BatchRank.sitesOf` uses.  No file-level table is consulted, so this is correct in a
gadget body as well as in the program. -/
def obBatchIndep (ln : Nat) (bs : List (String × IdxExpr × IdxExpr))
    (tgts : List (List (PKind × AddrE))) : Oblig :=
  { line := ln, binders := bs,
    test := fun _ _ aenv env =>
      let siteOf (ka : PKind × AddrE) : String × Nat × Nat :=
        (ka.2.family, ka.2.block.eval env aenv, ka.2.logical.eval env aenv)
      let sites := ((tgts.flatMap id).map siteOf).eraseDups
      let idxOf (s : String × Nat × Nat) : Nat :=
        ((sites.zipIdx.find? (fun p => p.1 == s)).map Prod.snd).getD 0
      -- `^^^`, not `|||`, so that repeated factors cancel. A `Y` sets both bits.
      let vecOf (t : List (PKind × AddrE)) : Nat :=
        t.foldl (fun v ka =>
          let i := idxOf (siteOf ka)
          match ka.1 with
          | .x => v ^^^ (1 <<< (2 * i))
          | .z => v ^^^ (1 <<< (2 * i + 1))
          | .y => v ^^^ (1 <<< (2 * i)) ^^^ (1 <<< (2 * i + 1))) 0
      let vs := tgts.map vecOf
      match (vs.zipIdx.find? (fun p => p.1 == 0)).map Prod.snd with
      | some i =>
          some s!"`mergeBatch` target #{i} measures the IDENTITY — its factors cancel, so the seam claims a bit it never measures"
      | none =>
        if gf2Rank vs != tgts.length then
          some s!"`mergeBatch` states {tgts.length} products but they span only {gf2Rank vs} independent logical operators — a dependent batch yields fewer bits than it claims, and the merged block's `k = Σ k − t` would be wrong by the difference"
        else none }

/-- **C3** — the merged block's declared `n` is the sum of its operands' data qubits.

**Over distinct patches, not over operands.**  An intra-block merge joins two logical qubits of
one patch: the data qubits are counted once, because merging two logicals inside a block adds no
data.  `parseProgram` in `FormalRV/QParamQEC/ParserProgram.lean` records that summing per operand
double-counted it and that the `n` check is what caught it. -/
def obMergedN (ln : Nat) (bs : List (String × IdxExpr × IdxExpr)) (n : Nat) (as : List AddrE) :
    Oblig :=
  { line := ln, binders := bs,
    test := fun _ D aenv env =>
      let ps := groundPatches aenv env as
      let cs := ps.filterMap (fun q => codeOf D ⟨q.1, q.2, 0⟩)
      if cs.length != ps.length then
        some "a merged operand names a family the `codes:` section does not declare"
      else
        let dataSum := (cs.map CSSCode.n).foldl (· + ·) 0
        if dataSum != n then
          some s!"merged block declared n = {n} but its operands hold {dataSum} data qubits — a merge preserves data"
        else none }

/-- The merged block's declared `k` is `Σ k − t`, where `t` is the number of products the statement
measures: `t = 1` for `merge` and `when … merge`, and the number of targets for a `mergeBatch`.

The merged group is `⟨⊕ Sₚ, M₁ … M_t⟩`. Each independent product measured adds one generator, so
with `n' = Σ nₚ` (`obMergedN`) one gets `k' = Σ nₚ − (Σ rₚ + t) = Σ kₚ − t`. This needs the `t`
products to be independent, which this obligation does not check: `obBatchIndep` does, on the same
statement.

`t > Σ k` is refused separately, because `Σ k − t` is truncated to `0` there. `groundPatches`
removes duplicates, so two logicals of one block count that block's `k` once. With `Σ k = 0` the
obligation holds vacuously. -/
def obMergedK (ln : Nat) (bs : List (String × IdxExpr × IdxExpr)) (k : Nat)
    (tss : List (List (PKind × AddrE))) : Oblig :=
  { line := ln, binders := bs,
    test := fun _ D aenv env =>
      -- `t` is the seam's width and is a parse-time `Nat`: the `&`-separated target count is
      --   syntactic, hence the same at every witness point.  `tot` is not — `groundPatches`
      --   dedupes at the point — which is why the partition, not a precomputed width, is the
      --   input: one value, so the count and the address list can never desync.
      let as := (tss.flatMap id).map Prod.snd
      let t  := tss.length
      let ps := groundPatches aenv env as
      let ks := ps.filterMap (fun q => (D.find? q.1).map BlockFamily.k)
      if ks.length != ps.length then
        some "a merged operand names a family the `codes:` section does not declare"
      else
        let tot := ks.foldl (· + ·) 0
        if tot == 0 then none        -- nothing to say about a block with no logicals
        else if t > tot then
          some s!"the seam measures {t} products but its operands hold only {tot} logical qubits — at most {tot} independent commuting logical operators exist there, so this batch cannot be independent"
        else if k != tot - t then
          some s!"merged block declared k = {k} but its operands hold {tot} logical qubits and the seam measures {t} product(s), which leaves {tot - t} — each independent product measured raises the stabilizer rank by one"
        else none }

/-- A seam that is open at a given point in the text: its name and every address it merged.
Kept symbolically, because its check count is `Σ` over distinct patches and which patches those
are depends on the loop variables — i.e. on the witness point. -/
structure OpenMerge where
  name : String
  ops  : List AddrE

/-- **C4** — an `extract`'s classical range is exactly `rounds × checkCount`, and the address it
names is either a legal address in a declared family or an enclosing merged block.

A merged block's check count is modelled as the sum of its operands' checks.  That is a
first-order model, not a derivation — a real merged code gains seam stabilizers and loses boundary
ones — and `parseDeclaredParams` in `FormalRV/QParamQEC/ParserProgram.lean` is where the tree
already states it. -/
def obExtract (ln : Nat) (bs : List (String × IdxExpr × IdxExpr)) (ms : List OpenMerge)
    (ad : AddrE) (rounds : IdxExpr) (r : RangeE) : Oblig :=
  { line := ln, binders := bs,
    test := fun _ D aenv env =>
      let a : Addr := ⟨ad.family, ad.block.eval env aenv, ad.logical.eval env aenv⟩
      let ck : Option Nat :=
        match D.find? a.family with
        | some _ => if addrOK D a then (codeOf D a).map checkCount else none
        | none =>
          match ms.find? (fun m => m.name == a.family) with
          | some m =>
              let ps := groundPatches aenv env m.ops
              let cs := ps.filterMap (fun q => codeOf D ⟨q.1, q.2, 0⟩)
              if cs.length != ps.length then none
              else some ((cs.map checkCount).foldl (· + ·) 0)
          | none => none
      match ck with
      | none =>
          some s!"`extract` names `{a.family}[{a.block}][{a.logical}]`, which is neither a legal address in a declared family nor an enclosing merged block"
      | some c0 =>
          let w := r.hi.eval env aenv - r.lo.eval env aenv
          let rr := rounds.eval env aenv
          if w != rr * c0 then
            some s!"syndrome range holds {w} bits but {rr} rounds x {c0} checks needs {rr * c0}"
          else none }

/-- **C5** — a `decode` reads exactly the range the preceding `extract` wrote. -/
def obDecode (ln : Nat) (bs : List (String × IdxExpr × IdxExpr)) (prev cur : RangeE) : Oblig :=
  { line := ln, binders := bs,
    test := fun _ _ aenv env =>
      let el := prev.lo.eval env aenv
      let eh := prev.hi.eval env aenv
      let dl := cur.lo.eval env aenv
      let dh := cur.hi.eval env aenv
      if el == dl && eh == dh then none
      else some s!"`decode` reads c[{dl},{dh}) but the preceding `extract` wrote c[{el},{eh})" }

/-- **C6** — an ancilla range is covered by a live enclosing `alloc` scope.

`live` is a field of the obligation rather than baked into the closure, because a gadget's body is
read once and checked at every call site, where the enclosing scopes are the CALLER's. -/
def obCovered (ln : Nat) (bs : List (String × IdxExpr × IdxExpr)) (lv : List RangeE)
    (what : String) (r : RangeE) : Oblig :=
  { line := ln, binders := bs, live := lv,
    test := fun live _ aenv env =>
      let lo := r.lo.eval env aenv
      let hi := r.hi.eval env aenv
      if live.any (fun s =>
           decide (s.lo.eval env aenv ≤ lo) && decide (hi ≤ s.hi.eval env aenv)) then none
      else some s!"{what} names `anc[{lo},{hi})`, which no live `alloc` scope covers" }

end FormalRV.QParamQEC.File
