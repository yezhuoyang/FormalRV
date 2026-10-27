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

/-! ## §9. THE ARITHMETIC CHECKS ARE DEFERRED TO THE WITNESS POINTS — AND UNROLLED.

Normalising two `IdxExpr`s to compare them is UNSOUND (`.sub` is monus, so `IdxExpr` is not a ring
and `(a-b)+b ≠ a`).  So every arithmetic check is an OBLIGATION: a line number, the binder stack it
was written under, the `alloc` scopes live where it was written, and a decision procedure.  At a
witness point the binder stack is UNROLLED — `for 0 <= i < n` at `n = 2` yields `i ∈ {0,1}` — and
the procedure runs at every resulting environment.

**AN OBLIGATION UNDER A ZERO-TRIP LOOP IS VACUOUS AT THAT POINT.**  That is not a hole to patch;
it is the truth: a body that does not run has nothing to check.  It IS a reason to declare more than
one witness point, and the file names the points it is honest at.

**AN `if` ARM IS A ZERO-TRIP LOOP WHEN ITS GUARD IS FALSE**, by construction (§3).  So a branch
false at every declared point is UNCHECKED at every declared point. -/

/-- `live → decl-at-the-point → tables → environment → the named refusal, if any`. -/
abbrev ObTest := List RangeE → QecDecl → IdxExpr.IdxArrEnv → (String → Nat) → Option String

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

/-- **A WITNESS POINT MAY NOT BE UNROLLED WITHOUT A BOUND.**  `for 0 <= i < n` nested three deep
at `n = 1000` is `10⁹` environments; building them would hang the elaborator with no message at all.
So the enumeration is CAPPED and a point past the cap is REFUSED BY NAME, never skipped — a skipped
check is a check that passed for the wrong reason. -/
def envCap : Nat := 4096

/-- Environments a binder stack produces, outermost binder first.  `none` = past the cap.

THE WIDTH IS SUMMED **BEFORE** THE LEVEL IS BUILT.  Testing the built list's length instead would
mean building it, which is the blow-up this cap exists to prevent. -/
def envsUnder (aenv : IdxExpr.IdxArrEnv) :
    List (String × IdxExpr × IdxExpr) → List (String → Nat) → Option (List (String → Nat))
  | [], envs => some envs
  | (v, lo, hi) :: rest, envs =>
      let ws := envs.map (fun env => hi.eval env aenv - lo.eval env aenv)
      if ws.sum > envCap then none
      else
        let step := (envs.zip ws).flatMap (fun p =>
          (List.range p.2).map (fun k => upd p.1 v (lo.eval p.1 aenv + k)))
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

/-- **C1** — an address names a DECLARED family, `block < count`, `logical < k`. -/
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
def groundPatches (aenv : IdxExpr.IdxArrEnv) (env : String → Nat) (as : List AddrE) :
    List (String × Nat) :=
  (as.map (fun a => (a.family, a.block.eval env aenv))).eraseDups

/-! ## §9a. PHYSICAL SUPPORT — THE PARALLEL SEAM'S NON-INTERFERENCE CRITERION.

`QECStmt.mergeBatch` (`Kernel/Syntax.lean:255-266`) is Cain–Xu 2026 App. C.1: ONE gadget measuring
`t` logical products at once, served by an ancilla system that is *"a union of **disjoint**,
graph-based ancilla systems"* — one graph per measured product, built ON THAT PRODUCT'S PHYSICAL
SUPPORT.  Two products sharing a data qubit cannot be given disjoint ancilla graphs.

Until §0c there was no way to state that: the reader could see a logical ADDRESS and nothing about
what physical qubits it touched.  A declared `logX[j]`/`logZ[j]` block is exactly that missing data,
so the criterion `FormalRV/QEC/Codes/LiftedProduct/LPParallelPPM.lean:105-115` already formalises —
`pairwiseDisjoint` over `ringSupport`, i.e. over PHYSICAL qubits — is now checkable from text.

**`LPauli.sameSite` (`Kernel/LPauli.lean:78`) IS THE CHEAP WRONG PREDICATE.**  It is
`patch = patch && logical = logical` — LOGICAL-ADDRESS equality.  On a high-rate LDPC block distinct
logicals overlap physically BY CONSTRUCTION, so address-disjointness accepts exactly the batches no
union-of-disjoint-ancilla gadget can serve.  Measured on the `[[4,2,2]]` fixture in §16d:
`Z̄₀ = Z[1]Z[3]` and `Z̄₁ = Z[2]Z[3]` are different addresses (`sameSite = false`, "parallel") and
share physical qubit 3.

**COMMUTATION IS IMPLIED, SO NO COMMUTATION OBLIGATION IS REGISTERED — and that is a theorem,
not a shortcut.**  Two Paulis with disjoint physical support commute: the symplectic form is a sum
over qubits where both act with different kinds, and there are none.  The union below
OVER-approximates each support, so the true supports are subsets and disjoint too, and the
implication survives the approximation.  Disjointness is STRICTLY stronger, which is the
anti-vacuity: §16d pins that the very pair C11 refuses does COMMUTE.  The refusal message says so
out loud, because "but they commute" is the first objection a reader will raise. -/

-- `suppMask` and `logRep` USED TO LIVE HERE.  `suppMask` moved up to §0c beside `StabDecl`
--   (`resolveRegs` needs it ~200 lines earlier than this); `logRep` was DELETED and replaced by
--   `BasisMasks.rep`, which answers the same question in the representation the answer is already
--   in.  Its docstring — why `none` must REFUSE, and why that arm is reachable — moved with it.

/-- `family[block]` as ONE key, GROUNDED.

**THERE IS NO PHYSICAL-QUBIT OFFSET AND ADDING ONE WOULD BE THE BUG.**  A `stab`/`logX`/`logZ`
index is a physical qubit INSIDE one block (:116), and the key already names the block, so supports
are compared PER BLOCK and a physical index is never rebased.  Adding a per-block base would be the
`.qec` face of the recorded "a gadget's slot base is added twice" trap.

**AND IT IS NOT `patchAt C.bases`, NOR A PREFIX SUM INTO `D.families`.**  For a GADGET every
register's base is the formal `.var "Pbase"`, which `IdxExpr.eval` reads as `0`, collapsing all of a
gadget's registers onto one block.  A prefix sum is no better here: `runObligs` runs every
obligation against the **program's** `QecDecl` (:2413 passes `S.fams`), while the closure carries
the **unit's** register list, so for a gadget the two lists are different and an index into one
would offset by the other's counts.  `(family, block)` is what `groundPatches` already uses, is
unit-local by construction, and needs no table at all.

**AND IT IS FAITHFUL ONLY BECAUSE THE CALL SITE REFUSES AN ALIASED REGISTER ARGUMENT.**  Inside
a gadget the `family` component is a register FORMAL's name, so `Z[P[0][0]]` and `Z[Q[0][1]]` key
differently *whatever the caller passed* — and `seam(…, P, P)` was ACCEPTED as a two-block seam while
the resolved program put both targets on ONE block with supports `{1,3}` and `{2,3}`.  MEASURED, not
supposed.  The repair is §0b′ in the call production, NOT a change here: a caller may not pass one
register for two register parameters, so distinct formals denote disjoint block ranges by induction
on call depth (the program's own registers are laid out by prefix sum over distinct names).  If you
are about to re-key this on a base or a prefix sum to "fix" aliasing — the two paragraphs above are
why that does not work, and `scripts/probes/ProbeGadgetRegisterArgs.lean` is the control that holds the
actual fix in place.

THE BASIS THE SUPPORTS ARE READ IN IS THE **UNIT'S OWN**, so a gadget declaring a different
`codes:` type for the register it is handed answers a different question with the same text.  That is
refused at the same call site, and for the same reason it cannot be refused anywhere else. -/
abbrev BlockKey := String × Nat

/-- One target's physical support: `(family, block) ↦ mask`, masks OR-ed per block. -/
def targetSupport (fs : List FamilyE) (aenv : IdxExpr.IdxArrEnv) (env : String → Nat)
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
        -- **THIS ARM IS WHY THE §0d REGISTRY RELAXATION IS SAFE.**  `FamilyE.masks` is the ONLY
        --   thing this file reads out of a register's logical basis, and a missing basis is an
        --   `.error` — the obligation FIRES.  So a bug in the registry lookup produces a REFUSAL,
        --   never a silent acceptance: the check fails CLOSED.  Do not turn this into a `getD ⟨⟩`.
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

/-- First target colliding with an EARLIER one: `(i, blockKey, qubit)`.

LINEAR, AND IT DECIDES THE PAIRWISE PREDICATE: a family of sets is pairwise disjoint **iff** each
is disjoint from the union of its predecessors.  So this is `LPParallelPPM.pairwiseDisjoint`
(:113-115) without the `t²` set-vs-set intersections — which matters at Cain–Xu's width, where the
naive form is `O(t²·w²)` element comparisons. -/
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

/-- Which earlier target owns the colliding qubit — one extra `O(t)` pass, on the FAILURE path
only, so the message can name both sides of the collision. -/
def overlapPartner (sups : List (List (BlockKey × Nat))) (i : Nat) (blk : BlockKey) (qb : Nat) :
    Option Nat :=
  ((sups.take i).zipIdx.find? (fun s => s.1.any (fun r => r.1 == blk && r.2.testBit qb))).map
    Prod.snd

/-- **C11 — A `mergeBatch`'S TARGETS HAVE PAIRWISE-DISJOINT PHYSICAL SUPPORT.**

THE CRITERION IS ON THE **DECLARED REPRESENTATIVES**, and that is a real limitation, stated: a
logical operator is a coset `P̄·S`, and a batch refused here might be servable after multiplying one
target by a stabilizer to move its support.  No such search is done.  It is defensible because
Cain–Xu's gadget builds its ancilla GRAPH on the chosen representative's support — so
representative-dependence is a property of the gadget, not an artifact of the check — but it means
C11 is NECESSARY-and-conservative and is nowhere proved sufficient.  It also means a declared
basis DECIDES which batches are expressible: a high-weight, heavily overlapping basis refuses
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

/-- **C11′ — THE HYPERGRAPH GADGET: PAIRWISE *LOGICAL* DISJOINTNESS.**

**THE PAPER GIVES TWO ANCILLA SHAPES AND C11 CHECKS ONLY THE FIRST.**  main.tex:439: a
high-rate gadget's ancilla system `A` is *"either a graph with multiple connected components (i.e. a
union of disjoint, graph-based ancilla systems) **or a hypergraph**"*.  C11 is the disjoint-union
case, where two products sharing a data qubit cannot both own their graph.  The HYPERGRAPH case is
weaker: Cowtan (cited there) measures *"an arbitrary set of logical operators … with **logically
disjoint support**"* — different LOGICAL qubits, physical overlap allowed — with ancilla
`Õ(kω)`, `ω` the max physical weight measured.

**THIS IS THE MODE THE PAPER'S `P` NEEDS, AND THE REASON IS ARITHMETIC.**  Under C11 the width is
capped by counting: `t · min-weight ≤ n`.  MEASURED on this tree's own bases —
`n / min-weight` = 87 (lp20), 51 (lpproc), 43 (lp16), 41 (lp24), and the greedy disjoint families
are 5 / 3 / 10 / 9.  The paper's RSA width is `P = 1160` (main.tex:228,230), which exceeds the best
of those bounds by 13×.  So C11 does not merely fail to *find* `P = 1160` on these codes — no
physically-disjoint family that large EXISTS in a 4350-qubit block whose lightest logical has
weight 50.  Expressing the paper's regime REQUIRES this second mode; it is not a tuning knob.

WHAT THIS MODE DOES **NOT** CHECK, and the honesty matters more here than anywhere else in the
file: the `Õ(kω)` ancilla bound is NOT derived — only the necessary floor "the band is at least as
wide as the heaviest operator measured" is.  And main.tex:439 says in its own words that *"we do not
know such a construction yet that can measure an arbitrary set of logically non-overlapping logicals
… with a guaranteed low overhead"*.  So a `mergeBatchHR` that parses is a statement that the batch
is logically disjoint — the paper's stated precondition — and NOTHING about a gadget existing to
serve it.  `LPauli.sameSite` is the right predicate HERE and the wrong one for C11; neither is
"the cheap wrong one", they model different gadgets. -/
def obBatchLogicalDisjoint (ln : Nat) (bs : List (String × IdxExpr × IdxExpr)) (fs : List FamilyE)
    (ar : RangeE) (tgts : List (List (PKind × AddrE))) : Oblig :=
  { line := ln, binders := bs,
    test := fun _ _ aenv env =>
      -- the logical SITES each target touches: (family, block, index)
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

/-- **C12 — THE `t` TARGETS ARE INDEPENDENT, so the seam really yields `t` bits.**

C11 ALONE DOES NOT GIVE THIS, measured: a target whose two factors CANCEL (`Z̄₀Z̄₀`) still reports
the union `{1,3}` as its support, so disjointness accepts it and the seam then claims a bit it never
measures.  That is exactly the case for which `obMergedK`'s corrected `Σ k − t` would be FALSE, so
C12 is not scope creep — it is what makes Lane 1 sound.

SOUND ONLY IF THE δᵢⱼ PAIRING HOLDS.  With a genuine symplectic basis, a nonempty product of
distinct basis elements is never in the stabilizer group, so GF(2) independence of the LOGICAL
vectors IS independence modulo `S` — which is the statement `Σ k − t` needs.

**AND WHERE THAT PREMISE COMES FROM DEPENDS ON WHICH PATH SUPPLIED THE BASIS.**  This used to
read "`stabOK` has already forced it", and since §0d that is FALSE for half the register-backing
types in the tree.  The two paths, stated separately because they have different status:

* **A WRITTEN block** — `stabOK`'s last clause (the `logX.find?` over `logZ` above) COMPUTES the
  pairing at parse time, on the exact operators the file wrote.  Unchanged.
* **A `CodeRegistry` basis** (`LP16`/`LP20`/`LP24`/`LPProc`/`LPTiny`) — `stabOK` does NOT run:
  there are no `stabs` to run it on, and the k² sweep would be ~20 h in the `PauliW` representation
  anyway.  The pairing is ACCEPTED-NOT-PROVED, verified by the external GF(2) solver and recorded
  in each `BasisImport` header (*"the symplectic pairing is EXACT: ⟨X̄ᵢ, Z̄ⱼ⟩ = δᵢⱼ over all 1224²
  pairs"*), under the owner's ruling of 2026-08-25 quoted there.  `LPTiny` is the exception and is
  the pin fixture for exactly that reason: its basis carries a kernel-checked certificate
  (`LPTinyBasisFullCert.lean`).  `scripts/probes/ProbeRegistryK.lean` converts a BOUNDED part of the claim
  back into a computed fact on demand.

So C12 is a real check on both paths, but it rests on a COMPUTATION on one and on RECORDED EXTERNAL
DATA on the other.  If you extend `CodeRegistry` to a code whose header does not record that
numeric δ-check, this paragraph stops being true of it.

The coordinates are the batch's OWN distinct `(family, block, logical)` sites, in the order met —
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
      -- `^^^`, not `|||`: repeated factors must CANCEL, which is the whole point.  A `Y` sets
      --   both bits, so the encoding is faithful on all three kinds.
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

**OVER DISTINCT PATCHES, NOT OVER OPERANDS.**  An INTRA-block merge joins two logical qubits of
ONE patch: the data qubits are counted once, because merging two logicals inside a block adds no
data.  `ParserProgram.lean:209-212` records that summing per operand double-counted it and that the
`n` check is what caught it. -/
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

/-- **THE MERGED BLOCK'S `k` — CHECKED, not just declared, AND AT THE SEAM'S WIDTH.**

`obMergedN` holds the declared `n` to the operands' data qubits, and NOTHING held `k` to anything:
`mergedTy` returns it and `parseDeclaredParams` never verified it, so every merged type in the
corpus could have claimed any `k` at all.  The emitter claimed **1** for all of them, including
`merged3` and `merged4`.

**THE RULE IS `Σ k − t`, WITH `t` THE NUMBER OF PRODUCTS THE SEAM MEASURES.**  The merged group is
`⟨⊕ Sₚ, M₁ … M_t⟩`: each independent product measured adds one generator, so the rank rises by `t`
and, with `n' = Σ nₚ` already pinned by `obMergedN`, `k' = Σ nₚ − (Σ rₚ + t) = Σ kₚ − t`.  `merge`
and `when … merge` measure ONE product (`t = 1` — a conditional merge takes one branch OR the
other, never both); a `mergeBatch` of `t` targets measures `t`.  Hard-coding `t = 1` REFUSED
every physically correct batch: a 2-target batch on a `k = 7` block had to declare `6`, and `5` —
the truth — was a parse error.

**THE RULE IS CONDITIONAL, AND THIS OBLIGATION DOES NOT DISCHARGE THE CONDITION.**  `Σ k − t` is
the merged `k` only if the `t` products are INDEPENDENT.  The same product written twice raises the
rank by ONE, so that block holds `Σ k − 1` and this check — demanding `Σ k − 2` — would endorse a
falsehood.  Independence belongs to the DISJOINTNESS obligation on the same statement
(`obBatchDisjoint`/`obBatchIndep` below, PHYSICAL support read off the §0c `logX`/`logZ` blocks, NOT
`LPauli.sameSite`'s logical-address equality).  That check settles it completely: disjoint supports
COMMUTE, and since `stabOK` has already forced `logX`/`logZ` to be a symplectic BASIS, a dependent
subset would have to XOR to the identity while its support is a nonempty disjoint union.  **The two
must ship together.**  This edit alone merely changes which wrong number a fabricated batch writes.

`t > Σ k` is refused SEPARATELY, and not for tidiness: `Nat` subtraction is monus, so `Σ k − t`
collapses to `0` there and a declared `k = 0` would pass a seam claiming more independent commuting
logicals than its operands contain.

`groundPatches` DEDUPES, and that is load-bearing: `merge_two_logicals_one_block.qec` merges
two logicals of ONE block, so the operand set is a single patch and the sum is that block's `k`.

`Σ k = 0` returns `none`, unchanged and VACUOUS — a merge on operands holding no logicals says
nothing, and the `t > Σ k` guard never fires there.  Stated, not fixed: no shipped file reaches it
and this lane changes no `t = 1` behaviour anywhere. -/
def obMergedK (ln : Nat) (bs : List (String × IdxExpr × IdxExpr)) (k : Nat)
    (tss : List (List (PKind × AddrE))) : Oblig :=
  { line := ln, binders := bs,
    test := fun _ D aenv env =>
      -- `t` is the seam's width and is a PARSE-TIME `Nat`: the `&`-separated target count is
      --   syntactic, hence the same at every witness point.  `tot` is NOT — `groundPatches`
      --   dedupes AT the point — which is why the PARTITION, not a precomputed width, is the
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
Kept SYMBOLICALLY, because its check count is `Σ` over distinct PATCHES and which patches those
are depends on the loop variables — i.e. on the witness point. -/
structure OpenMerge where
  name : String
  ops  : List AddrE

/-- **C4** — an `extract`'s classical range is exactly `rounds × checkCount`, and the address it
names is either a legal address in a declared family or an enclosing merged block.

A merged block's check count is MODELLED as the sum of its operands' checks.  That is a
first-order model, not a derivation — a real merged code gains seam stabilizers and loses boundary
ones — and `ParserProgram.lean:68-71` is where the tree already states it. -/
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

/-- **C6** — an ancilla range is covered by a LIVE enclosing `alloc` scope.

`live` is a FIELD of the obligation rather than baked into the closure, because a gadget's body is
read once and checked at every CALL SITE, where the enclosing scopes are the CALLER's. -/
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
