/-
  FormalRV.QParamQEC.Lower
  ────────────────────────
  **THE LOWERING: `QParamPPMAST` → `QECProg`, STRUCTURE PRESERVED.  Loops stay loops, calls stay calls,
  and every erasure is COUNTED.**

  Definitions only (house rule: spec ⟂ proof).

  ## §A. WHAT THIS IS, AND WHAT IT REFUSES TO BE

  `QParamPPMAST` (`Descent/QParamPPM.lean:276`) has 19 arms; `QECProg`
  (`QEC/Kernel/Syntax.lean:241`) has FOUR — `skip | stmt | seq | forRange` — and gains none here.
  `if` and a gadget `call` are DERIVED, by `File.iteProg` and `File.callProg`
  (`QParamQEC/File.lean:139,152`), which already exist and are reused verbatim.  The index
  translation is `ofGExpr`/`ofGPred` (`QParamQEC/OfGExpr.lean:112,152`), also reused verbatim: this
  module writes no second index translator and no second Iverson bracket.

  The one thing this module adds that nothing else in the tree has is a **ledger of what the
  lowering erased** — `Drops`, §5.  That is not decoration.  Three separate audits of the existing
  `.qec` emitter found silent losses, each of which parses perfectly and each of which reads as a
  smaller program rather than as an error:

  * 873 of 5,485 Pauli-product measurements (15.9%) vanish from the `.qec` corpus because their
    axis is mixed and `commonAxis` refuses them — leaving **no line at all**;
  * every adaptive `measureSel` is written as its two branches in sequence, so the artifact
    performs both;
  * `useT`/`useCCZ` route their magic patch nowhere, because the PPM IR gives it no index.

  So: **a drop that is not counted is the defect.**  Every arm below either produces a `QECStmt`,
  or raises a NAMED error, or increments a NAMED field of `Drops`.  There is no fourth outcome and
  no catch-all arm anywhere in the walk.

  ## §B. THE ARM-BY-ARM MAP, AND THE JUSTIFICATION FOR EACH

  | `QParamPPMAST` | `QECProg` | why |
  |---|---|---|
  | `nop` | `.skip` | — |
  | `app a b` | `.seq`, skip-absorbing | §C |
  | `forRange` | `QECProg.forRange` | 1:1 |
  | `forRangeH` | `QECProg.forRange` | §D |
  | `forRangeDown` | two `forRange`s | §D |
  | `ite p x y` | `File.iteProg` on `ofGPred p` | derived, not added |
  | `cond c b` | `QECStmt.condMerge` / unconditional | §F |
  | `call nm as m` | `File.callProg` | §G — a MISS IS AN ERROR |
  | `measP P dst` | scoped `alloc … free` | §E |
  | `meas q c` | `extract` + `decode` | §E, single patch |
  | `prepMagic` | `QECStmt.magic` / `alloc` | §H |
  | `ppmRot` | scoped `alloc` + `magic` | §I |
  | `frameP`, `frameC` | `.skip`, COUNTED | §J |
  | `gate`, `rot` | **REFUSED** | §K |
  | `embed` | **REFUSED** | §L |

  `useT` / `useCCZ` / `correct` / `record` are arms of the GROUND `PPMStmt`, not of `QParamPPMAST`, so
  they cannot appear here.  Their parametric counterparts are `prepMagic .tState` /
  `prepMagic .cczState` (§H) and `frameP` (§J), and those are the arms that carry them.

  ## §C. `app` ABSORBS `skip`, AND THAT IS NOT COSMETIC

  949 `frameP` nodes in the first half of the corpus and 2,184 in the second lower to `.skip`.
  Written as `.seq .skip .skip` they would still be NODES: `QECProg.nodes` (`Syntax.lean:252`)
  charges 1 for a `skip` and 1 for each `seq`, so a gadget that erased completely would print as a
  tree of several hundred nodes of nothing.  `mkSeq` collapses them, so *a body that erased
  entirely is syntactically `.skip`* — which is exactly the test §F's `cond` arm needs.

  ## §D. THE TWO NON-ASCENDING LOOPS

  **`forRangeH` (headfirst)** differs from `forRange` only in how the trips are ASSOCIATED, not in
  which trips run or in what order: `eventsIn` builds it with `foldr (f k ++ acc)` against
  `forRange`'s `foldl (acc ++ f k)` (`QParamPPM.lean:1095-1100`), and those produce the same list.
  So it lowers to the same `QECProg.forRange`, exactly.

  **`forRangeDown v hi B`** is `for hi > v >= 0`, i.e. `v = hi-1, hi-2, …, 0` — and the descending
  ORDER is load-bearing at the PPM layer (`QParamPPM.lean:1102-1109` records the bug where it was
  run ascending and a three-trip loop gave wires `[0,1,2]` instead of `[2,1,0]`).  `QECProg` binds
  ASCENDING only, so the loop is re-encoded as

      for #d<n> in 0 .. hi:            -- ascending, hi trips
        for v in (hi-1-#d<n>) .. (hi-1-#d<n>)+1:   -- ONE trip, binding v
          B

  the same one-trip-binder device `File.callProg` uses for a formal.  ★ **THIS PRESERVES THE ORDER,
  it does not merely preserve the trip set**: as `#d` ascends 0,1,…,hi-1 the bound `v` takes
  hi-1, hi-2, …, 0, in that order.  No substitution pass over the lowered body is needed — which
  matters, because the QEC layer has no `IdxExpr` substitution and building one would be a second
  rail.

  ⚠ THE ENCODING DUPLICATES `hi`, three times: once as the outer bound and twice inside the inner
  one-trip binder.  Nested descending loops therefore multiply, and `IdxExpr` has no `let` — the
  same cost `OfGExpr.lean` §C records for `ifLt`.  The corpus has 9 `forRangeDown` sites and none
  is nested.

  ⚠ And the fallback argument, in case a future consumer changes the encoding: at the QEC layer the
  order would not be observable anyway.  Every column in `Kernel/Resource.lean` is a `sumOver` or a
  `maxOver` of the body over the trip range — `progCycles`, `progMerges`, `progMagic`,
  `progChecks` are sums, `progPeakTiles` is a max — and both are invariant under permuting the
  trips.  So the RESOURCE image of a descending loop and its ascending re-encoding coincide
  regardless.  ⚠⚠ That argument does NOT extend to `Kernel/Exec` or to any scheduler: those are
  order-sensitive, and it is the encoding above, not the cost-blindness, that keeps them right.

  ## §E. A PAULI-PRODUCT MEASUREMENT IS A SCOPED BLOCK

      alloc <merge ancilla>
        syscall request <corridor>
          mergeOp <target>
          extract d
          syscall decode d
          split
        syscall release
      free

  ★ **SCOPED, SO IT IS BALANCE-ZERO BY CONSTRUCTION** — the owner's rule 5.  `split` is emitted by
  the same builder that emitted the merge and `free` by the same builder that emitted the `alloc`,
  so "split must yield what was merged" and "every alloc has its free" are not checks: they are
  facts about the only function that can produce these nodes.

  ⚠ **`request`/`release` ARE NOT IN THE OWNER'S SIX, AND THEY ARE EMITTED ANYWAY — HERE IS WHY.**
  `canMerge` (`Kernel/ResourceKernel.lean:260-266`) is
  `!s.merging && s.grant.isSome && 2 ≤ ps.length && <corridor touches every patch>`.  The second
  conjunct means the six-node form `alloc; mergeOp; extract; decode; split; free` is REFUSED by the
  reference monitor at the merge — it is not a smaller program, it is one `Kern.step` returns
  `none` on.  `Kernel/LPPPM.ppm` (`LPPPM.lean:72-76`), the tree's other hand-written lowering of
  exactly this shape, emits the corridor pair for the same reason.  `LowerCtx.emitCorridor := false`
  gives the literal six nodes back; it is a flag rather than a default so that choosing the
  monitor-refused form is a decision somebody made rather than one nobody noticed.

  ⚠ `decode` BEFORE `split` is the owner's stated order and is what is emitted.  The generated
  `.qec` corpus writes `extract; split; decode` instead.  The orders are not interchangeable for
  `Kernel/Discipline.decodeBeforeFeedforward`, which is about a CONDITIONAL running on undecoded
  syndrome; neither order violates it here, since nothing conditional sits between them.  The
  discrepancy with the corpus is recorded rather than resolved.

  **A SINGLE-FACTOR MEASUREMENT IS NOT A MERGE.**  446 of the first half's 880 measurements have
  one factor, and `canMerge` needs two patches.  There is no `readout` arm in `QECStmt`, so a
  one-factor product lowers to `extract d; decode d` — with NO merge, NO ancilla, and, because
  `QECStmt.extract` carries only `rounds` (`Syntax.lean:197`), **neither the address nor the Pauli
  axis survives**.  That is counted as `Drops.axisErased`, one per site.  It is a missing
  constructor, not something this module can repair, and the repair is a `QECStmt` arm.

  **MIXED AXIS IS ACCEPTED, NOT REFUSED.**  `LFactor` carries `kind` PER FACTOR
  (`Syntax.lean:142-146`) precisely so a mixed product is expressible, and `LPPPM.mixedPPM`
  (`LPPPM.lean:88`) already ships one.  The refusal in the tree lives in `commonAxisE`
  (`File.lean:96`), which is a SURFACE READER for `.qec` text, not the IR.  A lowering that inherits
  a surface reader's refusal would silently delete 873 measurements, which is the defect §A names.
  So mixed targets are BUILT and COUNTED (`Drops.mixedAxis`): the caller is told how many merges its
  cost model is pricing with a uniform-axis rule.

  ## §F. `cond` — THE ONE RUNTIME-ADAPTIVE PRIMITIVE, AND WHAT HAPPENS WHEN IT DOES NOT FIT

  `QParamPPMAST.cond c body` runs `body` when classical bit `c` is set.  `QECStmt.condMerge sel tT tE`
  (`Syntax.lean:183`) chooses BETWEEN TWO MERGE TARGETS by the XOR-parity of `sel`.  Three cases:

  1. **`body` is a single `measP` with ≥ 2 factors** → EXACT.  Emit the §E block with
     `condMerge [c] <target> []` in place of `mergeOp <target>`: parity 1 selects the target,
     parity 0 selects the empty product, i.e. nothing.  `evalStmt` (`Syntax.lean:273`) grounds a
     `condMerge` over the UNION of both branches' patches, and `union(P, ∅) = P`, so the space
     demand is exact and not merely bounded.  Counted as `Drops.condMerged`.
  2. **`body` lowers to `.skip`** → `.skip`.  EXACT: a guarded block of zero physical operations
     costs nothing whether the guard fires or not.  This is 803 of the first half's 880 `when`
     bodies — they are frame-only.  Nothing is counted, because nothing was approximated.
  3. **Otherwise** → the body is emitted UNCONDITIONALLY, and `Drops.condFlattened` is incremented.
     ⚠ A guarded ONE-factor measurement lands here, not in case 1: a one-factor product is a
     destructive read and not a merge, and `condMerge`'s two branches are merge TARGETS, so there is
     nothing for it to select between.

  ⚠ **WHY CASE 3 IS CONSERVATIVE, PRECISELY.**  Every column in `Kernel/Resource.lean` is monotone
  in the program: `cost(guarded B) ∈ {0, cost B}` and `cost(B) = cost(B)`, so the emitted program
  costs at least as much as the guarded one, at every parameter point, in every column.  It NEVER
  under-approximates.  ⚠⚠ It is also NOT SEMANTICS-PRESERVING and must not be read as if it were:
  the emitted program performs work the source performs only on one outcome.  A consumer computing
  resource may use it; a consumer computing what the program DOES may not.  The count is what makes
  that distinction visible rather than something a reader has to rediscover.

  ⚠ Case 3 cannot be improved by `condMerge`: its two branches are MERGE TARGETS, so it cannot gate
  an `alloc`, a `magic`, an `extract`, a `decode` or a nested measurement.  77 sites in the first
  half of the corpus contain exactly that (01_primer 7, 10_DJ 7, 20_Grover 28, 30_MeasAdder 25,
  40_Lookup 8).  The repair is a `QECStmt` arm, not a cleverer encoding here.

  ## §G. A CALL TO AN UNDECLARED GADGET IS AN ERROR

  At PPM the miss arm is `| none => .lit 0` / `| none => []` (`QParamPPM.lean:654,880`) — a call
  to a name nobody defined expands to a program that costs NOTHING.  `.qec` has a declaration
  section, so it can know better, and here a miss is `.error`.

  ⚠ **AND `QECProg` HAS NO FIXPOINT.**  `callProg` is not a call node — it INLINES the lowered body
  under one-trip binders.  So gadgets are lowered ONCE, in dependency order, by `lowerToFix`, and
  a name that never becomes lowerable is a CYCLE.  `40_Lookup.qppm`'s `unaryQROMSegCoh` calls itself
  under `if d != 0:`; it is refused BY NAME, with the reason, rather than unrolled to a numeral fuel
  past which the QEC program is a different program.  ★ The guard is not the obstacle — `d != 0` is
  a `GPred.nonzero` and `ofGPred` translates it — the absence of a fixpoint is.

  ⚠ `callProg` reads its arguments with `args.getD k (.lit 0)` and its formals with
  `formals.getD k "_"` (`File.lean:159-160`), so a wrong-arity call would silently bind a missing
  argument to ZERO.  The arity is therefore checked HERE, before `callProg` is reached.

  ⚠ A call carrying a non-identity `MapExpr` is refused for the same reason `embed` is — §L.

  ## §H. `prepMagic` — AND THE ONE SPECIES THAT MUST NOT BECOME `magic`

  `MagicSpecies` has three members, `MagicKind` (`Parametric/Surgery.lean:41`) has two, and the
  missing one is not an oversight: `MagicSpecies.isMagic` (`QParamPPM.lean:270`) answers **false**
  for `yState`, because `|Y+⟩` is a STABILISER state — a Clifford makes one from `|0⟩` and no
  factory is involved.  830 of the second half's 1,012 preparations and 364 of the first half's 434
  are `|Y+⟩`.  Routing them to `QECStmt.magic` would inflate the corpus's T count by roughly a
  factor of five.

  So `.tState`/`.cczState` become `QECStmt.magic k (.lit 1)`, and `.yState` becomes an `alloc` —
  it IS an ancilla patch, and the owner's rule 5 says every ancilla is allocated by a syscall
  before use.

  ⚠⚠ **AND ITS `free` IS NOT EMITTED, BY DEFAULT, DELIBERATELY.**  A `|Y+⟩` must stay live until
  the gadget that consumes it measures it, and the artifact does not say when that is: all 1,012
  preparations in the second half name the SAME site, `anc[0]`, an implicitly-recycled single slot.
  Freeing immediately would UNDER-state `progPeakTiles`, which is the forbidden direction.  Leaving
  it allocated over-states liveness, which is the safe one.  `Drops.yPrepUnfreed` counts them, so
  the alloc/free imbalance is a number the caller reads rather than a surprise the monitor reports.
  `LowerCtx.freeAfterYPrep := true` restores the balance at the cost of the understatement.

  ⚠ `QECStmt.magic (kind) (count)` carries NO DESTINATION (`Syntax.lean:216`), while the owner's
  surface is `magic |T> xN -> anc[lo,hi)`.  The `dst` wire of a `prepMagic` is therefore translated
  (so a bad index is still an error) and then discarded; `Drops.magicSiteErased` counts it.

  ## §I. `ppmRot` IS THE ONE NODE THAT ALREADY NAMES RANGES

  `ppmRot axis exp magic ancLo ancHi cLo cHi` (`QParamPPM.lean:341`) declares its resource as
  `with <magic> magic states anc[lo,hi) c[lo,hi)`, and its own docstring makes the owner's argument
  for it — *"A COUNT IS NOT ENOUGH … the collision a schedule has to avoid is a statement about
  ranges, and a number cannot express it."*  So it lowers to a scoped

      alloc <rotAnc (ancHi - ancLo)> ; magic |T> x<magic> ; free

  with zero new constructors.  ⚠ In the corpus every one of the 13 `ppmRot` sites names its magic
  count and its range top with a `GExpr.idx` array read (`tSynth[…]`, `synthAnc[…]`), so `ofGExpr`
  refuses them — see `OfGExpr.lean` §B.  That refusal is the whole blocker for this arm; it is an
  ENVIRONMENT gap, not a missing `QECStmt`.

  Three things a `ppmRot` carries have no `QECStmt` image and are counted together as
  `Drops.rotDetail`: the ANGLE `pi/2^exp`, the AXIS the rotation acts on, and the classical
  synthesis band `c[lo,hi)` — the classical-facing statements are `extract (rounds)` and
  `decode (rounds)`, and neither says "these bits are written by this rotation's synthesis".

  ## §J. FRAMES ERASE TO `.skip`, AND THE COUNT IS THE POINT

  `QECStmt` has no frame arm, deliberately, with the argument written out at
  `QParamQEC/Statements.lean:78-84`: a Pauli-frame update is classical bookkeeping costing ZERO
  physical operations, `Kernel/Compile.compileStmt` already sends `frameUpd`/`condFrame` to `.skip`,
  and this is a resource layer.  `frameC` is the same at the CLIFFORD group
  (`QParamPPM.lean:343-356`) — PPM has no rotation instruction, a Clifford is never executed, it
  is commuted into the frame.

  So both erase.  `Drops.frameP` and `Drops.frameC` count them, separately, because they are
  different groups and a consumer that wants to charge Cliffords (a `Device` with a nonzero frame
  latency, say) needs the second number and not the first.

  ## §K. `gate` AND `rot` ARE REFUSED, AND REFUSAL IS THE CONSERVATIVE ANSWER

  Neither occurs anywhere in the eight-file corpus, and both would be UNSOUND to erase:

  * `gate` is `X`/`CX`/`CCX` — a `CCX` is not free, it costs magic, and lowering it to `.skip`
    would be a magic state nobody paid for.  It is a CIRCUIT leaf that has not been compiled;
    `gateToPPM` is the rule that removes it, applied by the emitter at the leaf.
  * `rot` at symbolic `exp` has no fixed Clifford+T decomposition — that is the stated reason
    `ppmRot` exists (`QParamPPM.lean:321-326`) — and at depth ≤ 2 it is Clifford while at depth
    ≥ 3 it is not, a distinction no symbolic `exp` settles.  `rotToPPM`
    (`QParamPPM.lean:568`) is the pass that removes it, and `strayRots` (`:980`) is the check that
    it did.

  Refusing costs the caller a `.error`; erasing would cost it a wrong number with no error anywhere.

  ## §L. `embed` IS REFUSED BECAUSE THERE IS NO FLAT WIRE SPACE TO SHIFT

  `QParamPPMAST.embed off body` adds `off` to every `q`-register wire index in `body`
  (`QParamPPM.lean:127-130`).  A `.qec` address is `family[block][logical]` (`File.lean:62-66`);
  adding an integer to it is not an operation, because the three components are not one number.

  ⚠ This is EFFORT, not impossibility, and the fix is upstream: all 14 `embed` sites in the corpus
  (70_Gidney2025.qppm) carry a BARE PARAMETER offset (`dlogBase`, `helpBase`, `accBase`,
  `gradBase`), so each `@ shift(b): g(args)` rewrites as `g(args, b)` with `b` threaded as a formal.
  That rewrite belongs to the `.qppm`, at compile time — not to a wrapper here.

  ## §M. ADDRESSING: `family[block][logical]`, AND WHAT BLOCKS QLDPC

  A `PFactorS` names a FLAT wire in one of two registers (`PReg.q`/`PReg.anc`,
  `QParamPPM.lean:134`); an `LFactor` names `(patch, logical)`.  A `Band` (§3) is the bridge: it
  says which flat range belongs to which family, where that family's patches start, and how many
  logical qubits one of its blocks holds.

  ★ **`k = 1` — the surface case — always works, and the logical index is ALWAYS WRITTEN**, as
  `.lit 0`, never omitted.  The owner's rule, and `ResourceModelPins`'
  `lp39_surgery_cost_is_logical_index_dependent` is why: the logical index selects a different cost
  INSIDE one block.

  ⚠⚠ **`k > 1` — the QLDPC case — is where the arithmetic runs out, and it is named rather than
  faked.**  Splitting a flat index into `(block, logical)` is `(e / k, e % k)`, and `IdxExpr`
  (`Parametric/Syntax.lean:42`) is `lit|var|add|sub|mul|pow`: it has neither.  So `Band.resolve`
  handles `k > 1` only when the flat index is a LITERAL, where the division happens in `Nat` and
  the result is two `.lit`s — exact, not an approximation — and REFUSES a symbolic one by name.
  A `[[4350,1224,20]]` block addressed at a loop variable is the case that does not lower, and it
  is the same `div`/`mod` hole `OfGExpr.lean` §B documents.  It is not fixed by anything in this
  file.
-/
import FormalRV.QParamQEC.OfGExpr
import FormalRV.Descent.CoherentPPM

namespace FormalRV.QParamQEC

open FormalRV.QEC.Parametric (IdxExpr MagicKind)
open FormalRV.QEC.Kernel (QECStmt QECProg RegionE LFactor LTarget)
open FormalRV.PPM.Prog (PKind)
open FormalRV.Shor.Program.GateLang (GExpr GPred MapExpr)
open FormalRV.QParamPPM
  (QParamPPMAST PPMGadget PFactorS PReg CReg CSite MagicSpecies)
open FormalRV.QParamQEC.File (iteProg callProg seqAll)

/-! ## §1. Sequencing that absorbs `skip`.

See §C.  Without this, a body made entirely of erased frames is a tree of `seq`/`skip` nodes
instead of the single `skip` that §F case 2 tests for. -/

/-- `a ; b`, with `skip` absorbed on either side. -/
def mkSeq : QECProg → QECProg → QECProg
  | .skip, b => b
  | a, .skip => a
  | a, b     => .seq a b

/-! ## §2. The classical site.

Mirrors `CSite.eval` (`QParamPPM.lean:191-194`) constructor for constructor: the `c` register is
the program's own records and needs no offset; the `m` register is the PPM outcome register and
sits above the record width.

⚠ `mBaseOf` (`QParamPPM.lean:188`) returns `0` for an unbound `mBase` and the outcome bits then
land on top of the records.  Here `mBase` is a REQUIRED field of `LowerCtx`, defaulting to the
`IdxExpr` variable `"mBase"` — so it is a name a parameter point must bind, not a silent zero. -/

/-! ## §3. Bands — the flat-wire → `family[block][logical]` bridge.  See §M. -/

/-- Where one PPM register's flat wires live in the `.qec` address space.

`family` is carried for ERROR TEXT and provenance only: an `LFactor` holds a flat PATCH index, and
resolving a family name to one is `famPatchOffset` (`Statements.lean:90`), which needs a `QecDecl`
this module deliberately does not take.  The caller computes `patch0` and passes it. -/
structure Band where
  /-- The `codes:` family these wires belong to.  Error text only. -/
  family : String
  /-- Flat patch index of block 0 of this band. -/
  patch0 : IdxExpr
  /-- Logical qubits per block.  `1` is the surface case; an LP block may hold hundreds. -/
  k : Nat

/-- **Split a flat wire index into `(patch, logical)`.**  `k = 1` always works and writes the
logical index out as `.lit 0`; `k > 1` works at a LITERAL index and is refused by name at a symbolic
one.  See §M.

⚠ NOTHING IS NORMALISED — `patch0 = .lit 0` gives `0 + e`, not `e`.  Same discipline as
`OfGExpr.lean` §A: `IdxExpr.sub` is TRUNCATED, so `IdxExpr` is not a ring, and a lowering that
cancels or re-associates to make its output prettier is a lowering whose output is not the input's
image.  The printed `0 + …` is the price. -/
def Band.resolve (b : Band) (reg : String) (e : IdxExpr) : Except String (IdxExpr × IdxExpr) :=
  if b.k == 0 then
    .error s!"Band `{b.family}` (register `{reg}`) declares k = 0 logical qubits per block — \
a band with no logical qubits can address nothing"
  else if b.k == 1 then
    -- ★ THE LOGICAL INDEX IS WRITTEN, NOT OMITTED, even though it can only be 0.
    -- ⚠ A CLOSED SUM IS FOLDED.  `Render.familyOfPatch` needs a GROUND index to name the family,
    --   and `.add (.lit 5) (.lit 0)` is not one — the ancilla patch printed as `?patch(5 + 0)`,
    --   a marker the reader refuses, purely because the two literals were never added.
    .ok (match b.patch0, e with
         | .lit m, .lit n => .lit (m + n)
         | p, e => .add p e,
         .lit 0)
  else
    match e with
    | .lit v => .ok (.add b.patch0 (.lit (v / b.k)), .lit (v % b.k))
    | other =>
        .error s!"Band `{b.family}` (register `{reg}`) has k = {b.k} > 1, so the flat wire \
`{other.pretty}` splits as (patch, logical) = (patch0 + e/{b.k}, e mod {b.k}) — and IdxExpr \
(QEC/Parametric/Syntax.lean:42) is lit|var|add|sub|mul|pow, with NO div and NO mod.  Only a \
LITERAL flat index can be split here.  This is the same hole OfGExpr.lean §B names for GExpr.div \
and GExpr.mod; it is not repairable in the lowering."

/-! ## §4. Comparing Pauli kinds without assuming a `BEq` instance. -/

/-- Structural equality of Pauli kinds. -/
def sameKind : PKind → PKind → Bool
  | .x, .x => true
  | .z, .z => true
  | .y, .y => true
  | _,  _  => false

/-! ## §5. ★★ THE LEDGER — what the lowering ERASED or APPROXIMATED.

Every field is a SYNTACTIC count: the number of source NODES treated that way, not the number of
executions.  A `frameP` inside a loop counts ONCE.  That is the number a reporter wants ("this
program contains 949 erased frame updates"), and it is the only one computable without a parameter
point.  A call site re-counts its callee's ledger, because `callProg` inlines the callee's body.

★ The fields split into two groups, and the split is the point:

* **ERASURES** — `frameP frameC axisErased magicSiteErased rotDetail outcomeSlot` — information
  present in the `.qppm` and absent from the `QECProg`.  Each is a NAMED missing `QECStmt` arm.
* **APPROXIMATIONS** — `condFlattened yPrepUnfreed` — a `QECProg` that is not the source program,
  in a direction argued to be conservative (§F, §H).

`condMerged` and `mixedAxis` are neither: they are EXACT translations, counted so a caller can
report coverage and so a cost model is told which merges it is pricing with a uniform-axis rule. -/

/-- The lowering's approximation ledger.  See §5. -/
structure Drops where
  /-- §J — `frameP` nodes erased to `.skip`.  Pauli frame: zero physical operations. -/
  frameP : Nat := 0
  /-- §J — `frameC` nodes erased to `.skip`.  Clifford frame: zero physical operations. -/
  frameC : Nat := 0
  /-- §E — single-factor measurements: `QECStmt.extract` carries only `rounds`, so the ADDRESS and
  the Pauli AXIS are both lost. -/
  axisErased : Nat := 0
  /-- §H — `QECStmt.magic` carries no destination, so `prepMagic`'s target wire is lost. -/
  magicSiteErased : Nat := 0
  /-- §I — per `ppmRot`: the angle, the axis and the classical synthesis band, all lost. -/
  rotDetail : Nat := 0
  /-- §E — the PPM outcome slot a measurement writes.  No `QECStmt` records a logical outcome:
  `extract` carries syndrome ROUNDS and `decode` submits them.  ⚠ Note the asymmetry —
  `QECStmt.condMerge`'s `sel` READS outcome slots that nothing in the language WRITES. -/
  outcomeSlot : Nat := 0
  /-- §F case 3 — `cond` bodies emitted UNCONDITIONALLY.  Over-charges, never under-charges, and is
  NOT semantics-preserving. -/
  condFlattened : Nat := 0
  /-- §H — `|Y+⟩` preparations allocated with no matching `free`. -/
  yPrepUnfreed : Nat := 0
  /-- §F case 1 — `cond` bodies realised EXACTLY as `QECStmt.condMerge`.  Not a loss. -/
  condMerged : Nat := 0
  /-- §E — mixed-axis merges built.  Legal in `LFactor`; flagged because the surface reader
  `commonAxisE` refuses them and a uniform-axis cost model does not price them. -/
  mixedAxis : Nat := 0
  deriving Repr, DecidableEq, Inhabited

namespace Drops

def zero : Drops := {}

/-- Pointwise sum — the ledger of `a ; b`. -/
def add (a b : Drops) : Drops :=
  { frameP          := a.frameP + b.frameP
  , frameC          := a.frameC + b.frameC
  , axisErased      := a.axisErased + b.axisErased
  , magicSiteErased := a.magicSiteErased + b.magicSiteErased
  , rotDetail       := a.rotDetail + b.rotDetail
  , outcomeSlot     := a.outcomeSlot + b.outcomeSlot
  , condFlattened   := a.condFlattened + b.condFlattened
  , yPrepUnfreed    := a.yPrepUnfreed + b.yPrepUnfreed
  , condMerged      := a.condMerged + b.condMerged
  , mixedAxis       := a.mixedAxis + b.mixedAxis }

/-- Nodes whose information the `QECProg` does NOT carry.  ⚠ `condMerged` and `mixedAxis` are
excluded: they are exact.  `condFlattened` and `yPrepUnfreed` ARE included — an approximation is a
loss even when it is conservative. -/
def lost (d : Drops) : Nat :=
  d.frameP + d.frameC + d.axisErased + d.magicSiteErased + d.rotDetail + d.outcomeSlot
    + d.condFlattened + d.yPrepUnfreed

/-- A one-line report, for a caller that must print one. -/
def report (d : Drops) : String :=
  s!"lost {d.lost} (frameP {d.frameP}, frameC {d.frameC}, axis {d.axisErased}, \
magicSite {d.magicSiteErased}, rotDetail {d.rotDetail}, outcomeSlot {d.outcomeSlot}, \
condFlattened {d.condFlattened}, yPrepUnfreed {d.yPrepUnfreed}); \
exact: condMerged {d.condMerged}, mixedAxis {d.mixedAxis}"

end Drops

/-! ## §6. The lowering context — every floorplan and cost decision, NAMED.

⚠⚠ **NOT ONE OF THESE NUMBERS IS DERIVABLE FROM A `.qppm`.**  The artifact says which logical
operators are measured; it says nothing about which TILES anything occupies.  So they are fields,
with a default that is cited and whose disagreements are stated — the alternative is a constant
buried in a lowering, which is how `EmitQecExercises.lean:97`'s ancilla formula came to disagree
with the repo's own model everywhere except `d = 3`. -/

/-- Everything the lowering needs that a `.qppm` cannot tell it. -/
structure LowerCtx where
  /-- Syndrome-extraction rounds, per merge AND per single-patch read. -/
  d : Nat
  /-- Where the `q` register's flat wires live. -/
  qBand : Band
  /-- Where the `anc` register's flat wires live.  ⚠ `PReg.anc` is SHIFT-IMMUNE by design
  (`QParamPPM.lean:142-144`), which is why it is a separate band and not an offset into `q`. -/
  ancBand : Band
  /-- Base of the PPM outcome register `m` in the QEC layer's classical space.  See §2. -/
  mBase : IdxExpr := .var "mBase"
  /-- Footprint of the merge ANCILLA, given the number of factors.  See `chainAncTiles`. -/
  mergeAnc : Nat → RegionE
  /-- Footprint of the routing CORRIDOR presented to `request`, given the number of factors. -/
  mergeCorridor : Nat → RegionE
  /-- Footprint of a `|Y+⟩` stabiliser ancilla patch. -/
  yRegion : RegionE
  /-- Footprint of a `ppmRot`'s ancilla band, given its DECLARED width `ancHi - ancLo`. -/
  rotAnc : IdxExpr → RegionE
  /-- Emit the `request`/`release` pair around each merge?  ⚠ `false` gives the owner's literal six
  nodes and a program `canMerge` refuses — see §E. -/
  emitCorridor : Bool := true
  /-- Emit a `free` immediately after a `|Y+⟩` prepare?  ⚠ `true` balances the allocs and
  UNDER-states `progPeakTiles` — see §H. -/
  freeAfterYPrep : Bool := false

/-- **THE REPO'S OWN ANCILLA MODEL, at the rotated-surface weight.**

`ResourceModel.chainAncData w = w - 1` over `mergeWt = Σ xWtAt` (`Statements.lean:140`), and
`Codes/Surface/RotatedLogical.lean:79` pins `(logicalXSupp d).length = d`, so `k` rotated-surface
patches give `mergeWt = k·d` and `chainAncData = k·d - 1`.

⚠⚠ **THIS IS NOT `EmitQecExercises.lean:97`'s `(k-1)(d+2)`.**  The two agree at `d = 3` (5 and 5)
and disagree everywhere else — at `d = 27, k = 2` they are 29 and 53.  The emitter's formula was
obtained by generalising the `d = 3` example; this one is derived from the pinned logical weight.
A caller reproducing the existing `.qec` corpus byte-for-byte needs the emitter's, and must say so.

⚠ CHECK ancillas (`chainAncCheck w = w`) are NOT included — an ancilla system has both kinds and
which of them an `alloc anc[lo,hi)` line counts is not settled anywhere this module could cite. -/
def chainAncTiles (d k : Nat) : Nat := k * d - 1

/-- **A DEFAULT CONTEXT FROM A DISTANCE ALONE** — the only thing `lowerBody`'s signature supplies.

⚠⚠ **THE FLOORPLAN IS A PLACEHOLDER AND WILL BE REFUSED BY THE REFERENCE MONITOR.**  Every merge
allocates on row 0 at column 0, so two nested merges OVERLAP and `canAlloc`'s `disjointAll`
(`ResourceKernel.lean:245`) says no; the corridors are on row 1 and `canMerge`'s `touches`
(`:264-266`) has no reason to hold.  That is deliberate: a floorplan is a `Device`-level decision
and inventing a plausible one here would produce a program that passes the monitor for reasons
nobody chose.  A caller with a real board overrides `mergeAnc`/`mergeCorridor`/`yRegion`/`rotAnc`.

The addressing default is the corpus's own: one family `Q`, one logical qubit per patch
(`k = 1`), patches from 0 — which is exactly what `10_DJ.qec` writes as `Q[q][0]`. -/
def LowerCtx.ofDistance (d : Nat) : LowerCtx :=
  { d             := d
  , qBand         := ⟨"Q", .lit 0, 1⟩
  , ancBand       := ⟨"A", .var "ancPatch0", 1⟩
  , mBase         := .var "mBase"
  , mergeAnc      := fun k => .rect (.lit 0) (.lit 0) (.lit (chainAncTiles d k))
  , mergeCorridor := fun k => .rect (.lit 1) (.lit 0) (.lit k)
  , yRegion       := .rect (.lit 2) (.lit 0) (.lit 1)
  , rotAnc        := fun w => .rect (.lit 3) (.lit 0) w
  , emitCorridor  := true
  , freeAfterYPrep := false }

/-! ## §7. Leaves. -/

/-- A classical site as an `IdxExpr`.  See §2. -/
def ofCSite (C : LowerCtx) (s : CSite) : Except String IdxExpr := do
  let i ← ofGExpr s.idx
  match s.reg with
  | CReg.c => return i
  | CReg.m => return .add C.mBase i

/-- One PPM Pauli factor as an `LFactor`.  The register picks the band; the band splits the flat
index into `(patch, logical)`. -/
def ofFactor (C : LowerCtx) (f : PFactorS) : Except String LFactor := do
  let e ← ofGExpr f.qubit
  let b := match f.reg with
           | PReg.q   => C.qBand
           | PReg.anc => C.ancBand
  let (p, l) ← b.resolve (PReg.pretty f.reg) e
  return ⟨p, l, f.kind⟩

/-- Is this Pauli product mixed-axis?  See §E — the answer is REPORTED, never used to refuse. -/
def isMixedAxis : List PFactorS → Bool
  | []      => false
  | f :: fs => !fs.all (fun g => sameKind g.kind f.kind)

/-- **THE SCOPED MEASUREMENT BLOCK.**  §E.  `sel = none` is an ordinary merge; `sel = some s`
makes it a `condMerge` selected by outcome slot `s`, with the EMPTY product as the else-branch. -/
def measBlock (C : LowerCtx) (t : LTarget) (k : Nat) (sel : Option IdxExpr) : QECProg :=
  let m : QECStmt :=
    match sel with
    | none   => .mergeOp t
    | some s => .condMerge [s] t []
  seqAll
    ( [ QECProg.stmt (.alloc (C.mergeAnc k)) ]
      ++ (if C.emitCorridor then [QECProg.stmt (.request (C.mergeCorridor k))] else [])
      ++ [ QECProg.stmt m
         , QECProg.stmt (.extract (.lit C.d))
         , QECProg.stmt (.decode (.lit C.d))
         , QECProg.stmt .split ]
      ++ (if C.emitCorridor then [QECProg.stmt .release] else [])
      -- ⚠ NO `free`.  Owner, 2026-08-24: *"`free` looks unnecessary, please remove it."*  With
      --   `alloc` a flat declaration rather than a block, there is no scope for it to close, and
      --   the `anc:` header already states the total the program reaches.
      --   ⚠⚠ CONSEQUENCE, STATED: `Resource.progFrees` now reads 0 for every emitted program and
      --   the alloc/free balance the reference monitor tracks is gone.  That is a real loss of a
      --   modelled quantity, not a tidy-up, and it is the ruling's cost. )
      )

/-- **A SINGLE-PATCH DESTRUCTIVE READ.**  §E: no merge, no ancilla, no corridor.

★ THE ADDRESS IS CARRIED NOW.  `QECStmt.extract` used to hold only `rounds`, so this arm dropped
the one thing it knew — WHICH patch is being read — and the emitted `extract rounds=3` was a line
the surface cannot express.  §1b gave the node an `ExtractSite`; the band is left at `0` for
`SurfaceFill` to assign, because only a whole-program walk knows what came before. -/
def readBlock (C : LowerCtx) (f : LFactor) : QECProg :=
  mkSeq (QECProg.stmt (.extract (.lit C.d)
           (some ⟨⟨C.qBand.family, f.patch, f.logical⟩, ⟨.lit 0, .lit 0⟩⟩)))
        (QECProg.stmt (.decode (.lit C.d)))

/-- Lower a Pauli-product measurement.  Shared by `measP` and by §F case 1, which differ only in
whether a selector is present. -/
def lowerMeasP (C : LowerCtx) (P : List PFactorS) (dst : CSite) (sel : Option IdxExpr) :
    Except String (QECProg × Drops) := do
  -- Translate the destination even though nothing consumes it: a bad index must still be an error,
  -- and the loss is then counted rather than invisible.
  let _ ← ofCSite C dst
  match P with
  | [] =>
      .error "QParamPPMAST.measP with an EMPTY Pauli product — the identity is not a measurement, and \
the .qec emitter's habit of defaulting an empty product to `Q[0][0]` is a fabricated address"
  | [f] =>
      -- §E: one factor is not a merge.  `canMerge` (ResourceKernel.lean:263) needs 2 ≤ ps.length.
      let lf ← ofFactor C f
      match sel with
      | none =>
          return (readBlock C lf, { Drops.zero with axisErased := 1, outcomeSlot := 1 })
      -- ⚠ NOT REACHABLE FROM `lowerIn`: its `.cond` arm gates case 1 on `2 ≤ P.length` and sends a
      --   guarded one-factor read to the conservative case 3 instead.  Kept because `lowerMeasP` is
      --   callable directly, and a selector on a non-merge must not quietly become a merge.
      | some _ =>
          .error "lowerMeasP with a selector over a SINGLE-factor product: QECStmt.condMerge \
chooses between two MERGE targets, and a one-factor product is not a merge (canMerge, \
ResourceKernel.lean:263).  There is no conditional single-patch readout in QECStmt."
  | _ =>
      -- ⚠⚠ **A `Y` FACTOR IS REFUSED, BECAUSE A PLAIN MERGE CANNOT MEASURE ONE.**
      --   `Y = iXZ`, so a `Y_j` needs SIMULTANEOUS access to patch j's logical X and logical Z
      --   representatives.  The literature gives two routes and this module implements NEITHER:
      --     · a TWIST where the X- and Z-seam sections meet (Litinski–von Oppen; Chamberland–
      --       Campbell) — a weight-5 stabilizer and a twist-aware schedule and decoder;
      --     · the TWIST-FREE reduction — two lattice-surgery intervals against a |0> ancilla
      --       (and a reusable |Y> ancilla when the Y-count is odd), with a known phase correction.
      --   Emitting ONE `mergeOp` over a target containing `Y` would produce a seam whose check
      --   product is NOT the requested operator, and nothing downstream would say so.
      --   ★ MEASURED: the corpus contains ZERO Y factors today, so this refuses nothing that
      --     currently compiles — it closes the hole before something walks into it.
      --   ★ The repo already has the route: `QEC/Gidney21/YByEdgeTracking.lean` lowers a single
      --     logical Y with no twist and no |Y> by tracking a Clifford, and
      --     `QEC/LatticeSurgery/{MixedMergeCSS,FaithfulMixedMerge}.lean` handle the mixed-axis
      --     case this arm DOES accept.  Connecting them is the work; guessing is not.
      if P.any (fun f => f.kind matches PKind.y) then
        .error "QParamPPMAST.measP with a `Y` factor.  A plain merge measures the product of its seam checks, and a Y needs both the X and Z logical representatives of the same patch — which requires a TWIST (weight-5 stabilizer, twist-aware decoder) or the TWIST-FREE two-interval reduction. Neither is implemented here.  See QEC/Gidney21/YByEdgeTracking.lean for the intended route."
      else do
      let t ← P.mapM (ofFactor C)
      let dr : Drops :=
        { Drops.zero with
            outcomeSlot := 1
          , mixedAxis   := if isMixedAxis P then 1 else 0
          , condMerged  := (match sel with | none => 0 | some _ => 1) }
      return (measBlock C t P.length sel, dr)

/-! ## §8. The gadget table.

★ Gadgets are lowered ONCE, in dependency order, and a call site wraps the ALREADY-LOWERED body in
`callProg`.  That is what keeps the walk in §9 structurally recursive: nothing there ever descends
into a gadget body, so there is no fuel, no `partial`, and no unrolling.  A name that never becomes
lowerable is a cycle — §G. -/

/-- A lowered gadget: its name, its formals, its `QECProg` body, and the body's ledger. -/
abbrev Lowered := String × List String × QECProg × Drops

/-- The gadgets lowered so far. -/
abbrev LoweredEnv := List Lowered

def LoweredEnv.find (lg : LoweredEnv) (nm : String) : Option Lowered :=
  lg.find? (fun e => e.1 == nm)

/-! ## §9. ★★ THE WALK.

Structurally recursive on the `QParamPPMAST`.  `n` is a fresh-binder counter: `iteProg` and `callProg`
name their binders `#g<n>`, `#e<n>`, `#a<n>$k`, and `File.lean`'s `clean` strips everything from
`#` to end of line, so **no source line can name one** and no user index can capture one.  The
counter makes the names unique as well as unforgeable, so the printed program is readable.

⚠ TOTAL OVER ALL NINETEEN `QParamPPMAST` ARMS, with NO catch-all.  A catch-all is what would let a new
`QParamPPMAST` constructor lower to `.skip` — costing nothing — the day it is added. -/

/-- **THE LOWERING.**  `declared` is every gadget NAME the file declares; `lg` is the gadgets
already lowered.  Returns the program, its ledger, and the next fresh binder id. -/
def lowerIn (C : LowerCtx) (declared : List String) (lg : LoweredEnv) (n : Nat) :
    QParamPPMAST → Except String (QECProg × Drops × Nat)
  -- ── structure ──────────────────────────────────────────────────────────────────────────────
  | .nop => .ok (.skip, Drops.zero, n)
  | .app a b => do
      let (pa, da, n1) ← lowerIn C declared lg n a
      let (pb, db, n2) ← lowerIn C declared lg n1 b
      return (mkSeq pa pb, da.add db, n2)
  | .forRange v lo hi b => do
      let lo' ← ofGExpr lo
      let hi' ← ofGExpr hi
      let (pb, db, n1) ← lowerIn C declared lg n b
      return (.forRange v lo' hi' pb, db, n1)
  -- §D: headfirst differs from `forRange` only in `seq` ASSOCIATION, not in trips or order.
  | .forRangeH v lo hi b => do
      let lo' ← ofGExpr lo
      let hi' ← ofGExpr hi
      let (pb, db, n1) ← lowerIn C declared lg n b
      return (.forRange v lo' hi' pb, db, n1)
  -- §D: descending, re-encoded ORDER-FAITHFULLY as an ascending loop over a one-trip binder.
  | .forRangeDown v hi b => do
      let hi' ← ofGExpr hi
      let (pb, db, n1) ← lowerIn C declared lg (n + 1) b
      let k : String := s!"#d{n}"
      let s : IdxExpr := .sub (.sub hi' (.lit 1)) (.var k)
      return (.forRange k (.lit 0) hi' (.forRange v s (.add s (.lit 1)) pb), db, n1)
  -- ── derived control flow ───────────────────────────────────────────────────────────────────
  | .ite p x y => do
      let g ← ofGPred p
      let (px, dx, n1) ← lowerIn C declared lg (n + 1) x
      let (py, dy, n2) ← lowerIn C declared lg n1 y
      return (iteProg n g px py, dx.add dy, n2)
  | .call nm args mp =>
    if !mp.isId then
      .error s!"QParamPPMAST.call `{nm}` carries a NON-IDENTITY placement map `{mp.pretty}`.  A .qec \
address is family[block][logical] (File.lean:62-66); a wire map is a function on a FLAT index \
space, and there is no flat wire space at this layer to map.  Rewrite the placement as an extra \
formal at the .qppm layer — see the module header, §L."
    else do
      let as ← ofGExprs args
      match LoweredEnv.find lg nm with
      | some (_, formals, body, dr) =>
          if formals.length != as.length then
            .error s!"QParamPPMAST.call `{nm}` passes {as.length} argument(s) to a gadget declaring \
{formals.length} formal(s).  ⚠ callProg (File.lean:159-160) reads them with `args.getD k (.lit 0)` \
and `formals.getD k \"_\"`, so an unchecked arity mismatch binds a missing argument to ZERO — a \
wire index of 0 with no error anywhere."
          else
            -- ★★★ THE CALL SURVIVES THE LOWERING.  This was `callProg n formals as body`, which
            --   spliced the callee's body in and made the lowered program's SIZE depend on the
            --   parameters — `modmult`'s 28 gadgets expand to a megabyte at one parameter point.
            --   `body` is still looked up above, because the arity check and the drop ledger `dr`
            --   are facts about the callee that the call site must carry.
            return (QECProg.call nm as, dr, n + 1)
      | none =>
          if declared.contains nm then
            .error s!"QParamPPMAST.call `{nm}`: the gadget IS declared but could not be lowered before \
this call site, which means the call graph is CYCLIC (40_Lookup.qppm's `unaryQROMSegCoh` calls \
itself at d-1).  QECProg is skip|stmt|seq|forRange — no call node and no fixpoint — so a recursive \
gadget lowers only by unrolling to a NUMERAL fuel, past which the QEC program is a DIFFERENT \
program.  Refused rather than unrolled."
          else
            .error s!"QParamPPMAST.call `{nm}`: UNDECLARED gadget.  ⚠ At the PPM layer the miss arm is \
`| none => .lit 0` (QParamPPM.lean:654) — a call to a name nobody defined expands to a program \
that costs NOTHING.  A .qec file has a declaration section, so it can know better."
  -- §F ──────────────────────────────────────────────────────────────────────────────────────
  | .cond c body => do
      let sel ← ofCSite C c
      match body with
      -- Case 1: a single Pauli-product MERGE — EXACT, as a `condMerge`.
      -- ⚠ TWO OR MORE FACTORS, not merely "a measurement".  A one-factor product is a destructive
      --   READ (§E), `condMerge` selects between two MERGE targets, and there is no conditional
      --   single-patch readout in `QECStmt` — so a guarded one-factor read falls to case 3.
      | .measP P dst =>
          if 2 ≤ P.length then do
            let (p, dr) ← lowerMeasP C P dst (some sel)
            return (p, dr, n)
          else do
            -- ⚠ `body`, not a rebound catch-all variable: the recursive call must be on the
            -- constructor's own field for the structural recursion to be visible.
            let (pb, db, n1) ← lowerIn C declared lg n body
            match pb with
            | .skip => return (.skip, db, n1)
            | p => return (p, db.add { Drops.zero with condFlattened := 1 }, n1)
      | _ => do
          let (pb, db, n1) ← lowerIn C declared lg n body
          match pb with
          -- Case 2: the body erased entirely.  A guarded block of zero physical operations costs
          -- nothing whether the guard fires or not — EXACT, and nothing is counted.
          | .skip => return (.skip, db, n1)
          -- Case 3: emitted UNCONDITIONALLY.  Over-charges, never under-charges; not semantics-
          -- preserving.  See §F.
          | p => return (p, db.add { Drops.zero with condFlattened := 1 }, n1)
  -- ── measurement ────────────────────────────────────────────────────────────────────────────
  | .measP P dst => do
      let (p, dr) ← lowerMeasP C P dst none
      return (p, dr, n)
  -- A single-wire Z measurement (`Circ.measure`'s image).  One patch: §E's read block.
  | .meas q dst => do
      let e ← ofGExpr q
      let a ← C.qBand.resolve "q" e
      let _ ← ofGExpr dst
      -- ★ The resolved address is CARRIED into the read block now rather than discarded.
      return (readBlock C ⟨a.1, a.2, PKind.z⟩,
              { Drops.zero with axisErased := 1, outcomeSlot := 1 }, n)
  -- ── resource ───────────────────────────────────────────────────────────────────────────────
  | .prepMagic sp dst => do
      -- Translated so a bad index is still an error; then discarded — `magic` names no site (§H).
      let _ ← ofGExpr dst
      match sp with
      | MagicSpecies.tState =>
          return (.stmt (.magic MagicKind.tState (.lit 1)),
                  { Drops.zero with magicSiteErased := 1 }, n)
      | MagicSpecies.cczState =>
          return (.stmt (.magic MagicKind.cczState (.lit 1)),
                  { Drops.zero with magicSiteErased := 1 }, n)
      -- ★ NOT `magic`.  `MagicSpecies.isMagic` answers FALSE for `yState` — a stabiliser state.
      | MagicSpecies.yState =>
          if C.freeAfterYPrep then
            return (mkSeq (.stmt (.alloc C.yRegion)) (.stmt .free), Drops.zero, n)
          else
            return (.stmt (.alloc C.yRegion), { Drops.zero with yPrepUnfreed := 1 }, n)
  -- §I ──────────────────────────────────────────────────────────────────────────────────────
  | .ppmRot _neg axis _exp magic ancLo ancHi _cLo _cHi => do
      -- The axis is translated so a bad address is an error, then dropped: `magic` has no target.
      let _ ← axis.mapM (ofFactor C)
      let mg ← ofGExpr magic
      let lo ← ofGExpr ancLo
      let hi ← ofGExpr ancHi
      let blk : QECProg :=
        seqAll [ QECProg.stmt (.alloc (C.rotAnc (.sub hi lo)))
               , QECProg.stmt (.magic MagicKind.tState mg)
               , QECProg.stmt .free ]
      return (blk, { Drops.zero with rotDetail := 1 }, n)
  -- §J ──────────────────────────────────────────────────────────────────────────────────────
  | .frameP _ => .ok (.skip, { Drops.zero with frameP := 1 }, n)
  | .frameC _ => .ok (.skip, { Drops.zero with frameC := 1 }, n)
  -- §K ──────────────────────────────────────────────────────────────────────────────────────
  | .gate _ =>
      .error "QParamPPMAST.gate has no QEC image.  X/CX/CCX are CIRCUIT leaves that have not been \
compiled to Pauli-product form; a CCX is not free — it costs magic — so lowering one to .skip would \
be a magic state nobody paid for.  Compile it with gateToPPM; Circ.toQParamPPMAST applies that AT THE LEAF, so a .gate cannot reach here from the emitter at all."
  | .rot r =>
      .error s!"QParamPPMAST.rot has no QEC image: a rotation at symbolic depth pi/2^({r.exp.pretty}) \
has no fixed Clifford+T decomposition (QParamPPM.lean:321-326), and depth <= 2 is Clifford while \
depth >= 3 is not — a distinction no symbolic exponent settles.  Compile it with rotToPPM \
which the emitter applies AT THE LEAF; QParamPPMAST.strayRots is the check that it worked.  A rotation \
whose angle really is a parameter is QParamPPMAST.ppmRot, which this module DOES lower."
  -- §L ──────────────────────────────────────────────────────────────────────────────────────
  | .embed off _ =>
      .error s!"QParamPPMAST.embed (`@ shift({off.pretty})`) has no QEC image.  A .qec address is \
family[block][logical] (File.lean:62-66) — three components, not one number — so there is NO FLAT \
WIRE SPACE to shift and adding an offset to an address is not an operation.  ⚠ This is EFFORT, not \
impossibility: every embed site in the corpus carries a BARE PARAMETER offset, so `@ shift(b): \
g(args)` rewrites as `g(args, b)` with `b` threaded as a formal.  That rewrite belongs to the \
.qppm, at compile time, not to a wrapper here."

/-! ## §10. Lowering the gadget table. -/

/-- One pass: lower every gadget whose callees are already lowered.  A gadget that fails is SKIPPED
(it may only be waiting on a callee); the real error is recovered in `lowerEnvOf`. -/
def lowerPass (C : LowerCtx) (declared : List String) (genv : List PPMGadget)
    (acc : LoweredEnv) : LoweredEnv :=
  genv.foldl
    (fun a g =>
      if (LoweredEnv.find a g.name).isSome then a
      else
        match lowerIn C declared a 0 g.body with
        | .ok (p, dr, _) => a ++ [(g.name, g.params, p, dr)]
        | .error _       => a)
    acc

/-- Iterate `lowerPass` to a fixpoint, bounded by the number of gadgets.  ★ Structural on the pass
count, so no fuel argument escapes into the API: an ACYCLIC call graph of `m` gadgets is fully
lowered after at most `m` passes, and anything still missing is a cycle. -/
def lowerToFix (C : LowerCtx) (declared : List String) (genv : List PPMGadget) :
    Nat → LoweredEnv → LoweredEnv
  | 0,     acc => acc
  | m + 1, acc =>
      let acc' := lowerPass C declared genv acc
      if acc'.length == acc.length then acc' else lowerToFix C declared genv m acc'

/-- **THE GADGET TABLE, OR THE FIRST GADGET THAT CANNOT BE LOWERED — WITH ITS REAL ERROR.** -/
def lowerEnvOf (C : LowerCtx) (genv : List PPMGadget) : Except String LoweredEnv :=
  let declared := genv.map PPMGadget.name
  let lg := lowerToFix C declared genv genv.length []
  match genv.find? (fun g => (LoweredEnv.find lg g.name).isNone) with
  | none => .ok lg
  | some g =>
      match lowerIn C declared lg 0 g.body with
      | .error e => .error s!"gadget `{g.name}`: {e}"
      | .ok _ =>
          .error s!"gadget `{g.name}` lowers in isolation but was not reached by the fixpoint — \
lowerToFix stopped early.  This is an internal inconsistency in Lower.lean, not a defect in the \
input."

/-! ## §11. The entry points. -/

/-- **THE LOWERING, WITH ITS LEDGER.**  ★ This is the entry point a checked rail must use: §A's
rule is that a drop which is not counted is the defect, and this is the only signature that returns
the count. -/
def lowerWith (C : LowerCtx) (genv : List PPMGadget) (p : QParamPPMAST) :
    Except String (QECProg × Drops) := do
  let lg ← lowerEnvOf C genv
  let (prog, dr, _) ← lowerIn C (genv.map PPMGadget.name) lg 0 p
  return (prog, dr)

/-- **THE LOWERING.**  `QParamPPMAST → QECProg`, structure preserved.

⚠⚠ **THIS SIGNATURE DISCARDS THE LEDGER, AND THAT IS WHY `lowerWith` EXISTS.**  A caller that uses
this one gets a `QECProg` with no report of what was erased — 949 frame updates, 446 axes, every
outcome slot — and §A says an uncounted drop is the defect.  Use `lowerWith` unless the ledger is
genuinely not wanted, and use `dropsOf` if it is wanted later.

⚠ It also pins the whole floorplan and the ancilla model to `LowerCtx.ofDistance d`, whose
placeholder regions the reference monitor will refuse.  See `LowerCtx.ofDistance`. -/
def lowerBody (genv : List PPMGadget) (d : Nat) : QParamPPMAST → Except String QECProg :=
  fun p => (lowerWith (LowerCtx.ofDistance d) genv p).map Prod.fst

/-- The ledger alone, for a caller that already has the program.  ★ Computed by the SAME walk, so
it cannot disagree with what `lowerWith` reported; it is not a second census. -/
def dropsOf (C : LowerCtx) (genv : List PPMGadget) (p : QParamPPMAST) : Except String Drops :=
  (lowerWith C genv p).map Prod.snd

end FormalRV.QParamQEC
