/-
  FormalRV.QEC.Kernel.Syntax
  ──────────────────────────
  **THE PARAMETRIC SYSTEM-LEVEL PROGRAM.  DEFINITIONS ONLY (house rule: spec ⟂ proof).**

  `Parametric/Syntax.lean` fixed the parametric program at the PPM/logical level: loops stay loops,
  parameters stay parameters, and the printed form is bounded independently of every parameter.
  This module does the same at the SYSTEM/QEC level, which had no such object.

  ## ⚠ WHAT THIS REPLACES, AND WHY

  The first version of this kernel executed `List QECOp` — a FLAT list — with the loop supplied as a
  Lean-level trip count (`runLoop M body s n`).  That is not a parametric program:

  * the loop lives in the META-language, so the program cannot be printed, nested, or composed;
  * an inner bound depending on an outer index is INEXPRESSIBLE, so the triangular nests that
    Shor's IQFT ladder actually has cannot be written down at all;
  * `body` and `n` are separate arguments, so there is no single syntactic object to verify.

  `QECProg` below is a pure AST.  Loops are a CONSTRUCTOR carrying symbolic bounds, and — the point
  the design turns on — **the system calls `request` and `release` are AST nodes too**, not effects
  performed on the side.  A syscall is part of the program text, so it can be counted, printed and
  reasoned about exactly like a merge.

  ## THE TWO LAYERS OF INDEX

  `IdxExpr` (`Parametric/Syntax.lean:42`) is the repo's symbolic index type at the QEC layer and is
  REUSED here rather than duplicated.  A region's tiles are therefore symbolic — a corridor may
  depend on the loop variable — and `evalRegion` instantiates them.

  ## ★ THE INDEPENDENCE DISCIPLINE

  This module defines syntax and evaluation. Nothing else.  Two SEPARATE consumers import it and
  NEITHER imports the other:

      Kernel/Resource.lean   — what the program COSTS   (no `Kern`, no `step`, no invariant)
      Kernel/Exec.lean       — what the program DOES    (no cost function anywhere)

  Resource verification and correctness verification therefore cannot lean on one another, by
  construction of the import graph rather than by convention.
-/
import FormalRV.QEC.Kernel.ResourceKernel

namespace FormalRV.QEC.Kernel

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric

/-! ## §1. Symbolic tiles and regions.

A region is symbolic so that a corridor can depend on a loop variable.  Its LENGTH, however, is
syntactic — `evalRegion` is a `map` — which is why the tile demand of §2's resource walk is
computable without instantiating any parameter. -/

/-- A floorplan tile with symbolic coordinates. -/
abbrev CellE := IdxExpr × IdxExpr

/-- A symbolic region: a patch footprint or a routing corridor.

⚠ **`rect` IS WHY THIS IS AN INDUCTIVE AND NOT A `List CellE`.**  A concrete cell list has a
syntactic length, so no patch and no corridor could have a size that depends on a parameter — a
register of width `W` was literally not writable, and `Routing.corridor_width_is_not_parametric`
proved it.  That blocked every parametric statement about the board: "these two logical blocks do not
share a data qubit" cannot even be stated when a block's footprint must be a numeral.

`rect row col0 width` is the row-`row` span of `width` cells starting at column `col0`, with `width`
an `IdxExpr`.  The SEMANTIC side is unchanged — `evalRegion` still produces a plain `Region =
List Cell` — so `disjointAll`, `touches`, `canAlloc`, `Kern` and the whole reference monitor are
untouched by this change. -/
inductive RegionE where
  /-- An explicit list of tiles. -/
  | cells (cs : List CellE)
  /-- Row `row`, columns `[col0, col0 + width)` — a footprint whose SIZE is symbolic. -/
  | rect (row col0 width : IdxExpr)
  deriving Repr

/-- Environment update: bind `v` to `n`. -/
def upd (env : String → Nat) (v : String) (n : Nat) : String → Nat :=
  fun t => if t = v then n else env t

def evalCell (env : String → Nat) (c : CellE) : Cell := (c.1.eval env, c.2.eval env)

/-- `n` consecutive tiles of one row, starting at `col0`. -/
def rowCells (row col0 : Nat) : Nat → List Cell
  | 0 => []
  | n + 1 => (row, col0) :: rowCells row (col0 + 1) n

@[simp] theorem rowCells_length (row col0 n : Nat) : (rowCells row col0 n).length = n := by
  induction n generalizing col0 with
  | zero => rfl
  | succ n ih => simp [rowCells, ih]

def evalRegion (env : String → Nat) : RegionE → Region
  | .cells cs => cs.map (evalCell env)
  | .rect row col0 width => rowCells (row.eval env) (col0.eval env) (width.eval env)

/-- **THE SYMBOLIC TILE COUNT.**  A region's size as an `IdxExpr` — a numeral for an explicit cell
list, and the width itself for a rectangle. -/
def RegionE.sizeE : RegionE → IdxExpr
  | .cells cs => .lit cs.length
  | .rect _ _ w => w

/-- **★★ THE TILE COUNT IS THE SYMBOLIC SIZE, EVALUATED.**  Replaces the old `evalRegion_length`,
which said a region's length is independent of the environment.  That was true only because no region
could be parametric; it is now false, and deliberately so — a board that scales with the modulus MUST
depend on the modulus. -/
theorem evalRegion_length (env : String → Nat) (r : RegionE) :
    (evalRegion env r).length = r.sizeE.eval env := by
  cases r with
  | cells cs => simp [evalRegion, RegionE.sizeE, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand]
  | rect row col0 w => simp [evalRegion, RegionE.sizeE]

/-- **★ AND A REGION'S SIZE REALLY CAN READ A PARAMETER** — the negative control against the property
this change was made to destroy.  A rectangle of width `W` occupies `W` tiles, at every `W`. -/
theorem rect_size_reads_the_parameter (env : String → Nat) (w : Nat) (hw : env "W" = w) :
    (evalRegion env (.rect (.lit 1) (.lit 0) (.var "W"))).length = w := by
  simp [evalRegion, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, hw]

/-! ## §1a. ★ THE MEASURED OPERATOR — the one generalisation the language needs.

A merge measures a logical Pauli PRODUCT.  Naming it takes three pieces per factor, and the shape is
deliberately the one the layer above already uses: `PPM.Prog.PauliProduct = List PFactor`, with the
flat qubit index refined into `(patch, logical)` because a code block may hold many logical qubits.

Why each field is necessary, and why there are no others:

* `patch` — WHICH code block.  Present before.
* `logical` — WHICH logical qubit inside it.  A surface-code patch holds one, so this was
  recoverable and could be omitted; a `[[4350, 1224, 20]]` block holds 1,224 and it is not.
* `kind` — the Pauli type of THIS factor.  A single axis for the whole merge cannot express a mixed
  product, and Cain–Xu's entire instruction set is mixed: every PPM is `Z̄_i P̄` with `P̄` an
  arbitrary logical Pauli on another block (main.tex:444).  `QEC/Parametric/CssAxis.lean` §5 records
  the same limitation from the surface-code side ("a MIXED product … is still not expressible").

**Nothing about a code family appears here.**  No distance, no weight, no ancilla law, no rate.  The
syntax says WHICH logical operator is measured; how much that costs, and whether the merged object
is fault-tolerant, are verification-side questions parameterised by the code — which is the whole
point of keeping this layer a Clifford-circuit language. -/

/-- One factor of a logical Pauli product: a Pauli of the given kind on logical qubit `logical` of
patch `patch`.  Both indices are symbolic, so a factor may depend on a loop variable. -/
structure LFactor where
  patch   : IdxExpr
  logical : IdxExpr
  kind    : PKind
  deriving Repr, DecidableEq

/-- Explicit, mirroring `Parametric.Syntax`'s `instance : Inhabited LogicalOp` — `PKind` has no
derived default, so the repo supplies one at each such structure. -/
instance : Inhabited LFactor := ⟨⟨.lit 0, .lit 0, PKind.z⟩⟩

/-- The target of a merge: a logical Pauli product. -/
abbrev LTarget := List LFactor

/-- The patches a target touches, symbolically — what the space-safety monitor needs, and all it
needs.  The logical indices and Pauli kinds are invisible to it by design. -/
def LTarget.patches (t : LTarget) : List IdxExpr := t.map LFactor.patch

/-! ## §1b. ★★★ THE SURFACE FIELDS — which BITS and which ANCILLAS, stated in the program.

**Owner, 2026-08-24:** *"there should be explicit specification which set of classical bits store
syndrome data, which set of Ancilla qubits help Lattice Merge."*

`QECStmt` held `extract (rounds)` and nothing else, while the surface writes

    mergedSurface[[18,1,3]] T0 = merge Z[P[0][0]] Z[P[1][0]] with anc[0,5)
      extract T0[0][0] rounds=3 -> c[0,48)
      decode  rounds=3         c[0,48)

so five surface fields existed in the TEXT and nowhere in the term.  The reader checked them and
threw them away, the printer could not write them back, and nothing holding a `QECStmt` could say
which bits a syndrome landed in.  These four types are those fields.

⚠⚠ **EVERY ONE IS AN `Option`, AND THAT IS THE DESIGN, NOT A CONVENIENCE.**  88 sites in 41 files
CONSTRUCT these statements — the resource proofs, the Shor board, the audit layers — and none has a
syndrome band to state.  A default `⟨.lit 0, .lit 0⟩` would put a FABRICATED bit range into every
one of them, which is the plausible-number defect this repo keeps paying for.  `none` means **this
layer does not state it**; `Render` prints an unwritable marker rather than inventing one; and only
a reader that actually parsed the range, or an allocator that actually assigned it, makes a `some`. -/

/-- A half-open band `[lo, hi)` — a syndrome range `c[lo,hi)` or an ancilla range `anc[lo,hi)`. -/
structure Band where
  lo : IdxExpr
  hi : IdxExpr
  deriving Repr, Inhabited

/-- A symbolic address `family[block][logical]` — the `T0[0][0]` an `extract` names.
⚠ Distinct from `Addr` (`Layout.lean`), whose indices are `Nat` and so cannot name `P[i][0]`
inside a loop. -/
structure SAddr where
  family  : String
  block   : IdxExpr
  logical : IdxExpr
  deriving Repr, Inhabited

/-- The block a merge BINDS: `mergedSurface[[18,1,3]] T0 = … with anc[0,5)`.
★ `n` is checked against the operands — a merge preserves data — so it is a claim, not a label. -/
structure MergedBlk where
  /-- The code TYPE this block has, as `codes:` declares it — `mergedSurface`, `bridged`, `lp39`.
  ★ The parameters live in `codes:`, not here: repeating `[[n,k,d]]` at every merge site stated the
  same thing many times and let the statements disagree. -/
  ty   : String
  /-- The block this merge BINDS — the `T0` an `extract` then names. -/
  name : String
  n    : Nat
  k    : Nat
  anc  : Band
  deriving Repr, Inhabited

/-- What a `split` YIELDS: the block being split, and the logical operators it comes apart into.

★★ SYMMETRIC TO THE MERGE, deliberately.  A merge reads `<Type> T0 = merge Z[…] X[…] with anc[…)`;
a split reads `Z[…] X[…] = split T0`.  Owner, 2026-08-24: *"You split which logical qubit into what
set of logical qubits?"*  A bare `split` named neither, so the text said a seam closed without
saying what came out of it — and "a split must yield exactly what was merged" was a property no
reader could even state, let alone check. -/
structure SplitSite where
  /-- The block being split — the `T0` a merge bound. -/
  blk    : String
  /-- The logical operators it yields. -/
  yields : LTarget
  deriving Repr, Inhabited

/-- Where an extraction's syndrome goes: the block it reads and the bits it writes. -/
structure ExtractSite where
  blk : SAddr
  dst : Band
  deriving Repr, Inhabited

/-! ## §2. The statement — with SYSTEM CALLS AS AST NODES. -/

/-- One system-level statement.  `request`/`release` are ordinary constructors: the syscall is part
of the program text, not an effect performed beside it. -/
inductive QECStmt where
  /-- Bring a logical patch online at a symbolic footprint. -/
  | alloc (r : RegionE)
  /-- Retire the most recently allocated patch. -/
  | free
  /-- SYSCALL: request a routing corridor, presenting the corridor. -/
  | request (g : RegionE)
  /-- Open a seam measuring the logical Pauli product `tgt`. -/
  | mergeOp (tgt : LTarget) (blk : Option MergedBlk := none)
  /-- Open a seam whose measured operator is chosen AT RUNTIME by the XOR-parity of the earlier
  outcome slots `sel` — Litinski's selective destruction.

  This is the one adaptive primitive the π/8 block needs, and it is the source-level constructor
  `Parametric.QecStmtS.measSel` compiles to.  Without it a `measSel` could only be compiled by
  discarding one of its branches, which no semantic argument about that statement could survive.

  ⚠ The reference monitor cannot know which branch will run, so `evalStmt` grounds this to a merge
  over the UNION of both branches' patches.  That is the conservative reading: the corridor the OS
  grants must reach everything either outcome could touch.  It over-approximates the space demand
  and never under-approximates it. -/
  | condMerge (sel : List IdxExpr) (tgtT tgtE : LTarget)
  /-- **HIGH-RATE SURGERY**: one seam measuring SEVERAL logical Pauli products at once.

  Cain–Xu 2026 App. C.1 (`main.tex:439`): when `dim ker H_X'ᵀ = t > 1` a single gadget measures up
  to `t` logical operators in parallel, the ancilla system being "a union of disjoint, graph-based
  ancilla systems".  That is exactly ONE seam over the UNION of the targets' patches — which is why
  the reference monitor needs no change: `evalStmt` grounds this the same way it already grounds
  `condMerge`, over a union.

  ⚠ The targets must have pairwise-disjoint LOGICAL support for the batch to be physical.  That is
  a well-formedness obligation, checked by `Syscall.PPMContract.batchDisjoint`, not by the monitor —
  the monitor sees only patch indices. -/
  | mergeBatch (tgts : List LTarget)
  /-- Run syndrome extraction for a symbolic number of rounds.
  ★ `site` is §1b: the block read and the bits written.  `none` = not stated at this layer. -/
  | extract (rounds : IdxExpr) (site : Option ExtractSite := none)
  /-- Close the seam.  ★ `site` names the block and what it yields — §1b. -/
  | split (site : Option SplitSite := none)
  /-- SYSCALL: hand the corridor back. -/
  | release
  /-- SYSCALL: submit `rounds` of syndrome to the decoder.

  The decoder is a system RESOURCE — it has bandwidth (`Device.decoderChecksPerRound`) and
  latency (the reaction time a feed-forward must wait out), and a schedule that ignores it is
  reaction-unlimited by fiat.  Making it a node rather than an implicit background service is
  what lets both be counted, and lets §`decodeBeforeFeedforward` state the discipline that a
  conditional operation may not run on undecoded syndrome. -/
  | decode (rounds : IdxExpr) (src : Option Band := none)
  /-- SYSCALL: draw `count` magic states of species `kind` from the factory bank.

  A `|T⟩` or `|CCZ⟩` does not appear from nowhere: a factory occupies qubits and emits at a finite
  rate, so consuming one is a REQUEST on a system resource exactly as routing is.  Without this node
  the magic demand of a program is invisible at this layer and no audit can charge it — which was
  the state of affairs before, recorded in `Audit`'s header and now repaired. -/
  | magic (kind : MagicKind) (count : IdxExpr) (dst : Option Band := none)
  /-- **THE PAULI FRAME UPDATE.**  ★ APPENDED AT THE END OF THE INDUCTIVE, NEVER IN THE MIDDLE:
  inserting a constructor shifts the indices of everything after it, and a module compiled against
  the older inductive then MISREADS one constructor as its neighbour.

  ⚠⚠ **WHY THIS ARM HAD TO EXIST, MEASURED.**  The frame statement count across the three layers
  was `.qppm` **2978** → `.qec` **0** → `.sysprog` **2291**.  A Pauli-frame update costs zero
  physical operations, which is why this layer refused it — and that argument is right about COST
  and wrong about INFORMATION.  With no frame arm the `.sysprog`'s 2291 `pauliFrameUpdate` lines
  are not derivable from their own source: they were manufactured by the emitter from data the
  `.qec` did not contain.

  ★ It still costs ZERO in every `Kernel/Resource.lean` column — see `progCycles` etc., where it
  is charged exactly as `skip` is.  What it carries is the OUTCOME SIGN: a measurement result must
  be XOR'd with the symplectic commutation parity of the live frame with the measured product, and
  dropping the frame makes every downstream outcome bit wrong by a sign with no error anywhere.

  The layer ABOVE has `QecStmtS.frameUpd`; the layer BELOW has `SysOpKind.pauliFrameUpdate`.  Only
  this one lacked it. -/
  | frameUpd (tgt : LTarget)
  /-- A frame update conditioned on the XOR-parity of earlier outcome slots — the image of
  `.qppm`'s `when c[e]: frame P`.  803 of the corpus's 880 `when` bodies are frame-only, and every
  one of them erased to `.skip` before this arm existed. -/
  | condFrame (sel : List IdxExpr) (tgt : LTarget)
  /-- **A PARAMETRIC ROTATION `e^{∓i(π/2^exp)·axis}`, KEPT AS AN INSTRUCTION.**

  ⚠⚠ IT USED TO BE DECOMPOSED to `alloc; magic; free`, with the angle, the axis and the classical
  synthesis band dropped and counted.  A rotation at SYMBOLIC depth has no fixed Clifford+T
  sequence — that is the entire reason `ppmRot` exists one layer up — so the exponent IS the
  instruction, and decomposing it discards the only thing that says which rotation this is.

  ★ WHAT THIS LAYER ADDS IS `rounds`, AND IT COMES FROM THE DECLARED CODE.  The source names its
  magic count and its two bands; it cannot name the round count, because that is a property of the
  code the program will run on, not of the rotation. -/
  | ppmRot (neg : Bool) (axis : LTarget) (exp magic : IdxExpr)
           (anc : Band) (bits : Band) (rounds : IdxExpr)
  deriving Repr, Inhabited

/-- **THE UNIFORM-AXIS MERGE**, retained with its former signature so every existing program is
unchanged source.  One factor per patch, logical qubit 0, one shared Pauli kind — exactly the
surface-code case, where a patch holds a single logical qubit.

It is a DEFINITION, not a constructor: there is one merge node, so the language did not fork. -/
def QECStmt.merge (ax : PKind) (ps : List IdxExpr) : QECStmt :=
  .mergeOp (ps.map (fun p => ⟨p, .lit 0, ax⟩))

/-- The uniform merge touches exactly the patches it names — so the space-safety layer sees the same
thing it always did. -/
theorem QECStmt.merge_patches (ax : PKind) (ps : List IdxExpr) :
    LTarget.patches (ps.map (fun p => ⟨p, .lit 0, ax⟩)) = ps := by
  induction ps with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, LTarget.patches] at *; simp [ih]

/-! ## §3. The program.

`forRange` carries a NAMED loop variable and SYMBOLIC bounds, so its body is written once whatever
the trip count.  This is the constructor that makes the printed program finite at Shor scale. -/

/-- **THE PARAMETRIC SYSTEM-LEVEL PROGRAM.** -/
inductive QECProg where
  | skip
  | stmt (s : QECStmt)
  | seq (a b : QECProg)
  /-- `for v in lo .. hi: body` — the body is ONE block regardless of the trip count. -/
  | forRange (v : String) (lo hi : IdxExpr) (body : QECProg)
  /-- `g(e₁, …, e_k)` — A CALL, BY NAME.

  ⚠⚠⚠ **THE BODY IS NOT IN THIS NODE, AND THAT IS THE WHOLE POINT.**

  **Owner, 2026-08-24:** *"Don't inline call! This makes the proof non-parametricable!"*

  A call used to be encoded as `k` nested one-trip `forRange`s binding the formals under `k` more
  that snapshot the arguments (`QParamQEC.File.callProg`).  That needs no fuel and it costs exactly
  right — and it is still INLINING, because the callee's body is spliced at the call site.  The
  consequence is not stylistic: **the size of the program then depends on its parameters**, so
  there is no finite syntax to induct over and nothing about the program can be stated once and for
  all.  `modmult`'s twenty-eight gadgets expand to a megabyte of text at ONE parameter point; at a
  symbolic point they do not expand at all.

  With a call node the printed program is finite and parameter-independent — `nodes (.call …) = 1`
  — and a property of a gadget is proved ONCE and instantiated at each call site, which is what
  "parametric" means.

  ★ `callProg` IS NOT DELETED.  It stops being how a call is REPRESENTED and stays what it always
  was semantically: the COST identity.  `QECProg.resolve` (`QParamQEC/File.lean` §15) rewrites
  `.call` to exactly that encoding against a gadget environment, so every existing cost column
  keeps its meaning and its proofs without a signature change. -/
  | call (name : String) (args : List IdxExpr)
  deriving Repr, Inhabited

namespace QECProg

/-- Syntax nodes — the size of the PRINTED program, independent of every parameter.

★ A `.call` is ONE node whatever the callee contains.  That is the parametricity claim, stated
arithmetically: were the body spliced in, this number would depend on the gadget table. -/
def nodes : QECProg → Nat
  | .skip => 1
  | .stmt _ => 1
  | .seq a b => 1 + nodes a + nodes b
  | .forRange _ _ _ b => 1 + nodes b
  | .call _ _ => 1

/-- Trip count of a loop at a given environment. -/
def trips (env : String → Nat) (lo hi : IdxExpr) : Nat := hi.eval env - lo.eval env

/-- **★★ THE ANTI-VACUITY COMPANION FOR EVERY COST COLUMN.**

A cost column walks a `QECProg` and has no gadget environment, so it CANNOT price a `.call` — the
body is deliberately not in the node.  Every column therefore charges an unresolved call **ZERO**,
and zero is the single most dangerous number this repo produces: it is what a dropped gadget, an
undeclared callee and a silently-skipped constructor all look like.

⇒ **A COST IS ONLY MEANINGFUL ON A PROGRAM WITH `hasCall = false`.**  Resolve first
(`QParamQEC.File.resolve`, which rewrites each `.call` to the `callProg` encoding against the
gadget table) and quote this predicate beside any number you report — exactly as
`QParamSpecQEC.resourceKeysPresent` must be quoted beside any `specQECCostOK`.

★ This is why the call arm may be a plain `0` in ten columns without that being a silent default:
the default is LOUD, because this function exists and the discipline names it. -/
def hasCall : QECProg → Bool
  | .skip => false
  | .stmt _ => false
  | .seq a b => hasCall a || hasCall b
  | .forRange _ _ _ b => hasCall b
  | .call _ _ => true

/-- The names a program calls, in order — what a file must declare a `gadget` block for. -/
def callNames : QECProg → List String
  | .skip => []
  | .stmt _ => []
  | .seq a b => callNames a ++ callNames b
  | .forRange _ _ _ b => callNames b
  | .call nm _ => [nm]

end QECProg

/-! ## §4. Grounding a statement.

`QECStmt` is symbolic syntax; `QECOp` (`ResourceKernel.lean`) is its ground instance.  `evalStmt` is the
only bridge between them, and it is a definition — no theorem in this file. -/

def evalStmt (env : String → Nat) : QECStmt → QECOp
  | .alloc r => .alloc (evalRegion env r)
  | .free => .free
  | .request g => .request (evalRegion env g)
  | .mergeOp tgt _ => .merge ((LTarget.patches tgt).map (fun e => e.eval env))
  | .condMerge _ tT tE =>
      .merge ((LTarget.patches tT ++ LTarget.patches tE).map (fun e => e.eval env))
  | .mergeBatch ts => .merge ((ts.flatMap LTarget.patches).map (fun e => e.eval env))
  | .extract r _ => .extract (r.eval env)
  | .split _ => .split
  | .release => .release
  | .decode r _ => .decode (r.eval env)
  | .magic k c _ => .magic k (c.eval env)
  -- ★ A FRAME IS CLASSICAL: it grounds to the same `QECOp` `skip` does, which is what makes
  --   "a frame costs zero physical operations" a FACT about the ground semantics rather than a
  --   claim in a docstring.  The information it carries lives in the SYNTAX, for the layer below.
  | .frameUpd _ => .frame
  | .condFrame _ _ => .frame
  -- ★ A rotation's ground image is its MAGIC DRAW: that is the resource the monitor arbitrates.
  --   The angle is not a floorplan fact and the kernel has nothing to do with it.
  | .ppmRot _ _ _ m _ _ _ => .magic .tState (m.eval env)

/-! ## §5. Printing — the test of parametricity.

A form you cannot print in a few hundred lines is not parametric, merely compressed.  The printer
is total and its output size is `O(nodes)`, independent of every parameter. -/

def fmtRegion : RegionE → String
  | .cells cs =>
      "{" ++ String.intercalate ", "
        (cs.map (fun c => "(" ++ c.1.pretty ++ "," ++ c.2.pretty ++ ")")) ++ "}"
  | .rect row col0 w =>
      "{row " ++ row.pretty ++ ", cols " ++ col0.pretty ++ " +" ++ w.pretty ++ "}"

/-- A logical Pauli product, printed factor by factor: `Z(patch:logical)`. -/
def fmtTarget (t : LTarget) : String :=
  "[" ++ String.intercalate ", "
    (t.map (fun f =>
      (match f.kind with | PKind.x => "X" | PKind.z => "Z" | PKind.y => "Y")
        ++ "(" ++ f.patch.pretty ++ ":" ++ f.logical.pretty ++ ")")) ++ "]"

def QECStmt.pretty : QECStmt → String
  | .alloc r => "alloc " ++ fmtRegion r
  | .free => "free"
  | .request g => "syscall request " ++ fmtRegion g
  | .mergeOp tgt _ => "merge " ++ fmtTarget tgt
  | .condMerge sel tT tE =>
      "condMerge on parity[" ++ String.intercalate ", " (sel.map IdxExpr.pretty) ++ "] ? "
        ++ fmtTarget tT ++ " : " ++ fmtTarget tE
  | .mergeBatch ts =>
      "mergeBatch " ++ String.intercalate " & " (ts.map fmtTarget)
  | .extract r _ => "extract " ++ r.pretty
  | .split _ => "split"
  | .release => "syscall release"
  | .decode r _ => "syscall decode " ++ r.pretty
  | .magic k c _ =>
      "syscall magic " ++ (match k with | .tState => "|T>" | .cczState => "|CCZ>") ++ " x" ++ c.pretty
  | .frameUpd t => "frame " ++ fmtTarget t
  | .condFrame sel t =>
      "frame on parity[" ++ String.intercalate ", " (sel.map IdxExpr.pretty) ++ "] " ++ fmtTarget t
  | .ppmRot neg ax e m _ _ r =>
      "ppmrot(" ++ (if neg then "-" else "") ++ "pi/2^" ++ e.pretty ++ ") " ++ fmtTarget ax
        ++ " with " ++ m.pretty ++ " magic states rounds=" ++ r.pretty

def indent (n : Nat) : String := String.mk (List.replicate (2 * n) ' ')

def QECProg.pretty (ind : Nat) : QECProg → String
  | .skip => indent ind ++ "skip"
  | .stmt s => indent ind ++ s.pretty
  | .seq a b => QECProg.pretty ind a ++ "\n" ++ QECProg.pretty ind b
  | .forRange v lo hi body =>
      indent ind ++ "for " ++ v ++ " in " ++ lo.pretty ++ " .. " ++ hi.pretty ++ ":\n"
        ++ QECProg.pretty (ind + 1) body
  -- ★ ONE LINE, whatever the callee holds — the printed size of a call is the parametricity
  --   claim made visible.
  | .call nm args =>
      indent ind ++ nm ++ "(" ++ String.intercalate ", " (args.map IdxExpr.pretty) ++ ")"

end FormalRV.QEC.Kernel
