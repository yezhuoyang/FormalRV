import FormalRV.QParam.GateLang
import FormalRV.PPM.Syntax.Program
import FormalRV.Descent.Parametric

/-!
# Abstract syntax of the parametric PPM language

This module is the home of the abstract syntax of QParamPPM, the parametric PPM program language one
layer below QParam. `QParamPPMAST` keeps the structure of `Circ` (sequence, branches, loops, embedding,
calls) and replaces its gate leaves by Pauli-product measurements, rotations (`RotSym` over factors
`PFactorS`), frames and magic-state preparations (`MagicSpecies`). It also defines the registers and
classical sites (`PReg`, `CReg`, `CSite`), capture-avoiding substitution (`QParamPPMAST.substE`), gadgets
and their environment (`PPMGadget`, `PPMGadgetEnv`), and the parsed file `QppmFile`.

Only the leaf alphabet differs from `Circ`: QParam's leaves are gates over wires, QParamPPM's are
chiefly Pauli-product measurements, rotations and frames, under the same structure (sequence, `ite`,
the `forRange` loops, `embed`, `call`), so a reader of a `.prog` can read a `.qppm`. Placement
differs in reach: a call carries a `MapExpr` as in `Circ`, but elaboration realises only `id()` and
`shift(e)` (which composes with the `embed` offset). Any other placement yields no events and is
counted by `QParamPPMAST.callRefusals`; there is no general placement function on `QParamPPMAST`
mirroring `Circ.place`.
-/

namespace FormalRV.QParamPPM

open FormalRV.Shor.Program.GateLang
open FormalRV.PPM.Prog (PKind)
open FormalRV.Descent (GateS)

/-! # The QParamPPM abstract syntax — its one and only home

THIS BLOCK USED TO LIVE IN `Descent/QParamPPM.lean`, AND THAT WAS THE STRUCTURAL DEFECT.
`QParamPPM/Ast.lean` imported `Descent.CoherentPPM` to obtain its OWN syntax, so the language
depended on a compiler lane -- which in turn imported `Descent.LowerRotN` (the rival `PPMProgN`
model) and `Descent.Parametric` (the rival `PPMSym` model), and re-declared a byte-identical copy
of `ExactShorPPM.lowerFlatN`.  A `.qppm` program could not be spoken about without dragging in two
other PPM encodings.

THE ARROW NOW POINTS THE RIGHT WAY: QParamPPM owns the language; a compiler IMPORTS it and
TARGETS it.  Nothing here mentions a compiler, a lowering, or a semantics.

`RotSym.eval : RotSym → RotN` DELIBERATELY DID NOT MOVE.  It converts a symbolic rotation into
`LowerRotN`'s ground `RotN` -- a BRIDGE to another model, not syntax of this one.  It stays in
`Descent/QParamPPM.lean` with the compiler that needs it. -/
/-! ## §1. The parametric IR.

`QParamPPMAST` is `PPMSym` (`Parametric.lean:40`) with four leaves added.  Its qubit indices are `GExpr`,
so it is the program's own indexing — nothing is evaluated at compile time. -/

/-- **WHICH REGISTER A SITE NAMES.**

THE REGISTER IS ON THE SITE, NOT ON THE OPERATION -- the same correction the system layer
already forced, and for the same reason.  T-injection's joint measurement `measure Z q[c] Z q[t] Z
anc[0]` touches a DATA qubit and a RESOURCE qubit in ONE Pauli product, so an op-level tag could not
say which was which.

AND IT IS LOAD-BEARING, NOT COSMETIC.  `RotSym.eval` adds a call's `@ shift(k)` offset to
EVERY factor index (`off + f.qubit.eval`).  Put the injection ancilla in the `q` space and any
gadget invoked under a shift moves its ancilla by `k` -- directly into another gadget's data.  An
`anc` site is IMMUNE to the offset: the resource register is not what a placement map places.

The classical side needs no such tag: `.meas q c` already offsets the qubit and NOT the
destination bit, so a record index is shift-immune today. -/
inductive PReg where
  | q      -- the program's own qubits: PLACED by `@ shift`
  | anc    -- resource qubits (magic-state injection sites): NOT placed
  deriving Repr, DecidableEq, Inhabited

def PReg.pretty : PReg → String
  | .q => "q" | .anc => "anc"

/-- The offset a placement map contributes to a site in this register.

A resource (`anc`) site is not placed by the caller's `@ shift`.  The ground factor type `PFactor`
has no register field, so the value returned here is the physical wire; with base `0` every
magic-state site would sit on the program's own qubit 0, and none of the 64 outcome branches of a
compiled `CX` would carry `CX`.  The resource register therefore has its own base above the data,
`ancBase`.

The default is `0` only so that call sites which cannot see a base (`RotSym.eval`, and the
`DictBridge` simp sets that unfold this) keep their meaning.  Every path that reaches a
`quarterRot`/`injectTRot` site passes a real base; a `.rot` node carrying an `anc` factor does
not, which is a remaining gap. -/
def PReg.offset (r : PReg) (off : Nat) (ancBase : Nat := 0) : Nat :=
  match r with | .q => off | .anc => ancBase

/-- **WHICH CLASSICAL REGISTER A BIT NAMES.**

THE PPM OUTCOME BITS ARE A REGISTER OF THEIR OWN -- the "extra bits to store classical
measurement results introduced to support PPM" the layer was asked for.  They are NOT the program's
records, and keeping them apart is what makes T-injection expressible INSIDE A GADGET at all: an
injection outcome placed in `c` would have to sit above the program's record width, and a gadget
body cannot see that width.  `m[0]` needs no such knowledge.

A record index is already immune to a call's `@ shift` (`.meas q c` offsets the qubit and NOT
the destination), so this split is about COLLISION, not placement. -/
inductive CReg where
  | c      -- the source program's own records
  | m      -- PPM measurement outcomes: injection, lattice surgery
  deriving Repr, DecidableEq, Inhabited

def CReg.pretty : CReg → String
  | .c => "c" | .m => "m"

/-- A classical bit: an index AND the register it lives in. -/
structure CSite where
  idx : GExpr
  reg : CReg := .c
  deriving Repr, DecidableEq

/-- A DELIBERATE COERCION, AND A NARROW ONE.  Every classical site that existed before the PPM
outcome register did means the SOURCE PROGRAM's records, so `.c` is the right default and this lets
the existing sites keep their spelling.  It does not fire the other way: an `m` bit must be written
out, because writing one by accident is the mistake worth catching. -/
instance : CoeHead GExpr CSite := ⟨fun e => ⟨e, .c⟩⟩

def CSite.pretty (s : CSite) : String := s.reg.pretty ++ "[" ++ s.idx.pretty ++ "]"

/-- **WHERE THE `m` REGISTER STARTS IN THE GROUND CLASSICAL SPACE.**

A PARAMETER-POINT BINDING, not a number invented here -- the same mechanism `ppmRot` already
uses for `tSynth`/`synthAnc`/`synthBits`.  The ground `PPMStmt` layer has ONE classical space, so
`m[i]` has to land somewhere definite, and the only honest source for that base is the program's
own record width, which is a `GExpr` over the program's parameters.

UNBOUND, THIS RETURNS 0 AND THE `m` BITS COLLIDE WITH THE RECORDS.  That is the
`supportsOf`-`.getD` defect shape and it is NOT defended by a default -- a wrong base is a wrong
base.  It is defended by `needsMBase`, which a consumer must check BEFORE grounding. -/
def mBaseOf (aenv : ArrEnv) : Nat :=
  match aenv.lookup "mBase" with | some f => f 0 | none => 0

def CSite.eval (env : VarEnv) (aenv : ArrEnv) (s : CSite) : Nat :=
  match s.reg with
  | .c => s.idx.eval env aenv
  | .m => mBaseOf aenv + s.idx.eval env aenv
def CSite.subst (σ : List (String × GExpr)) (s : CSite) : CSite := ⟨s.idx.subst σ, s.reg⟩

/-- A symbolic Pauli factor: the qubit index is an EXPRESSION, and it NAMES ITS REGISTER. -/
structure PFactorS where
  qubit : GExpr
  kind  : PKind
  reg   : PReg := .q
  deriving Repr, DecidableEq

/-- A symbolic depth-parametric rotation `e^{∓i(π/2^exp)·axis}`.  Mirrors `RotN`
(`AngleDepth.lean:177`) with `exp` and the qubit indices symbolic. -/
structure RotSym where
  neg  : Bool
  exp  : GExpr
  axis : List PFactorS
  deriving Repr, DecidableEq

/-- **WHICH RESOURCE STATE A `prepMagic` DRAWS.**

Clifford gates are free at this layer; `T` and `CCZ` are NOT, and the distinction is the whole
reason a magic state is a first-class instruction rather than an accounting note.  A program that
uses `T` without naming where the state came from cannot be charged for it.

**AND ONE MEMBER IS DELIBERATELY NOT MAGIC.**  `yState` is the `+1` eigenstate of `Y`, which is
a STABILISER state: a Clifford makes one from `|0>`, no factory is involved, and charging for it
would inflate every `T` count in the corpus.  It lives here anyway because the INSTRUCTION that
supplies a resource state to a measurement gadget is the same instruction whatever the state is,
and splitting it would duplicate the wire plumbing, the `prepare` production and the renderer for
no gain.  THE COST DISCRIMINATION IS THEREFORE ON THE SPECIES, NOT ON THE CONSTRUCTOR --
`isMagic` below is the single place that decides, and `magicCountRaw` / `countsWith` both route
through it.  Anything that pattern-matches `.prepMagic _ _` and charges 1 is WRONG. -/
inductive MagicSpecies where
  | tState
  | cczState
  /-- **`|Y+>` -- THE π/4 GADGET'S RESOURCE.**  APPENDED AT THE END OF THE INDUCTIVE, NEVER IN
  THE MIDDLE: inserting a constructor shifts the indices of everything after it and a module
  compiled against the older inductive then MISREADS one constructor as its neighbour.

  WHY IT HAD TO EXIST.  `injectT`'s π/4 arm used to emit a `frameC`, which the ground lowering
  DELETES; the replacement is a measurement gadget, and that gadget consumes a `|Y+>` ancilla.
  Validated `.recycle_design/validate_ppm_quarter_arm.py` §A: with `|0>` the block is right on
  4/28 branches, with `|+>` 8/32, with `|Y->` 8/32, with `|Y+>` **32/32**.  The state is not a
  free choice; it is what makes the gadget the rotation it claims to be.

  NOT COUNTED BY `magicCount` -- see `isMagic`. -/
  | yState
  deriving DecidableEq, Repr, Inhabited

def MagicSpecies.pretty : MagicSpecies → String
  | .tState   => "|T>"
  | .cczState => "|CCZ>"
  | .yState   => "|Y+>"

/-- **IS THIS SPECIES A DISTILLED RESOURCE, i.e. does it cost anything?**

`|Y+>` is a stabiliser state and answers `false`; `|T>` and `|CCZ>` answer `true`.  Written as
an explicit match rather than `!= .yState` so that a species added later has to be classified
rather than defaulting into "free". -/
def MagicSpecies.isMagic : MagicSpecies → Bool
  | .tState   => true
  | .cczState => true
  | .yState   => false

/-- **THE PARAMETRIC PPM PROGRAM, COHERENT FRAGMENT.**  Loops stay loops; `m` stays `m`. -/
inductive QParamPPMAST where
  /-- A reversible leaf: `X` / `CX` / `CCX`, via `gateRots`. -/
  | gate         (g : GateS)
  /-- A rotation leaf, at symbolic depth. -/
  | rot          (r : RotSym)
  /-- `c<dst> = Measure Z[q]` — `q` is the wire, `c` the SOURCE program's classical bit. -/
  | meas         (q c : GExpr)
  /-- Everything in `body`, gated on the source program's classical bit `c`. -/
  | cond         (c : CSite) (body : QParamPPMAST)
  | nop
  | app          (a b : QParamPPMAST)
  | embed        (off : GExpr) (body : QParamPPMAST)
  | ite          (cond : GPred) (thenB elseB : QParamPPMAST)
  | forRange     (loopVar : String) (lo hi : GExpr) (body : QParamPPMAST)
  | forRangeH    (loopVar : String) (lo hi : GExpr) (body : QParamPPMAST)
  | forRangeDown (loopVar : String) (hi : GExpr) (body : QParamPPMAST)
  /-- A Pauli-product measurement — `measure Z[a]Z[b] -> c[e]`.  `meas` above measures one wire
  in Z, which is what `Circ.measure` compiles to; a product is what lattice surgery performs and
  what `PPMStmt.measure` takes, so this is the parametric form of the ground layer's principal
  leaf. -/
  | measP (P : List PFactorS) (dst : CSite)
  /-- A Pauli-frame update — `frame X[q]`.  Classical bookkeeping, zero physical operations, and
  `PPMStmt.frame`'s parametric counterpart. -/
  | frameP (P : List PFactorS)
  /-- A gadget call.

  It lets a `.prog` descend without being inlined first, which would be fuel-bounded and would
  destroy the loop and gadget structure the layer keeps.  `Circ` carries
  `.call nm args (m : MapExpr)`; this mirrors it so `Circ.toQParamPPMAST` maps `.call → .call`
  structure-preservingly.

  The placement `m` is realised at elaboration, not here — see `events`. -/
  | call (nm : String) (args : List GExpr) (m : MapExpr)
  /-- Prepare a distilled magic state on wire `dst`.

  PPM over Clifford operations is efficiently simulable; the non-Clifford power enters only by
  consuming a distilled state, and this node says where one comes from.  A `T` that appears
  without a `prepMagic` before it is a `T` nobody paid for.

  Constructors are appended at the end of the inductive, never in the middle: inserting one shifts
  the indices of everything after it, and a module compiled against the older inductive then reads
  one constructor as its neighbour (for example `.record` as `.useT`). -/
  | prepMagic (sp : MagicSpecies) (dst : GExpr)
  /-- A rotation whose angle is a parameter, with its cost declared.

  A rotation by `pi/2^k` with symbolic `k` has no fixed Clifford+T decomposition: the T-count
  depends on `k`, so no fixed gadget can stand for it.  A fixed angle compiles to a definite
  Clifford+T sequence with a known error, so only the parametric case needs this node.

  The instruction names its resource instead of carrying its circuit, and it names ranges, not
  counts.  `anc[lo,hi)` and `c[lo,hi)` say which ancilla qubits and which classical bits this
  rotation uses, in the same half-open form `.qec` writes for `alloc anc[0,5)` and `-> c[0,48)`.
  A count cannot tell whether two rotations in the same loop body land on the same ancillas; the
  collision a schedule avoids is a statement about ranges.  The gate count is left out because it
  follows from the angle and the magic count; the sites do not.

  The fields are the program's claim, not this file's derivation.  Nothing here computes a
  synthesis cost; a synthesis policy (Ross-Selinger, an exact ladder, a truncation) belongs to
  whatever produces the program, and the spec layer holds the listing to what it wrote.

  `neg` is the rotation's direction, the same bit `RotSym.neg` carries: `neg = true` is the
  adjoint of the `neg = false` rotation, and `ppmRotSynth` copies it across verbatim.  `rzRotSym`
  sets `neg := true`, so without this field a parametric `Rz` would compile to its adjoint.  It
  carries no index and is never substituted — `substE` below re-emits it unchanged.

  It has no default (`(neg : Bool := false)`): with one, both producers would keep elaborating
  while only the match arms errored, and the sign could still be dropped.  Arity forces a producer
  to state it. -/
  | ppmRot (neg : Bool) (axis : List PFactorS) (exp : GExpr) (magic : GExpr)
           (ancLo ancHi : GExpr) (cLo cHi : GExpr)
  /-- A Clifford frame update — `frame(pi/2^2) Z q[0]`.

  PPM has no rotation instruction.  The only physical operation is a joint Pauli measurement; a
  Clifford is never executed, it is commuted into the frame, which is why Litinski calls Clifford
  gates free.  Writing `rot Z q[i] by pi/2^2` would present an S-type Clifford as though the
  hardware had an instruction for it.

  `frameP` carries a Pauli frame update; this carries a Clifford one, and they are different
  groups, so they are different instructions rather than one with a flag.  Zero physical
  operations either way.

  It reuses `RotSym` so the SIGN survives: `P_{-π/4}` and `P_{π/4}` are different frame
  updates, and 380 of the corpus's 1032 S-type rotations are negative. -/
  | frameC (r : RotSym)
  /-- **A RECORD PARITY** — `parity m[d] <- ⊕ v < n . (c[src(v)] ∧ cond(v))`
  (`docs/design/RECORD_PARITY_GUARD.md` §4).  APPENDED AT THE END, as every constructor here is.

  A CLASSICAL step: it reads the records `src(v)` for the `v < n` with `cond(v)` and writes their
  XOR to the fresh record `dst`.  No quantum operation, no measurement, no preparation — its
  resource and noise counts are zero, and `.cond dst body` after it is an ordinary guard.  `v` is
  bound in `src` and `cond` only; `dst` is outside it.  This is what `Circ.cifPar` compiles to. -/
  | parityC (v : String) (n : GExpr) (src : CSite) (cond : GPred) (dst : CSite)
  /-- **AN AUTO-CORRECTED `|CCZ⟩` STATE** — `prepare |AutoCCZ> -> anc[a]`
  (`docs/design/CCZ_SELECTION_PASS.md` §8.3; Gidney & Fowler 2019).  APPENDED AT THE END.

  It claims NINE resource sites `a, …, a+8`: `a, a+1, a+2` hold the `|CCZ⟩` state `x, y, z`, and
  the pairs `(a+3, a+4)`, `(a+5, a+6)`, `(a+7, a+8)` are the routing pairs of the three possible
  `CZ` fix-ups, each prepared as `CZ|++⟩` and CNOT-linked from two state qubits.  It is ONE
  distilled resource (one magic state in every counter, like `|CCZ⟩`), not seven `T`.

  A CONSTRUCTOR, NOT A `MagicSpecies`: several consumers test `sp = .cczState` to decide a site
  count, and a new species would fall through those tests with the wrong count.  A constructor
  makes every match handle it. -/
  | prepAutoCcz (a : GExpr)
  /-- **THE NEGATED GUARD** — `when !c:` (`CCZ_SELECTION_PASS.md` §8.3).  APPENDED AT THE END.

  Everything in `body`, gated on the record `c` being `0`.  Ground meaning with existing `Circ`
  steps only: `X w; cif w body; X w` on the record wire `w`.  Side condition (checked by the
  located admission, not here): `body` neither reads nor writes `c`. -/
  | condNot (c : CSite) (body : QParamPPMAST)
  deriving Repr, DecidableEq

/-- Every scalar name, including nested binders, which an alpha-renaming must avoid. -/
def QParamPPMAST.scalarNames : QParamPPMAST → List String
  | .nop => []
  | .gate .I => []
  | .gate (.X q) => q.freeVars []
  | .gate (.CX a b) => a.freeVars [] ++ b.freeVars []
  | .gate (.CCX a b c) => a.freeVars [] ++ b.freeVars [] ++ c.freeVars []
  | .rot r | .frameC r =>
      r.exp.freeVars [] ++ r.axis.flatMap (fun f ↦ f.qubit.freeVars [])
  | .meas q c => q.freeVars [] ++ c.freeVars []
  | .measP ps dst => ps.flatMap (fun f ↦ f.qubit.freeVars []) ++ dst.idx.freeVars []
  | .frameP ps => ps.flatMap (fun f ↦ f.qubit.freeVars [])
  | .cond c b => c.idx.freeVars [] ++ b.scalarNames
  | .app a b => a.scalarNames ++ b.scalarNames
  | .embed o b => o.freeVars [] ++ b.scalarNames
  | .ite p a b => p.freeVars [] ++ a.scalarNames ++ b.scalarNames
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      v :: (lo.freeVars [] ++ hi.freeVars [] ++ b.scalarNames)
  | .forRangeDown v hi b => v :: (hi.freeVars [] ++ b.scalarNames)
  | .call _ args m => args.flatMap (fun e ↦ e.freeVars []) ++ m.freeVars []
  | .prepMagic _ dst => dst.freeVars []
  | .ppmRot _ ps e m al ah cl ch =>
      ps.flatMap (fun f ↦ f.qubit.freeVars []) ++
        [e, m, al, ah, cl, ch].flatMap (fun x ↦ x.freeVars [])
  | .parityC v n s q d =>
      v :: (n.freeVars [] ++ s.idx.freeVars [] ++ q.freeVars [] ++ d.idx.freeVars [])
  | .prepAutoCcz a => a.freeVars []
  | .condNot c b => c.idx.freeVars [] ++ b.scalarNames

/-- An identifier strictly longer than every forbidden name. -/
def QParamPPMAST.freshScalar (avoid : List String) : String :=
  String.ofList (List.replicate
    (avoid.foldr (fun s n ↦ max s.toList.length n) 0 + 1) '_')

/-- Entering a loop shadows its formal parameter and protects free caller arguments.
The extra substitution entry renames precisely the occurrences bound by this loop;
an inner loop with the same original name shadows that entry in turn. -/
def QParamPPMAST.underBinder (σ : List (String × GExpr)) (v : String)
    (body : QParamPPMAST) (avoid : List String := []) : String × List (String × GExpr) :=
  let active := σ.filter (fun p ↦ p.1 != v)
  let rhs := avoid ++ active.flatMap (fun p ↦ p.2.freeVars [])
  if rhs.contains v then
    let fresh := freshScalar (v :: (body.scalarNames ++ active.map Prod.fst ++ rhs))
    (fresh, (v, .var fresh) :: active)
  else (v, active)

/-- Symbolic substitution with additional names that enclosing placement expressions use.
Those names remain free when the allocator distributes placement through a loop. -/
def QParamPPMAST.substEWithAvoid (avoid : List String) (σ : List (String × GExpr)) :
    QParamPPMAST → QParamPPMAST
  | .nop            => .nop
  | .gate g         => .gate (match g with
                              | .I => .I
                              | .X q => .X (q.subst σ)
                              | .CX a b => .CX (a.subst σ) (b.subst σ)
                              | .CCX a b c => .CCX (a.subst σ) (b.subst σ) (c.subst σ))
  | .rot r          => .rot ⟨r.neg, r.exp.subst σ, r.axis.map (fun f => ⟨f.qubit.subst σ, f.kind, f.reg⟩)⟩
  | .meas q c       => .meas (q.subst σ) (c.subst σ)
  | .measP P d      => .measP (P.map (fun f => ⟨f.qubit.subst σ, f.kind, f.reg⟩)) (d.subst σ)
  | .frameP P       => .frameP (P.map (fun f => ⟨f.qubit.subst σ, f.kind, f.reg⟩))
  | .frameC r       => .frameC ⟨r.neg, r.exp.subst σ,
                                r.axis.map (fun f => ⟨f.qubit.subst σ, f.kind, f.reg⟩)⟩
  | .cond c b       => .cond (c.subst σ) (QParamPPMAST.substEWithAvoid avoid σ b)
  | .app a b        => .app (QParamPPMAST.substEWithAvoid avoid σ a)
                            (QParamPPMAST.substEWithAvoid avoid σ b)
  | .embed o b      => .embed (o.subst σ) (QParamPPMAST.substEWithAvoid avoid σ b)
  -- **THE PREDICATE IS SUBSTITUTED TOO, AND IT WAS NOT.**  This arm read `.ite p …`, leaving
  -- the guard in terms of the CALLEE'S FORMALS while the body around it had been rewritten to the
  -- caller's arguments.  `eventsIn` then evaluated that guard in the CALLER's environment, so a
  -- compile-time `if` inside a gadget branched on whatever the caller happened to bind to a name
  -- the callee owns — wrong whenever it terminates, and NON-TERMINATING when it does not:
  -- `Lookup.prog`'s `unaryQROMSegCoh` is self-recursive under `if d != 0`, and with `d` never
  -- decreasing the expansion ran forever (measured: no result at a 2,000,000-frame stack).
  -- `Circ.substE` has always done this correctly (`.ite (p.subst σ) …`); the PPM copy dropped it.
  | .ite p x y      => .ite (p.subst σ) (QParamPPMAST.substEWithAvoid avoid σ x)
                            (QParamPPMAST.substEWithAvoid avoid σ y)
  | .forRange v l h b =>
      let (v', σ') := QParamPPMAST.underBinder σ v b avoid
      .forRange v' (l.subst σ) (h.subst σ) (QParamPPMAST.substEWithAvoid avoid σ' b)
  | .forRangeH v l h b =>
      let (v', σ') := QParamPPMAST.underBinder σ v b avoid
      .forRangeH v' (l.subst σ) (h.subst σ) (QParamPPMAST.substEWithAvoid avoid σ' b)
  | .forRangeDown v h b =>
      let (v', σ') := QParamPPMAST.underBinder σ v b avoid
      .forRangeDown v' (h.subst σ) (QParamPPMAST.substEWithAvoid avoid σ' b)
  | .call nm as m   => .call nm (as.map (fun a => a.subst σ)) (m.subst σ)
  | .prepMagic sp d => .prepMagic sp (d.subst σ)
  -- `ng` IS RE-EMITTED VERBATIM.  A sign carries no index, so substituting it is meaningless
  --   — but DROPPING it here would re-run R1 inside the compiler, which inlines gadget calls
  --   through this very function, and no pin in the tree would see it.
  | .ppmRot ng ax e m al ah cl ch =>
      .ppmRot ng (ax.map (fun f => ⟨f.qubit.subst σ, f.kind, f.reg⟩)) (e.subst σ) (m.subst σ)
        (al.subst σ) (ah.subst σ) (cl.subst σ) (ch.subst σ)
  -- the parity's binder scopes the source site and the predicate, exactly as a loop binder
  --   scopes its body — renamed through `underBinder` on capture.  The count and the destination
  --   are outside it.
  | .parityC v n s q d =>
      let (v', σ') := QParamPPMAST.underBinder σ v (.ite q (.cond s .nop) .nop) avoid
      .parityC v' (n.subst σ) (s.subst σ') (q.subst σ') (d.subst σ)
  -- the nine-site preparation substitutes its base exactly as `prepMagic` does
  | .prepAutoCcz a  => .prepAutoCcz (a.subst σ)
  | .condNot c b    => .condNot (c.subst σ) (QParamPPMAST.substEWithAvoid avoid σ b)

/-- **SUBSTITUTE A GADGET'S PARAMETERS.**  Phase L0: inlining a `call` means replacing the
callee's parameter names by the caller's argument expressions, everywhere an index appears. -/
def QParamPPMAST.substE (σ : List (String × GExpr)) (p : QParamPPMAST) : QParamPPMAST :=
  p.substEWithAvoid [] σ

/-- Keep an enclosing placement's scalar names free when allocation enters nested loops. -/
def QParamPPMAST.embedHygienic (off : GExpr) (body : QParamPPMAST) : QParamPPMAST :=
  .embed off (body.substEWithAvoid (off.freeVars []) [])

/-- A PPM gadget definition — the parametric analogue of `GadgetDef`. -/
structure PPMGadget where
  name   : String
  params : List String
  body   : QParamPPMAST

/-- The gadget environment a `.qppm` program is elaborated against. -/
abbrev PPMGadgetEnv := List PPMGadget

/-- Right-nested sequencing of a list of blocks. -/
def QParamPPMAST.seqAll : List QParamPPMAST → QParamPPMAST
  | []      => .nop
  | [p]     => p
  | p :: ps => .app p (QParamPPMAST.seqAll ps)


/-- The AST of a QParamPPM program is `QParamPPMAST`, defined above. `Body` is the name the
parser, the renderer and the spec layer use. -/
abbrev Body := QParamPPMAST

/-- A parsed `.qppm` file.

Mirrors `QParamSpec.Parser.ProgFile` field for field where the two languages agree, so a reader
moving between the layers meets the same record. -/
structure QppmFile where
  /-- `params n, a, rec` — the symbolic parameters. -/
  params  : List String := []
  /-- **THE `amps` NAMES THE ARTIFACT DECLARES** — e.g. `amps α`.
  **WITHOUT THIS FIELD EVERY SPEC CITING AN AMPLITUDE IS VACUOUS, AND SILENTLY SO.**
  `SExpr.evalF`'s `.app` arm is `| none => 0`, so `ensures {{ Σ x . α(x) * … }}` over an artifact
  that cannot resolve `α` denotes the **ZERO VECTOR** — no error, no warning, and every TEXT gate
  still byte-green.  Measured before the table was carried: 65 of 126 transferred triples had an
  unresolved name, including all 8 of `Grover`'s. -/
  amps    : List String := []
  /-- **THE `define` TABLE, AS THE RAW LINES ON DISK** — the other half of what a spec MEANS.
  Kept as TEXT for the same reason `specs` is: folding it and re-printing would need a `Defn`
  printer agreeing with the reader exactly, a round-trip this corpus has been bitten by nine times.
  `QParamSpecPPM.SpecParse.envOf` folds them; this only carries.
  CONTINUATIONS INCLUDED — a `define` body may wrap onto an indented next line (`Grover`'s
  `grvAmp` does), and taking only the `define` line would truncate the body into a DIFFERENT,
  well-formed expression. -/
  defines : List String := []
  /-- `program[q: …, c: …]` — declared qubit and classical widths. -/
  qubits  : GExpr := .lit 0
  cwidth  : GExpr := .lit 0
  /-- PHASE L0: the file's `gadget` blocks.  Before `QParamPPMAST` gained `call` this field could not
  have existed -- a gadget had nowhere to be called FROM. -/
  gadgets : List PPMGadget := []
  /-- The program itself. -/
  prog    : Body := .nop
  /-- The `spec` block's `requires` line, if present (QParamSpecPPM owns its meaning). -/
  requires? : Option String := none
  /-- The `spec` block's `resource` line, as key/value text (QParamSpecPPM parses it). -/
  resource? : Option (List (String × String)) := none
  /-- **ONE SPEC PER UNIT -- the gadgets AND the program, exactly as `.prog` has.**

  `Grover.prog` carries EIGHT `spec` blocks, one per gadget; the `.qppm` carried one, about the
  program, and it stated resource only.  A gadget with no spec is a gadget nothing can be held to.

  STORED AS THE BLOCK'S LINES, not as parsed structure -- the same split this reader already
  makes for the program's spec: *"the program reader must not know what a `resource` key MEANS --
  that is the spec language's job"*.  QParamSpecPPM interprets; this only carries. -/
  specs   : List (String × List String) := []

instance : Inhabited QppmFile := ⟨{}⟩

end FormalRV.QParamPPM
