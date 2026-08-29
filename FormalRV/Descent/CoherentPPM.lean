/-
  FormalRV.Descent.CoherentPPM
  ════════════════════════════════════════════════════════════════════════════════════════════════
  **★★★★★★ THE PARAMETRIC `Circ → PPM` COMPILER FOR THE *COHERENT* FRAGMENT.**

  `Descent/Parametric.lean` compiles a `Circ` to a parametric PPM program — but only the
  **reversible** fragment.  `Circ.toPPMSym` returns `none` on FIVE constructors:

      | .H _ | .Rz _ _ | .measure _ _ | .cif _ _ | .call _ _ | .prim _ _ | .inv _ | .ctrl _ _ => none

  That is exactly why the shipped PPM listings are of `shorArith` — the modular multiplier with the
  QPE wrapper REMOVED — and not of a Shor program.  A COHERENT-QFT program is made of precisely the
  refused constructors: `Circ.cphase a b k = .ctrl a (.Rz b k)` is the QFT rung, `H` opens and closes
  every ladder, and `mz`/`mzRecord` are `.measure` + `.cif`.

  This module lifts that restriction.  It compiles

      X, CX, CCX, H, Rz, ctrl _ (Rz _ _)  [= cphase],  measure, cif, embed, ite, seq, forRange*

  to a parametric PPM program, **structure-preserving**: loops stay loops, parameters stay
  parameters, and the printed program's size is independent of every parameter.  This is the same
  discipline `METHOD.md` §1.1 states as the rule — *a compiler between parametric languages maps AST
  to AST; parameters are consumed by the elaborator*.

  ## ★★★★★ THE FOUR NEW LOWERING RULES, EACH ANCHORED TO AN OBJECT THAT WAS ALREADY VALIDATED

  Nothing here invents a rotation recipe.  Every leaf is delegated:

  | `Circ` leaf            | rotations                                   | source, already proved |
  |------------------------|---------------------------------------------|------------------------|
  | `X/CX/CCX`             | `gateRots`                                  | `PauliRotation/Compiler/GateBridge.lean:52` |
  | `H q`                  | `hRots q` (3 × π/4)                         | `ExactQFTInPPM.lean:157` |
  | `Rz q k`               | ONE `Z[q]` at depth `k+1`, sign `−`         | §1 below, derived + `#guard`ed |
  | `ctrl a (Rz b k)`      | `cpRungRots k a b` (3 × depth `k+2`)        | `ExactQFTInPPM.lean:139`, `denoteSeq_cpRungRots` |

  ⚠ **THE `Rz` DEPTH IS `k+1`, NOT `k`, AND THE SIGN IS NEGATIVE.**  `Circ.Rz q k` is
  `diag(1, e^{−iπ/2^k})` (`GateLang.lean:154`).  Writing `x = (1−z)/2`,

      diag(1, e^{iλx}) = e^{iλ/2} · e^{−i(λ/2)·Z}    with λ = −π/2^k,

  so `θ = λ/2 = −π/2^(k+1)`: `neg := true`, `exp := k+1`.  This is the SAME convention collision
  `ExactQFTInPPM` §A isolates as `quarter_angle` one level up (the cphase rung sits at `k+2`, not
  `k+1`, because it carries TWO bit-variables).  Both are `#guard`ed numerically in §2 against
  `Float` evaluations of the diagonal, WITH adjacent-depth negative controls, because a factor-2
  error here is invisible to every structural check.

  ## ★★★★ CONDITIONAL BLOCKS (`cif`) — AND WHY THEY ARE NOT FREE

  A `cif c body` whose body is a Pauli is a **Pauli-frame update** and costs nothing.  A `cif` whose
  body is a CLIFFORD is not: it must actually run.  In the measured-uncompute idiom GE2021 uses,
  BOTH occur — `Circ.mz q = measure q ; cif q (X q)` is the free kind, while Gidney's measured adder
  emits `cif c (H;CX;H;X)` (a conditional `CZ` and an `X`), which is not.

  `condStmt` transforms an already-lowered block so that every statement fires only when the selector
  slot is set.  Each arm is forced, not chosen:

  * `frame P`               ↦ `correct [s] P []`
  * `correct par thn els`   ↦ `correctQ (par.map ([s, ·])) thn els`
      — because `s ∧ (⊕ᵢ cᵢ) = ⊕ᵢ (s ∧ cᵢ)`; AND distributes over XOR, which is why `correctQ`'s
        monomial form is exactly expressive enough and no new statement kind is needed.
  * `measure dst P`         ↦ `measureSel [s] dst P [Z[flag]]`
      — `condBlock` (`LowerRotN.lean:162`) already uses this idiom: when the selector is 0 the block
        measures `Z` on a `|0⟩` flag, which is DETERMINISTIC, so the bound outcome is forced to 0 and
        every downstream `correct` is inert.  ⚠ `measureSel`'s well-formedness REFUSES an empty else
        branch (`Program.lean:130`), so "measure the identity" is not expressible and the flag is
        not decoration.
  * `measureSel sel dst Pt Pe` ↦ `measureSel2 [s] sel dst Z[flag] Z[flag] Pe Pt`
  * `useT` / `useCCZ`       ↦ **kept**, unconditionally.

  ⚠ **THE LAST ARM IS A DELIBERATE OVER-COUNT AND IT IS THE HONEST DIRECTION.**  A magic state that
  a branch may or may not consume is still *requested* from the factory before the branch is known,
  because the factory latency exceeds the classical decision. Charging it always over-counts magic in
  the branch-not-taken case and never under-counts.  It does not fire for GE2021: §4 measures that
  every `cif` body in that program is Clifford, so no `useT` is ever conditioned.

  * `measureSel2` under a `cif` would need THREE selectors and is REFUSED (`none`).  §4 measures that
    GE2021 never produces one — its `cif` bodies bottom out at depth 2 — so the refusal is a real
    guard on a case that does not arise rather than a silent truncation.

  ## ⚠ WHAT THIS MODULE DOES NOT DO

  * **No semantic theorem.**  `PPMSym`'s `sqAt` commuting square is not re-proved here; §3 gives the
    NUMERIC counterpart (`toQParamPPMAST` agrees with `Circ.toPPMSym`'s elaboration on the reversible
    fragment, at four parameter tuples), which is what the owner asked for at this stage.  The
    rotation-level denotations it delegates to (`denoteSeq_cpRungRots`, `lowerGate_denote`,
    `lowerRotN`'s cascade) ARE proved, in their own modules.
  * **No `.call` / `.prim` / `.inv` / general `.ctrl`.**  A program must be `Circ.instantiate`d
    first.  General quantum control over a non-`Rz` body is refused rather than mediated by an
    ancilla (`PPMCompile.lean` §5 does that for the reversible fragment) — GE2021 has none.
  * `deepMagicDepths` — a depth-`e ≥ 4` rotation consumes magic states that are NOT `|T⟩`.
    `lowerRotN` emits the cascade and `LowerRotN.deepMagicDepths` names their depths; **nothing in
    this repo prices them.**  §4's census reports how many the program needs, which is the number
    that obligation is about.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Descent.LowerRotN
import FormalRV.Descent.ExactQFTInPPM
import FormalRV.Descent.Parametric

namespace FormalRV.Descent.CoherentPPM

open FormalRV.PauliRotation
open FormalRV.PPM.Prog
open FormalRV.Resource
open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.AngleDepth
open FormalRV.Descent.LowerRotN
open FormalRV.Descent.ExactQFTInPPM
open FormalRV.Descent (GateS PPMSym)
open FormalRV.Framework (Gate)

set_option autoImplicit false

/-! ## §1. The parametric IR.

`QParamPPMAST` is `PPMSym` (`Parametric.lean:40`) with four leaves added.  Its qubit indices are `GExpr`,
so it is the program's own indexing — nothing is evaluated at compile time. -/

/-- **WHICH REGISTER A SITE NAMES.**

★★ THE REGISTER IS ON THE SITE, NOT ON THE OPERATION -- the same correction the system layer
already forced, and for the same reason.  T-injection's joint measurement `measure Z q[c] Z q[t] Z
anc[0]` touches a DATA qubit and a RESOURCE qubit in ONE Pauli product, so an op-level tag could not
say which was which.

⚠⚠ AND IT IS LOAD-BEARING, NOT COSMETIC.  `RotSym.eval` adds a call's `@ shift(k)` offset to
EVERY factor index (`off + f.qubit.eval`).  Put the injection ancilla in the `q` space and any
gadget invoked under a shift moves its ancilla by `k` -- directly into another gadget's data.  An
`anc` site is IMMUNE to the offset: the resource register is not what a placement map places.

★ The classical side needs no such tag: `.meas q c` already offsets the qubit and NOT the
destination bit, so a record index is shift-immune today. -/
inductive PReg where
  | q      -- the program's own qubits: PLACED by `@ shift`
  | anc    -- resource qubits (magic-state injection sites): NOT placed
  deriving Repr, DecidableEq, Inhabited

def PReg.pretty : PReg → String
  | .q => "q" | .anc => "anc"

/-- ★ THE OFFSET A PLACEMENT MAP CONTRIBUTES TO A SITE IN THIS REGISTER.  `anc` discards it. -/
def PReg.offset (r : PReg) (off : Nat) : Nat :=
  match r with | .q => off | .anc => 0

/-- **WHICH CLASSICAL REGISTER A BIT NAMES.**

★★ THE PPM OUTCOME BITS ARE A REGISTER OF THEIR OWN -- the "extra bits to store classical
measurement results introduced to support PPM" the layer was asked for.  They are NOT the program's
records, and keeping them apart is what makes T-injection expressible INSIDE A GADGET at all: an
injection outcome placed in `c` would have to sit above the program's record width, and a gadget
body cannot see that width.  `m[0]` needs no such knowledge.

⚠ A record index is already immune to a call's `@ shift` (`.meas q c` offsets the qubit and NOT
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

/-- ⚠ A DELIBERATE COERCION, AND A NARROW ONE.  Every classical site that existed before the PPM
outcome register did means the SOURCE PROGRAM's records, so `.c` is the right default and this lets
the existing sites keep their spelling.  It does not fire the other way: an `m` bit must be written
out, because writing one by accident is the mistake worth catching. -/
instance : CoeHead GExpr CSite := ⟨fun e => ⟨e, .c⟩⟩

def CSite.pretty (s : CSite) : String := s.reg.pretty ++ "[" ++ s.idx.pretty ++ "]"

/-- **WHERE THE `m` REGISTER STARTS IN THE GROUND CLASSICAL SPACE.**

★ A PARAMETER-POINT BINDING, not a number invented here -- the same mechanism `ppmRot` already
uses for `tSynth`/`synthAnc`/`synthBits`.  The ground `PPMStmt` layer has ONE classical space, so
`m[i]` has to land somewhere definite, and the only honest source for that base is the program's
own record width, which is a `GExpr` over the program's parameters.

⚠⚠ UNBOUND, THIS RETURNS 0 AND THE `m` BITS COLLIDE WITH THE RECORDS.  That is the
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

/-- **Instantiate one symbolic rotation at an offset — AND CANONICALISE ITS AXIS.**

⚠ **THE SORT IS LOAD-BEARING AND IT CANNOT LIVE IN THE PARAMETRIC LAYER.**  `PauliProduct`'s
canonical form is strictly increasing qubit indices (`sortedStrict`, `Program.lean:48`), and
`PPMStmt.wfAt` REFUSES anything else.  A symbolic axis cannot be sorted: `GExpr` indices are not
comparable until an environment exists.  This is `METHOD.md` §1.2 verbatim — *any operation in your
target that inspects a value must happen at elaboration* — and it is not hypothetical here: GE2021's
measured-uncompute emits `CZ(49, 42)`, control above target, so the unsorted form produced a program
whose 25 184th statement `PPMProg.wf` rejected.

Sorting is pure canonicalisation, not a rewrite: the factors of a sparse Pauli product act on
DISTINCT qubits, so they are tensor factors and commute. -/
def RotSym.eval (env : VarEnv) (aenv : ArrEnv) (off : Nat) (r : RotSym) : RotN :=
  ⟨r.neg, ⟨r.exp.eval env aenv⟩,
   (r.axis.map (fun f => (⟨f.reg.offset off + f.qubit.eval env aenv, f.kind⟩ : PFactor))).mergeSort
     (fun a b => a.qubit ≤ b.qubit)⟩

/-- **WHICH RESOURCE STATE A `prepMagic` DRAWS.**

⚠ Clifford gates are free at this layer; `T` and `CCZ` are NOT, and the distinction is the whole
reason a magic state is a first-class instruction rather than an accounting note.  A program that
uses `T` without naming where the state came from cannot be charged for it.

⚠⚠ **AND ONE MEMBER IS DELIBERATELY NOT MAGIC.**  `yState` is the `+1` eigenstate of `Y`, which is
a STABILISER state: a Clifford makes one from `|0>`, no factory is involved, and charging for it
would inflate every `T` count in the corpus.  It lives here anyway because the INSTRUCTION that
supplies a resource state to a measurement gadget is the same instruction whatever the state is,
and splitting it would duplicate the wire plumbing, the `prepare` production and the renderer for
no gain.  ★ THE COST DISCRIMINATION IS THEREFORE ON THE SPECIES, NOT ON THE CONSTRUCTOR --
`isMagic` below is the single place that decides, and `magicCountRaw` / `countsWith` both route
through it.  Anything that pattern-matches `.prepMagic _ _` and charges 1 is WRONG. -/
inductive MagicSpecies where
  | tState
  | cczState
  /-- **`|Y+>` -- THE π/4 GADGET'S RESOURCE.**  ⚠ APPENDED AT THE END OF THE INDUCTIVE, NEVER IN
  THE MIDDLE: inserting a constructor shifts the indices of everything after it and a module
  compiled against the older inductive then MISREADS one constructor as its neighbour.

  ★ WHY IT HAD TO EXIST.  `injectT`'s π/4 arm used to emit a `frameC`, which the ground lowering
  DELETES; the replacement is a measurement gadget, and that gadget consumes a `|Y+>` ancilla.
  Validated `.recycle_design/validate_ppm_quarter_arm.py` §A: with `|0>` the block is right on
  4/28 branches, with `|+>` 8/32, with `|Y->` 8/32, with `|Y+>` **32/32**.  The state is not a
  free choice; it is what makes the gadget the rotation it claims to be.

  ⚠ NOT COUNTED BY `magicCount` -- see `isMagic`. -/
  | yState
  deriving DecidableEq, Repr, Inhabited

def MagicSpecies.pretty : MagicSpecies → String
  | .tState   => "|T>"
  | .cczState => "|CCZ>"
  | .yState   => "|Y+>"

/-- **IS THIS SPECIES A DISTILLED RESOURCE, i.e. does it cost anything?**

⚠ `|Y+>` is a stabiliser state and answers `false`; `|T>` and `|CCZ>` answer `true`.  ★ Written as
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
  /-- **A PAULI-PRODUCT MEASUREMENT** — `measure Z[a]Z[b] -> c[e]`.  ⚠ ADDED 2026-08-22 for
  QParamPPM.  `meas` above measures ONE wire in Z, which is what `Circ.measure` compiles to; a
  product is what lattice surgery actually performs and what `PPMStmt.measure` has always taken.
  Without it the parametric layer could not express its own ground layer's principal leaf. -/
  | measP (P : List PFactorS) (dst : CSite)
  /-- **A PAULI-FRAME UPDATE** — `frame X[q]`.  ⚠ ADDED 2026-08-22.  Classical bookkeeping, ZERO
  physical operations, and `PPMStmt.frame`'s parametric counterpart. -/
  | frameP (P : List PFactorS)
  /-- **A GADGET CALL** — ★ PHASE L0 (`REFACTOR_PLAN_LOWER_LAYERS.md` §4).  ⚠ ADDED 2026-08-22.

  Without this the parametric PPM layer could not express a gadget at all, so every `.prog` had to
  be INLINED before it could descend — which is fuel-bounded and destroys the loop and gadget
  structure the layer exists to keep.  `Circ` carries `.call nm args (m : MapExpr)`; this mirrors it
  so `Circ.toQParamPPMAST` can map `.call → .call` structure-preservingly.

  ⚠ The placement `m` is realised at ELABORATION, not here — see `events`. -/
  | call (nm : String) (args : List GExpr) (m : MapExpr)
  /-- **PREPARE A DISTILLED MAGIC STATE** on wire `dst`.  ⚠ ADDED 2026-08-23.

  ★ THIS IS WHAT MAKES THE LAYER UNIVERSAL AND HONEST AT THE SAME TIME.  PPM over Clifford
  operations is efficiently simulable; the non-Clifford power enters ONLY by consuming a distilled
  state, and until now nothing in this IR said where one came from.  A `T` that appears without a
  `prepMagic` before it is a `T` nobody paid for.

  ⚠ APPENDED AT THE END OF THE INDUCTIVE, NEVER IN THE MIDDLE.  Inserting a constructor shifts the
  indices of everything after it, and a module compiled against the older inductive then MISREADS
  one constructor as its neighbour — this repo has been bitten by exactly that twice, most recently
  when `.record` was read as `.useT` and invented three magic states out of nothing. -/
  | prepMagic (sp : MagicSpecies) (dst : GExpr)
  /-- **A ROTATION WHOSE ANGLE IS A PARAMETER, WITH ITS COST DECLARED.**  ⚠ ADDED 2026-08-23.

  ★ THE PROBLEM THIS SOLVES.  A rotation by `pi/2^k` with SYMBOLIC `k` has no fixed Clifford+T
  decomposition: the T-count depends on `k`, so no fixed gadget can stand for it and emitting one
  would be a fabricated circuit.  A FIXED angle is different — that compiles to a definite
  Clifford+T sequence with a known error — so only the parametric case needs this node.

  ★★ SO THE INSTRUCTION NAMES ITS RESOURCE INSTEAD OF CARRYING ITS CIRCUIT — AND IT NAMES RANGES,
  NOT COUNTS.  `anc[lo,hi)` and `c[lo,hi)` say WHICH ancilla qubits and WHICH classical bits this
  rotation uses, in the same half-open form `.qec` writes for `alloc anc[0,5)` and `-> c[0,48)`.

  ⚠⚠ A COUNT IS NOT ENOUGH, and that is the whole reason this changed.  "4 ancillas" cannot tell
  you whether two rotations in the same loop body land on the SAME four ancillas — the collision a
  schedule has to avoid is a statement about ranges, and a number cannot express it.  The gate count
  is left OUT because it can be inferred from the angle and the magic count; the SITES cannot.

  ⚠⚠ THE FIELDS ARE THE PROGRAM'S CLAIM, NOT THIS FILE'S DERIVATION.  Nothing here computes a
  synthesis cost; a synthesis policy (Ross-Selinger, an exact ladder, a truncation) belongs to
  whatever produces the program, and the spec layer's job is to hold the listing to what it wrote.
  A number invented here would be a resource estimate with no source. -/
  | ppmRot (axis : List PFactorS) (exp : GExpr) (magic : GExpr)
           (ancLo ancHi : GExpr) (cLo cHi : GExpr)
  /-- **A CLIFFORD FRAME UPDATE** — `frame(pi/2^2) Z q[0]`.  ⚠⚠ ADDED 2026-08-23, AT THE END.

  ★★ PPM HAS NO ROTATION INSTRUCTION.  The only physical operation is a joint Pauli
  measurement; a Clifford is never EXECUTED, it is commuted into the frame, which is exactly why
  Litinski calls Clifford gates free.  Leaving `rot Z q[i] by pi/2^2` in the artifact wrote an
  S-type Clifford as though the hardware had an instruction for it.  It does not.

  ★ `frameP` carries a PAULI frame update; this carries a CLIFFORD one, and they are different
  groups, so they are different instructions rather than one with a flag.  Zero physical
  operations either way.

  ⚠ It reuses `RotSym` so the SIGN survives: `P_{-π/4}` and `P_{π/4}` are different frame
  updates, and 380 of the corpus's 1032 S-type rotations are negative. -/
  | frameC (r : RotSym)
  deriving Repr, DecidableEq

/-- **SUBSTITUTE A GADGET'S PARAMETERS.**  ⚠ Phase L0: inlining a `call` means replacing the
callee's parameter names by the caller's argument expressions, everywhere an index appears. -/
def QParamPPMAST.substE (σ : List (String × GExpr)) : QParamPPMAST → QParamPPMAST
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
  | .cond c b       => .cond (c.subst σ) (QParamPPMAST.substE σ b)
  | .app a b        => .app (QParamPPMAST.substE σ a) (QParamPPMAST.substE σ b)
  | .embed o b      => .embed (o.subst σ) (QParamPPMAST.substE σ b)
  -- ⚠⚠ **THE PREDICATE IS SUBSTITUTED TOO, AND IT WAS NOT.**  This arm read `.ite p …`, leaving
  -- the guard in terms of the CALLEE'S FORMALS while the body around it had been rewritten to the
  -- caller's arguments.  `eventsIn` then evaluated that guard in the CALLER's environment, so a
  -- compile-time `if` inside a gadget branched on whatever the caller happened to bind to a name
  -- the callee owns — wrong whenever it terminates, and NON-TERMINATING when it does not:
  -- `40_Lookup.prog`'s `unaryQROMSegCoh` is self-recursive under `if d != 0`, and with `d` never
  -- decreasing the expansion ran forever (measured: no result at a 2,000,000-frame stack).
  -- `Circ.substE` has always done this correctly (`.ite (p.subst σ) …`); the PPM copy dropped it.
  | .ite p x y      => .ite (p.subst σ) (QParamPPMAST.substE σ x) (QParamPPMAST.substE σ y)
  | .forRange v l h b     => .forRange v (l.subst σ) (h.subst σ) (QParamPPMAST.substE σ b)
  | .forRangeH v l h b    => .forRangeH v (l.subst σ) (h.subst σ) (QParamPPMAST.substE σ b)
  | .forRangeDown v h b   => .forRangeDown v (h.subst σ) (QParamPPMAST.substE σ b)
  | .call nm as m   => .call nm (as.map (fun a => a.subst σ)) m
  | .prepMagic sp d => .prepMagic sp (d.subst σ)
  | .ppmRot ax e m al ah cl ch =>
      .ppmRot (ax.map (fun f => ⟨f.qubit.subst σ, f.kind, f.reg⟩)) (e.subst σ) (m.subst σ)
        (al.subst σ) (ah.subst σ) (cl.subst σ) (ch.subst σ)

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

/-! ### The four leaf recipes, as symbolic rotations. -/

/-- `Rz q k` = `diag(1, e^{−iπ/2^k})` — ONE `Z[q]` rotation at depth `k+1`, sign negative.
See the module header for the derivation; §2 checks it numerically. -/
def rzRotSym (q k : GExpr) : RotSym :=
  ⟨true, .add k (.lit 1), [⟨q, PKind.z, .q⟩]⟩

/-- `ctrl a (Rz b k)` — the COHERENT controlled phase, as THREE `Z`-type rotations at depth `k+2`
with signs `−, −, +`.  This is `cpRungRots` (`ExactQFTInPPM.lean:139`) written symbolically; §2
pins that the two agree constructor for constructor at every ground `(d, x, y)`. -/
def cpRungSym (k a b : GExpr) : List RotSym :=
  [ ⟨true,  .add k (.lit 2), [⟨a, PKind.z, .q⟩]⟩
  , ⟨true,  .add k (.lit 2), [⟨b, PKind.z, .q⟩]⟩
  , ⟨false, .add k (.lit 2), [⟨a, PKind.z, .q⟩, ⟨b, PKind.z, .q⟩]⟩ ]

/-! ## §2. ★★★★★ THE COMPILER.

Structure-preserving, no evaluation.  ⚠ `.ctrl` is matched at the `Rz` body ONLY: a quantum control
over anything else is refused, because `Gate.ctrlBy` cannot express it and silently costing the body
unchanged is the exact under-count `costN?`'s docstring warns about. -/

def Circ.toQParamPPMAST : Circ → Option QParamPPMAST
  | .skip        => some .nop
  | .X q         => some (.gate (.X q))
  | .CX a b      => some (.gate (.CX a b))
  | .CCX a b c   => some (.gate (.CCX a b c))
  | .H q         => some (QParamPPMAST.seqAll
                            [ QParamPPMAST.rot ⟨false, .lit 2, [⟨q, PKind.z, .q⟩]⟩
                            , QParamPPMAST.rot ⟨false, .lit 2, [⟨q, PKind.x, .q⟩]⟩
                            , QParamPPMAST.rot ⟨false, .lit 2, [⟨q, PKind.z, .q⟩]⟩ ])
  | .Rz q k      => some (.rot (rzRotSym q k))
  | .measure q c => some (.meas q c)
  | .cif c b     => (Circ.toQParamPPMAST b).map (QParamPPMAST.cond c)
  | .ctrl a (.Rz b k) => some (QParamPPMAST.seqAll ((cpRungSym k a b).map QParamPPMAST.rot))
  | .ctrl _ _    => none
  | .prim _ _    => none
  -- ★ PHASE L0.  A gadget call is now STRUCTURE-PRESERVING: `.call -> .call`.  Before this the
  -- arrow refused it, so every program had to be fully inlined before it could descend -- which is
  -- fuel-bounded and loses the loop and gadget structure this layer exists to keep.
  | .call nm as m => some (.call nm as m)
  | .embed o b   => (Circ.toQParamPPMAST b).map (QParamPPMAST.embed o)
  | .ite p x y   => match Circ.toQParamPPMAST x, Circ.toQParamPPMAST y with
                    | some x', some y' => some (.ite p x' y')
                    | _, _ => none
  | .seq a b     => match Circ.toQParamPPMAST a, Circ.toQParamPPMAST b with
                    | some a', some b' => some (.app a' b')
                    | _, _ => none
  | .forRange v lo hi b  => (Circ.toQParamPPMAST b).map (QParamPPMAST.forRange v lo hi)
  | .forRangeH v lo hi b => (Circ.toQParamPPMAST b).map (QParamPPMAST.forRangeH v lo hi)
  | .forRangeDown v hi b => (Circ.toQParamPPMAST b).map (QParamPPMAST.forRangeDown v hi)

/-! ## §2c. ★★ COMPILING THE GATE LEAVES TO PPM.

A `gate CX q[a], q[b]` line is NOT a PPM program -- it is an uncompiled gate sitting in one.  In
Pauli-based computation every operation is a Pauli-product ROTATION or a Pauli MEASUREMENT, and a
CNOT is three π/4 rotations.  These are the SYMBOLIC mirror of
`PauliRotation/Compiler/GateDictionary.lean`, whose ground versions are verified -- `gateRots_countPi8`
proves their T-count equals `Gate.tcount` on the nose.

⚠ THE ANGLE CONVENTION IS THE ONE `rzRotSym` FIXES: `RotSym.exp` is the `e` in `pi/2^e`.  So
`piHalf = 1`, `piQuarter = 2`, `piEighth = 3`, and `exp ≤ 2` is Clifford while `exp = 3` is the
T-type rotation that must consume a magic state. -/

/-- `X q` -- one π/2 rotation about X. -/
def xRotsSym (q : GExpr) : List RotSym := [⟨false, .lit 1, [⟨q, PKind.x, .q⟩]⟩]

/-- `CX c t` -- THREE π/4 rotations.  `GateDictionary.cnotGate`, symbolically. -/
def cxRotsSym (c t : GExpr) : List RotSym :=
  [ ⟨false, .lit 2, [⟨c, PKind.z, .q⟩, ⟨t, PKind.x, .q⟩]⟩
  , ⟨true,  .lit 2, [⟨c, PKind.z, .q⟩]⟩
  , ⟨true,  .lit 2, [⟨t, PKind.x, .q⟩]⟩ ]

/-- `H q` -- the Z-X-Z Euler decomposition, three π/4 rotations. -/
def hRotsSym (q : GExpr) : List RotSym :=
  [ ⟨false, .lit 2, [⟨q, PKind.z, .q⟩]⟩
  , ⟨false, .lit 2, [⟨q, PKind.x, .q⟩]⟩
  , ⟨false, .lit 2, [⟨q, PKind.z, .q⟩]⟩ ]

/-- `CCZ a b c` -- SEVEN π/8 rotations: `+` on the three singles and the triple, `-` on the three
pairs.  T-count 7, no ancilla, and the rotation IR shows it directly.

⚠ `GateDictionary.cczGate` states its formula for `a < b < c` and `gateRots` SORTS its operands
first.  Sorting is impossible here -- the operands are `GExpr`s, not numbers -- but it is also
unnecessary: the seven-rotation SET is symmetric under permuting `a b c`, so the sort only picks a
canonical printing order.  Recorded because "the ground version sorts and this one cannot" is
exactly the kind of difference that otherwise gets discovered later. -/
def cczRotsSym (a b c : GExpr) : List RotSym :=
  [ ⟨false, .lit 3, [⟨a, PKind.z, .q⟩]⟩
  , ⟨false, .lit 3, [⟨b, PKind.z, .q⟩]⟩
  , ⟨false, .lit 3, [⟨c, PKind.z, .q⟩]⟩
  , ⟨true,  .lit 3, [⟨a, PKind.z, .q⟩, ⟨b, PKind.z, .q⟩]⟩
  , ⟨true,  .lit 3, [⟨a, PKind.z, .q⟩, ⟨c, PKind.z, .q⟩]⟩
  , ⟨true,  .lit 3, [⟨b, PKind.z, .q⟩, ⟨c, PKind.z, .q⟩]⟩
  , ⟨false, .lit 3, [⟨a, PKind.z, .q⟩, ⟨b, PKind.z, .q⟩, ⟨c, PKind.z, .q⟩]⟩ ]

/-- **EVERY GATE LEAF, AS PPM ROTATIONS.**  `GateDictionary.gateRots`, symbolically. -/
def gateRotsSym : GateS → List RotSym
  | .I         => []
  | .X q       => xRotsSym q
  | .CX c t    => cxRotsSym c t
  | .CCX a b t => hRotsSym t ++ cczRotsSym a b t ++ hRotsSym t

/-- **THE PASS.**  Replace every `gate` leaf by the rotations it compiles to, leaving gadget calls,
loops, parameters and every other leaf exactly where they are.

★ THIS IS "LOCALLY COMPILE THE GATES TO PPM": the structure is untouched and only the leaves move. -/
def QParamPPMAST.compileGates : QParamPPMAST → QParamPPMAST
  | .gate g            => QParamPPMAST.seqAll ((gateRotsSym g).map QParamPPMAST.rot)
  | .app a b           => .app a.compileGates b.compileGates
  | .cond c b          => .cond c b.compileGates
  | .embed o b         => .embed o b.compileGates
  | .ite p x y         => .ite p x.compileGates y.compileGates
  | .forRange v l h b  => .forRange v l h b.compileGates
  | .forRangeH v l h b => .forRangeH v l h b.compileGates
  | .forRangeDown v h b => .forRangeDown v h b.compileGates
  | p                  => p

/-! ## §2d. ★★ THE SYNTHESIS SPLIT: which rotations are already Clifford+T, and which are not.

With `RotSym.exp` the `e` in `pi/2^e`:

    e = 1   π/2   Pauli-type      CLIFFORD
    e = 2   π/4   S-type          CLIFFORD
    e = 3   π/8   T-type          NON-Clifford -- consumes ONE magic state
    e ≥ 4         smaller angle   NON-Clifford -- needs SYNTHESIS
    e symbolic     unknown angle   needs synthesis, and the T-COUNT DEPENDS ON e

★ So a rotation at a LITERAL `e ≤ 3` is already a Clifford+T primitive and stays.  A rotation whose
exponent is a PARAMETER is the one case no fixed gadget can express, and it becomes `ppmRot`.

⚠⚠ THE RESOURCE FIELDS ARE ARRAY PARAMETERS, NOT NUMBERS I CHOSE.  `tSynth[e]`, `synthAnc[e]` and
`synthBits[e]` are indexed by the exponent and must be BOUND by the program's parameter point.  A
synthesis policy -- Ross-Selinger at a stated ε, an exact ladder, a truncation -- decides what they
are; this file must not, because a T-count invented in the IR is a resource estimate with no source.
Naming the unknown is honest; guessing it is not. -/

/-- Is this exponent CLOSED and already a Clifford+T primitive?

⚠⚠ `match r.exp with | .lit n` IS NOT ENOUGH, and it classified 495 of the corpus's rotations
wrongly.  `rzRotSym` builds `exp = k+1`, so a Clifford rotation arrives as `.add (.lit 0) (.lit 2)`
-- a CONSTANT, but not a `.lit`.  Testing the constructor instead of the VALUE sent every one of
them to `ppmRot` as though its angle were a parameter.

★ `closedE` decides whether the exponent mentions a parameter, and `closedE_eval` (GateLang.lean)
proves a closed expression evaluates the same in EVERY environment -- so evaluating it in the empty
one is sound rather than a convenient guess. -/
def RotSym.isPrimitive (r : RotSym) : Bool :=
  closedE r.exp && r.exp.eval [] [] ≤ 3

/-- **THE SYNTHESIS PASS.**  A parametric-angle rotation becomes a `ppmRot` that NAMES its
resource; everything else is left exactly as it is. -/
def QParamPPMAST.synthesise : QParamPPMAST → QParamPPMAST
  | .rot r =>
      if r.isPrimitive then .rot r
      else .ppmRot r.axis r.exp
             (.idx "tSynth" r.exp)
             (.lit 0) (.idx "synthAnc" r.exp)
             (.lit 0) (.idx "synthBits" r.exp)
  | .app a b           => .app a.synthesise b.synthesise
  | .cond c b          => .cond c b.synthesise
  | .embed o b         => .embed o b.synthesise
  | .ite p x y         => .ite p x.synthesise y.synthesise
  | .forRange v l h b  => .forRange v l h b.synthesise
  | .forRangeH v l h b => .forRangeH v l h b.synthesise
  | .forRangeDown v h b => .forRangeDown v h b.synthesise
  | p                  => p

/-! ## §2e. ★★ HOW MANY MAGIC STATES A PROGRAM CONSUMES, PARAMETRICALLY.

A π/8 rotation is not a primitive: it is executed by consuming ONE distilled magic state, and the
count is what any allocator needs before it can hand out ancilla wires.  This computes it as a
`GExpr` in the program's own parameters, so a loop over `n` trips contributes `n · (body count)`
rather than an unrollable number.

⚠ THREE ARMS ARE DELIBERATELY CONSERVATIVE, and each over-counts rather than under-counts, because
an allocator that under-counts hands out a wire twice:

* `cond` is a RUNTIME branch -- the magic is drawn only if the outcome selects it, but which
  outcome is not known until execution, so it is counted as if always taken.
* `ite` is a COMPILE-TIME branch -- exactly one arm survives elaboration, but which one depends on
  the parameter point, so BOTH are counted.
* `call` is counted as ZERO, and that is the one place this is NOT conservative -- see below. -/

/-- **CONSTANT-FOLD A DERIVED EXPRESSION.**

⚠ `GExpr.prettyP` deliberately does NOT simplify -- its own comment records why: dropping `+ 0`
made `x+0` and `x` print alike and broke faithful round-tripping of a PROGRAM term whose index
really is `… + 0`.  That reasoning is about program terms.  A magic-state COUNT is a DERIVED
quantity that never round-trips, and unfolded it reads
`0+(0+(0+(1+(1+(1+(1+(1+(1+(1+(0+(0+0)))))))))))` -- arithmetically right and useless to a reader.
So folding happens HERE, on the count, and never on the program. -/
partial def foldE : GExpr → GExpr
  | .add a b =>
      match foldE a, foldE b with
      | .lit 0, y => y
      | x, .lit 0 => x
      | .lit m, .lit n => .lit (m + n)
      | x, y => .add x y
  | .sub a b =>
      match foldE a, foldE b with
      | x, .lit 0 => x
      | .lit m, .lit n => .lit (m - n)
      | x, y => .sub x y
  | .mul a b =>
      match foldE a, foldE b with
      | .lit 0, _ => .lit 0
      | _, .lit 0 => .lit 0
      | .lit 1, y => y
      | x, .lit 1 => x
      | .lit m, .lit n => .lit (m * n)
      | x, y => .mul x y
  | e => e

/-- Is this the T-type rotation, `π/8`?  ⚠ By VALUE, not by constructor: `closedE` first, because
`exp = k+1` arrives as an `.add`, not a `.lit`. -/
def RotSym.isTType (r : RotSym) : Bool :=
  closedE r.exp && r.exp.eval [] [] == 3

/-- **THE MAGIC-STATE COUNT, AS AN EXPRESSION.**

⚠⚠ THE `call` ARM RETURNS ZERO AND THAT IS A KNOWN UNDER-COUNT, not a convention.  A callee
consumes magic too, and resolving it needs the gadget environment -- which for a RECURSIVE gadget
(`40_Lookup`'s `unaryQROMSegCoh` calls itself at `d-1`) is a recurrence, not a lookup.  So this
counts the magic a body draws DIRECTLY.  Anything summing over a whole program must add the
callees' counts itself, and `callRefusals` is the existing companion that says how many calls were
not followed. -/
def QParamPPMAST.magicCountRaw : QParamPPMAST → GExpr
  | .rot r              => if r.isTType then .lit 1 else .lit 0
  | .ppmRot _ _ m _ _ _ _ => m
  -- ★★ ONE, NOT ZERO -- and that is what makes the count INVARIANT UNDER `injectT`.  Before the
  --   pass the demand is carried by the π/8 rotations; after it, by the prepared states.  Scoring
  --   `prepMagic` as 0 would make injection look like it eliminated the cost it actually NAMES.
  -- ⚠⚠ BUT IT DISCRIMINATES ON THE SPECIES, and it did not have to before `yState` existed.
  --   `|Y+>` is a STABILISER state -- the π/4 gadget's ancilla, made by a Clifford from `|0>` with
  --   no factory anywhere -- so charging for it would invent magic the program never drew.  The
  --   corpus has 1032 S-type rotations, so scoring them 1 each would roughly TRIPLE the T count.
  | .prepMagic sp _     => if sp.isMagic then .lit 1 else .lit 0
  | .app a b            => .add a.magicCountRaw b.magicCountRaw
  | .cond _ b           => b.magicCountRaw
  | .embed _ b          => b.magicCountRaw
  | .ite _ x y          => .add x.magicCountRaw y.magicCountRaw
  | .forRange _ lo hi b => .mul (.sub hi lo) b.magicCountRaw
  | .forRangeH _ lo hi b => .mul (.sub hi lo) b.magicCountRaw
  | .forRangeDown _ hi b => .mul hi b.magicCountRaw
  | .call _ _ _         => .lit 0
  | _                   => .lit 0

/-! ## §2f. ★★ T-INJECTION: THE π/8 ROTATION CONSUMES A PREPARED MAGIC STATE.

A π/8 rotation is not an operation the hardware has.  It is performed by CONSUMING a distilled
`|T⟩`, and until this pass ran, a `.rot` at `exp = 3` merely *implied* that -- `magicCount` could
add it up, but nothing in the program prepared anything or named where it went.

★ THE GADGET (Litinski, *A Game of Surface Codes*, §3.2 -- one-bit teleportation):

    prepare |T> -> anc[a]
    measure <P> Z anc[a] -> m[0]      the joint measurement: data AND resource in ONE product
    when m[0]: rot <P> by pi/2^2      the S-type correction, Clifford, free at this layer
    measure X anc[a] -> m[1]          consume the ancilla; this is what frees the site
    when m[1]: frame <P>              the Pauli byproduct, frame-only, zero operations

⚠⚠ THE SHAPE IS IMPLEMENTED; THE IDENTITY IS NOT PROVED HERE.  That the five lines above equal
`P_{π/8}` is the textbook construction, and this file does not verify it -- there is no
measurement-based rotation identity in the repo to appeal to.  It is an OPEN OBLIGATION, recorded
as one, not a theorem.

★★ WHY ONE ANCILLA SITE SERVES THE WHOLE PROGRAM.  `.app` is sequential composition, so every
injection completes -- prepare, measure, measure -- before the next begins, and the site is free
again.  The number of magic STATES (thousands) is therefore NOT the number of ancilla SITES (one).
That distinction is already the one `ppmRot` writes down when it says `3·eps magic states anc[0,1)`:
many states, one site.  A `for` loop does not change this -- its trips are sequential too.

⚠ AND THE SITE MUST BE IN THE `anc` REGISTER, NOT `q`.  `RotSym.eval` adds a call's `@ shift(k)`
to every `q` factor, so an injection ancilla in the `q` space would move with the caller's placement
-- straight into another gadget's data.  Same for the outcome bits: `m[0]`/`m[1]` are the PPM
outcome register, so a gadget body never has to know the program's record width to avoid it. -/

/-- **ONE π/4 (S-TYPE) ROTATION, AS THE MEASUREMENT GADGET THAT PERFORMS IT.**

⚠⚠ THIS REPLACES A `frameC`, AND THE `frameC` WAS DELETED ON THE WAY DOWN.  `events`/`eventsIn`
both map `.frameC _ => []` -- correctly, because `PPMStmt.frame` carries a PAULI and emitting one
would write `Z` where the program said `S`.  So the old π/4 arm produced an instruction with no
ground form at all, and EVERY Clifford in the corpus vanished: a `CX` is three π/4 rotations and an
`H` is three more.  Measured on DJ at `n = 3`: 12 Cliffords in, **0** out.

★ A CLIFFORD IN PPM IS A MEASUREMENT, NOT A FRAME.  The gadget is

    prepare |Y+> -> anc[a]
    measure <P> Z anc[a] -> m[m0]      the joint measurement: data AND resource in ONE product
    measure X anc[a]     -> m[m1]      consume the ancilla; this is what frees the site
    when m[m0]: frame <P>
    when m[m1]: frame <P>
    (if neg)    frame <P>

★★ TWO INDEPENDENT `when`s ARE THE XOR PARITY.  `lowerRotN` corrects this rotation with
`.correct [c, c+1] P`, an XOR of two outcomes, and `QParamPPMAST` has no parity condition -- `.cond`
takes ONE site and nesting gives AND, not XOR.  But a Pauli applied twice is the identity, so
applying `P` once per set outcome applies `P^(m0+m1) = P^(m0 XOR m1)`.  No new constructor.

⚠ THE ANCILLA MUST BE `|Y+>`, AND NOTHING IN THE IR USED TO PREPARE ONE.  Validated in
`.recycle_design/validate_ppm_quarter_arm.py` §A over a general Pauli-product axis on 1, 2 and 3
data qubits: `|0>` 4/28 branches, `|+>` 8/32, `|Y->` 8/32, **`|Y+>` 32/32** — and 340/340 across
the multi-qubit sweep.  ⚠ `|Y+>` is a STABILISER state, so it is NOT charged as magic
(`MagicSpecies.isMagic`).

⚠ THE `neg` ARM IS A SEPARATE CLAIM and it is `exp(+iπP/4) ≐ exp(-iπP/4)·P`, validated §B
(340/340).  It was previously untested at every axis and both signs; 380 of the corpus's 1032
S-type rotations are negative, so it is not a corner. -/
def quarterRot (a : GExpr) (m0 m1 : Nat) (r : RotSym) : QParamPPMAST :=
  QParamPPMAST.seqAll <|
    [ .prepMagic .yState a
    , .measP (r.axis ++ [⟨a, .z, .anc⟩]) ⟨.lit m0, .m⟩
    , .measP [⟨a, .x, .anc⟩] ⟨.lit m1, .m⟩
    , .cond ⟨.lit m0, .m⟩ (.frameP r.axis)
    , .cond ⟨.lit m1, .m⟩ (.frameP r.axis)
    ] ++ (if r.neg then [.frameP r.axis] else [])

/-- One π/8 rotation, replaced by the injection that performs it.

★ THE ORDER IS NOT THE TEXTBOOK ONE, AND THE REASON IS THE ANCILLA SITE.  `measure X anc[a]` is
what FREES the site, so it is moved ahead of the S-correction; the correction is then a `quarterRot`
gadget that reuses the SAME site instead of demanding a second one.  Both moves are legal because
the operations commute: `measure X anc[a]` acts on the ancilla alone and the correction on the data
alone, and the two data-side corrections are both generated by `P`.  ⚠ VALIDATED, not asserted --
§C (360/360 branches equal `exp(-iπP/8)`) and §E (the site is unentangled when handed back, worst
defect 8.9e-16).

⚠⚠ **AND THE NEGATIVE ROTATION WAS WRONG ON EVERY BRANCH.**  `|T>` is prepared whatever the sign,
so the gadget performs `exp(-iπP/8)`; the old code let `r.neg` enter only as the SIGN of the
S-correction, which fixes nothing -- `cond m[0]` fires on the branch that is already `T†` and
leaves the `T` branch alone.  Measured §F: at `neg = true` the old shape matched the target on
**0 of 120** branches, with Born probabilities summing to exactly 1 on every one of them, so no
normalisation check could see it.  **108 of the corpus's 252 T-injections are negative.**

★ THE FIX IS ONE UNCONDITIONAL S†, because `exp(-iπP/8)·exp(+iπP/4) = exp(+iπP/8)` -- i.e. run the
positive injection, which lands on `T` on every branch, then apply `S†` once.  §F: 480/480. -/
def injectTRot (a : GExpr) (r : RotSym) : QParamPPMAST :=
  QParamPPMAST.seqAll <|
    [ .prepMagic .tState a
    , .measP (r.axis ++ [⟨a, .z, .anc⟩]) ⟨.lit 0, .m⟩
    , .measP [⟨a, .x, .anc⟩] ⟨.lit 1, .m⟩
    , .cond ⟨.lit 1, .m⟩ (.frameP r.axis)
    , .cond ⟨.lit 0, .m⟩ (quarterRot a 2 3 ⟨false, .lit 2, r.axis⟩)
    ] ++ (if r.neg then [quarterRot a 4 5 ⟨true, .lit 2, r.axis⟩] else [])

/-- **THE PASS THAT REMOVES EVERY ROTATION.**  Structure-preserving: loops stay loops, calls stay
calls.

★★ PPM HAS NO ROTATION INSTRUCTION -- the only physical operation is a joint Pauli measurement.
So each rotation goes to what it actually IS:

    e = 1   π/2   the Pauli `P` itself      →  a PAULI frame update, zero operations
    e = 2   π/4   S-type Clifford          →  a CLIFFORD frame update, zero operations
    e = 3   π/8   non-Clifford             →  T-INJECTION: a prepared state and two measurements

★ THIS MAKES THE ARTIFACT CHEAPER, NOT DEARER.  A Clifford is never executed in PPM; it is
commuted into the frame, which is exactly why Litinski calls Clifford gates free.  The corpus's
1032 S-type and 75 Pauli-type rotations were being written as if the hardware had an instruction
for them, and they cost nothing at all.

⚠ WHY NOT COMMUTE THEM TO THE END, as Litinski does?  **BECAUSE THAT IS AN OPTIMISATION, AND
THIS COMPILER DOES NOT OPTIMISE -- IT ENFORCES CORRECTNESS.**  Commuting Cliffords past the π/8
rotations is what makes a PPM schedule SHORT; it is not what makes it a PPM program.  A local frame
update already says the right thing: the Clifford is not executed.  Reordering it would be a
transformation whose correctness this layer would then owe a proof of, bought for a speed-up
nothing here asked for. -/
def QParamPPMAST.injectT : QParamPPMAST → QParamPPMAST
  | .rot r              =>
      if r.isTType then injectTRot (.lit 0) r
      else if closedE r.exp && r.exp.eval [] [] == 1 then .frameP r.axis
      -- ⚠⚠ THIS ARM USED TO READ `.frameC r`, AND THAT DELETED EVERY CLIFFORD IN THE CORPUS.
      --   `events`/`eventsIn` map `.frameC _ => []`, so the instruction had no ground form; a `CX`
      --   is three π/4 rotations and an `H` is three more, and all of them vanished on the way
      --   down while `refusals`/`callRefusals` reported CLEAN (both take a `List Event`, and a
      --   dropped `frameC` produces no event to count).  ★ `lowerRotN` has compiled this rotation
      --   into two measurements and a correction all along; `injectT` ran FIRST and reached for
      --   the one constructor the lowering drops.  See `quarterRot`.
      else if closedE r.exp && r.exp.eval [] [] == 2 then quarterRot (.lit 0) 0 1 r
      else .rot r
  | .app a b            => .app a.injectT b.injectT
  | .cond c b           => .cond c b.injectT
  | .embed o b          => .embed o b.injectT
  | .ite p x y          => .ite p x.injectT y.injectT
  | .forRange v l h b   => .forRange v l h b.injectT
  | .forRangeH v l h b  => .forRangeH v l h b.injectT
  | .forRangeDown v h b => .forRangeDown v h b.injectT
  | p                   => p

/-! ## §2g. ★★ THE PARAMETRIC RESOURCE COUNT -- WITH CALLS RESOLVED.

⚠⚠ THE `call` ARM WAS THE WHOLE PROBLEM.  `magicCount` scored a call as **0**, so `20_Grover`'s
top-level read `0 magic` -- every one of its Toffolis is behind a gadget call.  A per-body count is
useless as a program figure while calls are invisible.

★ RESOLVING ONE NEEDS THE GADGET ENVIRONMENT AND A FUEL BOUND.  A callee is looked up and counted
with its arguments SUBSTITUTED, so the count stays in the caller's parameters.  Recursion
(`unaryQROMSegCoh` calls itself) makes this a recurrence rather than a lookup, and fuel is what
makes it terminate -- so the figure is a count of the call tree UP TO `fuel` levels, which
`countsExhausted` reports rather than hides. -/

structure PPMCounts where
  meas    : GExpr := .lit 0     -- joint Pauli measurements: the only PHYSICAL operation
  frame   : GExpr := .lit 0     -- frame updates, Pauli and Clifford: zero physical operations
  magicT  : GExpr := .lit 0     -- `|T⟩` states consumed
  /-- ★★ **THE APPROXIMATION ERROR -- AND IT COMES FROM DECOMPOSITION, NOT FROM MAGIC.**

  A distilled `|T⟩` is PERFECT here, so injecting one is EXACT: π/2, π/4 and π/8 all compile with
  zero error, and a gadget full of Toffolis approximates nothing.  Charging error per magic state
  was simply the wrong model.

  The error enters where a rotation has NO exact Clifford+T form and must be synthesised into a
  finite sequence -- `ExactSynthesisImpossible.QFTinv_not_exactly_cliffordT` is the theorem that
  there is no such form.  That is the `ppmRot` case, and only it.

  ⚠ `synthEps[e]` IS AN ARRAY PARAMETER, NOT A NUMBER THIS FILE CHOSE -- the same discipline
  `tSynth[e]`/`synthAnc[e]`/`synthBits[e]` already follow.  A synthesis policy (Ross-Selinger at a
  stated ε, an exact ladder, a truncation) decides it; inventing one here would be an error
  estimate with no source. -/
  synthEps : GExpr := .lit 0
  deriving Repr

-- ⚠ `GExpr` has no `Inhabited`, so the record cannot derive one; `partial` needs it to build the
--   recursor's default.  The zero count IS the natural inhabitant.
instance : Inhabited PPMCounts := ⟨⟨.lit 0, .lit 0, .lit 0, .lit 0⟩⟩

def PPMCounts.add (a b : PPMCounts) : PPMCounts :=
  ⟨.add a.meas b.meas, .add a.frame b.frame, .add a.magicT b.magicT,
   .add a.synthEps b.synthEps⟩

def PPMCounts.scale (k : GExpr) (a : PPMCounts) : PPMCounts :=
  ⟨.mul k a.meas, .mul k a.frame, .mul k a.magicT, .mul k a.synthEps⟩

def PPMCounts.fold (a : PPMCounts) : PPMCounts :=
  ⟨foldE a.meas, foldE a.frame, foldE a.magicT, foldE a.synthEps⟩

/-- ⚠⚠ **A MEMO TABLE, NOT A RE-EXPANSION.**  Counting a call by walking the callee AGAIN at every
call site is exponential in the call graph: `20_Grover` with fuel 24 did not finish in ten minutes.
Each gadget is counted ONCE, in ITS OWN parameters; a call then just SUBSTITUTES its arguments into
that finished expression.  Linear in the program, and it is the same number. -/
abbrev CountMemo := List (String × (List String × PPMCounts))

/-- Count one body against a memo of already-counted gadgets.

⚠ A CALL THE MEMO CANNOT ANSWER SCORES ZERO -- a forward reference, or a gadget that CALLS
ITSELF.  That is a genuine hole and `countsGap` reports it; it is not silently a number. -/
def QParamPPMAST.countsWith (memo : CountMemo) : QParamPPMAST → PPMCounts
  | .meas _ _           => ⟨.lit 1, .lit 0, .lit 0, .lit 0⟩
  | .measP _ _          => ⟨.lit 1, .lit 0, .lit 0, .lit 0⟩
  | .frameP _           => ⟨.lit 0, .lit 1, .lit 0, .lit 0⟩
  | .frameC _           => ⟨.lit 0, .lit 1, .lit 0, .lit 0⟩
  -- ⚠⚠ THE SPECIES DECIDES, NOT THE CONSTRUCTOR -- `|Y+>` is a stabiliser state and costs nothing.
  --   See `MagicSpecies.isMagic`; `magicCountRaw` makes the same discrimination and the two must
  --   not drift apart (`prepY_costs_no_magic` below pins them together).
  | .prepMagic sp _     => if sp.isMagic then ⟨.lit 0, .lit 0, .lit 1, .lit 0⟩
                                         else ⟨.lit 0, .lit 0, .lit 0, .lit 0⟩
  -- ★ THE ONLY SOURCE OF APPROXIMATION ERROR IN THE LAYER.
  | .ppmRot _ e m _ _ _ _ => ⟨.lit 0, .lit 0, m, .idx "synthEps" e⟩
  -- ⚠ A ROTATION IS NOT COUNTED: after `injectT` there are none, and the emitter refuses a file
  --   that still has one.  Pricing it would give the illegal instruction a cost.
  | .app a b            => (a.countsWith memo).add (b.countsWith memo)
  | .cond _ b           => b.countsWith memo
  | .embed _ b          => b.countsWith memo
  -- ⚠ A BRANCH IS THE **SUM**, NOT THE MAX: this is a resource CEILING.  Which arm runs is not
  --   known until the outcome is, so a max would understate the requirement.
  | .ite _ x y          => (x.countsWith memo).add (y.countsWith memo)
  | .forRange _ lo hi b => PPMCounts.scale (.sub hi lo) (b.countsWith memo)
  | .forRangeH _ lo hi b => PPMCounts.scale (.sub hi lo) (b.countsWith memo)
  | .forRangeDown _ hi b => PPMCounts.scale hi (b.countsWith memo)
  | .call nm as _ =>
      match memo.find? (fun e => e.1 == nm) with
      | none => ⟨.lit 0, .lit 0, .lit 0, .lit 0⟩
      | some (_, (ps, c)) =>
          let σ := ps.zip as
          ⟨c.meas.subst σ, c.frame.subst σ, c.magicT.subst σ, c.synthEps.subst σ⟩
  -- ⚠ `nop`, `gate` and `rot` score ZERO and are written out rather than caught by a wildcard:
  --   a `gate` means `compileGates` did not run and a `rot` means `injectT` did not, and both are
  --   refused upstream.  A silent `_ => 0` would price a broken pipeline as a correct one.
  | .nop | .gate _ | .rot _ => ⟨.lit 0, .lit 0, .lit 0, .lit 0⟩

/-! ### ★★ THE PIN THE COMMENT ABOVE PROMISED

⚠⚠ `countsWith`'s `prepMagic` arm points at "`prepY_costs_no_magic` below pins them together".
**That theorem did not exist** — the reference was dangling, and the two counters
(`magicCountRaw` and `countsWith`) were free to drift apart on the species discrimination with
nothing to catch it. Written now.

★ `magicCount_agrees_on_species` is the load-bearing one: it is by `cases sp`, so a species ADDED
LATER cannot pass unless it is classified consistently in BOTH counters. That is exactly the
property `MagicSpecies.isMagic`'s own docstring says it wants ("an explicit match rather than
`!= .yState` so that a species added later has to be classified rather than defaulting into free"). -/

/-- `|Y+⟩` is a stabiliser state: it costs no magic, in BOTH counters. -/
theorem prepY_costs_no_magic (memo : CountMemo) (a : GExpr) :
    (QParamPPMAST.prepMagic .yState a).magicCountRaw = .lit 0
      ∧ ((QParamPPMAST.prepMagic .yState a).countsWith memo).magicT = .lit 0 :=
  ⟨rfl, rfl⟩

/-- ⚠ AND THE CONTROL: `|T⟩` DOES cost, in both. Without this the theorem above would also hold of
a counter that scored everything zero. -/
theorem prepT_costs_one_magic (memo : CountMemo) (a : GExpr) :
    (QParamPPMAST.prepMagic .tState a).magicCountRaw = .lit 1
      ∧ ((QParamPPMAST.prepMagic .tState a).countsWith memo).magicT = .lit 1 :=
  ⟨rfl, rfl⟩

/-- ★★★ **THE TWO COUNTERS CANNOT DRIFT APART ON ANY SPECIES** — including one added later. -/
theorem magicCount_agrees_on_species (memo : CountMemo) (sp : MagicSpecies) (a : GExpr) :
    ((QParamPPMAST.prepMagic sp a).countsWith memo).magicT
      = (QParamPPMAST.prepMagic sp a).magicCountRaw := by
  cases sp <;> rfl

/-- One pass: each gadget counted against what this pass has produced so far, plus `seed`. -/
def memoPass (gs : List PPMGadget) (seed : CountMemo) : CountMemo :=
  gs.foldl (fun memo g =>
    let m := memo ++ seed.filter (fun e => (memo.find? (fun x => x.1 == e.1)).isNone)
    memo ++ [(g.name, (g.params, (g.body.countsWith m).fold))]) []

/-- ★★ **THE MEMO, TO A FIXPOINT.**

⚠⚠ ONE PASS IN DECLARATION ORDER IS NOT ENOUGH, AND THE FAILURE IS SILENT.  `40_Lookup` declares
`unaryQROMCoh` BEFORE the `unaryQROMSegCoh` it calls, so a single forward pass scored that call `0`
and the whole file's magic count read `0` — a plausible number, not an error.  Iterating lets a
forward reference resolve on a later pass.

⚠ TRUE RECURSION NEVER RESOLVES, and must not be made to look as though it had.
`unaryQROMSegCoh` calls ITSELF, so each pass would add one level of the recurrence.  The count is a
LOWER BOUND and `memoGaps` names the gadget rather than letting the number stand unqualified. -/
def buildMemo (gs : List PPMGadget) : CountMemo :=
  (List.range (min gs.length 8)).foldl (fun seed _ => memoPass gs seed) []

/-- ⚠⚠ **THE HOLE, REPORTED RATHER THAN HIDDEN.**  Every call this count could not answer --
a gadget not yet in the memo, which is a forward reference or RECURSION.  `unaryQROMSegCoh` calls
itself, so its count is the body's own operations and NOT its recursive descendants: a LOWER BOUND.
A number with an unreported gap is worse than no number. -/
def QParamPPMAST.countsGap (memo : CountMemo) : QParamPPMAST → List String
  | .call nm _ _        => if (memo.find? (fun e => e.1 == nm)).isSome then [] else [nm]
  | .app a b            => a.countsGap memo ++ b.countsGap memo
  | .cond _ b           => b.countsGap memo
  | .embed _ b          => b.countsGap memo
  | .ite _ x y          => x.countsGap memo ++ y.countsGap memo
  | .forRange _ _ _ b   => b.countsGap memo
  | .forRangeH _ _ _ b  => b.countsGap memo
  | .forRangeDown _ _ b => b.countsGap memo
  | _                   => []

/-- Every gadget name this body calls, directly. -/
def QParamPPMAST.calleesOf : QParamPPMAST → List String
  | .call nm _ _        => [nm]
  | .app a b            => a.calleesOf ++ b.calleesOf
  | .cond _ b           => b.calleesOf
  | .embed _ b          => b.calleesOf
  | .ite _ x y          => x.calleesOf ++ y.calleesOf
  | .forRange _ _ _ b   => b.calleesOf
  | .forRangeH _ _ _ b  => b.calleesOf
  | .forRangeDown _ _ b => b.calleesOf
  | _                   => []

/-- ★★ **THE RECURSIVE GADGETS -- the ones whose count is a LOWER BOUND.**

⚠⚠ `memoGaps` CANNOT FIND THESE, and believing otherwise is the trap.  After the fixpoint a
recursive gadget IS in the memo -- put there by an earlier pass -- so no call looks unresolved.
What the memo holds for it is a BOUNDED UNROLLING of its recurrence, not its count.  Recursion has
to be found in the CALL GRAPH, which is what this does: transitive closure, then self-membership. -/
def recursiveGadgets (gs : List PPMGadget) : List String :=
  let direct : List (String × List String) :=
    gs.map (fun g => (g.name, g.body.calleesOf.eraseDups))
  -- transitive closure by iteration; `gs.length` rounds suffice for a graph of that size
  let step := fun (m : List (String × List String)) =>
    m.map (fun (n, cs) =>
      (n, (cs ++ cs.flatMap (fun c =>
            match m.find? (fun e => e.1 == c) with
            | some (_, cs') => cs'
            | none => [])).eraseDups))
  let closed := (List.range (min gs.length 8)).foldl (fun m _ => step m) direct
  (closed.filter (fun (n, cs) => cs.contains n)).map Prod.fst

/-- ⚠⚠ **THE CALLS THE COUNT COULD NOT ANSWER, PER GADGET.**  A gadget still unresolved after the
fixpoint is genuinely recursive (directly or mutually), so its caller's figure is a LOWER BOUND.

⚠ Measured against the FIXPOINT memo.  Measuring against a single forward pass' final table is
what let `40_Lookup` report a clean `[]` beside a magic count of zero: the entry was added AFTER
the gadget that needed it, so nothing looked missing. -/
def memoGaps (gs : List PPMGadget) : List (String × String) :=
  let memo := buildMemo gs
  gs.flatMap (fun g => (g.body.countsGap memo).eraseDups.map (fun c => (g.name, c)))

/-- ⚠ DOES THIS PROGRAM CARRY A CLIFFORD FRAME UPDATE?  The ground `PPMStmt` layer models PAULI
frames only, so `eventsIn` DROPS these rather than mis-writing them as Paulis.  A consumer that
grounds a program must check this first. -/
def QParamPPMAST.needsCliffordFrame : QParamPPMAST → Bool
  | .frameC _           => true
  | .cond _ b           => b.needsCliffordFrame
  | .app a b            => a.needsCliffordFrame || b.needsCliffordFrame
  | .embed _ b          => b.needsCliffordFrame
  | .ite _ x y          => x.needsCliffordFrame || y.needsCliffordFrame
  | .forRange _ _ _ b   => b.needsCliffordFrame
  | .forRangeH _ _ _ b  => b.needsCliffordFrame
  | .forRangeDown _ _ b => b.needsCliffordFrame
  | _                   => false

/-- ★★ EVERY ROTATION STILL IN THE PROGRAM.  PPM has no rotation instruction, so after the pass
this MUST be empty -- the emitter refuses to write a file otherwise. -/
def QParamPPMAST.strayRots : QParamPPMAST → List RotSym
  | .rot r              => [r]
  | .cond _ b           => b.strayRots
  | .app a b            => a.strayRots ++ b.strayRots
  | .embed _ b          => b.strayRots
  | .ite _ x y          => x.strayRots ++ y.strayRots
  | .forRange _ _ _ b   => b.strayRots
  | .forRangeH _ _ _ b  => b.strayRots
  | .forRangeDown _ _ b => b.strayRots
  | _                   => []

/-- ⚠ DOES THIS PROGRAM USE THE `m` REGISTER?  A consumer that grounds it MUST bind `mBase` first,
or the outcome bits land on top of the records. -/
def QParamPPMAST.needsMBase : QParamPPMAST → Bool
  | .measP _ d          => d.reg == .m
  | .meas _ _           => false
  | .cond c b           => c.reg == .m || b.needsMBase
  | .app a b            => a.needsMBase || b.needsMBase
  | .embed _ b          => b.needsMBase
  | .ite _ x y          => x.needsMBase || y.needsMBase
  | .forRange _ _ _ b   => b.needsMBase
  | .forRangeH _ _ _ b  => b.needsMBase
  | .forRangeDown _ _ b => b.needsMBase
  | _                   => false

/-- **THE ROTATIONS THAT ARE NOT Clifford+T.**

The owner's rule is absolute: *"There cannot be rotations.  All gates go through Clifford + T ->
PPM with Magic state."*  After `compileGates.synthesise` a surviving `.rot` is legitimate ONLY if
its angle is one of the three primitives -- `π/2` (Pauli), `π/4` (S), `π/8` (T).  Two ways to
violate that, and this catches both:

  * a PARAMETRIC exponent -- should have become a `ppmRot`;
  * a CLOSED exponent finer than `π/8` (say `π/32`) -- a fixed angle, but not a primitive, so it
    still owes a T-sequence.  `synthesise` routes on parametricity, so this one would slip past.

★ Returned as a LIST, not a Bool, so a refusal can say which angle. -/
def QParamPPMAST.nonCliffordT : QParamPPMAST → List RotSym
  | .rot r              => if r.isPrimitive then [] else [r]
  | .app a b            => a.nonCliffordT ++ b.nonCliffordT
  | .cond _ b           => b.nonCliffordT
  | .embed _ b          => b.nonCliffordT
  | .ite _ x y          => x.nonCliffordT ++ y.nonCliffordT
  | .forRange _ _ _ b   => b.nonCliffordT
  | .forRangeH _ _ _ b  => b.nonCliffordT
  | .forRangeDown _ _ b => b.nonCliffordT
  | _                   => []

/-- The same count, folded so a reader can use it. -/
def QParamPPMAST.magicCount (p : QParamPPMAST) : GExpr := foldE p.magicCountRaw

/-! ## §3. THE INTERMEDIATE FORM — a flat list of PPM *events*.

Elaboration is two-stage, and the split is what keeps the parametric layer symbolic: stage one
instantiates the parameters into a flat `List Event` (rotations, measurements, conditional blocks);
stage two allocates ancillas and classical slots, which requires `Nat` indices and therefore cannot
happen before instantiation (`METHOD.md` §1.2).

⚠ `Event.cond` carries its body as a NESTED list, not a marker pair.  A `begin`/`end` marker pair
would let a malformed program open a block it never closes, and the allocator would then condition
the rest of the program — a silent, unbounded error.  The nesting makes it unrepresentable. -/

inductive Event where
  /-- One depth-parametric rotation. -/
  | rot  (r : RotN)
  /-- Measure `Z[q]`, binding the outcome to the SOURCE program's classical bit `c`. -/
  | meas (q c : Nat)
  /-- Run the block, gated on the source program's classical bit `c`. -/
  | cond (c : Nat) (body : List Event)
  /-- Measure a Pauli PRODUCT into the source program's classical bit `c`.  ⚠ ADDED 2026-08-22:
  `meas` above is single-wire Z, so a product had no elaborated form. -/
  | measP (P : PauliProduct) (c : Nat)
  /-- A Pauli-frame update.  ⚠ ADDED 2026-08-22. -/
  | frameP (P : PauliProduct)
  deriving Repr

/-- **STAGE ONE.**  Instantiate parameters; keep the block structure.  Mirrors `PPMSym.rots`
(`Parametric.lean:69`) arm for arm, with the three new leaves. -/
partial def QParamPPMAST.eventsIn (genv : PPMGadgetEnv) (env : VarEnv) (aenv : ArrEnv) (off : Nat) :
    QParamPPMAST → List Event
  | .call nm as m =>
      -- ★ PHASE L0's ELABORATION.  A call is INLINED here, not earlier: the AST keeps the call so
      -- the printed program stays parametric, and only elaboration to ground events expands it.
      match genv.find? (fun g => g.name == nm) with
      | none   => []          -- ⚠ counted by `refusals`; never silently dropped
      | some g =>
          let body := QParamPPMAST.substE (g.params.zip as) g.body
          -- ⚠ PLACEMENT.  `shift b` composes with the offset, which is what `embed` already means.
          -- Any other map is REFUSED rather than applied wrongly -- `Circ.place`'s general case
          -- needs a `QParamPPMAST.place`, which does not exist yet.
          match m with
          | .gen (.var v) => if v == idxVar then QParamPPMAST.eventsIn genv env aenv off body else []
          | .gen (.add (.var v) e) =>
              if v == idxVar then QParamPPMAST.eventsIn genv env aenv (off + e.eval env aenv) body else []
          | .gen (.add e (.var v)) =>
              if v == idxVar then QParamPPMAST.eventsIn genv env aenv (off + e.eval env aenv) body else []
          | _ => []
  | .nop         => []
  | .gate g      => (gateRots (g.eval env aenv off)).map (fun r => .rot (ofRot r))
  | .rot r       => [.rot (r.eval env aenv off)]
  | .meas q c    => [.meas (off + q.eval env aenv) (c.eval env aenv)]
  | .measP P dst => [.measP ((P.map (fun f => (⟨f.reg.offset off + f.qubit.eval env aenv, f.kind⟩ : PFactor))).mergeSort
                              (fun a b => a.qubit ≤ b.qubit)) (dst.eval env aenv)]
  | .frameP P    => [.frameP ((P.map (fun f => (⟨f.reg.offset off + f.qubit.eval env aenv, f.kind⟩ : PFactor))).mergeSort
                              (fun a b => a.qubit ≤ b.qubit))]
  -- ⚠⚠ A CLIFFORD FRAME UPDATE HAS NO GROUND `PPMStmt`.  `PPMStmt.frame` carries a PAULI, and
  --   emitting one here would write `Z` where the program said `S` -- a WRONG instruction, not a
  --   lossy one.  So it produces nothing, and the loss is reported by `needsCliffordFrame` rather
  --   than defended by a default; a consumer that grounds a program must check it first.
  | .frameC _    => []
  | .cond c b    => [.cond (c.eval env aenv) (QParamPPMAST.eventsIn genv env aenv off b)]
  | .app p q     => QParamPPMAST.eventsIn genv env aenv off p ++ QParamPPMAST.eventsIn genv env aenv off q
  | .embed o b   => QParamPPMAST.eventsIn genv env aenv (off + o.eval env aenv) b
  | .ite p x y   => if p.eval env aenv then QParamPPMAST.eventsIn genv env aenv off x
                                        else QParamPPMAST.eventsIn genv env aenv off y
  | .forRange v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => acc ++ QParamPPMAST.eventsIn genv ((v, lo.eval env aenv + k) :: env) aenv off b) []
  | .forRangeH v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldr
        (fun k acc => QParamPPMAST.eventsIn genv ((v, lo.eval env aenv + k) :: env) aenv off b ++ acc) []
  | .forRangeDown v hi b =>
      -- ⚠⚠ **`.reverse` IS LOAD-BEARING, AND IT WAS MISSING.**  `forRangeDown` IS the descending
      -- loop (`for n > k >= 0:`), so trip `k = hi-1` runs FIRST.  Written without the reverse,
      -- this arm ran a DESCENDING loop in ASCENDING order — measured on a call-free three-trip
      -- loop, `events` gave wires [2,1,0] and `eventsIn` gave [0,1,2].  ★ No `.call` is needed to
      -- trigger it, so it is not a gadget-path bug: any program using `forRangeDown` elaborated
      -- time-reversed through the Phase L0 route, and `Shor.prog` is the file that uses it.
      -- The four `paramPPM = groundPPM` `#guard`s ride on `events` below and could not see this.
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun acc k => acc ++ QParamPPMAST.eventsIn genv ((v, k) :: env) aenv off b) []
  -- ⚠⚠ A PREPARED MAGIC STATE IS INVISIBLE ON THE GROUND RAIL, and that is a REAL GAP, not a
  --   convention.  `Event` has no magic constructor, so there is nothing here to emit; the
  --   ground `PPMStmt` records only the CONSUMPTION (`useT`/`useCCZ`) and never the draw.
  --   Anything pricing distillation off `events`/`eventsIn` is therefore counting consumers,
  --   not supply -- pair it with a `prepMagic` count taken from the PARAMETRIC program.
  | .prepMagic _ _ => []
  -- ⚠⚠ A PARAMETRIC ROTATION HAS NO GROUND EXPANSION, and that is the point of the node: its
  --   Clifford+T sequence depends on the SYMBOLIC exponent, so there is no fixed list of
  --   events to emit.  Its cost travels with the instruction instead (`tCount` and friends),
  --   and the spec layer reads it there.  Emitting an approximation here would put a
  --   fabricated circuit on the ground rail.
  | .ppmRot _ _ _ _ _ _ _ => []

/-- **★★★ CALLS THIS ELABORATION DROPPED.**  ⚠ THE COMPANION `eventsIn` HAD NO COUNTERPART.

`eventsIn` returns `[]` for a call it cannot resolve — an unknown gadget name, or a placement `m`
outside the `id()`/`shift(e)` fragment.  `refusals` below takes a `List Event`, so it cannot see
such a call AT ALL: the events simply never exist.  Measured: an unresolved call yields
`events = 0, refusals = 0` — a dropped gadget is INVISIBLE, and `40_GadgetLoop.qppm` lowered to
the EMPTY program while `refusalsAt` reported zero refusals.

⚠ This mirrors `eventsIn` arm for arm, including loop unrolling and the `ite` branch, so it counts
the calls that THIS elaboration actually dropped — a call inside a zero-trip loop is not dropped
and is not counted.  Pair it with `refusals` at every count; neither alone is sound. -/
partial def QParamPPMAST.callRefusals (genv : PPMGadgetEnv) (env : VarEnv) (aenv : ArrEnv) :
    QParamPPMAST → Nat
  | .frameC _ => 0
  | .call nm as m =>
      match genv.find? (fun g => g.name == nm) with
      | none   => 1
      | some g =>
          let body := QParamPPMAST.substE (g.params.zip as) g.body
          match m with
          | .gen (.var v) =>
              if v == idxVar then QParamPPMAST.callRefusals genv env aenv body else 1
          | .gen (.add (.var v) _) =>
              if v == idxVar then QParamPPMAST.callRefusals genv env aenv body else 1
          | .gen (.add _ (.var v)) =>
              if v == idxVar then QParamPPMAST.callRefusals genv env aenv body else 1
          | _ => 1
  | .nop | .gate _ | .rot _ | .meas _ _ | .measP _ _ | .frameP _ => 0
  | .cond _ b    => QParamPPMAST.callRefusals genv env aenv b
  | .app p q     => QParamPPMAST.callRefusals genv env aenv p + QParamPPMAST.callRefusals genv env aenv q
  | .embed _ b   => QParamPPMAST.callRefusals genv env aenv b
  | .ite p x y   => if p.eval env aenv then QParamPPMAST.callRefusals genv env aenv x
                                        else QParamPPMAST.callRefusals genv env aenv y
  | .forRange v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => acc + QParamPPMAST.callRefusals genv ((v, lo.eval env aenv + k) :: env) aenv b) 0
  | .forRangeH v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => acc + QParamPPMAST.callRefusals genv ((v, lo.eval env aenv + k) :: env) aenv b) 0
  | .forRangeDown v hi b =>
      (List.range (hi.eval env aenv)).foldl
        (fun acc k => acc + QParamPPMAST.callRefusals genv ((v, k) :: env) aenv b) 0
  -- A magic preparation contains no call, so it refuses nothing.
  | .prepMagic _ _ => 0
  -- A parametric rotation contains no call.
  | .ppmRot _ _ _ _ _ _ _ => 0

/-- **STAGE ONE, GADGET-FREE.**  ⚠ UNCHANGED behaviour: the `oldRoute = newRoute` `#guard`s ride
on this function, so Phase L0 added `eventsIn` BESIDE it rather than rewriting it.  A `.call` here
yields no events and is counted by `refusals` — use `eventsIn` with a gadget environment to expand
one. -/
def QParamPPMAST.events (env : VarEnv) (aenv : ArrEnv) (off : Nat) : QParamPPMAST → List Event
  | .call _ _ _  => []
  | .nop         => []
  | .gate g      => (gateRots (g.eval env aenv off)).map (fun r => .rot (ofRot r))
  | .rot r       => [.rot (r.eval env aenv off)]
  | .meas q c    => [.meas (off + q.eval env aenv) (c.eval env aenv)]
  -- ★ Every factor's wire is offset by `off`, exactly as the single-wire arm does — the placement
  -- discipline must not differ between the one-factor and many-factor forms.
  | .measP P dst => [.measP ((P.map (fun f => (⟨f.reg.offset off + f.qubit.eval env aenv, f.kind⟩ : PFactor))).mergeSort
                              (fun a b => a.qubit ≤ b.qubit)) (dst.eval env aenv)]
  | .frameP P    => [.frameP ((P.map (fun f => (⟨f.reg.offset off + f.qubit.eval env aenv, f.kind⟩ : PFactor))).mergeSort
                              (fun a b => a.qubit ≤ b.qubit))]
  -- ⚠⚠ A CLIFFORD FRAME UPDATE HAS NO GROUND `PPMStmt`.  `PPMStmt.frame` carries a PAULI, and
  --   emitting one here would write `Z` where the program said `S` -- a WRONG instruction, not a
  --   lossy one.  So it produces nothing, and the loss is reported by `needsCliffordFrame` rather
  --   than defended by a default; a consumer that grounds a program must check it first.
  | .frameC _    => []
  | .cond c b    => [.cond (c.eval env aenv) (QParamPPMAST.events env aenv off b)]
  | .app p q     => QParamPPMAST.events env aenv off p ++ QParamPPMAST.events env aenv off q
  | .embed o b   => QParamPPMAST.events env aenv (off + o.eval env aenv) b
  | .ite p x y   => if p.eval env aenv then QParamPPMAST.events env aenv off x
                                        else QParamPPMAST.events env aenv off y
  | .forRange v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => acc ++ QParamPPMAST.events ((v, lo.eval env aenv + k) :: env) aenv off b) []
  | .forRangeH v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldr
        (fun k acc => QParamPPMAST.events ((v, lo.eval env aenv + k) :: env) aenv off b ++ acc) []
  | .forRangeDown v hi b =>
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun acc k => acc ++ QParamPPMAST.events ((v, k) :: env) aenv off b) []
  -- ⚠⚠ A PREPARED MAGIC STATE IS INVISIBLE ON THE GROUND RAIL, and that is a REAL GAP, not a
  --   convention.  `Event` has no magic constructor, so there is nothing here to emit; the
  --   ground `PPMStmt` records only the CONSUMPTION (`useT`/`useCCZ`) and never the draw.
  --   Anything pricing distillation off `events`/`eventsIn` is therefore counting consumers,
  --   not supply -- pair it with a `prepMagic` count taken from the PARAMETRIC program.
  | .prepMagic _ _ => []
  -- ⚠⚠ A PARAMETRIC ROTATION HAS NO GROUND EXPANSION, and that is the point of the node: its
  --   Clifford+T sequence depends on the SYMBOLIC exponent, so there is no fixed list of
  --   events to emit.  Its cost travels with the instruction instead (`tCount` and friends),
  --   and the spec layer reads it there.  Emitting an approximation here would put a
  --   fabricated circuit on the ground rail.
  | .ppmRot _ _ _ _ _ _ _ => []

/-! ## §4. ★★★★ STAGE TWO — THE ALLOCATOR.

Ancilla wires and classical slots are allocated in program order, exactly as `lowerFlat` /
`lowerFlatN` already thread them.  The one addition is `cmap`: the SOURCE program names its classical
bits (`recBase + g`, `q` itself for `mz`), while `PPMStmt.wfAt` forces a measurement's `dst` to be
the NEXT UNBOUND slot.  So the two numbering schemes must be related by a map, and `cmap` is it.

⚠ A source bit may be measured MORE THAN ONCE (`mz` reuses `q` as its own record slot, and the
program measures-and-resets the same wire in successive rounds).  `cmap` therefore holds the MOST
RECENT binding — `insert` at the front, `find?` first-match — which is the read-your-last-write
semantics `cif` needs.  A map keyed once would silently point every later `cif` at round 0's
outcome. -/

/-- Flat `List RotN` lowering, threading ancillas and slots.  Same recipe as
`ExactShorPPM.lowerFlatN`; restated here so this module does not import that 1300-line file. -/
def lowerFlatN (a c : Nat) : List RotN → PPMProg
  | []      => []
  | r :: rs => lowerRotN a c r ++ lowerFlatN (a + rotAncN r) (c + rotSlotsN r) rs

/-- Allocator state. -/
structure Alloc where
  /-- next free ancilla wire -/
  anc  : Nat
  /-- next unbound PPM outcome slot (the `p` register) -/
  slot : Nat
  /-- source classical bit ↦ PPM slot, most recent first -/
  cmap : List (Nat × Nat)
  /-- ★ next unbound HIGHER-PROGRAM record (the `c` register), 0-based in measurement order.
      ⚠ A SECOND COUNTER, not a slice of `slot`: the two registers are independent and both start
      at 0.  `00_GRAMMAR.md` §9.6 hands surface slots out in TIME order, and `Err.slotOutOfOrder`
      enforces it, so counting source measurements in program order reproduces exactly the `c[j]`
      the author wrote. -/
  recIdx : Nat := 0
  deriving Repr

/-- Gate one already-lowered statement on selector slot `s`, with `flag` a `|0⟩` wire.
`none` = outside the fragment (a four-way selective destruction cannot take a third selector). -/
def condStmt (s flag : Nat) : PPMStmt → Option PPMStmt
  | .frame P             => some (.correct [s] P [])
  | .correct par thn els => some (.correctQ (par.map (fun i => [s, i])) thn els)
  | .correctQ mons thn els => some (.correctQ (mons.map (fun m => s :: m)) thn els)
  | .measure dst P       => some (.measureSel [s] dst P [⟨flag, PKind.z⟩])
  -- ★ A RECORD SURVIVES GATING UNCHANGED.  The inner `measure` became a `measureSel`, which binds
  --   its slot on BOTH branches, so `src` is bound either way and the naming stays true.  Gating
  --   the export would be wrong in the other direction: it would leave the record unwritten while
  --   the slot it names exists.
  | .record dst src      => some (.record dst src)
  | .measureSel sel dst Pt Pe =>
      some (.measureSel2 [s] sel dst [⟨flag, PKind.z⟩] [⟨flag, PKind.z⟩] Pe Pt)
  | .measureSel2 .. => none
  | .useT q              => some (.useT q)
  | .useCCZ a b c        => some (.useCCZ a b c)

/-- **THE ALLOCATOR.**  Returns the lowered program and the final state.  `flag` is a dedicated
`|0⟩` wire, allocated once by `lower` below and never written, so `condStmt`'s skip branch is
deterministic. -/
partial def alloc (flag : Nat) (st : Alloc) : List Event → PPMProg × Alloc
  | [] => ([], st)
  | .rot r :: es =>
      let blk := lowerRotN st.anc st.slot r
      let st' := { st with anc := st.anc + rotAncN r, slot := st.slot + rotSlotsN r }
      let (rest, st'') := alloc flag st' es
      (blk ++ rest, st'')
  -- ★★ A SOURCE MEASUREMENT WRITES BOTH REGISTERS: the PPM outcome slot that physically holds the
  -- ±1 result, and the higher program's record that NAMES it.  The `record` export is what makes
  -- an algorithm's answer findable — before it, `cmap` held the correspondence and `lower` threw
  -- it away, so `10_DJ.ppm`'s three answer bits were indistinguishable from 54 teleportation
  -- outcomes sharing one flat register.
  | .meas q c :: es =>
      let blk := [PPMStmt.measure st.slot [⟨q, PKind.z⟩], PPMStmt.record st.recIdx st.slot]
      let st' := { st with slot := st.slot + 1, recIdx := st.recIdx + 1
                         , cmap := (c, st.slot) :: st.cmap }
      let (rest, st'') := alloc flag st' es
      (blk ++ rest, st'')
  | .measP P c :: es =>
      let blk := [PPMStmt.measure st.slot P, PPMStmt.record st.recIdx st.slot]
      let st' := { st with slot := st.slot + 1, recIdx := st.recIdx + 1
                         , cmap := (c, st.slot) :: st.cmap }
      let (rest, st'') := alloc flag st' es
      (blk ++ rest, st'')
  | .frameP P :: es =>
      -- a frame update binds NO slot: it is classical bookkeeping with zero physical operations.
      let (rest, st') := alloc flag st es
      (PPMStmt.frame P :: rest, st')
  | .cond c body :: es =>
      -- the selector: the PPM slot the source bit `c` was most recently bound to.  An UNBOUND
      -- source bit means the program conditions on something it never measured; the block is
      -- dropped and `Alloc.cmap` still records nothing, so `lowerReport` can see it.
      match st.cmap.find? (fun p => p.1 == c) with
      | none => alloc flag st es
      | some (_, s) =>
          let (inner, st') := alloc flag st body
          let gated := inner.filterMap (condStmt s flag)
          -- ⚠ `filterMap` DROPS a refused statement.  `condStmt` refuses only `measureSel2`, and
          -- `lowerRefusals` below counts them so a drop can never be silent.
          let (rest, st'') := alloc flag st' es
          (gated ++ rest, st'')

/-- Statements `alloc` would DROP: the refused arm, counted so the compilation cannot lie by
omission.  ⚠ Pair every use of `lower` with `#guard lowerRefusals … = 0`. -/
partial def refusals : List Event → Nat
  | [] => 0
  | .rot _ :: es | .meas _ _ :: es | .measP _ _ :: es | .frameP _ :: es => refusals es
  | .cond _ body :: es =>
      -- inside a `cond`, a nested `cond`'s own body is gated twice; `condStmt` handles the outer
      -- gate only, so a nested block whose statements are already `measureSel2` is the refused case.
      (body.countP (fun e => match e with | .rot r => decide (4 ≤ r.angle.exp) | _ => false))
        + refusals body + refusals es

/-! ## §4b. ⚠★★★★★★ THE POOLED ALLOCATOR — AND THE MEASUREMENT THAT FORCED IT.

`alloc` above is MONOTONE: every rotation gets a fresh ancilla wire and no wire is ever reused.  That
is what `lowerFlat` / `lowerFlatN` have always done, and for a rotation-list semantics it is the right
choice — the denotation theorems (`lowerGate_denote`, `lowerRotN`'s cascade) are stated over an
ancilla region that is written once.

**It is not a machine.**  Measured on the GE2021 coherent program at the toy environment: 13 344
rotations ⇒ **14 557 ancilla wires**, against 901 data wires.  Fed to the FTQ VM's `ge2021-d27`
device that is 14 643 logical patches = **31 963 680 physical qubits**, and the machine GE2021
reports has 19 248 768 — so the schedule is refused with `BoardOverflow`, at `N = 15`.  The paper's
own architecture recycles: a magic patch is consumed by one injection and re-requested for the next.

`allocPool` is that machine.  Ancillas are drawn round-robin from a fixed window
`[poolBase, poolBase + poolSize)`, so the ancilla footprint is a DECLARED CONSTANT rather than a
function of the program length.

## ⚠ WHY REUSE IS SCHEDULE-SOUND HERE, AND WHERE THE OBLIGATION MOVES TO

Reuse is sound exactly when two blocks sharing a wire never overlap in time.  Two things make that
hold, and neither is an assumption:

1. `PPMListing.emit` gives layer `i` the window `[i·2τ, (i+1)·2τ)` — merge then decode — so distinct
   layers are disjoint in time by construction.
2. Within ONE layer, the greedy scheduler pairs only `sitesDisjoint` statements
   (`PPMListing` §7), and two blocks drawn from the same pool slot SHARE that site.  So the scheduler
   refuses to pair them — automatically, with no extra check.

⚠ **WHAT DOES NOT TRANSFER, STATED PLAINLY.**  A reused patch is not a fresh `|0⟩`: the previous
block left it in an `X` or `Y` eigenstate.  The physical machine re-prepares it (`request_ancilla`),
and the emitted listing does NOT currently carry that syscall — `PPMListing.mergeOp` emits `measure`
and `decodeSyndrome` only.  So the pooled listing prices the SPACE honestly and omits the
re-preparation TIME, which is the one-directional error to be aware of.  The monotone lowering is
kept, unchanged, for every semantic theorem; the pool is for the schedule. -/

/-- Round-robin ancilla base for a block needing `k` wires, from the window
`[poolBase, poolBase + poolSize)`.  A block that would run past the end restarts at the base, so the
window is never exceeded — which is what makes the footprint a declared constant. -/
def poolTake (poolBase poolSize cur k : Nat) : Nat × Nat :=
  if cur + k ≤ poolSize then (poolBase + cur, cur + k) else (poolBase, min k poolSize)

/-- **THE POOLED ALLOCATOR.**  Identical to `alloc` except that ancilla wires are drawn from the
window rather than from an ever-rising counter.  Classical slots are still monotone — an outcome slot
is classical memory, it is not a patch, and `PPMStmt.wfAt` forces `dst` to be the next unbound one. -/
partial def allocPool (flag poolBase poolSize : Nat) (cur : Nat) (st : Alloc) :
    List Event → PPMProg × Alloc × Nat
  | [] => ([], st, cur)
  | .measP P c :: es =>
      let st' := { st with slot := st.slot + 1, cmap := (c, st.slot) :: st.cmap }
      let (rest, st'', cur') := allocPool flag poolBase poolSize cur st' es
      (PPMStmt.measure st.slot P :: rest, st'', cur')
  | .frameP P :: es =>
      let (rest, st', cur') := allocPool flag poolBase poolSize cur st es
      (PPMStmt.frame P :: rest, st', cur')
  | .rot r :: es =>
      let (a, cur') := poolTake poolBase poolSize cur (rotAncN r)
      let blk := lowerRotN a st.slot r
      let st' := { st with slot := st.slot + rotSlotsN r }
      let (rest, st'', cur'') := allocPool flag poolBase poolSize cur' st' es
      (blk ++ rest, st'', cur'')
  | .meas q c :: es =>
      let blk := [PPMStmt.measure st.slot [⟨q, PKind.z⟩]]
      let st' := { st with slot := st.slot + 1, cmap := (c, st.slot) :: st.cmap }
      let (rest, st'', cur'') := allocPool flag poolBase poolSize cur st' es
      (blk ++ rest, st'', cur'')
  | .cond c body :: es =>
      match st.cmap.find? (fun p => p.1 == c) with
      | none => allocPool flag poolBase poolSize cur st es
      | some (_, s) =>
          let (inner, st', cur') := allocPool flag poolBase poolSize cur st body
          let gated := inner.filterMap (condStmt s flag)
          let (rest, st'', cur'') := allocPool flag poolBase poolSize cur' st' es
          (gated ++ rest, st'', cur'')

/-! ## §5. THE ENTRY POINT. -/

/-- **★★★★★ COMPILE AND ELABORATE.**  `dataW` is the source program's wire bound: the flag sits at
`dataW`, ancillas start at `dataW + 1`, so nothing collides with the program's own wires. -/
def lower (env : VarEnv) (aenv : ArrEnv) (dataW : Nat) (c : Circ) : Option PPMProg :=
  (Circ.toQParamPPMAST c).map (fun p =>
    (alloc dataW ⟨dataW + 1, 0, [], 0⟩ (QParamPPMAST.events env aenv 0 p)).1)

/-- **★★★★★ COMPILE AND ELABORATE WITH A BOUNDED ANCILLA FOOTPRINT.**  Same program, ancillas drawn
from `[dataW+1, dataW+1+poolSize)`.  The total wire footprint is then `dataW + 1 + poolSize`,
independent of the program's length — which is what a device has. -/
def lowerPooled (env : VarEnv) (aenv : ArrEnv) (dataW poolSize : Nat) (c : Circ) : Option PPMProg :=
  (Circ.toQParamPPMAST c).map (fun p =>
    (allocPool dataW (dataW + 1) poolSize 0 ⟨dataW + 1, 0, [], 0⟩ (QParamPPMAST.events env aenv 0 p)).1)

/-- The events a program elaborates to — exposed so the resource census and the refusal count read
the SAME object the lowering does. -/
def eventsOf (env : VarEnv) (aenv : ArrEnv) (c : Circ) : Option (List Event) :=
  (Circ.toQParamPPMAST c).map (QParamPPMAST.events env aenv 0)

/-! ## §6. THE RESOURCE CENSUS — read off the EVENTS, not off the lowering.

⚠ Counting the lowered `PPMProg` would count `useT` statements, which is only the depth-3 magic.
A depth-`e ≥ 4` rotation emits ONE `useT` and `e − 3` deeper states that `lowerRotN`'s cascade
consumes WITHOUT a `useT` statement (`LowerRotN.lean:154` — "No `useT`: at depth ≥ 4 the consumed
state is not a T state").  So the T-count of the lowered program UNDER-COUNTS the magic, exactly as
`ExactShorPPM.lean:1232` proves.  This census reports both columns. -/

structure Census where
  /-- rotations by depth: `0` (identity), `1` (Pauli frame), `2` (π/4, Clifford), `3` (π/8 = T) -/
  clifford  : Nat
  /-- depth-3 rotations — one `|T⟩` each -/
  tCount    : Nat
  /-- depth-≥4 rotations — each needs a `|T⟩` AND `exp − 3` deeper, unpriced states -/
  deepRots  : Nat
  /-- total non-`|T⟩` magic states the deep cascades consume -/
  deepMagic : Nat
  /-- the largest depth any rotation reaches -/
  maxDepth  : Nat
  /-- measurements -/
  meas      : Nat
  /-- conditional blocks -/
  conds     : Nat
  deriving Repr, BEq, DecidableEq

instance : Inhabited Census := ⟨⟨0,0,0,0,0,0,0⟩⟩

def Census.add (a b : Census) : Census :=
  ⟨a.clifford + b.clifford, a.tCount + b.tCount, a.deepRots + b.deepRots,
   a.deepMagic + b.deepMagic, max a.maxDepth b.maxDepth, a.meas + b.meas, a.conds + b.conds⟩

def rotCensus (r : RotN) : Census :=
  match r.angle.exp with
  | 0 => ⟨1,0,0,0,0,0,0⟩
  | 1 => ⟨1,0,0,0,1,0,0⟩
  | 2 => ⟨1,0,0,0,2,0,0⟩
  | 3 => ⟨0,1,0,0,3,0,0⟩
  | (k+4) => ⟨0,1,1,k+1,k+4,0,0⟩

partial def census : List Event → Census
  | [] => default
  | .rot r :: es => (rotCensus r).add (census es)
  | .meas _ _ :: es => (Census.mk 0 0 0 0 0 1 0).add (census es)
  | .measP _ _ :: es => (Census.mk 0 0 0 0 0 1 0).add (census es)
  | .frameP _ :: es => census es
  | .cond _ b :: es => (Census.mk 0 0 0 0 0 0 1).add ((census b).add (census es))

/-! ## §7. NUMERIC VALIDATION — before any claim.

### §7a. The two angle conventions, against `Float`.

A factor-2 error in `rzRotSym`'s depth is invisible to every structural check, so it is checked
against the diagonal entry it is supposed to produce, with an adjacent-depth negative control. -/

private def piF : Float := 3.14159265358979323846

/-- `e^{−iπ/2^k}` — what `Circ.Rz q k` puts on `|1⟩`, as a `(re, im)` pair. -/
private def rzTarget (k : Nat) : Float × Float :=
  (Float.cos (piF / 2.0 ^ k.toFloat), -(Float.sin (piF / 2.0 ^ k.toFloat)))

/-- The `|1⟩` diagonal entry of `e^{−iθZ}` at `θ = −π/2^e`, TIMES the global phase `e^{−iθ}` that
makes the `|0⟩` entry 1.  With `θ = −π/2^e` this is `e^{2iθ} = e^{−iπ/2^(e−1)}`. -/
private def rotDiag (e : Nat) : Float × Float :=
  let θ := -(piF / 2.0 ^ e.toFloat)
  (Float.cos (2.0 * θ), Float.sin (2.0 * θ))

private def close (a b : Float × Float) : Bool :=
  ((a.1 - b.1).abs < 1e-12) && ((a.2 - b.2).abs < 1e-12)

/-! **★★★★ `Rz q k` REALLY IS DEPTH `k+1`.**  Checked at six depths. -/
#guard ([0,1,2,3,4,7].all (fun k => close (rotDiag (k+1)) (rzTarget k)))

/-! **⚠★★★★ AND THE NEGATIVE CONTROL: depth `k` and depth `k+2` are BOTH WRONG.**  Without this the
guard above would pass for a compiler that emitted any fixed offset. -/
#guard ([1,2,3,4].all (fun k => !(close (rotDiag k) (rzTarget k))
                              && !(close (rotDiag (k+2)) (rzTarget k))))

/-! ### §7b. The symbolic rung IS `cpRungRots`.

`cpRungSym` must instantiate to the object `denoteSeq_cpRungRots` is proved about; otherwise this
module would be delegating to a theorem about a different rung. -/

private def sameRung (d x y : Nat) : Bool :=
  ((cpRungSym (.lit d) (.lit x) (.lit y)).map (RotSym.eval [] [] 0)) == cpRungRots d x y

/-! **★★★★★ CONSTRUCTOR FOR CONSTRUCTOR, at every `(d, x, y)` with `x < y`.**

⚠ `x < y` is not a convenience: `denoteSeq_cpRungRots` carries `hxy : x < y` as a HYPOTHESIS
(`ExactQFTInPPM.lean:314`), because `cpRungRots` writes its two-qubit axis as `[Z[x], Z[y]]` and
that is canonical only in that order.  So the theorem this module delegates to says nothing at
`x > y`, and the guard must not either. -/
#guard (List.range 6).all (fun d => (List.range 5).all (fun x => (List.range 5).all (fun y =>
          !decide (x < y) || sameRung d x y)))

/-! **⚠★★★★★ AND AT `x > y` THE TWO DELIBERATELY DIFFER — `RotSym.eval` CANONICALISES.**

This is the discriminating control on the sort: `cpRungRots 1 3 1` leaves `[Z[3], Z[1]]`, which
`sortedStrict` refuses; `cpRungSym` instantiated gives `[Z[1], Z[3]]`, which it accepts.  Same
denotation (the factors commute), different representative — and only one of them is a legal
`PauliProduct`.  Pinned so the sort cannot be removed as "cosmetic". -/
#guard !(sameRung 1 3 1)
#guard ((cpRungSym (.lit 1) (.lit 3) (.lit 1)).map (RotSym.eval [] [] 0)).all
         (fun r => FormalRV.PPM.Prog.sortedStrict r.axis)
#guard !((cpRungRots 1 3 1).all (fun r => FormalRV.PPM.Prog.sortedStrict r.axis))

/-! ### §7c. THE COMMUTING SQUARE with the pre-existing reversible compiler.

On the fragment BOTH compilers accept, they must agree.  This is the guard that stops the new
compiler from being a second, drifting model of the same lowering. -/

/-- The reversible-fragment program, through the OLD route. -/
private def oldRoute (c : Circ) : PPMProg :=
  (Circ.toPPM? [] [] 0 40 0 c).getD []

/-- ...and through the NEW one, at the same ancilla/slot origin. -/
private def newRoute (c : Circ) : PPMProg :=
  ((Circ.toQParamPPMAST c).map (fun p =>
     lowerFlatN 40 0 ((QParamPPMAST.events [] [] 0 p).filterMap
        (fun e => match e with | .rot r => some r | _ => none)))).getD []

/-! **★★★★★ THE TWO COMPILERS AGREE ON THE VANILLA-SHOR ARITHMETIC, at four parameter tuples.**

`shorArith` is `X`/`CX`/`CCX` only, so `toQParamPPMAST` and `toPPMSym` see the same program; this pins
that the new leaf table did not perturb the old one. -/
#guard oldRoute (shorArith 2 3 2 2) == newRoute (shorArith 2 3 2 2)
#guard oldRoute (shorArith 2 3 1 1) == newRoute (shorArith 2 3 1 1)
#guard oldRoute (shorArith 3 5 2 3) == newRoute (shorArith 3 5 2 3)
#guard oldRoute (shorArith 3 7 3 5) == newRoute (shorArith 3 7 3 5)

/-! ...and the agreement is not vacuous — both routes are thousands of statements, not `[]`. -/
#guard (oldRoute (shorArith 3 5 2 3)).length > 10000

/-! ### §7d. THE NEW LEAVES EMIT, and the refused arms refuse. -/

/-! `H` is three π/4 rotations — Clifford, no magic. -/
#guard (eventsOf [] [] (Circ.H (.lit 0))).map census
        == some ⟨3, 0, 0, 0, 2, 0, 0⟩

/-! A depth-1 coherent rung (`cphase _ _ 1`) is three π/8 rotations — THREE `|T⟩`. -/
#guard (eventsOf [] [] (Circ.cphase (.lit 0) (.lit 1) (.lit 1))).map census
        == some ⟨0, 3, 0, 0, 3, 0, 0⟩

/-! **⚠★★★★★ A DEPTH-4 RUNG LEAVES THE CLIFFORD+T ALPHABET.**  `cphase _ _ 2` sits at rotation
depth 4: three rotations, three `|T⟩`, and three *further* magic states that nothing in this repo
prices.  This is `ExactSynthesisImpossible.QFTinv_not_exactly_cliffordT` as a resource statement. -/
#guard (eventsOf [] [] (Circ.cphase (.lit 0) (.lit 1) (.lit 2))).map census
        == some ⟨0, 3, 3, 3, 4, 0, 0⟩

/-! `CZ = cphase _ _ 0` is depth 2 — Clifford, no magic.  The k=0 rung must NOT cost T. -/
#guard (eventsOf [] [] (Circ.CZ (.lit 0) (.lit 1))).map census
        == some ⟨3, 0, 0, 0, 2, 0, 0⟩

/-! `mz` = one measurement + one conditional block. -/
#guard (eventsOf [] [] (Circ.mz (.lit 3))).map census == some ⟨1, 0, 0, 0, 1, 1, 1⟩

/-! **⚠ THE REFUSED ARMS REALLY REFUSE** — a `call`, a `prim`, an `inv`, and a quantum control over
a non-`Rz` body all give `none` rather than a silently empty program. -/
-- ⚠ INVERTED BY PHASE L0.  These two once asserted `.call` was REFUSED; they now assert it is
-- PRESERVED, which is the exit criterion for L0.  Rewritten rather than deleted: a phase that
-- removes its own detector has removed the evidence it worked.
#guard (Circ.toQParamPPMAST (.call "f" [] MapExpr.idM)) == some (QParamPPMAST.call "f" [] MapExpr.idM)
#guard (Circ.toQParamPPMAST (.prim "QFTinv" [])).isNone
#guard (Circ.toQParamPPMAST (.ctrl (.lit 0) (.X (.lit 1)))).isNone
#guard (Circ.toQParamPPMAST (.seq (.X (.lit 0)) (.call "f" [] MapExpr.idM))).isSome
-- ★ AND `.prim` IS STILL REFUSED -- the refusal set shrank by exactly one constructor, not two.
#guard (Circ.toQParamPPMAST (.prim "QFTinv" [])).isNone

/-! ### §7e. THE CONDITIONAL LOWERING IS REAL — and its skip branch is inert. -/

/-! `mz q` lowers to: measure `Z[q]` into PPM slot `p0`, EXPORT it as the program's record `c0`,
then a frame-`X[q]` gated on `p0`.  No magic, no surgery for the correction — the free kind of
`cif`.  ★ The middle statement is the register split: `p0` is the machine's outcome, `c0` is the
program's answer, and before `PPMStmt.record` existed the two were the same number. -/
#guard lower [] [] 8 (Circ.mz (.lit 3))
        == some [PPMStmt.measure 0 [⟨3, PKind.z⟩], PPMStmt.record 0 0,
                 PPMStmt.correct [0] [⟨3, PKind.x⟩] []]

/-! ★ AND THE TWO REGISTERS ARE SEPARATELY WELL-FORMED AND SEPARATELY SIZED. -/
#guard (lower [] [] 8 (Circ.mz (.lit 3))).map PPMProg.wfAll  == some true
#guard (lower [] [] 8 (Circ.mz (.lit 3))).map PPMProg.cwidth == some 1
#guard (lower [] [] 8 (Circ.mz (.lit 3))).map PPMProg.rwidth == some 1

/-! **★★★★ A CONDITIONAL CLIFFORD IS NOT FREE.**  `cif c (CZ a b)` after an `mz` lowers to a real
gated block: the `CZ`'s three π/4 rotations each become a `measureSel` pair against the flag wire
plus a `correctQ` — surgery that runs, not a frame update. -/
#guard ((lower [] [] 8 (Circ.seq (Circ.mz (.lit 3)) (Circ.cif (.lit 3) (Circ.CZ (.lit 0) (.lit 1))))).map
          List.length) == some 14

/-! ...and the flag wire really appears in the gated block's else-branch, at `dataW`. -/
#guard ((lower [] [] 8 (Circ.seq (Circ.mz (.lit 3)) (Circ.cif (.lit 3) (Circ.CZ (.lit 0) (.lit 1))))).map
          (fun p => p.any (fun s => match s with
                                    | .measureSel _ _ _ Pe => Pe == [⟨8, PKind.z⟩]
                                    | _ => false))) == some true

/-! **⚠★★★★★ A `cif` ON AN UNMEASURED BIT DROPS ITS BLOCK** — and that is visible, not silent: the
lowering is SHORTER than the unconditional one, and `Alloc.cmap` is what decides.  Pinned so the
`none` arm of `alloc` cannot be mistaken for "conditionals are free". -/
#guard lower [] [] 8 (Circ.cif (.lit 99) (Circ.CZ (.lit 0) (.lit 1))) == some []

/-! ### §7f. NON-DEGENERACY OF THE WHOLE PIPELINE. -/

/-- A three-wire coherent inverse QFT, written in `Circ` exactly as a QFT ladder is. -/
def demoIQFT3 : Circ :=
    Circ.cphase (.lit 1) (.lit 0) (.lit 1)
  ⨾ Circ.cphase (.lit 2) (.lit 0) (.lit 2)
  ⨾ Circ.H (.lit 0)
  ⨾ Circ.cphase (.lit 2) (.lit 1) (.lit 1)
  ⨾ Circ.H (.lit 1)
  ⨾ Circ.H (.lit 2)

/-! **★★★★★ IT COMPILES, IT EMITS, AND ITS MAGIC IS THE LADDER'S.**  Two depth-1 rungs (6 `|T⟩`),
one depth-2 rung (3 `|T⟩` + 3 unpriced deep states), nine Clifford rotations from the three `H`s. -/
#guard (eventsOf [] [] demoIQFT3).map census == some ⟨9, 9, 3, 3, 4, 0, 0⟩

/-! ...and the lowered program is a real PPM program. -/
#guard ((lower [] [] 3 demoIQFT3).map List.length).isSome

/-! **⚠ AND THE `Circ`-LEVEL COST WALKER AGREES ON THE CLIFFORD/ROTATION SPLIT.**  `cost?` counts
`rot := 1` for the one rung it cannot synthesise (`k = 2` under a control) — the same rotation this
module's census reports as `deepRots = 3` (three Pauli rotations per rung).  Two independent walks
over the same program, agreeing on WHICH rung is the expensive one. -/
/-! ### §7g. ⚠★★★★★ THE POOL REALLY BOUNDS THE FOOTPRINT — and the monotone lowering really does not.

`demoIQFT3` has 21 rotations.  Monotone allocation walks the ancilla counter up past every one of
them; pooled allocation stays inside its window.  Checked as an inequality on the MAXIMUM WIRE INDEX
the emitted program names, which is the number a device has to supply. -/

/-! The highest wire index any statement of a PPM program touches, plus one.  ⚠ Every branch of
every constructor, so a wire hidden in an else-axis cannot escape the bound. -/
private def stmtTop : PPMStmt → Nat
  | .measure _ P => P.width
  | .measureSel _ _ a b => max a.width b.width
  | .measureSel2 _ _ _ a b c d => max (max a.width b.width) (max c.width d.width)
  | .frame P => P.width
  | .correct _ a b => max a.width b.width
  | .correctQ _ a b => max a.width b.width
  -- ★ a record names classical slots only; it reaches no wire.
  | .record .. => 0
  | .useT q => q + 1
  | .useCCZ a b c => max (a + 1) (max (b + 1) (c + 1))

private def wireTop (p : PPMProg) : Nat := p.foldl (fun m s => max m (stmtTop s)) 0

/-! Monotone: the footprint GROWS past the data region. -/
#guard ((lower [] [] 3 demoIQFT3).map wireTop).getD 0 > 3 + 8

/-! ⚠ …and pooled at 8 slots, it does NOT: every wire the program names is a data wire, the flag, or
one of the eight pool slots. -/
#guard ((lowerPooled [] [] 3 8 demoIQFT3).map wireTop).getD 999 ≤ 3 + 1 + 8

/-! ⚠ THE DISCRIMINATING CONTROL — the pooled program is NOT a shorter program.  Same statement count
as the monotone one, so the bound comes from reusing wires and not from dropping work. -/
#guard (lower [] [] 3 demoIQFT3).map List.length == (lowerPooled [] [] 3 8 demoIQFT3).map List.length

/-! ⚠ AND ITS MAGIC BUDGET IS UNCHANGED — pooling wires must not pool magic states. -/
#guard ((lower [] [] 3 demoIQFT3).map countMagicT) == ((lowerPooled [] [] 3 8 demoIQFT3).map countMagicT)

/-! `poolTake` never leaves the window, at every cursor and every block size up to it. -/
#guard (List.range 9).all (fun cur => (List.range 9).all (fun k =>
          let r := poolTake 100 8 cur k
          decide (100 ≤ r.1) && decide (r.1 + min k 8 ≤ 108) && decide (r.2 ≤ 8)))

/-! ## §8. ⚠★★★★★★ THE FIRST GAP THE COMPILATION FOUND — `crzCost` UNDER-COUNTS EVERY COHERENT RUNG.

Compiling the coherent ladder put two independent cost models on the same program for the first
time, and they disagree.  The disagreement is not a convention: one of them is **wrong**.

`GateLang.crzCost` (`GateLang.lean:1081`) costs a singly-controlled `Rz` by

    crzCost k = rzCost (k+1) + rzCost (k+1) + { cliff := 2 }        -- k ≥ 1

citing "the standard identity `CRz(θ) = Rz(θ/2)·CX·Rz(−θ/2)·CX`".  That identity is real, but it
realises **controlled-`Rz`** — `diag(1, 1, e^{iθ/2}, e^{−iθ/2})` — and `Circ.cphase` is
**controlled-PHASE**, `diag(1, 1, 1, e^{−iπ/2^k})`.  The two differ by an `Rz` on the CONTROL, so
the correct count is THREE rotations at index `k+1`, not two.

MEASURED (numpy, `2×2` unitaries, `k = 1, 2, 3`): the two-rotation product does not equal `cphase`,
**not even up to global phase**; the three-rotation product equals it on the nose.  The same fact is
visible inside this repo — `cpRungRots` (`ExactQFTInPPM.lean:139`), whose denotation IS proved
(`denoteSeq_cpRungRots`), emits THREE rotations per rung.

**Consequence, and it is one-directional:** every `cphase` with `k ≥ 1` in the GE2021 coherent ladder
is under-costed by one `rzCost (k+1)` — one `|T⟩` at `k = 1`, one unsynthesised rotation at `k ≥ 2`.
`k = 0` (`CZ`) is special-cased to `{ cliff := 3 }` and is correct, which is why no reversible
program ever exposed this.  ⚠ `Circ.costN?`'s own docstring warns that a control raises the gate
class and that getting it wrong is "the wrong direction in a repo whose deliverable is a Toffoli
count"; this is that failure, one gate over.

The guards below pin BOTH numbers so the gap is a fact on the record rather than a note. -/

/-! `cost?` on the three-rung demo ladder: `t = 4`, `rot = 2` — the gate model. -/
#guard (demoIQFT3.cost? [] []) == some { t := 4, toff := 0, cliff := 9, rot := 2, meas := 0 }

/-! The PPM model on the SAME program: `tCount = 9`, `deepRots = 3`.  Per rung the counts are 3 and
2 — the missing control-side rotation, twice for the two `k = 1` rungs and once for the `k = 2`. -/
#guard ((eventsOf [] [] demoIQFT3).map (fun es => ((census es).tCount, (census es).deepRots)))
        == some (9, 3)

/-! ⚠ AND THE DISCREPANCY IS EXACTLY ONE ROTATION PER RUNG, NOT A SCALE FACTOR — checked on a SINGLE
rung so the arithmetic cannot be coincidence.  `cost?` says two `|T⟩` for one `CS`; the PPM lowering
says three, which is `CS`'s known T-count. -/
#guard ((Circ.cphase (.lit 0) (.lit 1) (.lit 1)).cost? [] []).map (fun c => c.t) == some 2
#guard ((eventsOf [] [] (Circ.cphase (.lit 0) (.lit 1) (.lit 1))).map (fun es => (census es).tCount))
        == some 3

/-! ⚠ …and `CZ` — the `k = 0` rung — AGREES in both models (zero magic), which is why the defect
never surfaced in a Clifford-only program.  This is the discriminating control: the models do not
simply disagree everywhere. -/
#guard ((Circ.CZ (.lit 0) (.lit 1)).cost? [] []).map (fun c => (c.t, c.rot)) == some (0, 0)
#guard ((eventsOf [] [] (Circ.CZ (.lit 0) (.lit 1))).map
          (fun es => ((census es).tCount, (census es).deepRots))) == some (0, 0)

end FormalRV.Descent.CoherentPPM
