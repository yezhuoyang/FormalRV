import FormalRV.Descent.LowerRotN
import FormalRV.Descent.ExactQFTInPPM
import FormalRV.Descent.Parametric
import FormalRV.QParamPPM.Ast
import FormalRV.QParamPPM.RotMerge
import FormalRV.QParam.ExprBounds

/-!
# The coherent `Circ → PPM` compiler: the compiler and its resource count

The leaf recipes as symbolic rotations (`RotSym.eval`, `rzRotSym`, `cpRungSym`, `gateRotsSym`);
the synthesis split between rotations already Clifford+T and the rest (`RotSym.isPrimitive`,
`RotSym.isTType`); the parametric magic-state count (`QParamPPMAST.magicCountRaw`); T-injection,
a π/8 rotation consuming a prepared magic state (`injectTRot`, `quarterRot`); the one rotation
rule and the emitter that uses it (`ppmRotSynth`, `rotToPPM`, `gateToPPM`); the straight-line run
where the deferred Clifford frame is flushed (`PendingRun`, `Circ.toPPMPending`,
`Circ.toQParamPPMAST`); and the parametric resource count with calls resolved (`PPMCounts`,
`QParamPPMAST.countsWith`, `QParamPPMAST.magicCount`).
-/

namespace FormalRV.QParamPPM

open FormalRV.PauliRotation
open FormalRV.PPM.Prog
open FormalRV.Resource
open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.AngleDepth
open FormalRV.Descent.LowerRotN
open FormalRV.Descent.ExactQFTInPPM
open FormalRV.Descent
open FormalRV.Framework (Gate)

set_option autoImplicit false

/-- **Instantiate one symbolic rotation at an offset — and canonicalise its axis.**

**The sort is load-bearing and it cannot live in the parametric layer.**  `PauliProduct`'s
canonical form is strictly increasing qubit indices (`sortedStrict`,
`FormalRV/PPM/Syntax/Program.lean`), and `PPMStmt.wfAt` refuses anything else.  A symbolic axis
cannot be sorted: `GExpr` indices are not comparable until an environment exists.  This is
`METHOD.md` §1.2 verbatim — *any operation in your target that inspects a value must happen at
elaboration* — and it is not hypothetical here: GE2021's measured-uncompute emits `CZ(49, 42)`,
control above target, so the unsorted form produced a program whose 25 184th statement `PPMProg.wf`
rejected.

Sorting is pure canonicalisation, not a rewrite: the factors of a sparse Pauli product act on
distinct qubits, so they are tensor factors and commute. -/
def RotSym.eval (env : VarEnv) (aenv : ArrEnv) (off : Nat) (r : RotSym) : RotN :=
  ⟨r.neg, ⟨r.exp.eval env aenv⟩,
   (r.axis.map (fun f => (⟨f.reg.offset off + f.qubit.eval env aenv, f.kind⟩ : PFactor))).mergeSort
     (fun a b => a.qubit ≤ b.qubit)⟩


/-! ### The four leaf recipes, as symbolic rotations. -/

/-- `Rz q k` = `diag(1, e^{−iπ/2^k})` — one `Z[q]` rotation at depth `k+1`, sign negative.
See the module header for the derivation; §2 checks it numerically. -/
def rzRotSym (q k : GExpr) : RotSym :=
  ⟨true, .add k (.lit 1), [⟨q, PKind.z, .q⟩]⟩

/-- `ctrl a (Rz b k)` — the coherent controlled phase, as three `Z`-type rotations at depth `k+2`
with signs `−, −, +`.  This is `cpRungRots` (`FormalRV/Descent/ExactQFTInPPM.lean`) written
symbolically; §2 pins that the two agree constructor for constructor at every ground `(d, x, y)`. -/
def cpRungSym (k a b : GExpr) : List RotSym :=
  [ ⟨true,  .add k (.lit 2), [⟨a, PKind.z, .q⟩]⟩
  , ⟨true,  .add k (.lit 2), [⟨b, PKind.z, .q⟩]⟩
  , ⟨false, .add k (.lit 2), [⟨a, PKind.z, .q⟩, ⟨b, PKind.z, .q⟩]⟩ ]

/-! ## §2. The compiler.

Structure-preserving, no evaluation.  `.ctrl` is matched at the `Rz` body only: a quantum control
over anything else is refused, because `Gate.ctrlBy` cannot express it and silently costing the body
unchanged is the exact under-count `costN?`'s docstring warns about. -/

/-! **The emitter lives after the rules**, in §2f′, below `gateRotsSym`, `quarterRot` and
`injectTRot`, so it can call them: it compiles a `Circ` to PPM in one pass and leaves no `.gate` or
`.rot` IOUs for later passes to redeem. -/

/-! ## §2c. Compiling the gate leaves to PPM.

A `gate CX q[a], q[b]` line is not a PPM program -- it is an uncompiled gate sitting in one.  In
Pauli-based computation every operation is a Pauli-product rotation or a Pauli measurement, and a
CNOT is three π/4 rotations.  These are the symbolic mirror of
`PauliRotation/Compiler/GateDictionary.lean`, whose ground versions are verified --
`gateRots_countPi8` proves their T-count equals `Gate.tcount` on the nose.

The angle convention is the one `rzRotSym` fixes: `RotSym.exp` is the `e` in `pi/2^e`.  So
`piHalf = 1`, `piQuarter = 2`, `piEighth = 3`, and `exp ≤ 2` is Clifford while `exp = 3` is the
T-type rotation that must consume a magic state. -/

/-- `X q` -- one π/2 rotation about X. -/
def xRotsSym (q : GExpr) : List RotSym := [⟨false, .lit 1, [⟨q, PKind.x, .q⟩]⟩]

/-- `CX c t` -- three π/4 rotations.  `GateDictionary.cnotGate`, symbolically. -/
def cxRotsSym (c t : GExpr) : List RotSym :=
  [ ⟨false, .lit 2, [⟨c, PKind.z, .q⟩, ⟨t, PKind.x, .q⟩]⟩
  , ⟨true,  .lit 2, [⟨c, PKind.z, .q⟩]⟩
  , ⟨true,  .lit 2, [⟨t, PKind.x, .q⟩]⟩ ]

/-- `H q` -- the Z-X-Z Euler decomposition, three π/4 rotations. -/
def hRotsSym (q : GExpr) : List RotSym :=
  [ ⟨false, .lit 2, [⟨q, PKind.z, .q⟩]⟩
  , ⟨false, .lit 2, [⟨q, PKind.x, .q⟩]⟩
  , ⟨false, .lit 2, [⟨q, PKind.z, .q⟩]⟩ ]

/-- `CCZ a b c` -- seven π/8 rotations: `+` on the three singles and the triple, `-` on the three
pairs.  T-count 7, no ancilla, and the rotation IR shows it directly.

`GateDictionary.cczGate` states its formula for `a < b < c` and `gateRots` sorts its operands
first.  Sorting is impossible here -- the operands are `GExpr`s, not numbers -- but it is also
unnecessary: the seven-rotation set is symmetric under permuting `a b c`, so the sort only picks a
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

/-- **Every gate leaf, as PPM rotations.**  `GateDictionary.gateRots`, symbolically. -/
def gateRotsSym : GateS → List RotSym
  | .I         => []
  | .X q       => xRotsSym q
  | .CX c t    => cxRotsSym c t
  | .CCX a b t => hRotsSym t ++ cczRotsSym a b t ++ hRotsSym t

/-! ## §2d. The synthesis split: which rotations are already Clifford+T, and which are not.

With `RotSym.exp` the `e` in `pi/2^e`:

    e = 1   π/2   Pauli-type      Clifford
    e = 2   π/4   S-type          Clifford
    e = 3   π/8   T-type          non-Clifford -- consumes one magic state
    e ≥ 4         smaller angle   non-Clifford -- needs synthesis
    e symbolic     unknown angle   needs synthesis, and the T-count depends on e

So a rotation at a literal `e ≤ 3` is already a Clifford+T primitive and stays.  A rotation whose
exponent is a parameter is the one case no fixed gadget can express, and it becomes `ppmRot`.

The resource fields are array parameters, not numbers I chose.  `tSynth[e]`, `synthAnc[e]` and
`synthBits[e]` are indexed by the exponent and must be bound by the program's parameter point.  A
synthesis policy -- Ross-Selinger at a stated ε, an exact ladder, a truncation -- decides what they
are; this file must not, because a T-count invented in the IR is a resource estimate with no source.
Naming the unknown is honest; guessing it is not. -/

/-- Is this exponent closed and already a Clifford+T primitive?

`match r.exp with | .lit n` is not enough, and it classified 495 of the corpus's rotations
wrongly.  `rzRotSym` builds `exp = k+1`, so a Clifford rotation arrives as `.add (.lit 0) (.lit 2)`
-- a constant, but not a `.lit`.  Testing the constructor instead of the value sent every one of
them to `ppmRot` as though its angle were a parameter.

`closedE` decides whether the exponent mentions a parameter, and `closedE_eval` (GateLang.lean)
proves a closed expression evaluates the same in every environment -- so evaluating it in the empty
one is sound rather than a convenient guess. -/
def RotSym.isPrimitive (r : RotSym) : Bool :=
  closedE r.exp && r.exp.eval [] [] ≤ 3

/-! ## §2e. How many magic states a program consumes, parametrically.

A π/8 rotation is not a primitive: it is executed by consuming one distilled magic state, and the
count is what any allocator needs before it can hand out ancilla wires.  This computes it as a
`GExpr` in the program's own parameters, so a loop over `n` trips contributes `n · (body count)`
rather than an unrollable number.

Three arms are deliberately conservative, and each over-counts rather than under-counts, because
an allocator that under-counts hands out a wire twice:

* `cond` is a runtime branch -- the magic is drawn only if the outcome selects it, but which
  outcome is not known until execution, so it is counted as if always taken.
* `ite` is a compile-time branch -- exactly one arm survives elaboration, but which one depends on
  the parameter point, so both are counted.
* `call` is counted as zero, and that is the one place this is not conservative -- see below. -/

/-- **Constant-fold a derived expression.**

`GExpr.prettyP` deliberately does not simplify -- its own comment records why: dropping `+ 0`
made `x+0` and `x` print alike and broke faithful round-tripping of a program term whose index
really is `… + 0`.  That reasoning is about program terms.  A magic-state count is a derived
quantity that never round-trips, and unfolded it reads
`0+(0+(0+(1+(1+(1+(1+(1+(1+(1+(0+(0+0)))))))))))` -- arithmetically right and useless to a reader.
So folding happens here, on the count, and never on the program. -/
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

/-- Is this the T-type rotation, `π/8`?  By value, not by constructor: `closedE` first, because
`exp = k+1` arrives as an `.add`, not a `.lit`. -/
def RotSym.isTType (r : RotSym) : Bool :=
  closedE r.exp && r.exp.eval [] [] == 3

/-- **The magic-state count, as an expression.**

The `call` arm returns zero and that is a known under-count, not a convention.  A callee
consumes magic too, and resolving it needs the gadget environment -- which for a recursive gadget
(`Lookup`'s `unaryQROMSegCoh` calls itself at `d-1`) is a recurrence, not a lookup.  So this
counts the magic a body draws directly.  Anything summing over a whole program must add the
callees' counts itself, and `callRefusals` is the existing companion that says how many calls were
not followed. -/
def QParamPPMAST.magicCountRaw : QParamPPMAST → GExpr
  | .rot r              => if r.isTType then .lit 1 else .lit 0
  | .ppmRot _ _ _ m _ _ _ _ => m
  -- One, NOT zero -- and that is what makes the count invariant under `injectT`.  Before the
  --   pass the demand is carried by the π/8 rotations; after it, by the prepared states.  Scoring
  --   `prepMagic` as 0 would make injection look like it eliminated the cost it actually names.
  -- But it discriminates on the species, and it did not have to before `yState` existed.
  --   `|Y+>` is a stabiliser state -- the π/4 gadget's ancilla, made by a Clifford from `|0>` with
  --   no factory anywhere -- so charging for it would invent magic the program never drew.  The
  --   corpus has 1032 S-type rotations, so scoring them 1 each would roughly triple the T count.
  | .prepMagic sp _     => if sp.isMagic then .lit 1 else .lit 0
  -- One distilled resource, like `|CCZ⟩` — not seven `T`, and not zero (the wildcard below).
  | .prepAutoCcz _      => .lit 1
  | .app a b            => .add a.magicCountRaw b.magicCountRaw
  | .cond _ b           => b.magicCountRaw
  | .condNot _ b        => b.magicCountRaw
  | .embed _ b          => b.magicCountRaw
  | .ite _ x y          => .add x.magicCountRaw y.magicCountRaw
  | .forRange _ lo hi b => .mul (.sub hi lo) b.magicCountRaw
  | .forRangeH _ lo hi b => .mul (.sub hi lo) b.magicCountRaw
  | .forRangeDown _ hi b => .mul hi b.magicCountRaw
  | .call _ _ _         => .lit 0
  | _                   => .lit 0

/-! ## §2f. T-injection: the π/8 rotation consumes a prepared magic state.

A π/8 rotation is not an operation the hardware has.  It is performed by consuming a distilled
`|T⟩`, and until this pass ran, a `.rot` at `exp = 3` merely *implied* that -- `magicCount` could
add it up, but nothing in the program prepared anything or named where it went.

The gadget (Litinski, *A Game of Surface Codes*, §3.2 -- one-bit teleportation):

    prepare |T> -> anc[a]
    measure <P> Z anc[a] -> m[0]      the joint measurement: data and resource in one product
    when m[0]: rot <P> by pi/2^2      the S-type correction, Clifford, free at this layer
    measure X anc[a] -> m[1]          consume the ancilla; this is what frees the site
    when m[1]: frame <P>              the Pauli byproduct, frame-only, zero operations

The shape is implemented; the identity is not proved here.  That the five lines above equal
`P_{π/8}` is the textbook construction, and this file does not verify it -- there is no
measurement-based rotation identity in the repo to appeal to.  It is an open obligation, recorded
as one, not a theorem.

Why one ancilla site serves the whole program.  `.app` is sequential composition, so every
injection completes -- prepare, measure, measure -- before the next begins, and the site is free
again.  The number of magic states (thousands) is therefore not the number of ancilla sites (one).
That distinction is already the one `ppmRot` writes down when it says `3·eps magic states anc[0,1)`:
many states, one site.  A `for` loop does not change this -- its trips are sequential too.

And the site must be in the `anc` register, not `q`.  `RotSym.eval` adds a call's `@ shift(k)`
to every `q` factor, so an injection ancilla in the `q` space would move with the caller's placement
-- straight into another gadget's data.  Same for the outcome bits: `m[0]`/`m[1]` are the PPM
outcome register, so a gadget body never has to know the program's record width to avoid it. -/

/-- **One π/4 (S-type) rotation, as the measurement gadget that performs it.**

This replaces a `frameC`, and the `frameC` was deleted on the way down.  `events`/`eventsIn`
both map `.frameC _ => []` -- correctly, because `PPMStmt.frame` carries a Pauli and emitting one
would write `Z` where the program said `S`.  So the old π/4 arm produced an instruction with no
ground form at all, and every Clifford in the corpus vanished: a `CX` is three π/4 rotations and an
`H` is three more.  Measured on DJ at `n = 3`: 12 Cliffords in, **0** out.

A Clifford in PPM is a measurement, not a frame.  The gadget is

    prepare |Y+> -> anc[a]
    measure <P> Z anc[a] -> m[m0]      the joint measurement: data and resource in one product
    measure X anc[a]     -> m[m1]      consume the ancilla; this is what frees the site
    when m[m0]: frame <P>
    when m[m1]: frame <P>
    (if neg)    frame <P>

Two independent `when`s are the XOR parity.  `lowerRotN` corrects this rotation with
`.correct [c, c+1] P`, an XOR of two outcomes, and `QParamPPMAST` has no parity condition -- `.cond`
takes one site and nesting gives AND, not XOR.  But a Pauli applied twice is the identity, so
applying `P` once per set outcome applies `P^(m0+m1) = P^(m0 XOR m1)`.  No new constructor.

The ancilla must be `|Y+>`.  Over a general Pauli-product axis on 1, 2 and 3 data qubits: `|0>` 4/28 branches, `|+>` 8/32, `|Y->` 8/32, **`|Y+>` 32/32** — and 340/340 across
the multi-qubit sweep.  `|Y+>` is a stabiliser state, so it is not charged as magic
(`MagicSpecies.isMagic`).

The `neg` arm is a separate claim and it is `exp(+iπP/4) ≐ exp(-iπP/4)·P`, validated §B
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

The order is not the textbook one, AND the reason is the ancilla site.  `measure X anc[a]` is
what frees the site, so it is moved ahead of the S-correction; the correction is then a `quarterRot`
gadget that reuses the same site instead of demanding a second one.  Both moves are legal because
the operations commute: `measure X anc[a]` acts on the ancilla alone and the correction on the data
alone, and the two data-side corrections are both generated by `P`.  Validated, not asserted --
§C (360/360 branches equal `exp(-iπP/8)`) and §E (the site is unentangled when handed back, worst
defect 8.9e-16).

**And the negative rotation was wrong on every branch.**  `|T>` is prepared whatever the sign,
so the gadget performs `exp(-iπP/8)`; the old code let `r.neg` enter only as the sign of the
S-correction, which fixes nothing -- `cond m[0]` fires on the branch that is already `T†` and
leaves the `T` branch alone.  Measured §F: at `neg = true` the old shape matched the target on
**0 of 120** branches, with Born probabilities summing to exactly 1 on every one of them, so no
normalisation check could see it.  **108 of the corpus's 252 T-injections are negative.**

The fix is one unconditional S†, because `exp(-iπP/8)·exp(+iπP/4) = exp(+iπP/8)` -- i.e. run the
positive injection, which lands on `T` on every branch, then apply `S†` once.  §F: 480/480. -/
def injectTRot (a b c : GExpr) (r : RotSym) : QParamPPMAST :=
  QParamPPMAST.seqAll <|
    [ .prepMagic .tState a
    , .measP (r.axis ++ [⟨a, .z, .anc⟩]) ⟨.lit 0, .m⟩
    , .measP [⟨a, .x, .anc⟩] ⟨.lit 1, .m⟩
    , .cond ⟨.lit 1, .m⟩ (.frameP r.axis)
    , .cond ⟨.lit 0, .m⟩ (quarterRot b 2 3 ⟨false, .lit 2, r.axis⟩)
    ] ++ (if r.neg then [quarterRot c 4 5 ⟨true, .lit 2, r.axis⟩] else [])

/-! ## §2f′. The one rotation rule — and the emitter that uses it.

**This replaced three passes and three copies of the same rule.**  `toQParamPPMAST` sat above
`gateRotsSym`, so it could not call it: it emitted `.gate`/`.rot` IOUs that `compileGates`,
`synthesise` and `injectT` redeemed on three later sweeps of the whole tree.  The cost was that the
same decomposition lived in three places — `H` expanded inline as a byte-identical copy of
`hRotsSym`, `ctrl (Rz)` inline as `cpRungSym`, and `X`/`CX`/`CCX` deferred to `gateRotsSym` — and
the AST carried two constructors that are not PPM at all.

Order was the fix.  With the rules stated first the emitter simply calls them.  `gateRotsSym` is
untouched, so `QParamPPM/DictBridge.lean`'s proof that it is the verified ground gate dictionary
still covers every gate this compiler emits. -/

/-- A rotation no fixed gadget can express: it becomes a `ppmRot` that names its resource.

The resource fields are array parameters, not numbers this file chose.  `tSynth[e]`,
`synthAnc[e]` and `synthBits[e]` are indexed by the exponent and must be bound by the program's
parameter point.  A synthesis policy — Ross–Selinger at a stated ε, an exact ladder, a truncation —
decides what they are; this file must not, because a T-count invented in the IR is a resource
estimate with no source.  Naming the unknown is honest; guessing it is not.

The sign is `r.neg`, copied, not derived.  `rzRotSym` always sets `neg := true`, so a `.ppmRot`
without it would compile every parametric `Rz` in the corpus to its adjoint, and neither the
renderer nor the reader could recover the direction.  `ppmRotSynth` is the one place the sign
enters a `.ppmRot`, and `QParamPPM/Ast.lean`'s `substE` is the one place it must survive
re-emission when the compiler inlines a gadget call.  §7d′'s two guards (`Validation.lean`) are
the only things in the tree that observe the bit: a hardcoded `false`, or `!r.neg`, would leave
every other pin green and the corpus byte-identical.

The resource fields below take no sign index.  The adjoint of a Clifford+T sequence is a
Clifford+T sequence of the same T-count, ancilla count and bit count, so `tSynth[e]`, `synthAnc[e]`
and `synthBits[e]` are shared by both directions.  14 of the corpus's 19 `ppmrot` lines carry a
leading `-`; the other 5 are `cpRungSym`'s two-factor rung, which is positive. -/
def ppmRotSynth (r : RotSym) : QParamPPMAST :=
  .ppmRot r.neg r.axis r.exp
    (.idx "tSynth" r.exp)
    (.lit 0) (.idx "synthAnc" r.exp)
    (.lit 0) (.idx "synthBits" r.exp)

/-- **Every rotation, to what it actually is.**  Total, and decided by the value of the exponent.

    e = 0   −I     a global phase        →  nothing
    e = 1   π/2    the Pauli itself      →  a Pauli frame update, zero operations
    e = 2   π/4    S-type Clifford       →  the `|Y+⟩` gadget
    e = 3   π/8    non-Clifford          →  T-injection, one magic state
    e ≥ 4 / open   smaller or unknown    →  `ppmRot`, naming its synthesis resource

PPM has no rotation instruction — the only physical operation is a joint Pauli measurement, and
a Clifford is never executed at all; it is commuted into the frame.  That is why Litinski calls
Clifford gates free, and it makes the artifact cheaper, not dearer.

**Commuting the Cliffords is not a speed-up and nothing is traded against correctness.**  Two π/4
rotations about one axis
are a π/2 rotation, i.e. a Pauli — which this very function sends to `.frameP`, an instruction with
no gadget, no ancilla and no measurement.  Leaving them apart emits two `|Y+⟩` gadgets to perform
something that is free.  The deferral is not an optimisation bolted onto a PPM compiler; it is what
makes the output a PPM program at all.

And the proof the reordering owes is paid.  `QParamPPM/RotMerge.lean` states
the rewrite, `#guard`s it as an operator (not just as a term shape), routes its one side condition
through the three-valued `commutesDExact`, and `QParamPPM/Denote.lean` §3b proves
`mergeCliffords_denote` — the merge preserves the value column — with no side condition at all,
because bit flips commute unconditionally.  See §2f″ for where the emitter applies it.

`e = 0` is dropped (`.nop`), not kept as a surviving `.rot`.  `exp(∓iπP) = −I` is a global
phase.  Dropping it is sound here only because `.cond` is a classical condition — a
classically-conditioned global phase stays global.  A quantum control would make it relative, and
quantum controls are decomposed to Clifford+T before they ever reach this function; they never
arrive as `.cond`.

The exponent is tested by value, not by constructor.  `rzRotSym` builds `exp = k+1`, so a
Clifford rotation arrives as `.add (.lit 0) (.lit 2)` — a constant that is not a `.lit`.  Matching
the constructor would misclassify 495 of the corpus's rotations as parametric. -/
def rotToPPM (site : GExpr) (r : RotSym) : QParamPPMAST :=
  if closedE r.exp then
    match r.exp.eval [] [] with
    | 0 => .nop
    | 1 => .frameP r.axis
    | 2 => quarterRot site 0 1 r
    | 3 => injectTRot site (.add site (.lit 1)) (.add site (.lit 2)) r
    | _ => ppmRotSynth r
  else ppmRotSynth r

/-- **How many resource sites one rotation consumes.**  A π/8 injection consumes three: the `|T⟩`
it teleports through, and one `|Y+⟩` for each of the two S-corrections `injectTRot` may run.
Writing them all on the same site would be legitimate only if the site were re-prepared between
uses — and `prepMagic` emits no ground event, so on the ground rail it never is. -/
def rotAncSlots (r : RotSym) : Nat :=
  if closedE r.exp then
    match r.exp.eval [] [] with
    | 2 => 1
    | 3 => 3
    | _ => 0
  else 0

/-- **Send a list of rotations to PPM, each on its own resource site.**  Returns the block and the
next free site.  The one copy: `PendingRun.flushAt` and `gateToPPM` both go through it, so the
site discipline cannot drift between the run rule and the leaf rule. -/
def rotsToPPMFrom (base : GExpr) (rs : List RotSym) : QParamPPMAST × Nat :=
  let step := fun (acc : List QParamPPMAST × Nat) (r : RotSym) =>
    (acc.1 ++ [rotToPPM (.add base (.lit acc.2)) r], acc.2 + rotAncSlots r)
  let (blocks, used) := rs.foldl step ([], 0)
  (QParamPPMAST.seqAll blocks, used)

/-- **Every gate, through the one verified dictionary.**  `gateRotsSym` is what `DictBridge.lean`
proves equal to the ground `GateDictionary`; composing it with `rotToPPM` is the whole gate rule.

This is the leaf-local rule, and the emitter does not call it directly — see §2f″.  A gate is
compiled as part of the straight-line run it sits in, so that a Clifford can cancel against its
neighbour.  On a run of one gate the two agree, which is what `#guard`s in §7d pin. -/
def gateToPPM (g : GateS) : QParamPPMAST :=
  (rotsToPPMFrom (.lit 0) (gateRotsSym g)).1

/-! ## §2f″. The straight-line run — where the deferred Clifford frame is flushed.

**Deferring a Clifford is not a speed-up bought against correctness**: it is what makes a PPM
program a PPM program.  Litinski's whole point is that a Clifford is never executed —
`rotToPPM` already sends a π/2 rotation to `.frameP`, an instruction with no gadget, no ancilla and
no measurement.  Two π/4 rotations about one axis are a π/2 rotation, so leaving them apart emits
two `|Y+⟩` gadgets to perform something that costs nothing at all.  Not deferring would avoid a
proof obligation, not protect correctness, and `QParamPPM/RotMerge.lean` discharges that obligation
with `#guard`s over the operator itself.

What is and is not crossed.  A run is a maximal chain of unitary leaves in a `.seq` spine.
Everything else is a barrier and closes the run: a `measure`, a `cif`, an `ite`, a loop header, an
`embed` (which moves wires, so the axes on either side are not in one frame) and a `.call` (whose
body is not visible here, and which this compiler never inlines).  The barrier list is the
correctness argument; adding a constructor to the run set is a claim about that constructor.

And each run carries its own distinctness witness.  The reordering rule must decide whether two
symbolic wire expressions are the same wire.  It cannot in general — so it is told, by the run's own
gate leaves: a `CX c t` asserts `c ≠ t` and a `CCX a b t` asserts its three operands pairwise
distinct.  That adds nothing to what this compiler already assumes: `DictBridge.bridge_CX` takes
exactly that hypothesis, and `bridge_CX_needs_distinct` proves the gate rule is false without it.
Measured: the witness is worth 30 of the 86 π/4 rotations
the pass removes, and without it those 30 would be merges nothing could justify. -/

/-- The rotation stream of one leaf — `none` for every constructor that breaks a run. -/
def Circ.runRots : Circ → Option (List RotSym)
  | .skip             => some []
  | .X q              => some (gateRotsSym (.X q))
  | .CX a b           => some (gateRotsSym (.CX a b))
  | .CCX a b c        => some (gateRotsSym (.CCX a b c))
  | .H q              => some (hRotsSym q)
  | .Rz q k           => some [rzRotSym q k]
  | .ctrl a (.Rz b k) => some (cpRungSym k a b)
  | _                 => none

/-- **The distinctness one gate leaf declares about its own operands** — and nothing else.

This is `opsOK`, the ground dictionary's own precondition, written as data.  It says nothing about
wires belonging to two different leaves; `H a ; CX b c` never asserts `a ≠ b`, because only the
program's `requires` could know that and this function cannot read it. -/
def Circ.runDistinct : Circ → PauliAlgebra.DistinctWires
  | .CX a b    => [(a, b)]
  | .CCX a b c => [(a, b), (a, c), (b, c)]
  | _          => []

/-- `.app` that does not manufacture `.nop` noise.  A run that merges away entirely is `.nop`, and
sequencing it would print an empty statement into every artifact. -/
def QParamPPMAST.appS : QParamPPMAST → QParamPPMAST → QParamPPMAST
  | .nop, b => b
  | a, .nop => a
  | a, b    => .app a b

/-- **A straight-line run still open**: the rotations gathered so far, and the distinctness their
own leaves declared. -/
structure PendingRun where
  rots     : List RotSym
  distinct : PauliAlgebra.DistinctWires
  /-- The next free resource site.  Each rotation gets its own site: if every
  `quarterRot`/`injectTRot` named `anc[0]`, a program's rotations would all teleport through one
  site, which is legitimate only if the site is re-prepared between uses, and `prepMagic` emits
  no ground event. -/
  ancNext  : GExpr

def PendingRun.emptyAt (e : GExpr) : PendingRun := ⟨[], [], e⟩
def PendingRun.empty : PendingRun := PendingRun.emptyAt (.lit 0)

/-- Extend the open run with one leaf's rotations and one leaf's distinctness. -/
def PendingRun.push (p : PendingRun) (c : Circ) (rs : List RotSym) : PendingRun :=
  ⟨p.rots ++ rs, p.distinct ++ Circ.runDistinct c, p.ancNext⟩

/-- **Close the run**: merge its Cliffords, then send every surviving rotation to PPM, each on its
own resource site.  Returns the block and the next free site. -/
def PendingRun.flushAt (p : PendingRun) : QParamPPMAST × GExpr :=
  let (blk, used) := rotsToPPMFrom p.ancNext (RotMerge.mergeCliffords p.distinct p.rots)
  (blk, .add p.ancNext (.lit used))


/-- The block alone, for callers that do not thread the site counter. -/
def PendingRun.flush (p : PendingRun) : QParamPPMAST := p.flushAt.1

/-- A loop's local resource ordinal. The literal-zero case keeps existing zero-based
programs' symbolic syntax unchanged. -/
def loopOrdinal (v : String) (lo : GExpr) : GExpr :=
  match lo with
  | .lit 0 => .var v
  | _ => .sub (.var v) lo

/-- Preserve a symbolic footprint; evaluate only an expression proved structurally closed. -/
def loopPitch (footprint : GExpr) : GExpr :=
  if closedE footprint then .lit (footprint.eval [] []) else footprint

/-- The lower bound and incoming base must survive the loop binder, and a uniform pitch must
not depend on that binder. Varying footprints require a separately proved allocation bound. -/
def loopLayoutOK (v : String) (lo base footprint : GExpr) : Bool :=
  !(lo.freeVars []).contains v && !(base.freeVars []).contains v &&
    !(footprint.freeVars []).contains v

/-- Folding a closed footprint never evaluates away an unsupplied program parameter. -/
theorem loopPitch_eval (footprint : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    (loopPitch footprint).eval env aenv = footprint.eval env aenv := by
  unfold loopPitch
  split
  · exact (closedE_eval footprint (by assumption) env aenv).symm
  · rfl

/-- Select one binder-independent allocation ceiling, retaining the previous
constant folding and symbolic syntax for uniform loops. -/
def loopFootprint (v : String) (hi raw : GExpr) : Option GExpr :=
  (FormalRV.QParam.ExprBounds.upperBound v hi raw).map loopPitch

/-- A successfully selected pitch does not capture its loop binder. -/
theorem loopFootprint_not_free {v : String} {hi raw pitch : GExpr}
    (h : loopFootprint v hi raw = some pitch) : v ∉ pitch.freeVars [] := by
  simp only [loopFootprint, Option.map_eq_some_iff] at h
  obtain ⟨bound, hb, rfl⟩ := h
  unfold loopPitch
  split
  · simp [FormalRV.Symbolic.NExpr.freeVars]
  · exact FormalRV.QParam.ExprBounds.upperBound_not_free hb

/-- Every iteration's counted footprint fits the selected pitch. -/
theorem loopFootprint_eval_le {v : String} {hi raw pitch : GExpr}
    (h : loopFootprint v hi raw = some pitch) (env : VarEnv) (aenv : ArrEnv) (k : Nat)
    (hk : k < hi.eval env aenv) :
    raw.eval ((v, k) :: env) aenv ≤ pitch.eval env aenv := by
  simp only [loopFootprint, Option.map_eq_some_iff] at h
  obtain ⟨bound, hb, rfl⟩ := h
  simpa only [loopPitch_eval] using
    FormalRV.QParam.ExprBounds.upperBound_eval_le hb env aenv k hk

/-- Uniform layouts preserve the existing emitted AST exactly. -/
theorem loopFootprint_of_not_free (v : String) (hi raw : GExpr)
    (h : v ∉ raw.freeVars []) : loopFootprint v hi raw = some (loopPitch raw) := by
  simp only [loopFootprint, FormalRV.QParam.ExprBounds.upperBound_of_not_free v hi raw h,
    Option.map_some]

/-- Compile `c` with a straight-line run already open, returning what is closed and what is still
open at the end.

The pending run is why runs are maximal across arbitrary `seq` nesting.  `.prog` bodies are
right-nested (`parseBlock` in `FormalRV/QParamSpec/Parser/StatementsAndSpecs.lean` builds
`stmt ; rest`), so a compiler that only merged within one `seq` node would see every statement alone
and merge nothing across statements — which is the entire win.  Handing the tail back to the caller
instead makes the nesting irrelevant.

Every recursive call is on a strict subterm, so this is structurally recursive and not `partial`.
That is deliberate: a `partial` emitter has no equations, and the compiler-correctness theorem this
layer exists for would have nothing to rewrite with. -/
def Circ.toPPMPending (pend : PendingRun) : Circ → Option (QParamPPMAST × PendingRun)
  -- The run leaves — nothing is emitted, the stream simply grows.
  | .skip             => some (.nop, pend)
  | .X q              => some (.nop, pend.push (.X q) (gateRotsSym (.X q)))
  | .CX a b           => some (.nop, pend.push (.CX a b) (gateRotsSym (.CX a b)))
  | .CCX a b c        => some (.nop, pend.push (.CCX a b c) (gateRotsSym (.CCX a b c)))
  | .H q              => some (.nop, pend.push (.H q) (hRotsSym q))
  | .Rz q k           => some (.nop, pend.push (.Rz q k) [rzRotSym q k])
  | .ctrl a (.Rz b k) => some (.nop, pend.push (.ctrl a (.Rz b k)) (cpRungSym k a b))
  -- The spine — the pending run threads left to right, and only the tail is handed back.
  | .seq a b     => match Circ.toPPMPending pend a with
                    | some (a', p1) => match Circ.toPPMPending p1 b with
                                       | some (b', p2) => some (a'.appS b', p2)
                                       | none => none
                    | none => none
  -- The barriers — each flushes the open run before its own statement, and opens a fresh one.
  -- Every barrier threads the resource-site counter.  A flushed run reports the next free site
  -- and the run opened after it starts there, so no two rotations of a straight-line program share
  -- a site. Loop bodies are counted once, then placed at their iteration ordinal times a proved
  -- binder-independent ceiling. Each iteration receives a separate resource interval.
  | .measure q c =>
      let (blk, n) := pend.flushAt
      some (blk.appS (.meas q c), .emptyAt n)
  | .call nm as m =>
      let (blk, n) := pend.flushAt
      some (blk.appS (.call nm as m), .emptyAt n)
  -- A record parity is refused here: this emitter has no outcome-record counter to place the
  --   parity's destination record at.  The rule-based pass chain compiles it (`Dict.cifPar`).
  | .cifPar _ _ _ _ _ => none
  | .cif c b     =>
      let (blk, n) := pend.flushAt
      (Circ.toPPMPending (.emptyAt n) b).map fun r =>
        let (inner, n') := r.2.flushAt
        (blk.appS (.cond c (r.1.appS inner)), .emptyAt n')
  | .embed o b   =>
      let (blk, n) := pend.flushAt
      (Circ.toPPMPending (.emptyAt n) b).map fun r =>
        let (inner, n') := r.2.flushAt
        (blk.appS (.embed o (r.1.appS inner)), .emptyAt n')
  | .forRange v lo hi b  =>
      let (blk, n) := pend.flushAt
      match Circ.toPPMPending (.emptyAt (.lit 0)) b with
      | none => none
      | some r0 =>
          -- PASS 1 counts what one trip consumes; PASS 2 recompiles the body with its site base
          -- indexed by the trip.  Without this every trip reuses one set of sites, and a resource
          -- site is only reusable if it is re-prepared — which the ground rail cannot express.
          match loopFootprint v hi r0.2.flushAt.2 with
          | none => none
          | some bodySlots =>
            if loopLayoutOK v lo n bodySlots then
              (Circ.toPPMPending (.emptyAt (.add n (.mul (loopOrdinal v lo) bodySlots))) b).map
                fun r =>
                let (inner, _) := r.2.flushAt
                (blk.appS (.forRange v lo hi (r.1.appS inner)),
                 .emptyAt (.add n (.mul (.sub hi lo) bodySlots)))
            else none

  | .forRangeH v lo hi b =>
      let (blk, n) := pend.flushAt
      match Circ.toPPMPending (.emptyAt (.lit 0)) b with
      | none => none
      | some r0 =>
          -- PASS 1 counts what one trip consumes; PASS 2 recompiles the body with its site base
          -- indexed by the trip.  Without this every trip reuses one set of sites, and a resource
          -- site is only reusable if it is re-prepared — which the ground rail cannot express.
          match loopFootprint v hi r0.2.flushAt.2 with
          | none => none
          | some bodySlots =>
            if loopLayoutOK v lo n bodySlots then
              (Circ.toPPMPending (.emptyAt (.add n (.mul (loopOrdinal v lo) bodySlots))) b).map
                fun r =>
                let (inner, _) := r.2.flushAt
                (blk.appS (.forRangeH v lo hi (r.1.appS inner)),
                 .emptyAt (.add n (.mul (.sub hi lo) bodySlots)))
            else none

  | .forRangeDown v hi b =>
      let (blk, n) := pend.flushAt
      match Circ.toPPMPending (.emptyAt (.lit 0)) b with
      | none => none
      | some r0 =>
          -- PASS 1 counts what one trip consumes; PASS 2 recompiles the body with its site base
          -- indexed by the trip.  Without this every trip reuses one set of sites, and a resource
          -- site is only reusable if it is re-prepared — which the ground rail cannot express.
          match loopFootprint v hi r0.2.flushAt.2 with
          | none => none
          | some bodySlots =>
            if loopLayoutOK v (.lit 0) n bodySlots then
              (Circ.toPPMPending (.emptyAt (.add n (.mul (.var v) bodySlots))) b).map fun r =>
                let (inner, _) := r.2.flushAt
                (blk.appS (.forRangeDown v hi (r.1.appS inner)),
                 .emptyAt (.add n (.mul hi bodySlots)))
            else none

  -- The two `ite` branches share sites deliberately: exactly one of them runs, so reusing the
  -- same sites costs nothing and the footprint is the max rather than the sum.
  | .ite p x y   =>
      let (blk, n) := pend.flushAt
      match Circ.toPPMPending (.emptyAt n) x, Circ.toPPMPending (.emptyAt n) y with
      | some rx, some ry =>
          let (ix, nx) := rx.2.flushAt
          let (iy, ny) := ry.2.flushAt
          -- The sum, not the max.  Only one branch runs, so the max would suffice — but these are
          -- Expressions (a branch inside a loop has a trip-dependent base) and `GExpr` has no
          -- `max`. `n + cx + cy` is conservative: it wastes sites, it never overlaps.
          some (blk.appS (.ite p (rx.1.appS ix) (ry.1.appS iy)),
                .emptyAt (.add nx (.sub ny n)))
      | _, _ => none
  -- The refusals are unchanged: a quantum control over anything but `Rz`, and every `prim`.
  | .ctrl _ _    => none
  | .prim _ _    => none

/-- **The compiler.**  Open a run, compile, flush whatever is still open at the end. -/
def Circ.toQParamPPMAST (c : Circ) : Option QParamPPMAST :=
  (Circ.toPPMPending .empty c).map fun r => r.1.appS r.2.flush


/-! ## §2g. The parametric resource count -- with calls resolved.

The `call` arm was the whole problem.  `magicCount` scored a call as **0**, so `Grover`'s
top-level read `0 magic` -- every one of its Toffolis is behind a gadget call.  A per-body count is
useless as a program figure while calls are invisible.

Resolving one needs the gadget environment and a fuel bound.  A callee is looked up and counted
with its arguments substituted, so the count stays in the caller's parameters.  Recursion
(`unaryQROMSegCoh` calls itself) makes this a recurrence rather than a lookup, and fuel is what
makes it terminate -- so the figure is a count of the call tree up to `fuel` levels, which
`countsExhausted` reports rather than hides. -/

structure PPMCounts where
  meas    : GExpr := .lit 0     -- joint Pauli measurements: the only physical operation
  frame   : GExpr := .lit 0     -- frame updates, Pauli and Clifford: zero physical operations
  magicT  : GExpr := .lit 0     -- `|T⟩` states consumed
  /-- **The approximation error -- and it comes from decomposition, not from magic.**

  A distilled `|T⟩` is perfect here, so injecting one is exact: π/2, π/4 and π/8 all compile with
  zero error, and a gadget full of Toffolis approximates nothing.  Charging error per magic state
  was simply the wrong model.

  The error enters where a rotation has no exact Clifford+T form and must be synthesised into a
  finite sequence -- `ExactSynthesisImpossible.QFTinv_not_exactly_cliffordT` is the theorem that
  there is no such form.  That is the `ppmRot` case, and only it.

  `synthEps[e]` is an array parameter, not a number this file chose -- the same discipline
  `tSynth[e]`/`synthAnc[e]`/`synthBits[e]` already follow.  A synthesis policy (Ross-Selinger at a
  stated ε, an exact ladder, a truncation) decides it; inventing one here would be an error
  estimate with no source. -/
  synthEps : GExpr := .lit 0
  deriving Repr

-- `GExpr` has no `Inhabited`, so the record cannot derive one; `partial` needs it to build the
--   recursor's default.  The zero count is the natural inhabitant.
instance : Inhabited PPMCounts := ⟨⟨.lit 0, .lit 0, .lit 0, .lit 0⟩⟩

def PPMCounts.add (a b : PPMCounts) : PPMCounts :=
  ⟨.add a.meas b.meas, .add a.frame b.frame, .add a.magicT b.magicT,
   .add a.synthEps b.synthEps⟩

def PPMCounts.scale (k : GExpr) (a : PPMCounts) : PPMCounts :=
  ⟨.mul k a.meas, .mul k a.frame, .mul k a.magicT, .mul k a.synthEps⟩

def PPMCounts.fold (a : PPMCounts) : PPMCounts :=
  ⟨foldE a.meas, foldE a.frame, foldE a.magicT, foldE a.synthEps⟩

/-- **A memo table, not a re-expansion.**  Counting a call by walking the callee again at every
call site is exponential in the call graph: `Grover` with fuel 24 did not finish in ten minutes.
Each gadget is counted once, in its own parameters; a call then just substitutes its arguments into
that finished expression.  Linear in the program, and it is the same number. -/
abbrev CountMemo := List (String × (List String × PPMCounts))

/-- Count one body against a memo of already-counted gadgets.

A call the memo cannot answer scores zero -- a forward reference, or a gadget that calls
itself.  That is a genuine hole and `countsGap` reports it; it is not silently a number. -/
def QParamPPMAST.countsWith (memo : CountMemo) : QParamPPMAST → PPMCounts
  | .meas _ _           => ⟨.lit 1, .lit 0, .lit 0, .lit 0⟩
  | .measP _ _          => ⟨.lit 1, .lit 0, .lit 0, .lit 0⟩
  | .frameP _           => ⟨.lit 0, .lit 1, .lit 0, .lit 0⟩
  | .frameC _           => ⟨.lit 0, .lit 1, .lit 0, .lit 0⟩
  -- The species decides, not the constructor -- `|Y+>` is a stabiliser state and costs nothing.
  --   See `MagicSpecies.isMagic`; `magicCountRaw` makes the same discrimination and the two must
  --   not drift apart (`prepY_costs_no_magic` below pins them together).
  | .prepMagic sp _     => if sp.isMagic then ⟨.lit 0, .lit 0, .lit 1, .lit 0⟩
                                         else ⟨.lit 0, .lit 0, .lit 0, .lit 0⟩
  -- The only source of approximation error in the layer.
  | .ppmRot _ _ e m _ _ _ _ => ⟨.lit 0, .lit 0, m, .idx "synthEps" e⟩
  -- A record parity is classical: no measurement, no frame, no magic, no synthesis error.
  | .parityC _ _ _ _ _  => ⟨.lit 0, .lit 0, .lit 0, .lit 0⟩
  -- an `|AutoCCZ⟩` is one magic state (as `|CCZ⟩`); its nine sites are resource, not counts
  | .prepAutoCcz _      => ⟨.lit 0, .lit 0, .lit 1, .lit 0⟩
  -- A rotation is not counted: after `injectT` there are none, and the emitter refuses a file
  --   that still has one.  Pricing it would give the illegal instruction a cost.
  | .app a b            => (a.countsWith memo).add (b.countsWith memo)
  | .cond _ b           => b.countsWith memo
  -- a negated guard is charged unconditionally too: a resource ceiling, as `.cond`
  | .condNot _ b        => b.countsWith memo
  | .embed _ b          => b.countsWith memo
  -- A branch is the **sum**, not the max: this is a resource ceiling.  Which arm runs is not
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
  -- `nop`, `gate` and `rot` score zero and are written out rather than caught by a wildcard:
  --   a `gate` means `compileGates` did not run and a `rot` means `injectT` did not, and both are
  --   refused upstream.  A silent `_ => 0` would price a broken pipeline as a correct one.
  | .nop | .gate _ | .rot _ => ⟨.lit 0, .lit 0, .lit 0, .lit 0⟩

/-! ### The pin the comment above promised

`countsWith`'s `prepMagic` arm points at "`prepY_costs_no_magic` below pins them together".
**That theorem did not exist** — the reference was dangling, and the two counters
(`magicCountRaw` and `countsWith`) were free to drift apart on the species discrimination with
nothing to catch it. Written now.

`magicCount_agrees_on_species` is the load-bearing one: it is by `cases sp`, so a species added
later cannot pass unless it is classified consistently in both counters. That is exactly the
property `MagicSpecies.isMagic`'s own docstring says it wants ("an explicit match rather than
`!= .yState` so that a species added later has to be classified rather than defaulting into
free"). -/

/-- `|Y+⟩` is a stabiliser state: it costs no magic, in both counters. -/
theorem prepY_costs_no_magic (memo : CountMemo) (a : GExpr) :
    (QParamPPMAST.prepMagic .yState a).magicCountRaw = .lit 0
      ∧ ((QParamPPMAST.prepMagic .yState a).countsWith memo).magicT = .lit 0 :=
  ⟨rfl, rfl⟩

/-- And the control: `|T⟩` does cost, in both. Without this the theorem above would also hold of
a counter that scored everything zero. -/
theorem prepT_costs_one_magic (memo : CountMemo) (a : GExpr) :
    (QParamPPMAST.prepMagic .tState a).magicCountRaw = .lit 1
      ∧ ((QParamPPMAST.prepMagic .tState a).countsWith memo).magicT = .lit 1 :=
  ⟨rfl, rfl⟩

/-- **The two counters cannot drift apart on any species** — including one added later. -/
theorem magicCount_agrees_on_species (memo : CountMemo) (sp : MagicSpecies) (a : GExpr) :
    ((QParamPPMAST.prepMagic sp a).countsWith memo).magicT
      = (QParamPPMAST.prepMagic sp a).magicCountRaw := by
  cases sp <;> rfl

/-- `|AutoCCZ⟩` costs one magic state in both counters (not seven `T`, not zero). -/
theorem prepAutoCcz_costs_one_magic (memo : CountMemo) (a : GExpr) :
    (QParamPPMAST.prepAutoCcz a).magicCountRaw = .lit 1
      ∧ ((QParamPPMAST.prepAutoCcz a).countsWith memo).magicT = .lit 1 :=
  ⟨rfl, rfl⟩

/-- One pass: each gadget counted against what this pass has produced so far, plus `seed`. -/
def memoPass (gs : List PPMGadget) (seed : CountMemo) : CountMemo :=
  gs.foldl (fun memo g =>
    let m := memo ++ seed.filter (fun e => (memo.find? (fun x => x.1 == e.1)).isNone)
    memo ++ [(g.name, (g.params, (g.body.countsWith m).fold))]) []

/-- **The memo, to a fixpoint.**

One pass in declaration order is not enough, and the failure is silent.  `Lookup` declares
`unaryQROMCoh` before the `unaryQROMSegCoh` it calls, so a single forward pass scored that call `0`
and the whole file's magic count read `0` — a plausible number, not an error.  Iterating lets a
forward reference resolve on a later pass.

True recursion never resolves, and must not be made to look as though it had.
`unaryQROMSegCoh` calls itself, so each pass would add one level of the recurrence.  The count is a
lower bound and `memoGaps` names the gadget rather than letting the number stand unqualified. -/
def buildMemo (gs : List PPMGadget) : CountMemo :=
  (List.range (min gs.length 8)).foldl (fun seed _ => memoPass gs seed) []

/-- **The hole, reported rather than hidden.**  Every call this count could not answer --
a gadget not yet in the memo, which is a forward reference or recursion.  `unaryQROMSegCoh` calls
itself, so its count is the body's own operations and not its recursive descendants: a lower bound.
A number with an unreported gap is worse than no number. -/
def QParamPPMAST.countsGap (memo : CountMemo) : QParamPPMAST → List String
  | .call nm _ _        => if (memo.find? (fun e => e.1 == nm)).isSome then [] else [nm]
  | .app a b            => a.countsGap memo ++ b.countsGap memo
  | .cond _ b           => b.countsGap memo
  | .condNot _ b        => b.countsGap memo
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
  | .condNot _ b        => b.calleesOf
  | .embed _ b          => b.calleesOf
  | .ite _ x y          => x.calleesOf ++ y.calleesOf
  | .forRange _ _ _ b   => b.calleesOf
  | .forRangeH _ _ _ b  => b.calleesOf
  | .forRangeDown _ _ b => b.calleesOf
  | _                   => []

/-- **The recursive gadgets -- the ones whose count is a lower bound.**

`memoGaps` cannot find these, and believing otherwise is the trap.  After the fixpoint a
recursive gadget is in the memo -- put there by an earlier pass -- so no call looks unresolved.
What the memo holds for it is a bounded unrolling of its recurrence, not its count.  Recursion has
to be found in the call graph, which is what this does: transitive closure, then self-membership. -/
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

/-- **The calls the count could not answer, per gadget.**  A gadget still unresolved after the
fixpoint is genuinely recursive (directly or mutually), so its caller's figure is a lower bound.

Measured against the fixpoint memo.  Measuring against a single forward pass' final table is
what let `Lookup` report a clean `[]` beside a magic count of zero: the entry was added after
the gadget that needed it, so nothing looked missing. -/
def memoGaps (gs : List PPMGadget) : List (String × String) :=
  let memo := buildMemo gs
  gs.flatMap (fun g => (g.body.countsGap memo).eraseDups.map (fun c => (g.name, c)))

/-- Does this program carry a Clifford frame update?  The ground `PPMStmt` layer models Pauli
frames only, so `eventsIn` drops these rather than mis-writing them as Paulis.  A consumer that
grounds a program must check this first. -/
def QParamPPMAST.needsCliffordFrame : QParamPPMAST → Bool
  | .frameC _           => true
  | .cond _ b           => b.needsCliffordFrame
  | .condNot _ b        => b.needsCliffordFrame
  | .app a b            => a.needsCliffordFrame || b.needsCliffordFrame
  | .embed _ b          => b.needsCliffordFrame
  | .ite _ x y          => x.needsCliffordFrame || y.needsCliffordFrame
  | .forRange _ _ _ b   => b.needsCliffordFrame
  | .forRangeH _ _ _ b  => b.needsCliffordFrame
  | .forRangeDown _ _ b => b.needsCliffordFrame
  | _                   => false

/-- Every rotation still in the program.  PPM has no rotation instruction, so after the pass
this must be empty -- the emitter refuses to write a file otherwise. -/
def QParamPPMAST.strayRots : QParamPPMAST → List RotSym
  | .rot r              => [r]
  | .cond _ b           => b.strayRots
  | .condNot _ b        => b.strayRots
  | .app a b            => a.strayRots ++ b.strayRots
  | .embed _ b          => b.strayRots
  | .ite _ x y          => x.strayRots ++ y.strayRots
  | .forRange _ _ _ b   => b.strayRots
  | .forRangeH _ _ _ b  => b.strayRots
  | .forRangeDown _ _ b => b.strayRots
  | _                   => []

/-- Does this program use the `m` register?  A consumer that grounds it must bind `mBase` first,
or the outcome bits land on top of the records. -/
def QParamPPMAST.needsMBase : QParamPPMAST → Bool
  | .measP _ d          => d.reg == .m
  | .meas _ _           => false
  | .parityC _ _ s _ d  => s.reg == .m || d.reg == .m
  | .cond c b           => c.reg == .m || b.needsMBase
  | .condNot c b        => c.reg == .m || b.needsMBase
  | .app a b            => a.needsMBase || b.needsMBase
  | .embed _ b          => b.needsMBase
  | .ite _ x y          => x.needsMBase || y.needsMBase
  | .forRange _ _ _ b   => b.needsMBase
  | .forRangeH _ _ _ b  => b.needsMBase
  | .forRangeDown _ _ b => b.needsMBase
  | _                   => false

/-- **The rotations that are not Clifford+T.**

The owner's rule is absolute: *"There cannot be rotations.  All gates go through Clifford + T ->
PPM with Magic state."*  After `rotToPPM` a surviving `.rot` is legitimate only if
its angle is one of the three primitives -- `π/2` (Pauli), `π/4` (S), `π/8` (T).  Two ways to
violate that, and this catches both:

  * a parametric exponent -- should have become a `ppmRot`;
  * a closed exponent finer than `π/8` (say `π/32`) -- a fixed angle, but not a primitive, so it
    still owes a T-sequence.  `synthesise` routes on parametricity, so this one would slip past.

Returned as a list, not a Bool, so a refusal can say which angle. -/
def QParamPPMAST.nonCliffordT : QParamPPMAST → List RotSym
  | .rot r              => if r.isPrimitive then [] else [r]
  | .app a b            => a.nonCliffordT ++ b.nonCliffordT
  | .cond _ b           => b.nonCliffordT
  | .condNot _ b        => b.nonCliffordT
  | .embed _ b          => b.nonCliffordT
  | .ite _ x y          => x.nonCliffordT ++ y.nonCliffordT
  | .forRange _ _ _ b   => b.nonCliffordT
  | .forRangeH _ _ _ b  => b.nonCliffordT
  | .forRangeDown _ _ b => b.nonCliffordT
  | _                   => []

/-- The same count, folded so a reader can use it. -/
def QParamPPMAST.magicCount (p : QParamPPMAST) : GExpr := foldE p.magicCountRaw

end FormalRV.QParamPPM
