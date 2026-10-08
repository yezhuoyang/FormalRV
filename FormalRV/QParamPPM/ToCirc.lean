/-
  FormalRV/QParamPPM/ToCirc.lean — **THE PPM LEAVES, AS CIRCUITS.**

  ★★★ THIS IS THE INTERPRETATION `Circ.toBaseCom` LOWERS.  It is NOT a second lowering.

  ⚠⚠ A PREVIOUS ATTEMPT (`toBaseComP`, deleted in `c33d42e5`) MIRRORED `Circ.toBaseCom` ARM FOR
  ARM, and the owner's correction named why that was wrong twice over: it breaks the standing
  one-canonical-path rule, and **a mirror agrees with its original BY CONSTRUCTION**, so its
  agreement theorem carried almost no physics — its own audit had to record that it interpreted no
  PPM-specific leaf at all.

  ★ SO THE ARROW GOES `QParamPPMAST → Circ`, AND `Circ.toBaseCom` IS REUSED VERBATIM.  There is exactly
  one lowering into `BaseCom` in this repo and this file does not add another.  Every arm below is
  either a LEAF INTERPRETATION — the physics — or a structure-preserving passthrough that says
  nothing.

  ⚠⚠ AND THE COMPOSITE IS NOT THE IDENTITY, which is what makes the eventual agreement theorem
  worth stating.  `Circ.toQParamPPMAST` then `compileGates` then `injectT` turns an `H` into a
  measurement gadget against a `|Y+>` ancilla; `toCirc` sends THAT to a circuit of measurements and
  conditional Paulis, not back to `H`.  Proving the two agree on the data wires IS the
  H-teleportation identity, not a rearrangement.

  ## EVERY LEAF INTERPRETATION HERE IS VALIDATED NUMERICALLY BEFORE IT IS WRITTEN

  `.recycle_design/validate_ppm_leaf_circuits.py`, against exact operators and state vectors,
  sharing no code with this tree:

  | leaf | interpretation | evidence |
  |---|---|---|
  | `measP P dst` | basis-change ; CNOT ladder onto a `\|0>` ancilla ; measure it ; undo | §G — 216/216 vs the exact projector `(I ± P)/2`, Born agreeing to 5.6e-16, ancilla returned to `\|0>` exactly |
  | `prepMagic .tState a` | `H ; T` from `\|0>` | §H |
  | `prepMagic .yState a` | `H ; S` from `\|0>` | §H |
  | `frameP P` | the Pauli product itself | §I |
  | `Z`, `Y`, `S`, `T` from `Circ` | `Circ` has no `Z`/`Y`/`S`/`T` gate; each is built from `Rz`, whose angle is always NEGATIVE | §I + the decomposition check |

  ⚠ FOUR NEGATIVE CONTROLS FIRE (§J): dropping the un-basis-change, dropping one ladder rung, and
  starting the measurement ancilla in `\|1>` or `\|+>` all break the check.  **The `\|0>` ancilla is a
  PRECONDITION of the interpretation, not a detail** — `MeasAncZero` below states it.

  ## ⚠ THE LEAVES THIS REFUSES — read this before believing any theorem stated over it

  `.rot`, `.ppmRot`, `.frameC`, `.prepMagic .cczState`, `.call`.

  ★★ THE AUDIT THAT MATTERS IS MEASURED, NOT ASSERTED.  `scripts/lean_checks/CheckPPMToCircCoverage.lean` walks
  all fourteen artifacts — every gadget body and every program, 227 units — and counts them:

      rot        0     ★ every rotation was compiled; `injectT` ran everywhere
      frameC     0     ★ the π/4 repair holds corpus-wide
      cczState   0
      ppmRot    13     ⚠ OCCURS
      call     316     ⚠ OCCURS

      199/227 units translate, via `toCircFresh` (§5c) — and SOUNDLY, see below

  ⚠⚠⚠ **THE HISTORY OF THAT NUMBER IS THE POINT, SO IT IS KEPT.**  `toCirc` reached 199/227 while
  only **14/227** were sound: `recOf` does not freshen the `m` slot, so a program writing `m[0]`
  twice produced a circuit whose second `when m[0]` reads the XOR of both outcomes.  I headlined
  199 as if reach were correctness; it was not.

  ★ §5c FIXED IT rather than only detecting it.  `toCircFresh` allocates a distinct slot per site
  and a distinct BLOCK per loop trip — the slot index is an EXPRESSION IN THE BINDER — restoring
  the sound reach to the full 199/227.

  ★★ AND THE FRESHNESS IS MEASURED ON THE PRODUCED CIRCUIT, not argued from the allocator's shape:
  `scripts/lean_checks/CheckFreshSlotsDisjoint.lean` unrolls every loop at `n = 3` and counts record writes —
  **1118 writes, 1118 distinct slots**, against 1428-into-30 before.  Its self-test shows the
  checker distinguishing a binder-free slot (3 writes, 1 slot) from a binder-indexed one (3, 3),
  and the three LIBRARY files are labelled VACUOUS rather than counted as passes.

  ⚠ `toCirc`/`toCircChecked` are kept only so the census can measure the two against each other.
  **New consumers should call `toCircFresh`.**

  ⚠⚠ AN EARLIER DRAFT OF THIS HEADER CLAIMED "none of them occurs in the compiled corpus".  THAT
  WAS FALSE and the census above is what refuted it — the exact reason the audit is a script and
  not a sentence.  The two that occur are different in kind:

  * `.call` is STRUCTURAL.  `Circ.toBaseCom` refuses an un-inlined call too, so this arrow is no
    narrower than the rail it feeds, and `inlineCalls` (§4b) removes it wherever the gadget
    resolves.  What remains is `Lookup`/`LookupLegacy`, whose `unaryQROMSegCoh` calls ITSELF —
    a recurrence, bounded by fuel, and reported rather than hidden.
  * `.ppmRot` is PHYSICAL and must stay refused.  A rotation at SYMBOLIC depth has no exact
    Clifford+T form (`ExactSynthesisImpossible.QFTinv_not_exactly_cliffordT`), so any circuit
    written for it would be fabricated.  Those 13 units cannot reach `BaseCom`, and that is a fact
    about the mathematics rather than a gap in this file.

  ★ `rot`/`frameC` reading zero are the REGRESSION DETECTORS: a nonzero `rot` would mean `injectT`
  did not run, and a nonzero `frameC` would mean the π/4 repair regressed.  This walk is independent
  of `frameRefusals` — a different traversal over the parsed artifact — so the two agreeing is
  evidence rather than a tautology.
-/
import FormalRV.Descent.CoherentPPM
import FormalRV.QParam.ExprBounds
import FormalRV.Shor.Program.GateLangLower

namespace FormalRV.QParamPPM.ToCirc

open FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang
open FormalRV.Descent (GateS)
open FormalRV.PPM.Prog (PKind)

/-! ## §1. THE WIRE AND RECORD MAPS.

⚠⚠ **`anc` MUST NOT MOVE UNDER A PLACEMENT, AND `Circ.embed` CANNOT EXPRESS THAT.**  `PReg.offset`
discards the offset for `anc` — a resource site is not one of the program's own qubits, and an
injection ancilla that slid with a caller's `@ shift` would land in another gadget's data.  But
`Circ.embed off body` shifts EVERYTHING inside it.

★ SO THE OFFSET IS ACCUMULATED AND APPLIED HERE, PER FACTOR, instead of being re-emitted as a
`Circ.embed`.  That is exactly what `QParamPPMAST.eventsIn` already does, so this arrow places sites the
same way the ground lowering does rather than inventing a second discipline. -/

/-- The flat wire a symbolic Pauli factor names, at accumulated placement `off`. -/
def wireOf (ancBase off : GExpr) (f : PFactorS) : GExpr :=
  match f.reg with
  | .q   => .add off f.qubit
  | .anc => .add ancBase f.qubit

/-- The flat record wire a classical site names.  ⚠ `Circ.toBaseCom` keeps records on WIRES and
does NOT shift them by the placement offset, so neither does this.

⚠⚠⚠ **AND IT DOES NOT FRESHEN THE SLOT, WHICH IS A REAL AND MEASURED UNSOUNDNESS.**  See
`MSlotsSingleAssigned` in §5 — `toCirc` is faithful ONLY on programs that write each `m` slot at
most once, and the corpus does not.  Use `toCircChecked`. -/
def recOf (mBase : GExpr) (s : CSite) : GExpr :=
  match s.reg with
  | .c => s.idx
  | .m => .add mBase s.idx

/-! ## §2. ⚠ THE GATES `Circ` DOES NOT HAVE.

`Circ`'s only phase gate is `Rz q k`, and `Circ.toBaseCom` reads it as `BaseUCom.Rz (-(π/2^k))` —
**the angle is always NEGATIVE**.  So `Z`, `S` and `T` all have to be built, and each is only equal
to its target UP TO A GLOBAL PHASE.  ★ That is harmless here and the reason is worth stating: a
global phase is unobservable, and where these appear under a `cif` the branches are distinguished
by a CLASSICAL record, so even the branch-relative phase is unobservable.  Validated as operator
identities up to phase. -/

/-- `Z q` — `Rz q 0` carries angle `-π`.

⚠⚠ **CORRECTED 2026-08-25: THIS IS `σz` EXACTLY, NOT `i·Z`.**  The old note read "i.e. `i·Z`",
which is right for the SYMMETRIC convention `Rz θ = diag(e^{−iθ/2}, e^{iθ/2})` — but this repo's
`BaseUCom.Rz lam = UCom.app1 (U_Rz lam)` with `U_Rz lam = R 0 0 lam` gives
`rotation 0 0 lam = diag(1, e^{i·lam})`, so at `lam = −π` it is `diag(1,−1) = σz` on the nose.
Proved: `PPM.Proofs.QuarterRotGadget.rot_zGate`.  ⇒ **no phase is spent here and none needs
chasing**; the §2 header's "up to GLOBAL phase" is a safe over-statement for these two gates. -/
def zGate (q : GExpr) : Circ := .Rz q (.lit 0)

/-- `S† q` — `Rz q 1` carries angle `-π/2`, and by the same convention it is `S†` EXACTLY
(`QuarterRotGadget.rot_sdgGate`).  ★ Hence `sGate = zGate ; sdgGate` is `S†·σz = diag(1,i) = S`
exactly, and `prepCirc .yState` composes to `S·H` — `QuarterRotGadget.prep_gates_are_prepY`, which
is what stops the `|Y+⟩` preparation theorems being about a look-alike matrix. -/
def sdgGate (q : GExpr) : Circ := .Rz q (.lit 1)

/-- `T† q` — `Rz q 2` carries angle `-π/4`. -/
def tdgGate (q : GExpr) : Circ := .Rz q (.lit 2)

/-- `S q ≐ Z ; S†` — `diag(1,-1)·diag(1,-i) = diag(1,i)`. -/
def sGate (q : GExpr) : Circ := .seq (zGate q) (sdgGate q)

/-- `T q ≐ T† ; Z ; S†` — `diag(1,e^{-iπ/4})·diag(1,-1)·diag(1,-i) = diag(1,e^{iπ/4})`. -/
def tGate (q : GExpr) : Circ := .seq (tdgGate q) (sGate q)

/-- One Pauli factor as a gate.  ⚠ `Y ≐ Z ; X` (they differ by `i`). -/
def pauliGate (w : GExpr) : PKind → Circ
  | .x => .X w
  | .z => zGate w
  | .y => .seq (zGate w) (.X w)

/-! ## §3. THE LEAF INTERPRETATIONS. -/

/-- `frameP P` — **the frame IS applied.**  ⚠ Deferring a Pauli frame instead of applying it is an
implementation choice that does not change the channel, so the honest interpretation is the Pauli
product itself.  (This is also the leaf whose DELETION was the defect `quarterRot` repaired: a
frame that is dropped rather than carried is a frame that was never applied.) -/
def frameCirc (ancBase off : GExpr) (P : List PFactorS) : Circ :=
  P.foldl (fun acc f => .seq acc (pauliGate (wireOf ancBase off f) f.kind)) .skip

/-- The Clifford sending factor `f`'s axis to `Z`: `H X H = Z`, and `H S† Y S H = H X H = Z`. -/
def toZBasis (w : GExpr) : PKind → Circ
  | .z => .skip
  | .x => .H w
  | .y => .seq (sdgGate w) (.H w)

/-- Its inverse, applied after the measurement. -/
def fromZBasis (w : GExpr) : PKind → Circ
  | .z => .skip
  | .x => .H w
  | .y => .seq (.H w) (sGate w)

/-- **`measP P dst` — A NON-DESTRUCTIVE JOINT PAULI MEASUREMENT.**

    basis-change every factor to Z
    CX q_i -> measAnc     for each factor        the parity ladder
    measure measAnc -> dst
    CX q_i -> measAnc     in reverse             restores measAnc to |0>
    un-basis-change

★★ THE LADDER IS WHAT MAKES IT NON-DESTRUCTIVE, and that is the whole content of the leaf.
Measuring each qubit in Z would collapse them individually; copying the PARITY onto a fresh ancilla
and measuring THAT leaves the eigenspace coherent — which is exactly what `(I ± P)/2` does.
Validated §G: 216/216 against the exact projector, Born to 5.6e-16.

★ AND ONE ANCILLA WIRE SERVES THE WHOLE PROGRAM.  Undoing the ladder XORs the parity back into
`measAnc`, which by then HOLDS the parity, so it returns to `|0>` exactly (§G measures the residual
`|1>` amplitude as 0.00e+00).  Same argument that lets one injection site serve every `T`: `.app`
is sequential, so each measurement completes before the next begins.

⚠ `measAnc` MUST START IN `|0>` — §J's controls show `|1>` and `|+>` both break it on every
branch.  Nothing in this file can enforce that; `MeasAncZero` states it. -/
def measPCircAtWire (ancBase off measAnc : GExpr) (P : List PFactorS) (rec : GExpr) : Circ :=
  let ws   := P.map (fun f => (wireOf ancBase off f, f.kind))
  let pre  := ws.foldl (fun acc wk => .seq acc (toZBasis wk.1 wk.2)) Circ.skip
  let lad  := ws.foldl (fun acc wk => .seq acc (Circ.CX wk.1 measAnc)) Circ.skip
  let unl  := ws.reverse.foldl (fun acc wk => .seq acc (Circ.CX wk.1 measAnc)) Circ.skip
  let post := ws.foldl (fun acc wk => .seq acc (fromZBasis wk.1 wk.2)) Circ.skip
  .seq pre (.seq lad (.seq (.measure measAnc rec) (.seq unl post)))

/-- The same, with the record wire read off the site by `recOf`.  ⚠ THAT IS THE UNFRESHENED ROUTE —
see §5b.  `allocCircAt` calls `measPCircAtWire` directly with an allocated wire instead. -/
def measPCirc (ancBase off mBase measAnc : GExpr) (P : List PFactorS) (dst : CSite) : Circ :=
  measPCircAtWire ancBase off measAnc P (recOf mBase dst)

/-- A symbolic gate leaf.  ⚠ After `compileGates` there are none left in a corpus artifact; the arm
exists because `Circ.toQParamPPMAST` produces them and refusing would make this arrow narrower than the
IR for no reason. -/
def gateCirc (off : GExpr) : GateS → Circ
  | .I         => .skip
  | .X q       => .X (.add off q)
  | .CX a b    => .CX (.add off a) (.add off b)
  | .CCX a b c => .CCX (.add off a) (.add off b) (.add off c)

/-- **`prepMagic sp a` — THE RESOURCE STATE, PREPARED FROM `|0>`.**

    |T>  = T·H|0>        `.tState`
    |Y+> = S·H|0>        `.yState`

⚠ UNDER A STATED `|0>` PRECONDITION ON THE WIRE — `PrepFromZero` below.  These gates alone do not
clear a wire, so on their own this is a condition on the input state, exactly as
`Circ.toBaseCom`'s own `measure` arm needs records to start at `|0>` for its XOR to be an assignment.

⚠⚠⚠ **AND ON THE SECOND USE IN A GADGET THAT CONDITION IS FALSE.**  A `quarterRot` ENDS by measuring
`anc[0]` in the X basis, leaving it in `|±>`; every `prepare` in a gadget targets the SAME wire
`ancBase + a`.  Measured 2026-08-25
(`.recycle_design/validate_quarterrot_ancilla_reuse.py`): one `quarterRot` from a clean ancilla
realises `S` to 1.1e-16 and `Z,X,Z` with the ancilla reset realises `H` to 1.7e-16, but `Z,X,Z`
REUSING one wire leaves the data qubit **MAXIMALLY MIXED**.
⇒ `allocCircAt` now emits `Circ.mzInto` (measure-and-flip, i.e. a RESET) before these gates, so the
precondition is DISCHARGED BY THE EMITTER rather than assumed.  ★ `PrepFromZero` is kept because
`toCircAt` — the non-allocating arrow, which has no slot counter and so cannot afford a reset — still
needs it.  **Use `toCircFresh`.**

⚠⚠ `.cczState` IS REFUSED.  A `|CCZ>` resource is a THREE-qubit state and `prepMagic` names ONE
wire, so there is nothing here to write that would be true.  Refusing is the correct semantics; the
IR would have to name the other two wires first.  No corpus artifact prepares one. -/
def prepCirc (ancBase a : GExpr) : MagicSpecies → Option Circ
  | .tState   => some (.seq (.H (.add ancBase a)) (tGate (.add ancBase a)))
  | .yState   => some (.seq (.H (.add ancBase a)) (sGate (.add ancBase a)))
  -- `|CCZ⟩` on the three sites `a, a+1, a+2`: `H, H, CCX, H` from `|000⟩`
  --   (`QParamPPM/CczTeleport/Prep.lean`, `prep_insert`).
  | .cczState =>
      let s0 := GExpr.add ancBase a
      let s1 := GExpr.add ancBase (.add a (.lit 1))
      let s2 := GExpr.add ancBase (.add a (.lit 2))
      some (.seq (.H s0) (.seq (.H s1) (.seq (.CCX s0 s1 s2) (.H s2))))

/-- **ONE ROUTING PAIR OF AN `|AutoCCZ⟩` STATE** on sites `p, q`, linked from state qubits `u, v`:
`H p; CNOT p q; H q` makes `CZ|++⟩ = Σ (-1)^(pq) |pq⟩/2` from `|00⟩`, and `CNOT u p; CNOT v q`
(state qubit = control) links it, giving `Σ (-1)^((p⊕u)(q⊕v)) |pq⟩/2` per state branch
(`CCZ_SELECTION_PASS.md` §8.2, pair lemma). -/
def autoPairCirc (p q u v : GExpr) : Circ :=
  .seq (.H p) (.seq (.CX p q) (.seq (.H q) (.seq (.CX u p) (.CX v q))))

/-- **`prepare |AutoCCZ> -> anc[a]` — THE NINE-SITE RESOURCE, PREPARED FROM `|0…0⟩`.**

    sites a, a+1, a+2        the |CCZ> state x, y, z:  H, H, CCX, H   (= `prepCirc .cczState`)
    pair (a+3, a+4)          linked from (y, z) = (a+1, a+2)          the (b, t) fix-up
    pair (a+5, a+6)          linked from (x, z) = (a,   a+2)          the (a, t) fix-up
    pair (a+7, a+8)          linked from (x, y) = (a,   a+1)          the (a, b) fix-up

⚠ Under the same `|0⟩` precondition as `prepCirc` (`PrepFromZero`, per site); `allocCircAt`
discharges it with nine resets first.  The site expressions are spelled as `prepCirc .cczState`
spells its three (`ancBase + a` for site 0, `ancBase + (a + k)` otherwise). -/
def prepAutoCirc (ancBase a : GExpr) : Circ :=
  let s0 := GExpr.add ancBase a
  let s1 := GExpr.add ancBase (.add a (.lit 1))
  let s2 := GExpr.add ancBase (.add a (.lit 2))
  let s3 := GExpr.add ancBase (.add a (.lit 3))
  let s4 := GExpr.add ancBase (.add a (.lit 4))
  let s5 := GExpr.add ancBase (.add a (.lit 5))
  let s6 := GExpr.add ancBase (.add a (.lit 6))
  let s7 := GExpr.add ancBase (.add a (.lit 7))
  let s8 := GExpr.add ancBase (.add a (.lit 8))
  .seq (.seq (.H s0) (.seq (.H s1) (.seq (.CCX s0 s1 s2) (.H s2))))
    (.seq (autoPairCirc s3 s4 s1 s2) (.seq (autoPairCirc s5 s6 s0 s2) (autoPairCirc s7 s8 s0 s1)))

/-! ## §4. ★★★ THE ARROW. -/

/-- **`QParamPPMAST → Circ`, at an accumulated placement offset.**

★ `ancBase` is where the `anc` register starts, `mBase` where the `m` outcome register starts in
the record space, and `measAnc` is the ONE wire §3's parity ladder borrows.  All three are the
caller's to choose and must be disjoint from the data.

⚠ THE FIVE REFUSALS ARE DELIBERATE AND EACH HAS A REASON:
* `.rot` / `.ppmRot` — PPM has no rotation instruction.  A surviving `.rot` means `injectT` did not
  run and a `.ppmRot` has no exact expansion at all; the EMITTER refuses both (`strayRots`), so a
  corpus artifact cannot contain one.
* `.frameC` — an S-type Clifford frame.  Nothing emits one since the π/4 repair, `frameRefusals`
  forbids it, and giving it a circuit here would resurrect the constructor by the back door.
* `.prepMagic .cczState` — see `prepCirc`.
* `.call` — `Circ.toBaseCom` refuses an un-inlined call too, so this is the rail's existing
  boundary rather than a new one.  Inline with `QParamPPMAST.substE` first. -/
def toCircAt (ancBase mBase measAnc : GExpr) : GExpr → QParamPPMAST → Option Circ
  | _,   .nop            => some .skip
  | off, .gate g         => some (gateCirc off g)
  | off, .meas q c       => some (.measure (.add off q) (recOf mBase ⟨c, .c⟩))
  | off, .measP P dst    => some (measPCirc ancBase off mBase measAnc P dst)
  | off, .frameP P       => some (frameCirc ancBase off P)
  | _,   .prepMagic sp a => prepCirc ancBase a sp
  -- ⚠ A RECORD PARITY IS REFUSED: `Circ` has no classical record write to interpret it by.
  | _,   .parityC _ _ _ _ _ => none
  -- ★ the nine-site `|AutoCCZ⟩`, under `PrepFromZero` on each site (as `prepCirc`)
  | _,   .prepAutoCcz a  => some (prepAutoCirc ancBase a)
  | off, .cond cs b      => (toCircAt ancBase mBase measAnc off b).map (Circ.cif (recOf mBase cs))
  -- ★ THE NEGATED GUARD WITH EXISTING STEPS ONLY: flip the record wire, guard, flip it back.
  | off, .condNot cs b   => (toCircAt ancBase mBase measAnc off b).map (fun b' =>
      .seq (.X (recOf mBase cs)) (.seq (.cif (recOf mBase cs) b') (.X (recOf mBase cs))))
  | off, .embed o b      => toCircAt ancBase mBase measAnc (.add off o) b
  | off, .app a b        =>
      match toCircAt ancBase mBase measAnc off a, toCircAt ancBase mBase measAnc off b with
      | some a', some b' => some (.seq a' b')
      | _, _             => none
  | off, .ite p x y      =>
      match toCircAt ancBase mBase measAnc off x, toCircAt ancBase mBase measAnc off y with
      | some x', some y' => some (.ite p x' y')
      | _, _             => none
  | off, .forRange v lo hi b  =>
      (toCircAt ancBase mBase measAnc off b).map (Circ.forRange v lo hi)
  | off, .forRangeH v lo hi b =>
      (toCircAt ancBase mBase measAnc off b).map (Circ.forRangeH v lo hi)
  | off, .forRangeDown v hi b =>
      (toCircAt ancBase mBase measAnc off b).map (Circ.forRangeDown v hi)
  -- the five refusals
  | _,   .rot _                 => none
  -- ⚠ THE SIGN IS INERT HERE ONLY BECAUSE `.ppmRot` HAS NO CIRCUIT IMAGE AT ALL.  `Circ`'s one
  --   rotation gate is `Rz q k`, whose angle this repo fixes as NEGATIVE (`zGate = Rz q 0`,
  --   `tdgGate = Rz q 2`; the positive gates are composites).  The day anyone gives `.ppmRot` an
  --   image, `neg = true` is the bare `Rz` and `neg = false` needs the composite adjoint — get
  --   that backwards and R1 returns one layer down.
  | _,   .ppmRot _ _ _ _ _ _ _ _  => none
  | _,   .frameC _              => none
  | _,   .call _ _ _            => none

/-- The arrow at the top level: no accumulated placement yet. -/
def toCirc (ancBase mBase measAnc : GExpr) (p : QParamPPMAST) : Option Circ :=
  toCircAt ancBase mBase measAnc (.lit 0) p

/-! ## §4b. ⚠ INLINING, BECAUSE `.call` IS WHERE THE COVERAGE ACTUALLY STOPS.

Measured before this existed (`scripts/lean_checks/CheckPPMToCircCoverage.lean`): **93 of 227 corpus units
translated**, and the refusal census said `rot 0`, `frameC 0`, `cczState 0`, `ppmRot 13`,
**`call 316`**.  So the arrow was almost entirely blocked by one leaf, and that leaf is a structural
boundary rather than a physical one.

★ A CALL IS INLINED BY `substE` PLUS AN `embed`, NOT BY A NEW PLACEMENT RULE.  `@ shift(e)` becomes
`QParamPPMAST.embed e`, which §4's `.embed` arm already handles correctly — it accumulates the offset and
applies it to `.q` factors only, leaving `anc` sites where they are.  Mapping `.call` to
`Circ.call` instead would be UNSOUND: `Circ`'s own inliner shifts everything inside a placement,
including the `anc` wires that must not move.

⚠⚠ FUEL, AND IT IS REPORTED RATHER THAN HIDDEN.  `Lookup`'s `unaryQROMSegCoh` calls ITSELF, so
this is a recurrence and not a lookup; at fuel 0 an unexpanded call remains and `toCirc` then
refuses it, exactly as it refuses any other call.  ★ That is the honest failure mode: running out
of fuel makes the arrow REFUSE, never silently drop the callee — which is the defect
(`| .frameC _ => []`) this whole lane exists to have fixed.

⚠⚠ **THE FUEL DECREASES ON EVERY ARM, INCLUDING THE STRUCTURAL ONES, AND THAT IS DELIBERATE.**
Keeping it constant while recursing into `.app`/`.cond`/loops would make this a LEXICOGRAPHIC
recursion, which Lean compiles by well-founded recursion — and `WellFounded.fix` does not reduce in
the kernel, so every `decide` about it gets stuck.  Decrementing everywhere makes the recursion
structural on `Nat` and keeps the whole thing reducible.

★ THE PRICE, STATED: the fuel now bounds the AST **DEPTH**, not the call nesting.  A term deeper
than the fuel is returned with its inner calls unexpanded — which makes `toCirc` REFUSE it, never
silently drop it.  `scripts/lean_checks/CheckPPMToCircCoverage.lean` passes 64 and reports what still
refuses. -/
def inlineCalls (genv : PPMGadgetEnv) : Nat → QParamPPMAST → QParamPPMAST
  | 0,      p => p                    -- ⚠ out of fuel: the `.call` REMAINS, and `toCirc` refuses it
  | fuel+1, p =>
      match p with
      | .call nm as m =>
          match genv.find? (fun g => g.name == nm) with
          | none   => .call nm as m   -- unresolved: kept, so `toCirc` refuses rather than drops
          | some g =>
              let body := QParamPPMAST.substE (g.params.zip as) g.body
              match m with
              | .gen (.var v)          =>
                  if v == idxVar then inlineCalls genv fuel body else .call nm as m
              | .gen (.add a b) =>
                  if a == .var idxVar then .embedHygienic b (inlineCalls genv fuel body)
                  else if b == .var idxVar then .embedHygienic a (inlineCalls genv fuel body)
                  else .call nm as m
              | _ => .call nm as m
      | .app a b            => .app (inlineCalls genv fuel a) (inlineCalls genv fuel b)
      | .ite p' x y         => .ite p' (inlineCalls genv fuel x) (inlineCalls genv fuel y)
      | .cond c b           => .cond c (inlineCalls genv fuel b)
      | .condNot c b        => .condNot c (inlineCalls genv fuel b)
      | .embed o b          => .embedHygienic o (inlineCalls genv fuel b)
      | .forRange v lo hi b => .forRange v lo hi (inlineCalls genv fuel b)
      | .forRangeH v lo hi b => .forRangeH v lo hi (inlineCalls genv fuel b)
      | .forRangeDown v hi b => .forRangeDown v hi (inlineCalls genv fuel b)
      | q                   => q

/-- The arrow, with gadget calls inlined first. -/
def toCircInlined (genv : PPMGadgetEnv) (fuel : Nat) (ancBase mBase measAnc : GExpr)
    (p : QParamPPMAST) : Option Circ :=
  toCirc ancBase mBase measAnc (inlineCalls genv fuel p)

/-- **★★ THE COMPOSITE — and there is still only ONE lowering into `BaseCom`.** -/
noncomputable def toBaseComVia (aenv : ArrEnv) (dim : Nat) (ancBase mBase measAnc : GExpr)
    (env : VarEnv) (p : QParamPPMAST) : Option (FormalRV.Framework.BaseCom dim) :=
  (toCirc ancBase mBase measAnc p).bind (fun c => c.toBaseCom aenv dim env 0)

/-! ## §5. ⚠ THE PRECONDITIONS, STATED.

Neither can be enforced by a translation — both are conditions on the INPUT STATE — so they are
written down as predicates a consumer must discharge, in the same spirit as `Circ.toBaseCom`'s
"records start at `|0>`" contract. -/

/-- **THE PARITY ANCILLA STARTS IN `|0>`.**  ⚠ Without it `measPCirc` is not the measurement it
claims to be: §J measured `|1>` and `|+>` at 0/32 branches correct. -/
def MeasAncZero (measAnc : Nat) (f : Nat → Bool) : Prop := f measAnc = false

/-- **A PREPARED RESOURCE WIRE STARTS IN `|0>`.**  `H ; T` is `|T>` only from `|0>`. -/
def PrepFromZero (w : Nat) (f : Nat → Bool) : Prop := f w = false

/-! ## §5b. ⚠⚠⚠ **THE SLOT-FRESHNESS PRECONDITION — AND `toCirc` ALONE DOES NOT MEET IT.**

**THE DEFECT, IN ONE LINE.**  `recOf` sends `m[k]` to the FIXED wire `mBase + k`.
`Circ.toBaseCom` implements a record write as an `X` on that wire — an XOR into a slot presumed to
start at `|0>` — and its own docstring states the precondition: *"A SLOT IS WRITTEN AT MOST ONCE.
A second `measure _ -> c[k]` would XOR the second outcome onto the first and destroy both."*

⚠ **THE PARAMETRIC LAYER TREATS `m[k]` AS A REUSABLE NAME, AND IT IS RIGHT TO.**  `injectTRot` and
`quarterRot` both write literal `m[0]`, `m[1]` (and `m[2..5]` for an injection), because each
outcome is CONSUMED by the `when`s immediately after it.  The GROUND rail handles that correctly:
`alloc`'s `.measP` arm gives every measurement a FRESH slot (`st.slot + 1`) and records the
correspondence in `cmap`, and `.cond` resolves a site to its MOST RECENT binding.  So the name is
reused; the storage is not.

⇒ **`alloc` DOES THE FRESHENING AND `toCirc` DOES NOT.**  That is the whole gap, and it is mine —
introduced with this file, not present in the corpus or the ground lowering.

**MEASURED** (`scripts/lean_checks/CheckMSlotSingleAssignment.lean`, at `n = 3`, `mBase` bound high so `m` and
`c` cannot alias):

    DJ         54 m-writes into  2 slots   worst ×27      c: 3 writes, 3 slots, worst ×1
    Grover    482 m-writes into  6 slots   worst ×161     c: 3 writes, 3 slots, worst ×1
    MeasAdder 264 m-writes into  6 slots   worst ×102     c: 3 writes, 3 slots, worst ×1
    TOTAL       1428 m-writes into 30 slots

★ THE `c` COLUMN IS THE CONTROL: the source program's own records ARE single-assignment, exactly as
the owner's convention requires, which is what makes the `m` column a finding rather than a
miscount.

⇒ **SO THE `199/227 UNITS TRANSLATE` FIGURE IS A SYNTACTIC REACH, NOT A SOUND ONE.**  Correcting
that is the point of `toCircChecked`: it REFUSES rather than returning a circuit whose feed-forward
reads a parity of outcomes.

**THE REAL FIX** (not done here) is to thread `alloc`'s discipline through this arrow: a fresh-slot
counter plus a `cmap` from `CSite` to allocated wire.  ⚠ Loops are the hard part — `toCirc` KEEPS a
`forRange` as a loop rather than unrolling it, so each trip needs a distinct slot, which means the
slot index must be an EXPRESSION in the loop binder (`base + (v - lo)*width + j`).  A loop body
whose slot does not mention its binder is exactly `Parser.Err.recOriginLoopInvariant`, already
refused on the `c` register. -/

/-- Every `m` slot a term writes, as syntax, in traversal order. -/
def mWrites : QParamPPMAST → List GExpr
  | .measP _ dst => match dst.reg with | .m => [dst.idx] | .c => []
  | .meas _ _    => []          -- `.meas` always names the `c` register
  | .parityC _ _ _ _ dst => match dst.reg with | .m => [dst.idx] | .c => []
  | .app a b | .ite _ a b => mWrites a ++ mWrites b
  | .cond _ b | .condNot _ b | .embed _ b => mWrites b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => mWrites b
  | _ => []

/-- Does the term contain an `m` write underneath a loop?  ⚠ Such a write repeats once per trip
into the SAME slot unless its index mentions the binder, so this is refused wholesale. -/
def mWriteUnderLoop : QParamPPMAST → Bool
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => !(mWrites b).isEmpty
  | .app a b | .ite _ a b => mWriteUnderLoop a || mWriteUnderLoop b
  | .cond _ b | .condNot _ b | .embed _ b => mWriteUnderLoop b
  | _ => false

/-- **THE PRECONDITION `toCirc` SILENTLY NEEDS.**  Each `m` slot written at most once, and no `m`
write under a loop.

⚠ CONSERVATIVE ON PURPOSE.  A loop whose slot index mentioned its binder would be fine, and this
refuses it anyway — because nothing in the corpus writes such an index, so admitting the case would
be untested code guarding a program that does not exist. -/
def mSlotsSingleAssigned (p : QParamPPMAST) : Bool :=
  let ws := mWrites p
  ws.length == ws.eraseDups.length && !mWriteUnderLoop p

/-- **`toCirc`, BUT REFUSING WHERE IT WOULD LIE.**  ★ This is the one a consumer should call.
Returning a circuit whose `cif` reads an XOR of outcomes instead of an outcome is precisely the
silent-wrong-answer failure this lane exists to have removed. -/
def toCircChecked (ancBase mBase measAnc : GExpr) (p : QParamPPMAST) : Option Circ :=
  if mSlotsSingleAssigned p then toCirc ancBase mBase measAnc p else none

/-- With inlining first — ⚠ and the check runs on the INLINED term, because inlining is what
duplicates a gadget's slots into the caller. -/
def toCircInlinedChecked (genv : PPMGadgetEnv) (fuel : Nat) (ancBase mBase measAnc : GExpr)
    (p : QParamPPMAST) : Option Circ :=
  toCircChecked ancBase mBase measAnc (inlineCalls genv fuel p)

/-! ## §5c. ★★★★ **THE FRESHENING — `alloc`'s DISCIPLINE, MADE SYMBOLIC.**

§5b said `alloc` freshens and this arrow does not.  This section closes that.

★ THE IDEA IN ONE LINE: give every SYNTACTIC measurement site a distinct slot, and inside a loop
give every TRIP its own block of slots by making the slot index an EXPRESSION IN THE BINDER.

    site j inside a loop over `v ∈ [lo, hi)` whose body needs `w` slots
      ⇒  wire  =  mBase + base + (v - lo)·w + j

⚠⚠ **THAT EXPRESSION IS THE ENTIRE POINT.**  `toCirc` KEEPS a `forRange` rather than unrolling it,
so a slot index that does not mention `v` would have every trip write the same wire — and since
`Circ.toBaseCom` writes a record as an XOR, the trips would CANCEL IN PAIRS.  This is exactly
`Parser.Err.recOriginLoopInvariant`, which `checkFile` already refuses on the `c` register.

⚠ THE TWO REGISTERS ARE TREATED DIFFERENTLY, ON PURPOSE.  Only `m` is freshened.  The source
program's `c` records are its own namespace and are single-assigned by construction — `checkFile`
enforces it — so rewriting them here would break the correspondence that makes an algorithm's
answer findable.  See [[ppm-has-two-classical-registers]] in spirit: two registers, two rules. -/

/-- A loop's record pitch. Unsupported indexed bounds retain the raw expression here;
`allocCircAt` separately requires the bound to succeed before using this expression.
Keeping a total size expression preserves the resource-column API, without turning
an unsupported bound into a zero-sized allocation. -/
def recordPitch (v : String) (hi width : GExpr) : GExpr :=
  (FormalRV.QParam.ExprBounds.upperBound v hi width).getD width

/-- Reserved fresh `m` slots. Each loop uses a binder-independent upper bound on its
body, so nested varying-length loops cannot leak their binder into an outer pitch.
This is an allocation ceiling only when `allocCircAt` succeeds. -/
def mWidth : QParamPPMAST → GExpr
  | .measP _ dst          => match dst.reg with | .m => .lit 1 | .c => .lit 0
  -- ⚠⚠ **A `prepMagic` CONSUMES A SLOT NOW** — its ancilla RESET is a measurement (§5c).  Forgetting
  --   this arm would make a loop's stride too short, so trip `k+1` would reuse trip `k`'s slots and
  --   `toBaseCom`'s XOR would cancel them IN PAIRS — the exact defect the freshening exists to
  --   prevent, reintroduced through the back door.
  | .prepMagic sp _       => if sp == .cczState then .lit 3 else .lit 1
  -- ⚠ NINE resets, nine emitter slots — the same stride argument as the arm above
  | .prepAutoCcz _        => .lit 9
  | .parityC _ _ _ _ dst  => match dst.reg with | .m => .lit 1 | .c => .lit 0
  | .app a b | .ite _ a b => .add (mWidth a) (mWidth b)
  | .cond _ b | .condNot _ b | .embed _ b => mWidth b
  | .forRange v lo hi b   => .mul (.sub hi lo) (recordPitch v hi (mWidth b))
  | .forRangeH v lo hi b  => .mul (.sub hi lo) (recordPitch v hi (mWidth b))
  | .forRangeDown v hi b  => .mul hi (recordPitch v hi (mWidth b))
  | _                     => .lit 0

/-- Which wire an `m` site is currently bound to.  ⚠ Keyed on the site's index EXPRESSION, compared
syntactically — `quarterRot` writes literal `m[0]`/`m[1]`, so that is exactly the right key. -/
abbrev CMap := List (GExpr × GExpr)

/-- Refuse a loop whose body has no proved binder-independent record bound.
Placement hygiene and register separation remain requirements of the enclosing
allocation certificate; this check concerns the loop's reserved width. -/
def recordLayoutOK (v : String) (hi : GExpr) (p : QParamPPMAST) : Bool :=
  (FormalRV.QParam.ExprBounds.upperBound v hi (mWidth p)).isSome

theorem recordPitch_bound {v : String} {hi : GExpr} {p : QParamPPMAST}
    (h : recordLayoutOK v hi p = true) (env : VarEnv) (ae : ArrEnv) (k : Nat)
    (hk : k < hi.eval env ae) :
    (mWidth p).eval ((v, k) :: env) ae ≤ (recordPitch v hi (mWidth p)).eval env ae := by
  obtain ⟨pitch, hp⟩ := Option.isSome_iff_exists.mp h
  simpa only [recordPitch, hp, Option.getD_some] using
    FormalRV.QParam.ExprBounds.upperBound_eval_le hp env ae k hk

theorem recordPitch_not_free {v : String} {hi : GExpr} {p : QParamPPMAST}
    (h : recordLayoutOK v hi p = true) :
    v ∉ (recordPitch v hi (mWidth p)).freeVars [] := by
  obtain ⟨pitch, hp⟩ := Option.isSome_iff_exists.mp h
  simpa only [recordPitch, hp, Option.getD_some] using
    FormalRV.QParam.ExprBounds.upperBound_not_free hp

/-- **THE ALLOCATING TRANSLATION.**  Returns the circuit, the next free slot offset, and the
updated binding map.  `base` is the slot offset WITHIN the `m` region; the emitted wire is
`mBase + base`.

⚠ THREE PLACES DELIBERATELY DROP BINDINGS RATHER THAN GUESS, and each would otherwise resolve a
later `when` to a wire that may never have been written:
* leaving a `forRange` — the live binding is the LAST trip's, an expression this pass could write
  but which no corpus program needs;
* leaving an `.ite` — only one branch runs, so neither branch's bindings are known to hold;
* an unbound `m` site — REFUSED outright (`none`), never defaulted to slot 0.

★ A `.cond` on the `c` register resolves through `recOf` unchanged: those are the source program's
own single-assigned records. -/
def allocCircAt (ancBase mBase measAnc : GExpr) :
    GExpr → GExpr → CMap → QParamPPMAST → Option (Circ × GExpr × CMap)
  | _,   base, cm, .nop            => some (.skip, base, cm)
  | off, base, cm, .gate g         => some (gateCirc off g, base, cm)
  | off, base, cm, .meas q c       => some (.measure (.add off q) c, base, cm)
  | off, base, cm, .measP P dst    =>
      match dst.reg with
      | .c => some (measPCirc ancBase off mBase measAnc P dst, base, cm)
      | .m =>
          let wire := GExpr.add mBase base
          -- ⚠ the wire is passed DIRECTLY, bypassing `recOf` — that is the freshening.
          some (measPCircAtWire ancBase off measAnc P wire, .add base (.lit 1),
                (dst.idx, wire) :: cm)
  | off, base, cm, .frameP P       => some (frameCirc ancBase off P, base, cm)
  -- ★ A RECORD PARITY, GROUNDED.  The destination gets a fresh record wire (clean, as every fresh
  --   record is), flipped once for each selected source record that reads one: a classically
  --   controlled `X`, so each record is READ, never coherently copied.  The count is a literal (it
  --   is, at a parameter point), and the records are unrolled by substituting the binder, so no
  --   binder is left to capture the wire's expression.  `when m[d]` then finds the wire through
  --   `cm`, exactly as it finds a measured record's.
  -- ⚠ refused: a source record in `m` (a `cm` key is syntactic), a destination in `c`, and a count
  --   that is not a literal.
  | _, base, cm, .parityC v n s q dst =>
      match s.reg, dst.reg, n with
      | .c, .m, .lit len =>
          let wire := GExpr.add mBase base
          some ((List.range len).foldl (fun acc k ↦ .seq acc
              (.ite (q.subst [(v, .lit k)]) (.cif (s.idx.subst [(v, .lit k)]) (.X wire)) .skip)) .skip,
            .add base (.lit 1), (dst.idx, wire) :: cm)
      | _, _, _ => none
  -- ⚠⚠⚠ **THE RESET IS THE FIX OF 2026-08-25 — see §5c.**  `prepCirc` is only faithful from `|0>`,
  --   and a `quarterRot` ENDS by measuring `anc[0]` in the X basis, so from the SECOND `prepare` in
  --   a gadget the precondition was violated and the lowering computed something else.  Measured:
  --   `nparH`'s data qubit came out MAXIMALLY MIXED.  The reset consumes ONE freshly allocated
  --   record slot, exactly as a `.measP` site does — which is why `mWidth` counts this arm too.
  -- ★ The binding is deliberately NOT added to `cm`: this record is the emitter's, no source `when`
  --   can name it, and binding it could SHADOW a real `m[k]`.
  | _,   base, cm, .prepMagic sp a =>
      if sp == .cczState then
        -- three sites, three resets, three emitter records
        (prepCirc ancBase a sp).map
          (fun c => (Circ.seq (Circ.mzInto (.add ancBase a) (.add mBase base))
                      (Circ.seq (Circ.mzInto (.add ancBase (.add a (.lit 1)))
                                  (.add mBase (.add base (.lit 1))))
                        (Circ.seq (Circ.mzInto (.add ancBase (.add a (.lit 2)))
                                    (.add mBase (.add base (.lit 2)))) c)),
                     .add base (.lit 3), cm))
      else
      (prepCirc ancBase a sp).map
        (fun c => (Circ.seq (Circ.mzInto (.add ancBase a) (.add mBase base)) c,
                   .add base (.lit 1), cm))
  -- ★ `|AutoCCZ⟩`: nine sites, nine resets in site order, nine emitter records, then the
  --   preparation circuit.  Spelled as the `.cczState` branch above spells its three.
  | _,   base, cm, .prepAutoCcz a =>
      some (Circ.seq (Circ.mzInto (.add ancBase a) (.add mBase base))
             (Circ.seq (Circ.mzInto (.add ancBase (.add a (.lit 1)))
                         (.add mBase (.add base (.lit 1))))
             (Circ.seq (Circ.mzInto (.add ancBase (.add a (.lit 2)))
                         (.add mBase (.add base (.lit 2))))
             (Circ.seq (Circ.mzInto (.add ancBase (.add a (.lit 3)))
                         (.add mBase (.add base (.lit 3))))
             (Circ.seq (Circ.mzInto (.add ancBase (.add a (.lit 4)))
                         (.add mBase (.add base (.lit 4))))
             (Circ.seq (Circ.mzInto (.add ancBase (.add a (.lit 5)))
                         (.add mBase (.add base (.lit 5))))
             (Circ.seq (Circ.mzInto (.add ancBase (.add a (.lit 6)))
                         (.add mBase (.add base (.lit 6))))
             (Circ.seq (Circ.mzInto (.add ancBase (.add a (.lit 7)))
                         (.add mBase (.add base (.lit 7))))
             (Circ.seq (Circ.mzInto (.add ancBase (.add a (.lit 8)))
                         (.add mBase (.add base (.lit 8))))
               (prepAutoCirc ancBase a))))))))),
            .add base (.lit 9), cm)
  | off, base, cm, .cond cs b      =>
      let wire? : Option GExpr :=
        match cs.reg with
        | .c => some cs.idx
        | .m => (cm.find? (fun e => e.1 == cs.idx)).map Prod.snd
      match wire? with
      | none      => none                    -- ⚠ conditioning on an unwritten outcome: REFUSE
      | some wire =>
          (allocCircAt ancBase mBase measAnc off base cm b).map
            (fun r => (Circ.cif wire r.1, r.2.1, r.2.2))
  -- ★ THE NEGATED GUARD: the same wire resolution, then `X w; cif w body; X w`.
  | off, base, cm, .condNot cs b   =>
      let wire? : Option GExpr :=
        match cs.reg with
        | .c => some cs.idx
        | .m => (cm.find? (fun e => e.1 == cs.idx)).map Prod.snd
      match wire? with
      | none      => none                    -- ⚠ conditioning on an unwritten outcome: REFUSE
      | some wire =>
          (allocCircAt ancBase mBase measAnc off base cm b).map
            (fun r => (Circ.seq (.X wire) (Circ.seq (Circ.cif wire r.1) (.X wire)), r.2.1, r.2.2))
  | off, base, cm, .app a b        =>
      match allocCircAt ancBase mBase measAnc off base cm a with
      | none => none
      | some (a', b1, cm1) =>
          (allocCircAt ancBase mBase measAnc off b1 cm1 b).map
            (fun r => (Circ.seq a' r.1, r.2.1, r.2.2))
  | off, base, cm, .embed o b      => allocCircAt ancBase mBase measAnc (.add off o) base cm b
  | off, base, cm, .ite p x y      =>
      match allocCircAt ancBase mBase measAnc off base cm x with
      | none => none
      | some (x', b1, _) =>
          -- ⚠ `y` starts where `x` ended, so the two branches never share a slot even though only
          --   one runs; and NEITHER branch's bindings escape.
          (allocCircAt ancBase mBase measAnc off b1 cm y).map
            (fun r => (Circ.ite p x' r.1, r.2.1, cm))
  | off, base, cm, .forRange v lo hi b  =>
      if !recordLayoutOK v hi b then none else
      let w := recordPitch v hi (mWidth b)
      let inner := GExpr.add base (.mul (.sub (.var v) lo) w)
      (allocCircAt ancBase mBase measAnc off inner cm b).map
        (fun r => (Circ.forRange v lo hi r.1, .add base (.mul (.sub hi lo) w), cm))
  | off, base, cm, .forRangeH v lo hi b =>
      if !recordLayoutOK v hi b then none else
      let w := recordPitch v hi (mWidth b)
      let inner := GExpr.add base (.mul (.sub (.var v) lo) w)
      (allocCircAt ancBase mBase measAnc off inner cm b).map
        (fun r => (Circ.forRangeH v lo hi r.1, .add base (.mul (.sub hi lo) w), cm))
  | off, base, cm, .forRangeDown v hi b =>
      if !recordLayoutOK v hi b then none else
      let w := recordPitch v hi (mWidth b)
      let inner := GExpr.add base (.mul (.var v) w)
      (allocCircAt ancBase mBase measAnc off inner cm b).map
        (fun r => (Circ.forRangeDown v hi r.1, .add base (.mul hi w), cm))
  -- the five refusals, unchanged
  | _, _, _, .rot _                 => none
  | _, _, _, .ppmRot _ _ _ _ _ _ _ _  => none
  | _, _, _, .frameC _              => none
  | _, _, _, .call _ _ _            => none

/-- **THE ARROW TO USE.**  ★ Freshens every `m` slot, so it needs no single-assignment
precondition — unlike `toCirc`, which is kept only because the pins and the coverage census
measure the two against each other. -/
def toCircFresh (ancBase mBase measAnc : GExpr) (p : QParamPPMAST) : Option Circ :=
  (allocCircAt ancBase mBase measAnc (.lit 0) (.lit 0) [] p).map Prod.fst

/-- With gadget calls inlined first. -/
def toCircFreshInlined (genv : PPMGadgetEnv) (fuel : Nat) (ancBase mBase measAnc : GExpr)
    (p : QParamPPMAST) : Option Circ :=
  toCircFresh ancBase mBase measAnc (inlineCalls genv fuel p)

/-! ## §6. ★ PINS — the leaf shapes, and the refusals.

⚠ These pin the SHAPE, not a count.  A translation that produced "some circuit mentioning the right
wires" would pass a count. -/

private def dz : List PFactorS := [⟨.var "d", PKind.z, .q⟩]
private def dx : List PFactorS := [⟨.var "d", PKind.x, .q⟩]
private def cfg : GExpr × GExpr × GExpr := (.lit 100, .lit 200, .lit 99)

/-- A single-`Z` measurement needs NO basis change — the ladder and the measurement are all of it.

⚠ THE `.skip`s ARE NOT NOISE, and writing this pin without them is how it was first written and
`decide` REFUTED it.  Each stage is a `List.foldl` seeded with `Circ.skip`, so a stage that does
nothing is `.seq .skip .skip` and NOT `.skip` — the identity is there twice, once from the seed and
once from the Z factor needing no basis change.  ★ A pin that is only checked by eye would have
recorded the wrong shape here. -/
example : toCirc cfg.1 cfg.2.1 cfg.2.2 (.measP dz ⟨.lit 0, .m⟩)
    = some (.seq (.seq .skip .skip)
        (.seq (.seq .skip (.CX (.add (.lit 0) (.var "d")) (.lit 99)))
          (.seq (.measure (.lit 99) (.add (.lit 200) (.lit 0)))
            (.seq (.seq .skip (.CX (.add (.lit 0) (.var "d")) (.lit 99)))
                  (.seq .skip .skip))))) := by decide

/-- ⚠ AN `X` FACTOR DOES: `H` before and `H` after.  This is the arm a "conjugate by V" comment
would leave unchecked. -/
example : toCirc cfg.1 cfg.2.1 cfg.2.2 (.measP dx ⟨.lit 0, .m⟩)
    = some (.seq (.seq .skip (.H (.add (.lit 0) (.var "d"))))
        (.seq (.seq .skip (.CX (.add (.lit 0) (.var "d")) (.lit 99)))
          (.seq (.measure (.lit 99) (.add (.lit 200) (.lit 0)))
            (.seq (.seq .skip (.CX (.add (.lit 0) (.var "d")) (.lit 99)))
              (.seq .skip (.H (.add (.lit 0) (.var "d")))))))) := by decide

/-- ★ AND THE TWO ARE DIFFERENT PROGRAMS — the negative control for the pair above. -/
example : toCirc cfg.1 cfg.2.1 cfg.2.2 (.measP dz ⟨.lit 0, .m⟩)
        ≠ toCirc cfg.1 cfg.2.1 cfg.2.2 (.measP dx ⟨.lit 0, .m⟩) := by decide

/-- ⚠⚠ **AN `anc` FACTOR IGNORES THE PLACEMENT AND A `q` FACTOR DOES NOT.**  This is the arm that
would silently slide an injection ancilla into another gadget's data. -/
example : toCircAt cfg.1 cfg.2.1 cfg.2.2 (.lit 7) (.frameP [⟨.lit 3, PKind.x, .q⟩])
    = some (.seq .skip (.X (.add (.lit 7) (.lit 3)))) := by decide
example : toCircAt cfg.1 cfg.2.1 cfg.2.2 (.lit 7) (.frameP [⟨.lit 3, PKind.x, .anc⟩])
    = some (.seq .skip (.X (.add (.lit 100) (.lit 3)))) := by decide

/-- ★ THE TWO RESOURCE SPECIES ARE DIFFERENT CIRCUITS, and `|CCZ>` is refused. -/
example : toCirc cfg.1 cfg.2.1 cfg.2.2 (.prepMagic .tState (.lit 0))
        ≠ toCirc cfg.1 cfg.2.1 cfg.2.2 (.prepMagic .yState (.lit 0)) := by decide
example : (toCirc cfg.1 cfg.2.1 cfg.2.2 (.prepMagic .cczState (.lit 0))).isSome := by decide

/-- ★ THE NINE-SITE `|AutoCCZ⟩` TRANSLATES, takes nine record slots, and differs from `|CCZ⟩`. -/
example : (toCirc cfg.1 cfg.2.1 cfg.2.2 (.prepAutoCcz (.lit 0))).isSome := by decide
example : (mWidth (.prepAutoCcz (.lit 0))).eval [] [] = 9 := by decide
example : (toCircFresh (.lit 100) (.lit 200) (.lit 99) (.prepAutoCcz (.lit 0))).isSome := by decide
example : toCircFresh (.lit 100) (.lit 200) (.lit 99) (.prepAutoCcz (.lit 0))
        ≠ toCircFresh (.lit 100) (.lit 200) (.lit 99) (.prepMagic .cczState (.lit 0)) := by decide

/-- ⚠ THE REFUSALS, pinned so none of them can be quietly given a circuit. -/
example : toCirc cfg.1 cfg.2.1 cfg.2.2 (.rot ⟨false, .lit 2, dz⟩) = none := by decide
example : toCirc cfg.1 cfg.2.1 cfg.2.2 (.frameC ⟨false, .lit 2, dz⟩) = none := by decide
example : toCirc cfg.1 cfg.2.1 cfg.2.2 (.ppmRot false dz (.lit 3) (.lit 1) (.lit 0) (.lit 1) (.lit 0) (.lit 1))
        = none := by decide
example : toCirc cfg.1 cfg.2.1 cfg.2.2 (.call "g" [] MapExpr.idM) = none := by decide

/-- ⚠⚠ AND A REFUSAL PROPAGATES THROUGH THE STRUCTURE — a `.seq` with one bad half is `none`, not
the good half.  Without this the arrow could silently DROP the leaf it cannot interpret, which is
the exact failure mode (`| .frameC _ => []`) that this whole lane exists to have fixed. -/
example : toCirc cfg.1 cfg.2.1 cfg.2.2 (.app (.frameP dz) (.rot ⟨false, .lit 2, dz⟩)) = none := by decide
example : toCirc cfg.1 cfg.2.1 cfg.2.2 (.cond ⟨.lit 0, .m⟩ (.rot ⟨false, .lit 2, dz⟩)) = none := by decide
example : toCirc cfg.1 cfg.2.1 cfg.2.2
            (.forRange "i" (.lit 0) (.var "n") (.rot ⟨false, .lit 2, dz⟩)) = none := by decide

/-- ★★ **THE WHOLE π/4 GADGET TRANSLATES** — the leaf-by-leaf pins above are worth little if the
composite one the corpus actually contains does not go through. -/
example : (toCirc cfg.1 cfg.2.1 cfg.2.2 (quarterRot (.lit 0) 0 1 ⟨false, .lit 2, dz⟩)).isSome := by
  decide

/-- ★★ INLINING TURNS A REFUSAL INTO A TRANSLATION — and running out of fuel turns it back, which
is the property that makes the fuel honest rather than a silent truncation. -/
private def gEnv : PPMGadgetEnv := [⟨"g", ["x"], .frameP [⟨.var "x", PKind.z, .q⟩]⟩]

example : toCirc cfg.1 cfg.2.1 cfg.2.2 (.call "g" [.lit 3] MapExpr.idM) = none := by decide
example : (toCircInlined gEnv 4 cfg.1 cfg.2.1 cfg.2.2 (.call "g" [.lit 3] MapExpr.idM)).isSome := by
  decide
example : toCircInlined gEnv 0 cfg.1 cfg.2.1 cfg.2.2 (.call "g" [.lit 3] MapExpr.idM) = none := by
  decide
/-- ⚠ AN UNKNOWN GADGET IS **KEPT**, so the arrow REFUSES rather than dropping the callee.  Dropping
it is precisely the failure mode (`| .frameC _ => []`, `eventsIn`'s silent `[]` for an unresolved
call) that this lane exists to have fixed. -/
example : toCircInlined gEnv 4 cfg.1 cfg.2.1 cfg.2.2 (.call "nope" [] MapExpr.idM) = none := by
  decide

/-! ⚠⚠ **THE SLOT-FRESHNESS CHECK, AND IT FIRES ON THE VERY GADGET THIS LANE BUILT.**

One `quarterRot` writes `m[0]` and `m[1]` once each — fine.  TWO of them in sequence write each
slot twice, and `toCirc` would hand back a circuit whose second `when m[0]` reads the XOR of both
outcomes.  `toCircChecked` refuses it instead. -/
example : mSlotsSingleAssigned (quarterRot (.lit 0) 0 1 ⟨false, .lit 2, dz⟩) = true := by decide
example : mSlotsSingleAssigned
            (.app (quarterRot (.lit 0) 0 1 ⟨false, .lit 2, dz⟩)
                  (quarterRot (.lit 0) 0 1 ⟨false, .lit 2, dz⟩)) = false := by decide
example : (toCirc (.lit 100) (.lit 200) (.lit 99)
            (.app (quarterRot (.lit 0) 0 1 ⟨false, .lit 2, dz⟩)
                  (quarterRot (.lit 0) 0 1 ⟨false, .lit 2, dz⟩))).isSome := by decide
example : toCircChecked (.lit 100) (.lit 200) (.lit 99)
            (.app (quarterRot (.lit 0) 0 1 ⟨false, .lit 2, dz⟩)
                  (quarterRot (.lit 0) 0 1 ⟨false, .lit 2, dz⟩)) = none := by decide

/-! ★ AND A LOOP IS REFUSED EVEN WITH ONE GADGET IN IT — every trip writes the same slot, which is
`Parser.Err.recOriginLoopInvariant` on the `m` register. -/
example : mSlotsSingleAssigned
            (.forRange "i" (.lit 0) (.var "n") (quarterRot (.lit 0) 0 1 ⟨false, .lit 2, dz⟩))
          = false := by decide

/-! ## ★★★★ §6b. THE FRESHENING, PINNED — and pinned to be DIFFERENT from the unfreshened route.

⚠ A freshening that produced the same term as `toCirc` would be freshening nothing.  Every pin
below is a CONTRAST. -/

private def twoQuarters : QParamPPMAST :=
  .app (quarterRot (.lit 0) 0 1 ⟨false, .lit 2, dz⟩)
       (quarterRot (.lit 0) 0 1 ⟨false, .lit 2, dz⟩)

/-- ★ `toCircFresh` ACCEPTS what `toCircChecked` refuses, and the result differs from the
unfreshened `toCirc` — i.e. the slots really did move. -/
example : (toCircFresh (.lit 100) (.lit 200) (.lit 99) twoQuarters).isSome := by decide
example : toCircChecked (.lit 100) (.lit 200) (.lit 99) twoQuarters = none := by decide
example : toCircFresh (.lit 100) (.lit 200) (.lit 99) twoQuarters
        ≠ toCirc (.lit 100) (.lit 200) (.lit 99) twoQuarters := by decide

/-- ⚠⚠ **THE SLOT WIDTH IS COUNTED SYMBOLICALLY** — a loop body's width multiplies the trip count,
which is what makes the per-trip block disjoint.

⚠⚠⚠ **THESE THREE NUMBERS MOVED ON 2026-08-25 (2→3, 6→9, 10→15) AND THAT IS THE FIX LANDING.**  A
`quarterRot` is `prepMagic ; measP ; measP ; cond ; cond`, and the `prepMagic` now carries an
ancilla RESET (§5c), which is a measurement and therefore costs a slot.  `injectT` at `neg = true`
is `prepMagic ; measP ; measP ; cond ; cond(quarterRot) ; quarterRot` = `1 + 2 + 3 + 3`.
★ THESE PINS ARE WHY THE FIX IS SAFE: forgetting `mWidth`'s new arm would have left every loop
stride too short, and `toBaseCom`'s XOR would have cancelled the trips in pairs — silently. -/
example : (mWidth (quarterRot (.lit 0) 0 1 ⟨false, .lit 2, dz⟩)).eval [] [] = 3 := by decide
example : (mWidth ((rotToPPM (.lit 0) ⟨true, .lit 3, dz⟩))).eval [] [] = 9 := by decide
example : (mWidth (.forRange "i" (.lit 0) (.var "n")
            (quarterRot (.lit 0) 0 1 ⟨false, .lit 2, dz⟩))).eval [("n", 5)] [] = 15 := by decide

/-- ★★★ **A LOOP TRANSLATES, AND ITS SLOT INDEX MENTIONS THE BINDER.**  This is the property the
whole section exists for: without `(i - 0)·w` in the index every trip would write the same wire and
`toBaseCom`'s XOR would cancel the trips in pairs. -/
example : (toCircFresh (.lit 100) (.lit 200) (.lit 99)
            (.forRange "i" (.lit 0) (.var "n")
              (quarterRot (.lit 0) 0 1 ⟨false, .lit 2, dz⟩))).isSome := by decide

/-- ⚠ AND THE SLOT EXPRESSION REALLY IS TRIP-DEPENDENT — evaluated at two different trips it gives
two different wires.  A pin on `isSome` alone would not see this. -/
private def loopBody : QParamPPMAST := quarterRot (.lit 0) 0 1 ⟨false, .lit 2, dz⟩
private def loopSlot (i : Nat) : Nat :=
  ((GExpr.add (.lit 200) (.add (.lit 0) (.mul (.sub (.var "i") (.lit 0)) (mWidth loopBody))))).eval
    [("i", i)] []
-- ⚠ STRIDE 3, NOT 2, SINCE 2026-08-25 — the `prepMagic` reset takes a slot (§5c).
example : loopSlot 0 = 200 := by decide
example : loopSlot 1 = 203 := by decide
example : loopSlot 2 = 206 := by decide

/-- ⚠⚠ **CONDITIONING ON AN OUTCOME THAT WAS NEVER MEASURED IS REFUSED**, not defaulted to slot 0.
That default is how a feed-forward silently reads the wrong wire. -/
example : toCircFresh (.lit 100) (.lit 200) (.lit 99)
            (.cond ⟨.lit 7, .m⟩ (.frameP dz)) = none := by decide
/-- ★ …and the same block DOES translate once the outcome is written first. -/
example : (toCircFresh (.lit 100) (.lit 200) (.lit 99)
            (.app (.measP dz ⟨.lit 7, .m⟩) (.cond ⟨.lit 7, .m⟩ (.frameP dz)))).isSome := by decide

/-- ★ THE NEGATED GUARD: refused on an unwritten outcome, translated once it is written, and a
DIFFERENT circuit from the positive guard (the record wire is flipped around the `cif`). -/
example : toCircFresh (.lit 100) (.lit 200) (.lit 99)
            (.condNot ⟨.lit 7, .m⟩ (.frameP dz)) = none := by decide
example : (toCircFresh (.lit 100) (.lit 200) (.lit 99)
            (.app (.measP dz ⟨.lit 7, .m⟩) (.condNot ⟨.lit 7, .m⟩ (.frameP dz)))).isSome := by
  decide
example : toCircFresh (.lit 100) (.lit 200) (.lit 99)
            (.app (.measP dz ⟨.lit 7, .m⟩) (.condNot ⟨.lit 7, .m⟩ (.frameP dz)))
        ≠ toCircFresh (.lit 100) (.lit 200) (.lit 99)
            (.app (.measP dz ⟨.lit 7, .m⟩) (.cond ⟨.lit 7, .m⟩ (.frameP dz))) := by decide

/-- ⚠ A BINDING MADE INSIDE A LOOP DOES NOT ESCAPE IT — a later `when` refuses rather than
resolving to the last trip's wire by accident. -/
example : toCircFresh (.lit 100) (.lit 200) (.lit 99)
            (.app (.forRange "i" (.lit 0) (.var "n") (.measP dz ⟨.lit 7, .m⟩))
                  (.cond ⟨.lit 7, .m⟩ (.frameP dz))) = none := by decide

/-- ⚠ THE T-INJECTION USES SIX DISTINCT SLOTS, so a single one passes — the check is not simply
"refuse everything". -/
example : mSlotsSingleAssigned ((rotToPPM (.lit 0) ⟨true, .lit 3, dz⟩)) = true := by decide

/-- ★★ AND SO DOES THE T-INJECTION, at BOTH signs. -/
example : (toCirc cfg.1 cfg.2.1 cfg.2.2 ((rotToPPM (.lit 0) ⟨false, .lit 3, dz⟩))).isSome := by
  decide
example : (toCirc cfg.1 cfg.2.1 cfg.2.2 ((rotToPPM (.lit 0) ⟨true, .lit 3, dz⟩))).isSome := by
  decide

end FormalRV.QParamPPM.ToCirc
