import FormalRV.Descent.CtrlElim

/-!
# Control elimination through gadget calls without inlining

This module removes a control over a gadget call without inlining the gadget or unrolling a loop. A
controlled call becomes a call of the callee's controlled twin, named with the `!ctl!` marker
(`ctlName`), which takes the control and the scratch wire as extra arguments; `twin` builds one twin
and `ctlClose` closes the environment under twins, refusing on fuel exhaustion. `ctrlOneG`
eliminates one control layer through calls, windows and the unitary leaves, and the whole-program
pass `elimCtrlG` produces programs satisfying `ctrlPPMReady`, where a controlled `Rz` is the only
control left. The module checks these definitions numerically by `#guard`, including the `Shor`
shape and the refusals.

`Circ.ctrlOne` of `CtrlElim` refuses `call` and `embed`, which is exactly the shape of the
controlled modular multiplication in `Shor.prog` (`ctrl j: modMulMCP(…) @ shift(m)`, a `ctrl` over a
placed `call`, or in block form a `ctrl` over an `embed` over a `call`). Removing that control by
inlining every gadget and unrolling every loop is not an option here, because the PPM layer keeps
gadget and loop structure.

## The rules added to `ctrlOne`

1. A caller cites its callee's controlled twin: `ctrl cw (call n args @id)` becomes
   `call !ctl!n (args ++ [cw, anc]) @id`, with control and scratch as ordinary wire arguments.
2. A window is crossed by copying the control, never by subtracting it. Under `@ shift(o)` the body
   sees `j + o`, so a control below `o` is invisible inside, and `GExpr.sub` is ℕ-truncated, so
   subtracting would alias the control onto a data wire. The emission is
   `CX cw (o + s.cw) ⨾ embed o (call !ctl!n (args ++ [s.cw, s.anc]) @id) ⨾ CX cw (o + s.cw)`, with
   `s.cw` and `s.anc` local to the window. A call placed by its own `@ shift(o)` map is treated
   the same way.
3. A controlled phase `ctrl cw (Rz q k)` is kept: it is a PPM primitive, compiled downstream as
   `cpRungSym` (three Z-rotations, no ancilla, no Toffoli). Hence the output invariant is
   `ctrlPPMReady`, not control-freedom.
4. A controlled Hadamard becomes a controlled phase, `CH = (I⊗U)·CZ·(I⊗U†)` with `U ∝ Ry(π/4)`
   since `Ry(π/4)·Z·Ry(−π/4) = (Z+X)/√2 = H`: two `T`-type rotations, no ancilla, no Toffoli.

`measure` and `cif` stay refused under a control (a coherent branch has no classical register),
as do `prim` and nested control. Nested control is refused on the source by `elimCtrlG`, by
decision (§7): every `ctrl` in the `.prog` corpus is single-level.

## Validation

§4 sweeps every input assignment for each rule and for mutants of each emission, comparing
against the source's `Circ.applyNat` after `Circ.expand` on both sides: `applyNat` reads an
unexpanded `.call` as the identity, which would make every comparison pass (guard `N0`). Because
`applyNat` also maps `H` and `Rz` to the identity, rule 4 is checked against the 2×2 matrices in §6.
-/

namespace FormalRV.Descent.CtrlGadget

open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.CtrlElim

/-! ## §1. Naming — the `!ctl!` marker, mirroring `!rev!`.

`List Char`, not `String.startsWith`, for the same reason `revMark` is
(`FormalRV/QParam/GateLang/CircAndGadgets.lean`): a structural `List Char` function reduces with
`"abc".toList`, so `isCtl`/`dropCtl` close by `rfl` at any literal name.  `String.splitOn` and
friends do not. -/

def ctlMark : List Char := ['!', 'c', 't', 'l', '!']
def ctlPrefix : String := String.ofList ctlMark
def isCtl (n : String) : Bool := ctlMark.isPrefixOf n.toList
def dropCtl (n : String) : String := String.ofList (n.toList.drop ctlMark.length)
def ctlName (n : String) : String := ctlPrefix ++ n

/-- The two extra parameters a controlled twin takes, appended to the callee's own. -/
def ctlCwParam : String := "__cw"
def ctlAncParam : String := "__anc"

#guard isCtl (ctlName "toff") = true
#guard dropCtl (ctlName "toff") = "toff"
#guard isCtl "toff" = false

/-! ## §2. The slot table.

**It cannot be a formula off the declared widths.**  A `.prog`'s `[q: …]` is a conservative
bound, and the bounds do not nest: `modMulInPlace[q: 4*bits + 3]` (`Shor.prog:124`) is placed
at `@ shift(bits)` inside `modMulMCP[q: 4*bits + 3]` (`:105, :107`), and
`bits + (4*bits+3) > 4*bits+3`.  So a slot must be chosen per gadget against the band that gadget's
own `assumes`/`ensures` actually names, and checked by measurement. -/

/-- Where a gadget's controlled twin keeps its control copy and its scratch wire — both in the
    CALLEE's own local frame. -/
structure CtlSlots where
  cw : GExpr
  anc : GExpr
  deriving Repr, DecidableEq

abbrev SlotTable := String → CtlSlots

/-! ## §3. The body rule.

The first nine arms are `Circ.ctrlOne`'s (`FormalRV/Descent/CtrlElim.lean`) verbatim — same X→CX,
CX→CCX, CCX→three-Toffolis-through-`anc`, and the same structural congruences.  Only the last two
are new. -/

/-! ### §3a. Controlled Hadamard — the gate spellings it needs.

**`Circ.Rz q k` is the *negative* standard rotation.**  Its docstring (`Circ` in
`FormalRV/QParam/GateLang/CircAndGadgets.lean`) says it puts `exp(-i·π/2^k)` on `|1⟩`, so
`Rz q k ∝ Rz_std(-π/2^k)`: `Rz q 0` is `Z`, `Rz q 1` is `S†`, `Rz q 2` is `T†`.  The positive gates
are composites, and getting this backwards silently conjugates by `Ry(-π/4)` instead of `Ry(π/4)` —
which is still unitary, still type-checks, and produces `(Z-X)/√2` instead of `H`. -/

/-- `S = Z·S†` — the positive quarter turn, as a composite. -/
def sGateC (q : GExpr) : Circ := .seq (.Rz q (.lit 0)) (.Rz q (.lit 1))

/-- `T = Z·S†·T†` — the positive eighth turn, as a composite. -/
def tGateC (q : GExpr) : Circ := .seq (.seq (.Rz q (.lit 0)) (.Rz q (.lit 1))) (.Rz q (.lit 2))

/-- `Ry(+π/4)` as `S† · H · T · H · S` (circuit order: first applied first). -/
def ryPosC (q : GExpr) : Circ :=
  .seq (.seq (.seq (.seq (.Rz q (.lit 1)) (.H q)) (tGateC q)) (.H q)) (sGateC q)

/-- `Ry(−π/4)` as `S† · H · T† · H · S`. -/
def ryNegC (q : GExpr) : Circ :=
  .seq (.seq (.seq (.seq (.Rz q (.lit 1)) (.H q)) (.Rz q (.lit 2))) (.H q)) (sGateC q)

/-- **Controlled Hadamard.**  `CH = (I⊗U)·CZ·(I⊗U†)` with `U ∝ Ry(π/4)`, since
`Ry(π/4)·Z·Ry(−π/4) = (Z+X)/√2 = H`.  The middle factor `CZ = ctrl a (Rz b 0)` is a controlled
phase, which the emitter already takes natively — so a controlled Hadamard costs no ancilla and no
Toffoli, only the two `T`-type rotations inside the two `Ry`s.

`Circ.applyNat` cannot see this.  It maps both `H` and `Rz` to the identity
(`Circ.applyNat` in `FormalRV/QParam/GateLang/CircAndGadgets.lean`), so §4's sweep is blind here and
would pass for any emission.  §6 validates it against the 2×2 matrices instead. -/
def ctrlH (cw q : GExpr) : Circ :=
  .seq (.seq (ryNegC q) (.ctrl cw (.Rz q (.lit 0)))) (ryPosC q)

/-- The offset a shift map contributes, if it is one.  The arm order is `eventsIn`'s
(`CoherentPPM.lean`): `#i + e` is tried before `e + #i`, so a map that mentions `#i` on both sides
resolves the same way in both places. -/
def shiftOffsetOf : MapExpr → Option GExpr
  | .gen (.add (.var v) e) => if v == idxVar then some e
                              else match e with
                                   | .var w => if w == idxVar then some (.var v) else none
                                   | _ => none
  | .gen (.add e (.var v)) => if v == idxVar then some e else none
  | _ => none

/-- **Control elimination, one layer, through a gadget call.** -/
def ctrlOneG (slots : SlotTable) (anc cw : GExpr) : Circ → Option Circ
  | .skip      => some .skip
  | .X q       => some (.CX cw q)
  | .CX a b    => some (.CCX cw a b)
  | .CCX a b t => some (.seq (.seq (.CCX cw a anc) (.CCX anc b t)) (.CCX cw a anc))
  | .seq p q   =>
      match ctrlOneG slots anc cw p, ctrlOneG slots anc cw q with
      | some p', some q' => some (.seq p' q')
      | _, _ => none
  | .ite pr x y =>
      match ctrlOneG slots anc cw x, ctrlOneG slots anc cw y with
      | some x', some y' => some (.ite pr x' y')
      | _, _ => none
  | .forRange v lo hi b  => (ctrlOneG slots anc cw b).map (Circ.forRange v lo hi)
  | .forRangeH v lo hi b => (ctrlOneG slots anc cw b).map (Circ.forRangeH v lo hi)
  | .forRangeDown v hi b => (ctrlOneG slots anc cw b).map (Circ.forRangeDown v hi)
  -- New arm 1 — cite the twin.  `cw`/`anc` are appended as wire arguments in the CALLEE's own
  --   frame, so the placement must be the identity: `expand1` substitutes the arguments and then
  --   places the whole body (`Circ.expand1` in `FormalRV/QParam/GateLang/CircAndGadgets.lean`), so
  --   a non-identity map would shift them along with everything else and the control would land
  --   somewhere else entirely.
  | .call n args m =>
      if m.isId then some (.call (ctlName n) (args ++ [cw, anc]) m)
      else
        -- A call placed by `@ shift(o)` is arm 2's situation with the window written postfix.
        --   `GRAMMAR.md:645` makes `@` a postfix on the call — `f(a) @ shift(o)` — so the
        --   placement arrives as the call's own map rather than as an enclosing `.embed`, and the
        --   `isId` refusal above rejected the entire corpus form.  The treatment is identical:
        --   `s.cw`/`s.anc` are local to the window, the control is CNOT-copied to the outer
        --   absolute address `o + s.cw`, and the map places the twin's arguments along with its
        --   body — which is exactly what makes local slots the right thing to pass.
        match shiftOffsetOf m with
        | some o =>
            let s := slots n
            some (.seq (.seq (.CX cw (.add o s.cw))
                             (.call (ctlName n) (args ++ [s.cw, s.anc]) m))
                       (.CX cw (.add o s.cw)))
        | none => none
  -- New arm 2 — copy the control across the window.  `s.cw`/`s.anc` are local to the window;
  --   the copy is written at the outer absolute address `o + s.cw`.  No `GExpr.sub` is formed.
  | .embed o (.call n args m) =>
      if m.isId then
        let s := slots n
        some (.seq (.seq (.CX cw (.add o s.cw))
                         (.embed o (.call (ctlName n) (args ++ [s.cw, s.anc]) m)))
                   (.CX cw (.add o s.cw)))
      else none
  -- New arm 3 — A controlled phase is already A PPM primitive.  It is not eliminated: the
  --   emitter takes `ctrl _ (Rz _ _)` natively as `cpRungSym`, three Z-rotations, no ancilla and
  --   no Toffoli.  This is why the output invariant is `ctrlPPMReady` and not `ctrlFree`.
  | .Rz q k => some (.ctrl cw (.Rz q k))
  -- New arm 4 — controlled Hadamard, via the conjugation that turns it into a controlled phase.
  --   See §6: `CH = (I⊗U) · CZ · (I⊗U†)` with `U ∝ Ry(π/4)`, because `Ry(π/4)·Z·Ry(−π/4) = H`.
  | .H q => some (ctrlH cw q)
  -- Anything under a quantum control must be unitary, so `measure` and `cif` stay refused —
  --   there is no classical register inside a coherent branch.  Checked against the corpus: no
  --   `.prog` in this repo puts a measurement under a `ctrl`.  (`measuredsqrt.prog:73` mentions
  --   `(-1)^(ctrl AND F(addr))`, which is a controlled phase, not a controlled measurement.)
  --   `prim` stays refused because it is opaque, and `ctrl` because `elimCtrlG` peels nesting
  --   bottom-up before this function ever sees it.
  | .measure _ _ | .cif _ _ | .prim _ _ | .ctrl _ _ | .embed _ _ | .cifPar _ _ _ _ _ => none

/-- Every gadget name a body calls, so the twin closure knows what else it must build. -/
def calledNames : Circ → List String
  | .call n _ _ => [n]
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => calledNames b
  | .ite _ a b | .seq a b => calledNames a ++ calledNames b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => calledNames b
  | _ => []

/-- The controlled twin of one gadget: same parameters plus the control and the scratch. -/
def twin (slots : SlotTable) (d : GadgetDef) : Option GadgetDef :=
  (ctrlOneG slots (.var ctlAncParam) (.var ctlCwParam) d.body).map fun b =>
    { name := ctlName d.name, params := d.params ++ [ctlCwParam, ctlAncParam],
      body := b, doc := "controlled twin of " ++ d.name }

/-- Close a gadget environment under twinning, following calls.

Fuel exhaustion is a refusal, not a truncation.  A gadget that (transitively) calls itself under
a control has no finite twin closure, and returning a partial environment would emit calls to
twins that do not exist. -/
def ctlClose (slots : SlotTable) : GadgetEnv → Nat → List String → Option GadgetEnv
  | genv, _, [] => some genv
  | _, 0, _ :: _ => none
  | genv, f + 1, n :: ns =>
      if (genv.find (ctlName n)).isSome then ctlClose slots genv f ns
      else match genv.find n with
        | none => none
        | some d => match twin slots d with
            | none => none
            -- **`d.body`, not `t.body`.**  `twin` builds `t` by rewriting every `.call n` in
            --   `d.body` to `.call (ctlName n)`, so `calledNames t.body` is a list of already
            --   Prefixed names; recursing on it asks for the twin of `!ctl!leaf`, looks up
            --   `!ctl!!ctl!leaf` and `!ctl!leaf`, finds neither, and returns `none` at the arm
            --   above.  The closure must walk the original callees.  This one token is why
            --   `elimCtrlG` could never build Shor's twin set.
            | some t => ctlClose slots (t :: genv) f (calledNames d.body ++ ns)

/-! ## §4. Numeric validation — every input assignment, and every way of being wrong.

The reference is always `Circ.applyNat env <source>`: its `.ctrl` arm
(`FormalRV/QParam/GateLang/CircAndGadgets.lean`) is the definition of control and its `.embed` arm
(`:550-552`) is the definition of the window.

Never route a comparison through `Circ.toGate` — its `.ctrl` arm is `| .ctrl _ b => b.toGate env`
(`Circ.toGate` in `FormalRV/QParam/GateLang/CircAndGadgets.lean`), i.e. the control is erased, and
every guard below would pass. -/

private def bitsOfN (n : Nat) : Nat → Bool := fun i => n.testBit i

/-- Sweep every state on wires `< s` — so every wire `≥ s` starts clean — and compare the compiled
    program against the SOURCE's own `applyNat` on wires `< w`.  Taking `w > s` makes one guard
    check both the action and the restoration of the scratch wires. -/
private def sweepG (g g' : GadgetEnv) (fuel : Nat) (env : VarEnv) (s w : Nat)
    (src out : Circ) : Bool :=
  (List.range (2 ^ s)).all fun n =>
    (List.range w).all fun i =>
      Circ.applyNat env (Circ.expand g' fuel out) (bitsOfN n) i
        == Circ.applyNat env (Circ.expand g fuel src) (bitsOfN n) i

/-! ### §4a. The leaf arms — X and CX had zero numeric coverage in this repo.

`twoToff` (`FormalRV/Descent/CtrlElim.lean`) and `gT`/`gTT` (`CtrlAncReuse.lean:153`) are
CCX-only. -/

def gLeaf : Circ :=
  .seq (.seq (.X (.lit 0)) (.CX (.lit 0) (.lit 1))) (.CCX (.lit 0) (.lit 1) (.lit 2))

/-- No call anywhere, so the slot table is never consulted. -/
def noSlots : SlotTable := fun _ => ⟨.lit 0, .lit 0⟩

def cLeaf : Circ := (ctrlOneG noSlots (.lit 4) (.lit 3) gLeaf).getD .skip

-- N1 — the action matches `if f 3 then gLeaf else id`, and wire 4 comes back clean.
#guard sweepG [] [] 0 [] 4 5 (.ctrl (.lit 3) gLeaf) cLeaf = true

-- N1′ — and it is not vacuous.  The mutant drops the control on the `X` leaf only.
def cLeafMut : Circ :=
  .seq (.seq (.X (.lit 0)) (.CCX (.lit 3) (.lit 0) (.lit 1)))
       (.seq (.seq (.CCX (.lit 3) (.lit 0) (.lit 4)) (.CCX (.lit 4) (.lit 1) (.lit 2)))
             (.CCX (.lit 3) (.lit 0) (.lit 4)))
#guard sweepG [] [] 0 [] 4 5 (.ctrl (.lit 3) gLeaf) cLeafMut = false

/-! ### §4b. A controlled call — arm 1 and the twin closure. -/

def toffDef : GadgetDef :=
  { name := "toff", params := ["a", "b", "t"], body := .CCX (.var "a") (.var "b") (.var "t") }

def tenv : GadgetEnv := [toffDef]
def slots0 : SlotTable := fun _ => ⟨.lit 3, .lit 4⟩
def tenv' : GadgetEnv := (ctlClose slots0 tenv 4 ["toff"]).getD []

#guard (tenv'.find (ctlName "toff")).isSome = true
#guard ((tenv'.find (ctlName "toff")).map (fun d => d.params)).getD []
        == ["a", "b", "t", ctlCwParam, ctlAncParam]

def srcCall : Circ := .ctrl (.lit 3) (.call "toff" [.lit 0, .lit 1, .lit 2] MapExpr.idM)
def outCall : Circ :=
  (ctrlOneG slots0 (.lit 4) (.lit 3) (.call "toff" [.lit 0, .lit 1, .lit 2] MapExpr.idM)).getD .skip

-- N0 — run this first.  `applyNat` reads a `.call` as the identity
-- (`FormalRV/QParam/GateLang/CircAndGadgets.lean`), so
--   without expansion every guard below compares identity with identity and passes for any
--   emission.  This is the guard that the battery is about something.
#guard (Circ.expand tenv 8 srcCall).hasCall = false
#guard (Circ.expand tenv' 8 outCall).hasCall = false

-- N2 — the twin really is the callee's body, controlled.
#guard sweepG tenv tenv' 8 [] 4 5 srcCall outCall = true

-- N2′ — and the argument order matters: swapping `cw` and `anc` is caught.
def outCallMut : Circ := .call (ctlName "toff") [.lit 0, .lit 1, .lit 2, .lit 4, .lit 3] MapExpr.idM
#guard sweepG tenv tenv' 8 [] 4 5 srcCall outCallMut = false

/-! ### §4c. A controlled call across a window — arm 2.  This is the `Shor` shape.

Window at 1, so the callee's local wires 0,1,2 are absolute 1,2,3.  Its local `cw = 3`/`anc = 4`
are absolute 4,5.  The outer control is wire 0 — below the window, exactly as Shor's `j < m`. -/

def srcEmbed : Circ :=
  .ctrl (.lit 0) (.embed (.lit 1) (.call "toff" [.lit 0, .lit 1, .lit 2] MapExpr.idM))
def outEmbed : Circ :=
  (ctrlOneG slots0 (.lit 7) (.lit 0)
     (.embed (.lit 1) (.call "toff" [.lit 0, .lit 1, .lit 2] MapExpr.idM))).getD .skip

#guard (Circ.expand tenv 8 srcEmbed).hasCall = false
#guard (Circ.expand tenv' 8 outEmbed).hasCall = false

-- N3 — the copy/uncopy pair carries the control into the window and leaves nothing behind.
#guard sweepG tenv tenv' 8 [] 4 6 srcEmbed outEmbed = true

-- N3a — **§0's index underflow, made numeric.**  The mutant does what subtracting would do:
--   at `cw = 0`, `o = 1`, ℕ-truncation gives `0 - 1 = 0`, so the control aliases onto the
--   window's local wire 0 — absolute wire 1, which is data.
def outEmbedMutSub : Circ :=
  .embed (.lit 1) (.call (ctlName "toff")
    [.lit 0, .lit 1, .lit 2, GExpr.sub (.lit 0) (.lit 1), GExpr.sub (.lit 7) (.lit 1)] MapExpr.idM)
#guard sweepG tenv tenv' 8 [] 4 6 srcEmbed outEmbedMutSub = false

-- N3b — dropping the uncopy is invisible on the data wires and caught only by `w > s`.
def outEmbedMutNoUncopy : Circ :=
  .seq (.CX (.lit 0) (.add (.lit 1) (.lit 3)))
       (.embed (.lit 1) (.call (ctlName "toff") [.lit 0, .lit 1, .lit 2, .lit 3, .lit 4]
       MapExpr.idM))
#guard sweepG tenv tenv' 8 [] 4 4 srcEmbed outEmbedMutNoUncopy = true   -- data wires agree…
#guard sweepG tenv tenv' 8 [] 4 6 srcEmbed outEmbedMutNoUncopy = false  -- …the scratch does not

-- N3c — **the degenerate copy.**  If a slot is chosen so that the copy address equals the
--   outer control, the emitted instruction is `CX q q`, and `applyNat`'s CX writes
--   `f t := f t ⊕ f a` — so a self-CX clears the wire and silently zeroes the control.
def outEmbedMutSelf : Circ :=
  .seq (.seq (.CX (.lit 4) (.add (.lit 1) (.lit 3)))
             (.embed (.lit 1) (.call (ctlName "toff")
                [.lit 0, .lit 1, .lit 2, .lit 3, .lit 4] MapExpr.idM)))
       (.CX (.lit 4) (.add (.lit 1) (.lit 3)))
#guard sweepG tenv tenv' 8 [] 5 6
        (.ctrl (.lit 4) (.embed (.lit 1) (.call "toff" [.lit 0, .lit 1, .lit 2] MapExpr.idM)))
        outEmbedMutSelf = false

/-! ### §4d. The refusals — and the anti-vacuity control that they are not refusing everything. -/

-- `.H` and `.Rz` are not refused — see §6.  A controlled phase is a PPM primitive, and a
--   controlled Hadamard decomposes into one.  Both emit; the pins are in §6.
#guard (ctrlOneG noSlots (.lit 5) (.lit 4) (.H (.lit 0))).isSome = true
#guard (ctrlOneG noSlots (.lit 5) (.lit 4) (.Rz (.lit 0) (.lit 1))).isSome = true
#guard ctrlOneG noSlots (.lit 5) (.lit 4) (.measure (.lit 0) (.lit 1)) = none
#guard ctrlOneG noSlots (.lit 5) (.lit 4) (.cif (.lit 0) (.X (.lit 1))) = none
#guard ctrlOneG noSlots (.lit 5) (.lit 4) (.prim "QFTinv" []) = none
#guard ctrlOneG noSlots (.lit 5) (.lit 4) (.ctrl (.lit 0) (.X (.lit 1))) = none
-- A non-identity map is refused: `expand1` places the body after substituting the arguments,
--   so `cw`/`anc` would be shifted along with the callee's own wires.
#guard ctrlOneG slots0 (.lit 5) (.lit 4) (.call "toff" [] (MapExpr.gen (.lit 3))) = none
-- And an `embed` over anything but an `@id()` call: arm 2's copy address is only defined
--   against a named callee's slot.
#guard ctrlOneG slots0 (.lit 5) (.lit 4) (.embed (.lit 1) (.CCX (.lit 0) (.lit 1) (.lit 2))) = none
-- The anti-vacuity control — without it, "refuses the bad shapes" is indistinguishable from
--   "refuses everything".
#guard (ctrlOneG noSlots (.lit 5) (.lit 4) (.seq gLeaf gLeaf)).isSome = true
#guard (ctrlOneG slots0 (.lit 5) (.lit 4)
          (.embed (.lit 1) (.call "toff" [.lit 0] MapExpr.idM))).isSome = true

/-! ### §4e. Fuel exhaustion is a refusal, not a partial environment. -/

def selfDef : GadgetDef :=
  { name := "selfCall", params := ["a"], body := .call "selfCall" [.var "a"] MapExpr.idM }

/-! **This pin read `= none` and was pinning a bug.**  A self-recursive gadget's twin closure is
finite — one twin, whose body calls itself — and the closure now finds it: the first visit builds
`!ctl!selfCall` and registers it, the second sees `(genv.find (ctlName n)).isSome` and stops.  It
returned `none` only because `ctlClose` recursed on `calledNames t.body` (already `!ctl!`-prefixed)
and then hunted for `!ctl!!ctl!selfCall`.  The old value was the prefix defect, read back. -/
#guard (ctlClose slots0 [selfDef] 3 ["selfCall"]).isSome = true

/-! ### The real fuel test — a chain longer than the budget.  Without this, §4e would have no
exhaustion case at all once the self-recursive one started closing. -/

def chainA : GadgetDef := { name := "cA", params := [], body := .call "cB" [] MapExpr.idM }
def chainB : GadgetDef := { name := "cB", params := [], body := .call "cC" [] MapExpr.idM }
def chainC : GadgetDef := { name := "cC", params := [], body := .skip }
def chainEnv : GadgetEnv := [chainA, chainB, chainC]

#guard (ctlClose slots0 chainEnv 3 ["cA"]).isSome = true    -- enough fuel: closes
#guard  ctlClose slots0 chainEnv 1 ["cA"]           = none   -- one short: refuses
#guard (ctlClose slots0 tenv 4 ["nosuch"]) = none


/-! ## §5. The whole-program pass, and its output invariant.

**The invariant is `ctrlPPMReady`, not `ctrlFree`, and that is the point.**  `Circ.elimCtrl`
promises `ctrlFree` (`CtrlElim.lean:1001`), and `ShorCapstone.lean:199` depends on it — so the
`ctrl _ (Rz _ _)` pass-through could not be added there without falsifying a shipped theorem.
It is added here instead, under the weaker invariant that is exactly `toQParamPPMAST`'s domain
with respect to controls: a controlled phase is compiled natively as `cpRungSym`
(`CoherentPPM.lean`), so removing it would be work done to no purpose — and `qftInv`'s body
(`Shor.prog:361-365`) is precisely that shape. -/

/-- The controls `Circ.toQParamPPMAST` can still take: a controlled `Rz`, and nothing else. -/
def ctrlPPMReady : Circ → Bool
  | .ctrl _ (.Rz _ _) => true
  | .ctrl _ _ => false
  | .cif _ b | .embed _ b | .cifPar _ _ _ _ b => ctrlPPMReady b
  | .ite _ a b | .seq a b => ctrlPPMReady a && ctrlPPMReady b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => ctrlPPMReady b
  | _ => true

/-- Is there a `ctrl` anywhere in here? -/
def hasCtrl : Circ → Bool
  | .ctrl _ _ => true
  | .cif _ b | .embed _ b | .cifPar _ _ _ _ b => hasCtrl b
  | .ite _ a b | .seq a b => hasCtrl a || hasCtrl b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => hasCtrl b
  | _ => false

/-- **Remove exactly the controls the PPM emitter refuses, and nothing else.**

`anc` is one wire, not a supply `sup : Nat → GExpr` indexed by nesting depth with the rule "the
supply must decrease with depth" (which bottom-up elimination of nested `ctrl`s would need, the
inner layer having written `sup (d+1)`).  With nesting refused (§7) there is only ever one layer
to serve, so a depth-indexed family would carry generality nothing exercises. -/
def elimCtrlG (slots : SlotTable) (anc : GExpr) : Circ → Option Circ
  -- Pass through — the controlled-phase rung is compiled natively downstream.
  | .ctrl c (.Rz q k) => some (.ctrl c (.Rz q k))
  -- **Nested control is refused, by decision** — see §7.  It is refused here, on the
  --   source, rather than falling out of some arm's absence: a refusal that happens by accident is
  --   one nobody can rely on, and this one has to be legible at the `.prog` layer.
  | .ctrl cw b =>
      if hasCtrl b then none
      else match elimCtrlG slots anc b with
        | some b' => ctrlOneG slots anc cw b'
        | none => none
  | .seq x y =>
      match elimCtrlG slots anc x, elimCtrlG slots anc y with
      | some x', some y' => some (.seq x' y')
      | _, _ => none
  | .ite pr x y =>
      match elimCtrlG slots anc x, elimCtrlG slots anc y with
      | some x', some y' => some (.ite pr x' y')
      | _, _ => none
  | .forRange v lo hi b  => (elimCtrlG slots anc b).map (Circ.forRange v lo hi)
  | .forRangeH v lo hi b => (elimCtrlG slots anc b).map (Circ.forRangeH v lo hi)
  | .forRangeDown v hi b => (elimCtrlG slots anc b).map (Circ.forRangeDown v hi)
  | .embed o b => if ctrlPPMReady b then some (.embed o b) else none
  | .cif c b   => if ctrlPPMReady b then some (.cif c b) else none
  | .cifPar v n c q b => if ctrlPPMReady b then some (.cifPar v n c q b) else none
  | c => some c

/-! ### §5a. The `Shor` shape, in miniature.

`shorProgram` (`FormalRV/Shor/Program/ShorFull.lean`) and the parsed `shProgC`
(`Audit/Vanilla/ProgramRow.lean:59`) both put the controlled multiplier as

    forRange "j" 0 m (ctrl (var "j") (embed (var "m") (call "modMulMCP" … @id)))

which is arm 2 verbatim, wrapped in a loop.  The QPE tail adds a controlled `Rz`. -/

/-- One scratch wire, not a supply indexed by nesting depth: with nesting refused,
there is only ever one layer to serve. -/
def ancDemo : GExpr := .lit 9

def toyShor : Circ :=
  .seq (.seq (.call "nparH" [.lit 2] MapExpr.idM)
             (.forRange "j" (.lit 0) (.lit 2)
                (.ctrl (.var "j")
                   (.embed (.lit 2) (.call "toff" [.lit 0, .lit 1, .lit 2] MapExpr.idM)))))
       (.ctrl (.lit 0) (.Rz (.lit 1) (.lit 2)))

def toyShorOut : Circ := (elimCtrlG slots0 ancDemo toyShor).getD .skip

-- The pass accepts the Shor shape.
#guard (elimCtrlG slots0 ancDemo toyShor).isSome = true
-- …its output is in the emitter's domain with respect to controls…
#guard ctrlPPMReady toyShorOut = true
-- …and nothing was inlined.  This is the anti-vacuity guard for the whole route: the
--   shipped alternative reaches the same place by `expand`ing every gadget away, and a pass that
--   had quietly done so would satisfy every other guard here.
#guard toyShorOut.hasCall = true
-- The loop is still a loop — structure preserved, not unrolled.
#guard (match toyShorOut with
        | .seq (.seq _ (.forRange _ _ _ _)) _ => true | _ => false)
-- And the controlled phase survived, un-eliminated, because the emitter takes it natively.
#guard (match toyShorOut with
        | .seq _ (.ctrl _ (.Rz _ _)) => true | _ => false)

/-! ### §5b. The refusals of the whole-program pass. -/

-- A control over a body the rules cannot take is refused by the whole pass, not silently
--   passed through.  The body must be unitary: a measurement under a coherent branch has no
--   meaning, and the refusal propagates out of an enclosing `seq` rather than being swallowed.
#guard elimCtrlG slots0 ancDemo (.ctrl (.lit 0) (.measure (.lit 1) (.lit 2))) = none
#guard elimCtrlG slots0 ancDemo (.ctrl (.lit 0) (.cif (.lit 1) (.X (.lit 2)))) = none
#guard elimCtrlG slots0 ancDemo
        (.seq (.call "nparH" [.lit 2] MapExpr.idM)
              (.ctrl (.lit 0) (.measure (.lit 1) (.lit 2)))) = none
-- …and a controlled Hadamard is not among them any more: it decomposes into a controlled phase.
#guard (elimCtrlG slots0 ancDemo (.ctrl (.lit 0) (.H (.lit 1)))).isSome = true
-- …and the pass-through arm really is a pass-through, not an elimination.
#guard elimCtrlG slots0 ancDemo (.ctrl (.lit 0) (.Rz (.lit 1) (.lit 2)))
        = some (.ctrl (.lit 0) (.Rz (.lit 1) (.lit 2)))
-- Anti-vacuity: a `ctrlPPMReady` program is not simply everything.
#guard ctrlPPMReady (.ctrl (.lit 0) (.X (.lit 1))) = false
#guard ctrlPPMReady (.ctrl (.lit 0) (.Rz (.lit 1) (.lit 2))) = true


/-! ## §6. Controlled Hadamard, validated against the 2×2 matrices.

**§4'S sweep is blind here and would pass for any emission.**  `Circ.applyNat` maps `H` to the
identity ("not diagonal: no bit-value meaning") and `Rz` to the identity ("diagonal: genuinely the
identity on bit values") — `Circ.applyNat` in `FormalRV/QParam/GateLang/CircAndGadgets.lean`.  So
the bit-value column cannot see a controlled Hadamard at all, and a numeric guard written in that
column would be a tautology.

The check reduces to two 2×2 facts.  `ctrlH` emits `(I⊗U†) · CZ · (I⊗U)` — as a matrix,
`onB(U) · CZ · onB(U†)`, whose blocks are `|0><0|⊗(U·U†)` and `|1><1|⊗(U·Z·U†)`.  So it is `CH`
exactly when

    U · U†  = I        (no leftover global phase — which would become observable under a control)
    U · Z · U† = H     (the conjugation identity, `Ry(π/4)·Z·Ry(−π/4) = (Z+X)/√2`)

and the 4×4 control structure is inherited from `ctrl _ (Rz _ 0)`, which §7b of `CoherentPPM`
already pins against `cpRungRots`.

The matrices are read off the emitted term, not transcribed.  `m2of` interprets the actual
`ryPosC`/`ryNegC` circuits, so a change to the gate spelling cannot drift away from what is
checked here. -/

private abbrev C2 := Float × Float
private def cmul (x y : C2) : C2 := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
private def cadd (x y : C2) : C2 := (x.1 + y.1, x.2 + y.2)

/-- A 2×2 complex matrix, row-major. -/
private structure M2 where
  a : C2
  b : C2
  c : C2
  d : C2

private def mmul (x y : M2) : M2 :=
  ⟨cadd (cmul x.a y.a) (cmul x.b y.c), cadd (cmul x.a y.b) (cmul x.b y.d),
   cadd (cmul x.c y.a) (cmul x.d y.c), cadd (cmul x.c y.b) (cmul x.d y.d)⟩

private def idM2 : M2 := ⟨(1.0, 0.0), (0.0, 0.0), (0.0, 0.0), (1.0, 0.0)⟩
private def piF2 : Float := 3.14159265358979323846
private def hM : M2 :=
  let r := 1.0 / Float.sqrt 2.0
  ⟨(r, 0.0), (r, 0.0), (r, 0.0), (-r, 0.0)⟩
/-- `Rz q k` puts `exp(-i·π/2^k)` on `|1⟩` — `Circ` in
`FormalRV/QParam/GateLang/CircAndGadgets.lean`. -/
private def rzM (k : Nat) : M2 :=
  ⟨(1.0, 0.0), (0.0, 0.0), (0.0, 0.0),
   (Float.cos (piF2 / 2.0 ^ k.toFloat), -(Float.sin (piF2 / 2.0 ^ k.toFloat)))⟩
private def zM : M2 := rzM 0

/-- **Read a single-wire `Rz`/`H` circuit as its matrix.**  `a ⨾ b` runs `a` first, so the
matrix is `b · a`. -/
private def m2of : Circ → Option M2
  | .skip => some idM2
  | .H _ => some hM
  | .Rz _ k => some (rzM (k.eval [] []))
  | .seq a b => match m2of a, m2of b with
                | some x, some y => some (mmul y x)
                | _, _ => none
  | _ => none

private def closeC (x y : C2) : Bool := ((x.1 - y.1).abs < 1e-12) && ((x.2 - y.2).abs < 1e-12)
private def closeM (x y : M2) : Bool :=
  closeC x.a y.a && closeC x.b y.b && closeC x.c y.c && closeC x.d y.d

private def uM : M2 := (m2of (ryPosC (.lit 0))).getD idM2
private def udgM : M2 := (m2of (ryNegC (.lit 0))).getD idM2

/-! ### §6a. The harness itself — before it is trusted to judge anything. -/
#guard closeM (mmul hM hM) idM2          -- H² = I
#guard !(closeM hM idM2)                 -- …and `closeM` is not simply true
#guard closeM (mmul zM zM) idM2          -- Z² = I
#guard (m2of (ryPosC (.lit 0))).isSome   -- the reader really read the emitted term
#guard (m2of (.CX (.lit 0) (.lit 1))).isNone  -- and refuses what it cannot represent

/-! ### §6b. The two facts that make `ctrlH` correct. -/

-- `U` and `U†` are exact adjoints.  This is not pedantry: `Rz` carries a global phase, and a
--   residual one here would be invisible in isolation but relative once `ctrlH` sits under a
--   further control.
#guard closeM (mmul uM udgM) idM2

-- `U · Z · U† = H` — the conjugation that turns a controlled phase into a controlled
--   Hadamard.
#guard closeM (mmul (mmul uM zM) udgM) hM

/-! ### §6c. The negative controls.  Without these, §6b passes for a `U` that is not `Ry(π/4)`. -/

-- Conjugating the other way gives `(Z−X)/√2`, not `H`.  This is the guard that catches getting
--   `Rz`'s sign convention backwards — `Circ.Rz q k` is the negative standard rotation, so the
--   Positive quarter turn is the composite, and swapping them is silent and still unitary.
#guard !(closeM (mmul (mmul udgM zM) uM) hM)

-- And the angle must be π/4.  At depth 3 the conjugation is by `Ry(π/8)` and misses.
private def uDepth3 : M2 :=
  (m2of (.seq (.seq (.seq (.seq (.Rz (.lit 0) (.lit 1)) (.H (.lit 0)))
                          (.seq (.seq (.Rz (.lit 0) (.lit 0)) (.Rz (.lit 0) (.lit 1)))
                                (.Rz (.lit 0) (.lit 3))))
                    (.H (.lit 0))) (sGateC (.lit 0)))).getD idM2
#guard !(closeM (mmul (mmul uDepth3 zM) udgM) hM)

/-! ### §6d. And the emitted term really has that shape — the link between §6 and `ctrlOneG`. -/

-- `ctrlH` is `U† ⨾ CZ ⨾ U`, and the middle factor is a controlled phase, which is why a
--   controlled Hadamard needs no ancilla and no Toffoli.
#guard (match ctrlH (.lit 0) (.lit 1) with
        | .seq (.seq _ (.ctrl _ (.Rz _ _))) _ => true | _ => false)
-- …so the whole thing stays inside `ctrlPPMReady`.
--   The two guards that the PPM emitter takes it, and that it costs exactly two `T`, live in
--   `FormalRV/Audit/Textbook/Semantic/Composition/CtrlDescend.lean` — this module is a `Circ`-level
--   pass and must not import the PPM compiler.
#guard ctrlPPMReady (ctrlH (.lit 0) (.lit 1)) = true



/-! ## §7. Nested (multi-) control is refused — by decision, not by omission.

**The corpus does not use it, and supporting it would be untested generality.**  Counted, not
assumed: there are exactly seven `ctrl` statements in every `.prog` in the tree, and every one is
single-level —

  * `FormalRV/Audit/Gidney2025/Gidney2025.prog` — **zero** `ctrl` statements
  * `FormalRV/Audit/CainXu2026/CainXu2026.prog`, `FormalRV/Audit/SharedGadgets/GE2021.shared.prog`
    — one each, the QFT rung `ctrl w: Rz(...)`, a controlled phase
  * `FormalRV/Examples/Shor/Shor.prog`, `FormalRV/Examples/Shor/ShorLegacy.prog` — two each: the
    same rung, and `ctrl j: @ shift(m): call`
  * `FormalRV/Examples/Primer/primer.prog` — one, a controlled `Rz` rung
  * the whole `Arithmetic/` lane — **zero**

Grep for `^\s*ctrl\s+[^:]+:`.  A plain `grep ctrl` returns 43 hits in `CainXu2026.prog` and
one real one: the rest are `ctrlCliff`/`ctrlOps`, resource-formula names.

What refusing nesting costs.  The pass does not lower `ctrl (ctrl (X …))` → `CCX`,
`ctrl (ctrl (CX …))` → three Toffolis, or `ctrl (ctrl (Rz …))` by a `ccPhase` gadget (the textbook
`CCU`-from-`C√U`; for a phase the square root is just the next depth, so it needs no ancilla).
The identities, for a program that needs them:

    CC-Rz(k)(a,b,t) = CPh(a,t,θ/2) ⨾ CX(a,b) ⨾ CPh(b,t,−θ/2) ⨾ CX(a,b) ⨾ CPh(b,t,θ/2)

    and `Rz(j)† = ∏_{i≤j} Rz(i)`, because `Σ_{i≤j} 2^(-i) = 2 − 2^(-j)` and the `2` is a full turn.

And the supply is one wire, not a `sup : Nat → GExpr` indexed by nesting depth with the rule
"the supply must decrease".  With nesting refused there is only ever one layer, so a depth-indexed
family would be exactly the unused generality this decision is about. -/

-- The refusal, at each of the four nested shapes.
#guard elimCtrlG noSlots ancDemo (.ctrl (.lit 0) (.ctrl (.lit 1) (.X (.lit 2)))) = none
#guard elimCtrlG noSlots ancDemo (.ctrl (.lit 0) (.ctrl (.lit 1) (.CX (.lit 2) (.lit 3)))) = none
#guard elimCtrlG noSlots ancDemo (.ctrl (.lit 0) (.ctrl (.lit 1) (.Rz (.lit 2) (.lit 1)))) = none
#guard elimCtrlG noSlots ancDemo (.ctrl (.lit 0) (.ctrl (.lit 1) (.H (.lit 2)))) = none

-- It looks through structure.  A nested control buried under a loop, a window or a `seq` is
--   still a nested control, and refusing only the immediate shape would let those through.
#guard elimCtrlG noSlots ancDemo
        (.ctrl (.lit 0) (.forRange "i" (.lit 0) (.lit 2) (.ctrl (.lit 1) (.X (.lit 2))))) = none
#guard elimCtrlG noSlots ancDemo
        (.ctrl (.lit 0) (.seq (.X (.lit 3)) (.ctrl (.lit 1) (.X (.lit 2))))) = none
#guard elimCtrlG noSlots ancDemo
        (.ctrl (.lit 0) (.embed (.lit 1) (.ctrl (.lit 1) (.X (.lit 2))))) = none

-- Anti-vacuity: single-level control is untouched, so this is a refusal of nesting and not of
--   control.  All four leaf shapes still pass.
#guard (elimCtrlG noSlots ancDemo (.ctrl (.lit 0) (.X (.lit 2)))).isSome = true
#guard (elimCtrlG noSlots ancDemo (.ctrl (.lit 0) (.CX (.lit 1) (.lit 2)))).isSome = true
#guard (elimCtrlG noSlots ancDemo (.ctrl (.lit 0) (.H (.lit 2)))).isSome = true
#guard elimCtrlG noSlots ancDemo (.ctrl (.lit 0) (.Rz (.lit 2) (.lit 1)))
        = some (.ctrl (.lit 0) (.Rz (.lit 2) (.lit 1)))

-- And `hasCtrl` itself is not simply true — otherwise every control would refuse.
#guard hasCtrl (.ctrl (.lit 0) (.X (.lit 1))) = true
#guard hasCtrl (.seq (.X (.lit 0)) (.CX (.lit 1) (.lit 2))) = false
#guard hasCtrl (.forRange "i" (.lit 0) (.lit 2) (.X (.lit 0))) = false

end FormalRV.Descent.CtrlGadget
