/-
  FormalRV.Descent.CtrlGadget — REMOVING THE LAST CONTROL QUBIT, WITHOUT INLINING.

  ★★★★★ WHY THIS MODULE EXISTS, AND WHY `CtrlElim` COULD NOT BE EXTENDED IN PLACE.

  `Circ.ctrlOne` (CtrlElim.lean:253) eliminates one control layer for the permutation leaves and
  the structural formers, and REFUSES `call` and `embed`.  That refusal is exactly the shape
  `50_Shor.prog:67-69` is written in:

      for 0 ≤ j < m:
        ctrl j:
          @ shift(m):
            modMulMCP(bits, N, …) @ id()

  i.e. `ctrl` over an `embed` over a `call`.  It is the ONE node `Circ.toQParamPPMAST` refuses in
  the whole of `50_Shor` — every other node, including `qftInv`'s `ctrl base+s: Rz(...)`, already
  descends (that one natively, as `cpRungSym`).

  ⚠⚠ **THE SHIPPED ROUTE SOLVES IT BY INLINING, AND THAT IS WHAT WE MAY NOT DO.**
  `ShorCapstone.lean:158-166` runs `expand 22 → pushEmbed → elimCtrl → toGate?`, which inlines
  every gadget and unrolls every loop.  `toQParamPPMAST`'s `.call` arm exists precisely to stop
  that: the PPM layer keeps gadget and loop structure.  So the un-inlined route is open, and this
  module is it.

  ★ THE FOUR NEW RULES (the first two are the un-inlined route; the last two are the unitary
    leaves `ctrlOne` had no rewrite for)

  1. **A CALLER CITES ITS CALLEE'S CONTROLLED TWIN.**  `ctrl cw (call n args @id)` becomes
     `call !ctl!n (args ++ [cw, anc]) @id` — the control and the scratch ride in as ordinary wire
     ARGUMENTS, and the twin's body is the callee's body with `ctrlOne`'s rules applied.  Nothing
     is inlined and no loop is unrolled.

  2. **CROSS A WINDOW BY COPYING THE CONTROL, NEVER BY SUBTRACTING IT.**  Under `@ shift(o)` the
     body sees `fun j => f (j + o)` (`GateLang.lean:550`), so a control wire BELOW `o` — Shor's
     `j < m` — is invisible from inside.  Subtracting is worse than merely wrong: `GExpr.sub` is
     ℕ-truncated (`GateLang.lean:82`), so `0 - 1 = 0` silently ALIASES the control onto a data
     wire.  Instead the control is CNOT-copied to a window-local slot, the twin is called inside
     the window, and the copy is undone:

         CX cw (o + s.cw) ⨾ embed o (call !ctl!n (args ++ [s.cw, s.anc]) @id) ⨾ CX cw (o + s.cw)

     No `GExpr.sub` is ever formed.

  3. **A CONTROLLED PHASE IS NOT ELIMINATED — IT IS ALREADY A PPM PRIMITIVE.**  `ctrl cw (Rz q k)`
     is emitted as itself and compiled downstream as `cpRungSym`: three Z-rotations, no ancilla and
     no Toffoli.  This is why the pass's invariant is `ctrlPPMReady` rather than `ctrlFree`.

  4. **A CONTROLLED HADAMARD BECOMES A CONTROLLED PHASE.**  `CH = (I⊗U)·CZ·(I⊗U†)` with
     `U ∝ Ry(π/4)`, because `Ry(π/4)·Z·Ry(−π/4) = (Z+X)/√2 = H`.  So it costs two `T` — one per
     `Ry` — and again no ancilla and no Toffoli.  ⚠ `Circ.applyNat` maps BOTH `H` and `Rz` to the
     identity, so §4's sweep is blind to this rule and would pass for any emission; §6 validates it
     against the 2×2 matrices, read off the emitted term.

  ⚠ WHAT STAYS REFUSED: `measure` and `cif` — anything under a quantum control must be UNITARY,
  and there is no classical register inside a coherent branch.  Checked against the corpus: no
  `.prog` in this repo puts a measurement under a `ctrl`.

  ⚠⚠ AND **NESTED CONTROL IS REFUSED BY DECISION** (§7).  The corpus contains SEVEN `ctrl`
  statements and every one is single-level; `Audit/Gidney2025` has none at all.  Supporting nesting
  meant carrying a depth-indexed ancilla supply and a `ccPhase` gadget that no program exercised —
  untested generality in a tree whose whole point is that green means something.  It is refused on
  the SOURCE, so the refusal is legible at the `.prog` layer rather than emerging from a missing arm.

  ⚠ NUMERIC VALIDATION BEFORE ANY PROOF — the module's own standing rule, inherited from
  `CtrlElim`.  §4 sweeps every input assignment for each rule AND each way of getting it wrong;
  the mutants are what stop the battery from being a tautology.

  ⚠⚠ AND THE ONE TRAP THAT MAKES THE WHOLE BATTERY NECESSARY: `Circ.applyNat` reads a `.call` as
  the IDENTITY (`GateLang.lean:548`).  A comparison that forgets to `Circ.expand` both sides is
  identity-vs-identity and passes for ANY emission.  `N0` is the guard that this did not happen.
-/
import FormalRV.Descent.CtrlElim

namespace FormalRV.Descent.CtrlGadget

open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.CtrlElim

/-! ## §1. NAMING — the `!ctl!` marker, mirroring `!rev!`.

⚠ `List Char`, not `String.startsWith`, for the same reason `revMark` is (`GateLang.lean:794`):
a structural `List Char` function reduces with `"abc".toList`, so `isCtl`/`dropCtl` close by
`rfl` at any literal name.  `String.splitOn` and friends do not. -/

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

/-! ## §2. THE SLOT TABLE.

⚠⚠ **IT CANNOT BE A FORMULA OFF THE DECLARED WIDTHS.**  A `.prog`'s `[q: …]` is a conservative
bound, and the bounds do not nest: `modMulInPlace[q: 4*bits + 3]` (`50_Shor.prog:124`) is placed
at `@ shift(bits)` INSIDE `modMulMCP[q: 4*bits + 3]` (`:105, :107`), and
`bits + (4*bits+3) > 4*bits+3`.  So a slot must be chosen per gadget against the band that gadget's
own `assumes`/`ensures` actually names, and checked by measurement. -/

/-- Where a gadget's controlled twin keeps its control copy and its scratch wire — both in the
    CALLEE's OWN local frame. -/
structure CtlSlots where
  cw : GExpr
  anc : GExpr
  deriving Repr, DecidableEq

abbrev SlotTable := String → CtlSlots

/-! ## §3. THE BODY RULE.

The first nine arms are `Circ.ctrlOne`'s (CtrlElim.lean:253-270) verbatim — same X→CX, CX→CCX,
CCX→three-Toffolis-through-`anc`, and the same structural congruences.  Only the last two are new. -/

/-! ### §3a. CONTROLLED HADAMARD — the gate spellings it needs.

⚠⚠ **`Circ.Rz q k` IS THE *NEGATIVE* STANDARD ROTATION.**  Its docstring (`GateLang.lean:412`)
says it puts `exp(-i·π/2^k)` on `|1⟩`, so `Rz q k ∝ Rz_std(-π/2^k)`: `Rz q 0` is `Z`, `Rz q 1` is
`S†`, `Rz q 2` is `T†`.  The POSITIVE gates are composites, and getting this backwards silently
conjugates by `Ry(-π/4)` instead of `Ry(π/4)` — which is still unitary, still type-checks, and
produces `(Z-X)/√2` instead of `H`. -/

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

/-- **CONTROLLED HADAMARD.**  `CH = (I⊗U)·CZ·(I⊗U†)` with `U ∝ Ry(π/4)`, since
`Ry(π/4)·Z·Ry(−π/4) = (Z+X)/√2 = H`.  The middle factor `CZ = ctrl a (Rz b 0)` is a controlled
PHASE, which the emitter already takes natively — so a controlled Hadamard costs no ancilla and no
Toffoli, only the two `T`-type rotations inside the two `Ry`s.

⚠ `Circ.applyNat` CANNOT SEE THIS.  It maps both `H` and `Rz` to the identity
(`GateLang.lean:543-544`), so §4's sweep is blind here and would pass for ANY emission.  §6
validates it against the 2×2 matrices instead. -/
def ctrlH (cw q : GExpr) : Circ :=
  .seq (.seq (ryNegC q) (.ctrl cw (.Rz q (.lit 0)))) (ryPosC q)

/-- The offset a shift map contributes, if it is one.  ⚠ THE ARM ORDER IS `eventsIn`'s
(`CoherentPPM.lean`): `#i + e` is tried before `e + #i`, so a map that mentions `#i` on both sides
resolves the same way in both places. -/
def shiftOffsetOf : MapExpr → Option GExpr
  | .gen (.add (.var v) e) => if v == idxVar then some e
                              else match e with
                                   | .var w => if w == idxVar then some (.var v) else none
                                   | _ => none
  | .gen (.add e (.var v)) => if v == idxVar then some e else none
  | _ => none

/-- **CONTROL ELIMINATION, ONE LAYER, THROUGH A GADGET CALL.** -/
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
  -- ★ NEW ARM 1 — CITE THE TWIN.  `cw`/`anc` are appended as WIRE arguments in the CALLEE's own
  --   frame, so the placement must be the identity: `expand1` substitutes the arguments and THEN
  --   places the whole body (`GateLang.lean:871-876`), so a non-identity map would shift them
  --   along with everything else and the control would land somewhere else entirely.
  | .call n args m =>
      if m.isId then some (.call (ctlName n) (args ++ [cw, anc]) m)
      else
        -- ★★ A CALL PLACED BY `@ shift(o)` IS ARM 2's SITUATION WITH THE WINDOW WRITTEN POSTFIX.
        --   `00_GRAMMAR.md:645` makes `@` a postfix on the call — `f(a) @ shift(o)` — so the
        --   placement arrives as the call's own map rather than as an enclosing `.embed`, and the
        --   `isId` refusal above rejected the entire corpus form.  The treatment is identical:
        --   `s.cw`/`s.anc` are LOCAL to the window, the control is CNOT-copied to the OUTER
        --   absolute address `o + s.cw`, and the map places the twin's arguments along with its
        --   body — which is exactly what makes local slots the right thing to pass.
        match shiftOffsetOf m with
        | some o =>
            let s := slots n
            some (.seq (.seq (.CX cw (.add o s.cw))
                             (.call (ctlName n) (args ++ [s.cw, s.anc]) m))
                       (.CX cw (.add o s.cw)))
        | none => none
  -- ★ NEW ARM 2 — COPY THE CONTROL ACROSS THE WINDOW.  `s.cw`/`s.anc` are LOCAL to the window;
  --   the copy is written at the OUTER absolute address `o + s.cw`.  No `GExpr.sub` is formed.
  | .embed o (.call n args m) =>
      if m.isId then
        let s := slots n
        some (.seq (.seq (.CX cw (.add o s.cw))
                         (.embed o (.call (ctlName n) (args ++ [s.cw, s.anc]) m)))
                   (.CX cw (.add o s.cw)))
      else none
  -- ★ NEW ARM 3 — A CONTROLLED PHASE IS ALREADY A PPM PRIMITIVE.  It is NOT eliminated: the
  --   emitter takes `ctrl _ (Rz _ _)` natively as `cpRungSym`, three Z-rotations, no ancilla and
  --   no Toffoli.  This is why the output invariant is `ctrlPPMReady` and not `ctrlFree`.
  | .Rz q k => some (.ctrl cw (.Rz q k))
  -- ★ NEW ARM 4 — CONTROLLED HADAMARD, via the conjugation that turns it into a controlled PHASE.
  --   See §6: `CH = (I⊗U) · CZ · (I⊗U†)` with `U ∝ Ry(π/4)`, because `Ry(π/4)·Z·Ry(−π/4) = H`.
  | .H q => some (ctrlH cw q)
  -- ⚠ ANYTHING UNDER A QUANTUM CONTROL MUST BE UNITARY, so `measure` and `cif` stay refused —
  --   there is no classical register inside a coherent branch.  Checked against the corpus: NO
  --   `.prog` in this repo puts a measurement under a `ctrl`.  (`measuredsqrt.prog:73` mentions
  --   `(-1)^(ctrl AND F(addr))`, which is a controlled PHASE, not a controlled measurement.)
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

⚠ FUEL EXHAUSTION IS A REFUSAL, NOT A TRUNCATION.  A gadget that (transitively) calls itself under
a control has no finite twin closure, and returning a PARTIAL environment would emit calls to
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
            -- ⚠⚠ **`d.body`, NOT `t.body`.**  `twin` builds `t` by rewriting every `.call n` in
            --   `d.body` to `.call (ctlName n)`, so `calledNames t.body` is a list of ALREADY
            --   PREFIXED names; recursing on it asks for the twin of `!ctl!leaf`, looks up
            --   `!ctl!!ctl!leaf` and `!ctl!leaf`, finds neither, and returns `none` at the arm
            --   above.  The closure must walk the ORIGINAL callees.  This one token is why
            --   `elimCtrlG` could never build Shor's twin set.
            | some t => ctlClose slots (t :: genv) f (calledNames d.body ++ ns)

/-! ## §4. NUMERIC VALIDATION — every input assignment, and every way of being wrong.

The reference is ALWAYS `Circ.applyNat env <source>`: its `.ctrl` arm (`GateLang.lean:549`) IS the
definition of control and its `.embed` arm (`:550-552`) IS the definition of the window.

⚠ NEVER route a comparison through `Circ.toGate` — its `.ctrl` arm is `| .ctrl _ b => b.toGate env`
(`GateLang.lean:594`), i.e. the control is ERASED, and every guard below would pass. -/

private def bitsOfN (n : Nat) : Nat → Bool := fun i => n.testBit i

/-- Sweep every state on wires `< s` — so every wire `≥ s` starts CLEAN — and compare the compiled
    program against the SOURCE's own `applyNat` on wires `< w`.  Taking `w > s` makes one guard
    check BOTH the action and the restoration of the scratch wires. -/
private def sweepG (g g' : GadgetEnv) (fuel : Nat) (env : VarEnv) (s w : Nat)
    (src out : Circ) : Bool :=
  (List.range (2 ^ s)).all fun n =>
    (List.range w).all fun i =>
      Circ.applyNat env (Circ.expand g' fuel out) (bitsOfN n) i
        == Circ.applyNat env (Circ.expand g fuel src) (bitsOfN n) i

/-! ### §4a. The leaf arms — X and CX had ZERO numeric coverage in this repo.

`twoToff` (`CtrlElim.lean:110`) and `gT`/`gTT` (`CtrlAncReuse.lean:153`) are CCX-only. -/

def gLeaf : Circ :=
  .seq (.seq (.X (.lit 0)) (.CX (.lit 0) (.lit 1))) (.CCX (.lit 0) (.lit 1) (.lit 2))

/-- No call anywhere, so the slot table is never consulted. -/
def noSlots : SlotTable := fun _ => ⟨.lit 0, .lit 0⟩

def cLeaf : Circ := (ctrlOneG noSlots (.lit 4) (.lit 3) gLeaf).getD .skip

-- ★ N1 — the action matches `if f 3 then gLeaf else id`, and wire 4 comes back clean.
#guard sweepG [] [] 0 [] 4 5 (.ctrl (.lit 3) gLeaf) cLeaf = true

-- ★ N1′ — AND IT IS NOT VACUOUS.  The mutant drops the control on the `X` leaf only.
def cLeafMut : Circ :=
  .seq (.seq (.X (.lit 0)) (.CCX (.lit 3) (.lit 0) (.lit 1)))
       (.seq (.seq (.CCX (.lit 3) (.lit 0) (.lit 4)) (.CCX (.lit 4) (.lit 1) (.lit 2)))
             (.CCX (.lit 3) (.lit 0) (.lit 4)))
#guard sweepG [] [] 0 [] 4 5 (.ctrl (.lit 3) gLeaf) cLeafMut = false

/-! ### §4b. A CONTROLLED CALL — arm 1 and the twin closure. -/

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

-- ⚠⚠ N0 — RUN THIS FIRST.  `applyNat` reads a `.call` as the IDENTITY (`GateLang.lean:548`), so
--   without expansion every guard below compares identity with identity and passes for ANY
--   emission.  This is the guard that the battery is about something.
#guard (Circ.expand tenv 8 srcCall).hasCall = false
#guard (Circ.expand tenv' 8 outCall).hasCall = false

-- ★ N2 — the twin really is the callee's body, controlled.
#guard sweepG tenv tenv' 8 [] 4 5 srcCall outCall = true

-- ★ N2′ — and the ARGUMENT ORDER matters: swapping `cw` and `anc` is caught.
def outCallMut : Circ := .call (ctlName "toff") [.lit 0, .lit 1, .lit 2, .lit 4, .lit 3] MapExpr.idM
#guard sweepG tenv tenv' 8 [] 4 5 srcCall outCallMut = false

/-! ### §4c. A CONTROLLED CALL ACROSS A WINDOW — arm 2.  **This is the `50_Shor` shape.**

Window at 1, so the callee's local wires 0,1,2 are absolute 1,2,3.  Its local `cw = 3`/`anc = 4`
are absolute 4,5.  The OUTER control is wire 0 — BELOW the window, exactly as Shor's `j < m`. -/

def srcEmbed : Circ :=
  .ctrl (.lit 0) (.embed (.lit 1) (.call "toff" [.lit 0, .lit 1, .lit 2] MapExpr.idM))
def outEmbed : Circ :=
  (ctrlOneG slots0 (.lit 7) (.lit 0)
     (.embed (.lit 1) (.call "toff" [.lit 0, .lit 1, .lit 2] MapExpr.idM))).getD .skip

#guard (Circ.expand tenv 8 srcEmbed).hasCall = false
#guard (Circ.expand tenv' 8 outEmbed).hasCall = false

-- ★ N3 — the copy/uncopy pair carries the control into the window and leaves nothing behind.
#guard sweepG tenv tenv' 8 [] 4 6 srcEmbed outEmbed = true

-- ⚠★ N3a — **§0's INDEX UNDERFLOW, MADE NUMERIC.**  The mutant does what subtracting would do:
--   at `cw = 0`, `o = 1`, ℕ-truncation gives `0 - 1 = 0`, so the control aliases onto the
--   window's local wire 0 — absolute wire 1, which is DATA.
def outEmbedMutSub : Circ :=
  .embed (.lit 1) (.call (ctlName "toff")
    [.lit 0, .lit 1, .lit 2, GExpr.sub (.lit 0) (.lit 1), GExpr.sub (.lit 7) (.lit 1)] MapExpr.idM)
#guard sweepG tenv tenv' 8 [] 4 6 srcEmbed outEmbedMutSub = false

-- ★ N3b — DROPPING THE UNCOPY is invisible on the data wires and caught only by `w > s`.
def outEmbedMutNoUncopy : Circ :=
  .seq (.CX (.lit 0) (.add (.lit 1) (.lit 3)))
       (.embed (.lit 1) (.call (ctlName "toff") [.lit 0, .lit 1, .lit 2, .lit 3, .lit 4] MapExpr.idM))
#guard sweepG tenv tenv' 8 [] 4 4 srcEmbed outEmbedMutNoUncopy = true   -- data wires agree…
#guard sweepG tenv tenv' 8 [] 4 6 srcEmbed outEmbedMutNoUncopy = false  -- …the scratch does not

-- ⚠★ N3c — **THE DEGENERATE COPY.**  If a slot is chosen so that the copy address equals the
--   outer control, the emitted instruction is `CX q q`, and `applyNat`'s CX writes
--   `f t := f t ⊕ f a` — so a self-CX CLEARS the wire and silently zeroes the control.
def outEmbedMutSelf : Circ :=
  .seq (.seq (.CX (.lit 4) (.add (.lit 1) (.lit 3)))
             (.embed (.lit 1) (.call (ctlName "toff")
                [.lit 0, .lit 1, .lit 2, .lit 3, .lit 4] MapExpr.idM)))
       (.CX (.lit 4) (.add (.lit 1) (.lit 3)))
#guard sweepG tenv tenv' 8 [] 5 6
        (.ctrl (.lit 4) (.embed (.lit 1) (.call "toff" [.lit 0, .lit 1, .lit 2] MapExpr.idM)))
        outEmbedMutSelf = false

/-! ### §4d. THE REFUSALS — and the anti-vacuity control that they are not refusing everything. -/

-- ⚠ `.H` AND `.Rz` ARE NO LONGER REFUSED — see §6.  A controlled phase IS a PPM primitive, and a
--   controlled Hadamard decomposes into one.  Both now emit; the pins are in §6.
#guard (ctrlOneG noSlots (.lit 5) (.lit 4) (.H (.lit 0))).isSome = true
#guard (ctrlOneG noSlots (.lit 5) (.lit 4) (.Rz (.lit 0) (.lit 1))).isSome = true
#guard ctrlOneG noSlots (.lit 5) (.lit 4) (.measure (.lit 0) (.lit 1)) = none
#guard ctrlOneG noSlots (.lit 5) (.lit 4) (.cif (.lit 0) (.X (.lit 1))) = none
#guard ctrlOneG noSlots (.lit 5) (.lit 4) (.prim "QFTinv" []) = none
#guard ctrlOneG noSlots (.lit 5) (.lit 4) (.ctrl (.lit 0) (.X (.lit 1))) = none
-- ⚠ A NON-IDENTITY MAP IS REFUSED: `expand1` places the body AFTER substituting the arguments,
--   so `cw`/`anc` would be shifted along with the callee's own wires.
#guard ctrlOneG slots0 (.lit 5) (.lit 4) (.call "toff" [] (MapExpr.gen (.lit 3))) = none
-- ⚠ AND AN `embed` OVER ANYTHING BUT AN `@id()` CALL: arm 2's copy address is only defined
--   against a named callee's slot.
#guard ctrlOneG slots0 (.lit 5) (.lit 4) (.embed (.lit 1) (.CCX (.lit 0) (.lit 1) (.lit 2))) = none
-- ★ THE ANTI-VACUITY CONTROL — without it, "refuses the bad shapes" is indistinguishable from
--   "refuses everything".
#guard (ctrlOneG noSlots (.lit 5) (.lit 4) (.seq gLeaf gLeaf)).isSome = true
#guard (ctrlOneG slots0 (.lit 5) (.lit 4)
          (.embed (.lit 1) (.call "toff" [.lit 0] MapExpr.idM))).isSome = true

/-! ### §4e. FUEL EXHAUSTION IS A REFUSAL, not a partial environment. -/

def selfDef : GadgetDef :=
  { name := "selfCall", params := ["a"], body := .call "selfCall" [.var "a"] MapExpr.idM }

/-! ⚠⚠ **THIS PIN READ `= none` AND WAS PINNING A BUG.**  A self-recursive gadget's twin closure is
FINITE — one twin, whose body calls itself — and the closure now finds it: the first visit builds
`!ctl!selfCall` and registers it, the second sees `(genv.find (ctlName n)).isSome` and stops.  It
returned `none` only because `ctlClose` recursed on `calledNames t.body` (already `!ctl!`-prefixed)
and then hunted for `!ctl!!ctl!selfCall`.  The old value was the prefix defect, read back. -/
#guard (ctlClose slots0 [selfDef] 3 ["selfCall"]).isSome = true

/-! ### THE REAL FUEL TEST — a chain longer than the budget.  ⚠ Without this, §4e would have no
exhaustion case at all once the self-recursive one started closing. -/

def chainA : GadgetDef := { name := "cA", params := [], body := .call "cB" [] MapExpr.idM }
def chainB : GadgetDef := { name := "cB", params := [], body := .call "cC" [] MapExpr.idM }
def chainC : GadgetDef := { name := "cC", params := [], body := .skip }
def chainEnv : GadgetEnv := [chainA, chainB, chainC]

#guard (ctlClose slots0 chainEnv 3 ["cA"]).isSome = true    -- enough fuel: closes
#guard  ctlClose slots0 chainEnv 1 ["cA"]           = none   -- one short: refuses
#guard (ctlClose slots0 tenv 4 ["nosuch"]) = none


/-! ## §5. THE WHOLE-PROGRAM PASS, AND ITS OUTPUT INVARIANT.

⚠⚠ **THE INVARIANT IS `ctrlPPMReady`, NOT `ctrlFree`, AND THAT IS THE POINT.**  `Circ.elimCtrl`
promises `ctrlFree` (`CtrlElim.lean:1001`), and `ShorCapstone.lean:199` depends on it — so the
`ctrl _ (Rz _ _)` pass-through could NOT be added there without falsifying a shipped theorem.
It is added here instead, under the weaker invariant that is exactly `toQParamPPMAST`'s domain
with respect to controls: a controlled PHASE is compiled natively as `cpRungSym`
(`CoherentPPM.lean`), so removing it would be work done to no purpose — and `qftInv`'s body
(`50_Shor.prog:361-365`) is precisely that shape. -/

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

/-- **REMOVE EXACTLY THE CONTROLS THE PPM EMITTER REFUSES, AND NOTHING ELSE.**

⚠ `anc` IS ONE WIRE, not a supply indexed by nesting depth.  It used to be `sup : Nat → GExpr`
with the rule "the supply must DECREASE with depth", because `ctrl` was eliminated bottom-up and
the inner layer already wrote `sup (d+1)`.  With nesting refused (§7) there is only ever one layer
to serve, so the depth-indexed family was carrying generality nothing exercised. -/
def elimCtrlG (slots : SlotTable) (anc : GExpr) : Circ → Option Circ
  -- ★ PASS THROUGH — the controlled-phase rung is compiled natively downstream.
  | .ctrl c (.Rz q k) => some (.ctrl c (.Rz q k))
  -- ⚠⚠ **NESTED CONTROL IS REFUSED, BY DECISION** — see the header.  It is refused HERE, on the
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

/-! ### §5a. THE `50_Shor` SHAPE, in miniature.

`shorProgram` (`Shor/Program/ShorFull.lean:33`) and the parsed `shProgC`
(`Audit/Vanilla/ProgramRow.lean:59`) both put the controlled multiplier as

    forRange "j" 0 m (ctrl (var "j") (embed (var "m") (call "modMulMCP" … @id)))

which is arm 2 verbatim, wrapped in a loop.  The QPE tail adds a controlled `Rz`. -/

/-- ⚠ ONE scratch wire, not a supply indexed by nesting depth: with nesting refused,
there is only ever one layer to serve. -/
def ancDemo : GExpr := .lit 9

def toyShor : Circ :=
  .seq (.seq (.call "nparH" [.lit 2] MapExpr.idM)
             (.forRange "j" (.lit 0) (.lit 2)
                (.ctrl (.var "j")
                   (.embed (.lit 2) (.call "toff" [.lit 0, .lit 1, .lit 2] MapExpr.idM)))))
       (.ctrl (.lit 0) (.Rz (.lit 1) (.lit 2)))

def toyShorOut : Circ := (elimCtrlG slots0 ancDemo toyShor).getD .skip

-- ★ THE PASS ACCEPTS THE SHOR SHAPE.
#guard (elimCtrlG slots0 ancDemo toyShor).isSome = true
-- ★ …its output is in the emitter's domain with respect to controls…
#guard ctrlPPMReady toyShorOut = true
-- ⚠★ …AND NOTHING WAS INLINED.  This is the anti-vacuity guard for the whole route: the
--   shipped alternative reaches the same place by `expand`ing every gadget away, and a pass that
--   had quietly done so would satisfy every other guard here.
#guard toyShorOut.hasCall = true
-- ★ THE LOOP IS STILL A LOOP — structure preserved, not unrolled.
#guard (match toyShorOut with
        | .seq (.seq _ (.forRange _ _ _ _)) _ => true | _ => false)
-- ★ AND THE CONTROLLED PHASE SURVIVED, un-eliminated, because the emitter takes it natively.
#guard (match toyShorOut with
        | .seq _ (.ctrl _ (.Rz _ _)) => true | _ => false)

/-! ### §5b. THE REFUSALS OF THE WHOLE-PROGRAM PASS. -/

-- ⚠ A control over a body the rules cannot take is refused by the WHOLE pass, not silently
--   passed through.  ★ THE BODY MUST BE UNITARY: a measurement under a coherent branch has no
--   meaning, and the refusal propagates out of an enclosing `seq` rather than being swallowed.
#guard elimCtrlG slots0 ancDemo (.ctrl (.lit 0) (.measure (.lit 1) (.lit 2))) = none
#guard elimCtrlG slots0 ancDemo (.ctrl (.lit 0) (.cif (.lit 1) (.X (.lit 2)))) = none
#guard elimCtrlG slots0 ancDemo
        (.seq (.call "nparH" [.lit 2] MapExpr.idM)
              (.ctrl (.lit 0) (.measure (.lit 1) (.lit 2)))) = none
-- ★ …and a controlled HADAMARD is NOT among them any more: it decomposes into a controlled phase.
#guard (elimCtrlG slots0 ancDemo (.ctrl (.lit 0) (.H (.lit 1)))).isSome = true
-- ★ …and the pass-through arm really is a pass-through, not an elimination.
#guard elimCtrlG slots0 ancDemo (.ctrl (.lit 0) (.Rz (.lit 1) (.lit 2)))
        = some (.ctrl (.lit 0) (.Rz (.lit 1) (.lit 2)))
-- ★ ANTI-VACUITY: a `ctrlPPMReady` program is not simply everything.
#guard ctrlPPMReady (.ctrl (.lit 0) (.X (.lit 1))) = false
#guard ctrlPPMReady (.ctrl (.lit 0) (.Rz (.lit 1) (.lit 2))) = true


/-! ## §6. CONTROLLED HADAMARD, VALIDATED AGAINST THE 2×2 MATRICES.

⚠⚠ **§4'S SWEEP IS BLIND HERE AND WOULD PASS FOR ANY EMISSION.**  `Circ.applyNat` maps `H` to the
identity ("NOT diagonal: no bit-value meaning") and `Rz` to the identity ("diagonal: genuinely the
identity on bit values") — `GateLang.lean:543-544`.  So the bit-value column cannot see a
controlled Hadamard at all, and a numeric guard written in that column would be a tautology.

★ THE CHECK REDUCES TO TWO 2×2 FACTS.  `ctrlH` emits `(I⊗U†) · CZ · (I⊗U)` — as a matrix,
`onB(U) · CZ · onB(U†)`, whose blocks are `|0><0|⊗(U·U†)` and `|1><1|⊗(U·Z·U†)`.  So it is `CH`
exactly when

    U · U†  = I        (no leftover global phase — which would become OBSERVABLE under a control)
    U · Z · U† = H     (the conjugation identity, `Ry(π/4)·Z·Ry(−π/4) = (Z+X)/√2`)

and the 4×4 control structure is inherited from `ctrl _ (Rz _ 0)`, which §7b of `CoherentPPM`
already pins against `cpRungRots`.

⚠ THE MATRICES ARE READ OFF THE EMITTED TERM, not transcribed.  `m2of` interprets the actual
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
/-- `Rz q k` puts `exp(-i·π/2^k)` on `|1⟩` — `GateLang.lean:412`. -/
private def rzM (k : Nat) : M2 :=
  ⟨(1.0, 0.0), (0.0, 0.0), (0.0, 0.0),
   (Float.cos (piF2 / 2.0 ^ k.toFloat), -(Float.sin (piF2 / 2.0 ^ k.toFloat)))⟩
private def zM : M2 := rzM 0

/-- **READ A SINGLE-WIRE `Rz`/`H` CIRCUIT AS ITS MATRIX.**  ⚠ `a ⨾ b` runs `a` FIRST, so the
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

/-! ### §6a. THE HARNESS ITSELF — before it is trusted to judge anything. -/
#guard closeM (mmul hM hM) idM2          -- H² = I
#guard !(closeM hM idM2)                 -- …and `closeM` is not simply true
#guard closeM (mmul zM zM) idM2          -- Z² = I
#guard (m2of (ryPosC (.lit 0))).isSome   -- the reader really read the emitted term
#guard (m2of (.CX (.lit 0) (.lit 1))).isNone  -- and refuses what it cannot represent

/-! ### §6b. ★★★★★ THE TWO FACTS THAT MAKE `ctrlH` CORRECT. -/

-- ★ `U` and `U†` are EXACT adjoints.  ⚠ This is not pedantry: `Rz` carries a global phase, and a
--   residual one here would be invisible in isolation but RELATIVE once `ctrlH` sits under a
--   further control.
#guard closeM (mmul uM udgM) idM2

-- ★★★★★ `U · Z · U† = H` — the conjugation that turns a controlled PHASE into a controlled
--   HADAMARD.
#guard closeM (mmul (mmul uM zM) udgM) hM

/-! ### §6c. THE NEGATIVE CONTROLS.  Without these, §6b passes for a `U` that is not `Ry(π/4)`. -/

-- ⚠ CONJUGATING THE OTHER WAY gives `(Z−X)/√2`, not `H`.  This is the guard that catches getting
--   `Rz`'s sign convention backwards — `Circ.Rz q k` is the NEGATIVE standard rotation, so the
--   POSITIVE quarter turn is the composite, and swapping them is silent and still unitary.
#guard !(closeM (mmul (mmul udgM zM) uM) hM)

-- ⚠ AND THE ANGLE MUST BE π/4.  At depth 3 the conjugation is by `Ry(π/8)` and misses.
private def uDepth3 : M2 :=
  (m2of (.seq (.seq (.seq (.seq (.Rz (.lit 0) (.lit 1)) (.H (.lit 0)))
                          (.seq (.seq (.Rz (.lit 0) (.lit 0)) (.Rz (.lit 0) (.lit 1)))
                                (.Rz (.lit 0) (.lit 3))))
                    (.H (.lit 0))) (sGateC (.lit 0)))).getD idM2
#guard !(closeM (mmul (mmul uDepth3 zM) udgM) hM)

/-! ### §6d. AND THE EMITTED TERM REALLY HAS THAT SHAPE — the link between §6 and `ctrlOneG`. -/

-- ★ `ctrlH` is `U† ⨾ CZ ⨾ U`, and the middle factor is a CONTROLLED PHASE, which is why a
--   controlled Hadamard needs no ancilla and no Toffoli.
#guard (match ctrlH (.lit 0) (.lit 1) with
        | .seq (.seq _ (.ctrl _ (.Rz _ _))) _ => true | _ => false)
-- ★ …so the whole thing stays inside `ctrlPPMReady`.
--   ⚠ The two guards that the PPM EMITTER takes it, and that it costs exactly two `T`, live in
--   `Audit/Vanilla/CtrlDescend.lean` — this module is a `Circ`-level pass and must not
--   import the PPM compiler.
#guard ctrlPPMReady (ctrlH (.lit 0) (.lit 1)) = true



/-! ## §7. ⚠⚠ NESTED (MULTI-) CONTROL IS REFUSED — BY DECISION, NOT BY OMISSION.

**THE CORPUS DOES NOT USE IT, AND SUPPORTING IT WOULD BE UNTESTED GENERALITY.**  Counted, not
assumed: there are exactly SEVEN `ctrl` statements in every `.prog` in the tree, and every one is
single-level —

  * `Audit/Gidney2025/70_Gidney2025.prog` — **zero** `ctrl` statements
  * `Audit/CainXu2026/80_CainXu2026.prog`, `Audit/GidneyEkera2021/60_GE2021.prog` — one each, the
    QFT rung `ctrl w: Rz(...)`, a controlled PHASE
  * `Audit/Vanilla/50_Shor.prog` — two: the same rung, and `ctrl j: @ shift(m): call`
  * `Corpus/Primer/01_primer.prog`, `FormalRV/Examples/Shor/Shor.prog` — the same two shapes
  * the whole `Arithmetic/` lane — **zero**

⚠ GREP FOR `^\s*ctrl\s+[^:]+:`.  A plain `grep ctrl` returns 43 hits in `80_CainXu2026.prog` and
one real one: the rest are `ctrlCliff`/`ctrlOps`, RESOURCE-FORMULA NAMES.

★ WHAT WAS REMOVED, AND WHAT IT COST.  The pass did handle `ctrl (ctrl (X …))` → `CCX` and
`ctrl (ctrl (CX …))` → three Toffolis, and a `ccPhase` gadget was written for
`ctrl (ctrl (Rz …))` (the textbook `CCU`-from-`C√U`; for a PHASE the square root is just the next
depth, so it needed no ancilla).  All of it is gone.  ⚠ The knowledge worth keeping, if a program
ever needs it again:

    CC-Rz(k)(a,b,t) = CPh(a,t,θ/2) ⨾ CX(a,b) ⨾ CPh(b,t,−θ/2) ⨾ CX(a,b) ⨾ CPh(b,t,θ/2)

    and `Rz(j)† = ∏_{i≤j} Rz(i)`, because `Σ_{i≤j} 2^(-i) = 2 − 2^(-j)` and the `2` is a full turn.

★ AND THE SUPPLY IS NOW ONE WIRE.  It used to be `sup : Nat → GExpr` indexed by nesting depth,
with the rule "the supply must DECREASE".  With nesting refused there is only ever one layer, so
carrying a depth-indexed family was exactly the unused generality this decision is about. -/

-- ★★ THE REFUSAL, at each of the four shapes it used to accept.
#guard elimCtrlG noSlots ancDemo (.ctrl (.lit 0) (.ctrl (.lit 1) (.X (.lit 2)))) = none
#guard elimCtrlG noSlots ancDemo (.ctrl (.lit 0) (.ctrl (.lit 1) (.CX (.lit 2) (.lit 3)))) = none
#guard elimCtrlG noSlots ancDemo (.ctrl (.lit 0) (.ctrl (.lit 1) (.Rz (.lit 2) (.lit 1)))) = none
#guard elimCtrlG noSlots ancDemo (.ctrl (.lit 0) (.ctrl (.lit 1) (.H (.lit 2)))) = none

-- ⚠ IT LOOKS THROUGH STRUCTURE.  A nested control buried under a loop, a window or a `seq` is
--   still a nested control, and refusing only the immediate shape would let those through.
#guard elimCtrlG noSlots ancDemo
        (.ctrl (.lit 0) (.forRange "i" (.lit 0) (.lit 2) (.ctrl (.lit 1) (.X (.lit 2))))) = none
#guard elimCtrlG noSlots ancDemo
        (.ctrl (.lit 0) (.seq (.X (.lit 3)) (.ctrl (.lit 1) (.X (.lit 2))))) = none
#guard elimCtrlG noSlots ancDemo
        (.ctrl (.lit 0) (.embed (.lit 1) (.ctrl (.lit 1) (.X (.lit 2))))) = none

-- ★ ANTI-VACUITY: single-level control is untouched, so this is a refusal of NESTING and not of
--   control.  All four leaf shapes still pass.
#guard (elimCtrlG noSlots ancDemo (.ctrl (.lit 0) (.X (.lit 2)))).isSome = true
#guard (elimCtrlG noSlots ancDemo (.ctrl (.lit 0) (.CX (.lit 1) (.lit 2)))).isSome = true
#guard (elimCtrlG noSlots ancDemo (.ctrl (.lit 0) (.H (.lit 2)))).isSome = true
#guard elimCtrlG noSlots ancDemo (.ctrl (.lit 0) (.Rz (.lit 2) (.lit 1)))
        = some (.ctrl (.lit 0) (.Rz (.lit 2) (.lit 1)))

-- ⚠ AND `hasCtrl` ITSELF IS NOT SIMPLY TRUE — otherwise every control would refuse.
#guard hasCtrl (.ctrl (.lit 0) (.X (.lit 1))) = true
#guard hasCtrl (.seq (.X (.lit 0)) (.CX (.lit 1) (.lit 2))) = false
#guard hasCtrl (.forRange "i" (.lit 0) (.lit 2) (.X (.lit 0))) = false

end FormalRV.Descent.CtrlGadget
