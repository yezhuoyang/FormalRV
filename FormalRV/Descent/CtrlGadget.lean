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

  ★ THE TWO NEW RULES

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
      if m.isId then some (.call (ctlName n) (args ++ [cw, anc]) m) else none
  -- ★ NEW ARM 2 — COPY THE CONTROL ACROSS THE WINDOW.  `s.cw`/`s.anc` are LOCAL to the window;
  --   the copy is written at the OUTER absolute address `o + s.cw`.  No `GExpr.sub` is formed.
  | .embed o (.call n args m) =>
      if m.isId then
        let s := slots n
        some (.seq (.seq (.CX cw (.add o s.cw))
                         (.embed o (.call (ctlName n) (args ++ [s.cw, s.anc]) m)))
                   (.CX cw (.add o s.cw)))
      else none
  | .H _ | .Rz _ _ | .measure _ _ | .cif _ _ | .prim _ _ | .ctrl _ _ | .embed _ _ => none

/-- Every gadget name a body calls, so the twin closure knows what else it must build. -/
def calledNames : Circ → List String
  | .call n _ _ => [n]
  | .cif _ b | .ctrl _ b | .embed _ b => calledNames b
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
            | some t => ctlClose slots (t :: genv) f (calledNames t.body ++ ns)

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

#guard ctrlOneG noSlots (.lit 5) (.lit 4) (.H (.lit 0)) = none
#guard ctrlOneG noSlots (.lit 5) (.lit 4) (.Rz (.lit 0) (.lit 1)) = none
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
#guard ctlClose slots0 [selfDef] 3 ["selfCall"] = none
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
  | .cif _ b | .embed _ b => ctrlPPMReady b
  | .ite _ a b | .seq a b => ctrlPPMReady a && ctrlPPMReady b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => ctrlPPMReady b
  | _ => true

/-- **REMOVE EXACTLY THE CONTROLS THE PPM EMITTER REFUSES, AND NOTHING ELSE.**

`d` is the control-NESTING depth and `sup d` the scratch wire for that depth.  ⚠ The supply must
DECREASE with depth: `ctrl` is eliminated bottom-up, so by the time the outer layer is controlled
its body already writes `sup (d+1)`, and `sup d` must sit above it. -/
def elimCtrlG (slots : SlotTable) (sup : Nat → GExpr) : Nat → Circ → Option Circ
  -- ★ PASS THROUGH — the controlled-phase rung is compiled natively downstream.
  | _, .ctrl c (.Rz q k) => some (.ctrl c (.Rz q k))
  | d, .ctrl cw b =>
      match elimCtrlG slots sup (d + 1) b with
      | some b' => ctrlOneG slots (sup d) cw b'
      | none => none
  | d, .seq x y =>
      match elimCtrlG slots sup d x, elimCtrlG slots sup d y with
      | some x', some y' => some (.seq x' y')
      | _, _ => none
  | d, .ite pr x y =>
      match elimCtrlG slots sup d x, elimCtrlG slots sup d y with
      | some x', some y' => some (.ite pr x' y')
      | _, _ => none
  | d, .forRange v lo hi b  => (elimCtrlG slots sup d b).map (Circ.forRange v lo hi)
  | d, .forRangeH v lo hi b => (elimCtrlG slots sup d b).map (Circ.forRangeH v lo hi)
  | d, .forRangeDown v hi b => (elimCtrlG slots sup d b).map (Circ.forRangeDown v hi)
  | _, .embed o b => if ctrlPPMReady b then some (.embed o b) else none
  | _, .cif c b   => if ctrlPPMReady b then some (.cif c b) else none
  | _, c => some c

/-! ### §5a. THE `50_Shor` SHAPE, in miniature.

`shorProgram` (`Shor/Program/ShorFull.lean:33`) and the parsed `shProgC`
(`QParamSpec/Corpus/Shor/ProgramRow.lean:59`) both put the controlled multiplier as

    forRange "j" 0 m (ctrl (var "j") (embed (var "m") (call "modMulMCP" … @id)))

which is arm 2 verbatim, wrapped in a loop.  The QPE tail adds a controlled `Rz`. -/

def supDemo : Nat → GExpr := fun d => .lit (9 - d)

def toyShor : Circ :=
  .seq (.seq (.call "nparH" [.lit 2] MapExpr.idM)
             (.forRange "j" (.lit 0) (.lit 2)
                (.ctrl (.var "j")
                   (.embed (.lit 2) (.call "toff" [.lit 0, .lit 1, .lit 2] MapExpr.idM)))))
       (.ctrl (.lit 0) (.Rz (.lit 1) (.lit 2)))

def toyShorOut : Circ := (elimCtrlG slots0 supDemo 0 toyShor).getD .skip

-- ★ THE PASS ACCEPTS THE SHOR SHAPE.
#guard (elimCtrlG slots0 supDemo 0 toyShor).isSome = true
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
--   passed through.
#guard elimCtrlG slots0 supDemo 0 (.ctrl (.lit 0) (.H (.lit 1))) = none
#guard elimCtrlG slots0 supDemo 0
        (.seq (.call "nparH" [.lit 2] MapExpr.idM) (.ctrl (.lit 0) (.H (.lit 1)))) = none
-- ★ …and the pass-through arm really is a pass-through, not an elimination.
#guard elimCtrlG slots0 supDemo 0 (.ctrl (.lit 0) (.Rz (.lit 1) (.lit 2)))
        = some (.ctrl (.lit 0) (.Rz (.lit 1) (.lit 2)))
-- ★ ANTI-VACUITY: a `ctrlPPMReady` program is not simply everything.
#guard ctrlPPMReady (.ctrl (.lit 0) (.X (.lit 1))) = false
#guard ctrlPPMReady (.ctrl (.lit 0) (.Rz (.lit 1) (.lit 2))) = true

end FormalRV.Descent.CtrlGadget
