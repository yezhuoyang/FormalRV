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

/-! ### §3b. THE DOUBLY-CONTROLLED PHASE.

⚠⚠ **RULE 3 CREATED THIS GAP AND IT HAD TO BE CLOSED.**  `ctrl (Rz q k)` is emitted as itself, so
`elimCtrlG` hands the OUTER layer a body that still contains a `ctrl` — which `ctrlOneG` had no arm
for.  Nesting therefore worked for the permutation ladder (`ctrl (ctrl (X …)))` → `CCX`) and failed
for `ctrl (ctrl (Rz …))` and `ctrl (ctrl (H …))`.  §7 pins all four cases.

★ THE CONSTRUCTION IS THE TEXTBOOK `CCU`-FROM-`C√U`, and for a PHASE the square root is just the
next depth — `Rz(k+1)` — so it costs NO ancilla and no Toffoli:

    CC-Rz(k)(a,b,t) = CPh(a,t,θ/2) ⨾ CX(a,b) ⨾ CPh(b,t,−θ/2) ⨾ CX(a,b) ⨾ CPh(b,t,θ/2)

⚠ `Rz(j)†` IS A COMPOSITE, because `Circ.Rz` only turns one way: `Rz(j)† = ∏_{i≤j} Rz(i)`, since
`Σ_{i≤j} 2^(-i) = 2 - 2^(-j)` and the `2` is a full turn.  Control distributes over the product. -/

/-- `Rz q j` run BACKWARDS, as `∏_{i ≤ j} Rz q i`. -/
def rzAdj (q : GExpr) (j : Nat) : Circ :=
  (List.range (j + 1)).foldl (fun acc i => .seq acc (.Rz q (.lit i))) .skip

/-- `ctrl c (Rz t j)` run backwards — control distributes over the product. -/
def cRzAdj (c q : GExpr) (j : Nat) : Circ :=
  (List.range (j + 1)).foldl (fun acc i => .seq acc (.ctrl c (.Rz q (.lit i)))) .skip

/-- **A DOUBLY-CONTROLLED PHASE**, entirely out of singly-controlled phases and two `CX`. -/
def ccPhase (a b t : GExpr) (k : Nat) : Circ :=
  .seq (.seq (.seq (.seq (.ctrl a (.Rz t (.lit (k+1)))) (.CX a b))
                   (cRzAdj b t (k+1)))
             (.CX a b))
       (.ctrl b (.Rz t (.lit (k+1))))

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
  -- ★ NEW ARM 3 — A CONTROLLED PHASE IS ALREADY A PPM PRIMITIVE.  It is NOT eliminated: the
  --   emitter takes `ctrl _ (Rz _ _)` natively as `cpRungSym`, three Z-rotations, no ancilla and
  --   no Toffoli.  This is why the output invariant is `ctrlPPMReady` and not `ctrlFree`.
  | .Rz q k => some (.ctrl cw (.Rz q k))
  -- ★ NEW ARM 4 — CONTROLLED HADAMARD, via the conjugation that turns it into a controlled PHASE.
  --   See §6: `CH = (I⊗U) · CZ · (I⊗U†)` with `U ∝ Ry(π/4)`, because `Ry(π/4)·Z·Ry(−π/4) = H`.
  | .H q => some (ctrlH cw q)
  -- ★ NEW ARM 5 — A DOUBLY-CONTROLLED PHASE.  Rule 3 leaves a `ctrl (Rz …)` behind, so this is
  --   what the OUTER layer meets when controls nest.  ⚠ Only a LITERAL depth: the half-angle is
  --   `k+1`, and `Rz(k+1)†` is a product of `k+2` gates whose LENGTH depends on `k`, so a symbolic
  --   depth has no fixed circuit.  A parametric doubly-controlled phase is refused, loudly.
  | .ctrl c (.Rz q k) =>
      match k with
      | .lit kk => some (ccPhase cw c q kk)
      | _ => none
  -- ⚠ ANYTHING UNDER A QUANTUM CONTROL MUST BE UNITARY, so `measure` and `cif` stay refused —
  --   there is no classical register inside a coherent branch.  Checked against the corpus: NO
  --   `.prog` in this repo puts a measurement under a `ctrl`.  (`measuredsqrt.prog:73` mentions
  --   `(-1)^(ctrl AND F(addr))`, which is a controlled PHASE, not a controlled measurement.)
  --   `prim` stays refused because it is opaque, and `ctrl` because `elimCtrlG` peels nesting
  --   bottom-up before this function ever sees it.
  | .measure _ _ | .cif _ _ | .prim _ _ | .ctrl _ _ | .embed _ _ => none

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
--   passed through.  ★ THE BODY MUST BE UNITARY: a measurement under a coherent branch has no
--   meaning, and the refusal propagates out of an enclosing `seq` rather than being swallowed.
#guard elimCtrlG slots0 supDemo 0 (.ctrl (.lit 0) (.measure (.lit 1) (.lit 2))) = none
#guard elimCtrlG slots0 supDemo 0 (.ctrl (.lit 0) (.cif (.lit 1) (.X (.lit 2)))) = none
#guard elimCtrlG slots0 supDemo 0
        (.seq (.call "nparH" [.lit 2] MapExpr.idM)
              (.ctrl (.lit 0) (.measure (.lit 1) (.lit 2)))) = none
-- ★ …and a controlled HADAMARD is NOT among them any more: it decomposes into a controlled phase.
#guard (elimCtrlG slots0 supDemo 0 (.ctrl (.lit 0) (.H (.lit 1)))).isSome = true
-- ★ …and the pass-through arm really is a pass-through, not an elimination.
#guard elimCtrlG slots0 supDemo 0 (.ctrl (.lit 0) (.Rz (.lit 1) (.lit 2)))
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
--   `QParamSpec/Corpus/Shor/CtrlDescend.lean` — this module is a `Circ`-level pass and must not
--   import the PPM compiler.
#guard ctrlPPMReady (ctrlH (.lit 0) (.lit 1)) = true


/-! ## §7. NESTED (MULTI-) CONTROL.

⚠ NOT USED ANYWHERE IN THE CORPUS.  There are exactly SEVEN `ctrl` statements in all the `.prog`
files, and every one is single-level: five are the QFT rung `ctrl w: Rz(...)` (a controlled PHASE)
and two are Shor's `ctrl j: @ shift(m): modMulMCP(...)`.  These pins exist so the pass has a stated
behaviour on nesting anyway, rather than an accidental one.

★ HOW NESTING WORKS: `elimCtrlG` peels bottom-up, carrying a control-NESTING depth `d`, and takes
its scratch from `sup d`.  ⚠ The supply must DECREASE with depth — the inner layer is eliminated
first and already writes `sup (d+1)`, so `sup d` has to sit above it. -/

private abbrev Mono := List (Nat × C2)
private def monoId : Mono := (List.range 8).map (fun i => (i, (1.0, 0.0)))
/-- `f` first, then `g`. -/
private def monoComp (f g : Mono) : Mono :=
  f.map (fun jp =>
    let (j, pp) := jp
    let (kk, q) := g.getD j (j, (1.0, 0.0))
    (kk, cmul pp q))

private def phaseOf (k : Nat) : C2 :=
  (Float.cos (piF2 / 2.0 ^ k.toFloat), -(Float.sin (piF2 / 2.0 ^ k.toFloat)))

/-- **READ A 3-WIRE `CX` / `ctrl (Rz)` CIRCUIT AS A MONOMIAL OPERATOR** — every factor of
`ccPhase` sends one basis state to one basis state with a phase, so nothing bigger is needed.
⚠ Read off the EMITTED term, so the check cannot drift from the construction. -/
private def monoOf : Circ → Option Mono
  | .skip => some monoId
  | .CX c t => some ((List.range 8).map (fun i =>
      ((if i.testBit (c.eval [] []) then i ^^^ (1 <<< (t.eval [] [])) else i), (1.0, 0.0))))
  | .ctrl c (.Rz t k) => some ((List.range 8).map (fun i =>
      (i, if i.testBit (c.eval [] []) && i.testBit (t.eval [] []) then phaseOf (k.eval [] [])
          else (1.0, 0.0))))
  | .seq a b => match monoOf a, monoOf b with
                | some x, some y => some (monoComp x y)
                | _, _ => none
  | _ => none

/-- Phase `exp(-i·π/2^k)` exactly when all three wires are set. -/
private def ccTarget (a b t k : Nat) : Mono :=
  (List.range 8).map (fun i =>
    (i, if i.testBit a && i.testBit b && i.testBit t then phaseOf k else (1.0, 0.0)))

private def closeMono (f g : Mono) : Bool :=
  (List.range 8).all (fun i =>
    let (j1, p1) := f.getD i (0, (0.0, 0.0))
    let (j2, p2) := g.getD i (0, (0.0, 0.0))
    j1 == j2 && closeC p1 p2)

private def ccM (k : Nat) : Mono :=
  (monoOf (ccPhase (.lit 2) (.lit 1) (.lit 0) k)).getD monoId

/-! ### §7a. The harness, before it judges anything. -/
#guard (monoOf (ccPhase (.lit 2) (.lit 1) (.lit 0) 1)).isSome   -- it really read the emitted term
#guard closeMono monoId monoId
#guard !(closeMono ((monoOf (.CX (.lit 2) (.lit 1))).getD monoId) monoId)  -- a CX is not the identity
#guard (monoOf (.H (.lit 0))).isNone                            -- and it refuses what it cannot represent

/-! ### §7b. ★★★★★ THE DOUBLY-CONTROLLED PHASE IS EXACTLY A DOUBLY-CONTROLLED PHASE. -/
#guard [0, 1, 2, 3].all (fun k => closeMono (ccM k) (ccTarget 2 1 0 k))

/-! ### §7c. The negative controls. -/
-- ⚠ THE DEPTH IS NOT OFF BY ONE.  Without this, a construction that used `Rz k` instead of the
--   half-angle `Rz (k+1)` would pass §7b at no `k` — but one that used `k+1` everywhere might.
#guard [0, 1, 2].all (fun k => !(closeMono (ccM k) (ccTarget 2 1 0 (k + 1))))
-- ⚠ AND IT REALLY IS DOUBLY controlled: a SINGLY-controlled phase on the same wires is different.
#guard !(closeMono (ccM 1) ((monoOf (.ctrl (.lit 1) (.Rz (.lit 0) (.lit 1)))).getD monoId))

/-! ### §7d. THE FOUR NESTING CASES, as the pass actually handles them. -/
-- ★ A doubly-controlled X is a Toffoli, on the nose.
#guard elimCtrlG noSlots supDemo 0 (.ctrl (.lit 0) (.ctrl (.lit 1) (.X (.lit 2))))
        = some (.CCX (.lit 0) (.lit 1) (.lit 2))
-- ★ …and `applyNat` CAN see this one, so it is checked as a permutation too.
#guard (List.range 8).all (fun n =>
  let f : Nat → Bool := fun i => n.testBit i
  (List.range 3).all (fun i =>
    Circ.applyNat [] (.CCX (.lit 0) (.lit 1) (.lit 2)) f i
      == Circ.applyNat [] (.ctrl (.lit 0) (.ctrl (.lit 1) (.X (.lit 2)))) f i))
-- ★ A doubly-controlled CX needs the ancilla ladder.
#guard (elimCtrlG noSlots supDemo 0 (.ctrl (.lit 0) (.ctrl (.lit 1) (.CX (.lit 2) (.lit 3))))).isSome = true
-- ★ A doubly-controlled PHASE — this is what arm 5 added; it was `none` before.
#guard (elimCtrlG noSlots supDemo 0 (.ctrl (.lit 0) (.ctrl (.lit 1) (.Rz (.lit 2) (.lit 1))))).isSome = true
-- ★ A doubly-controlled HADAMARD, which reduces to the case above.
#guard (elimCtrlG noSlots supDemo 0 (.ctrl (.lit 0) (.ctrl (.lit 1) (.H (.lit 2))))).isSome = true

/-! ### §7e. ⚠ WHAT NESTING STILL REFUSES. -/
-- ⚠ A PARAMETRIC depth under two controls.  The half-angle is `k+1` and `Rz(k+1)†` is a product of
--   `k+2` gates — a circuit whose LENGTH depends on `k`, which no fixed term can express.  A
--   SINGLY-controlled parametric phase is fine (it is emitted as itself); only the double refuses.
#guard ctrlOneG noSlots (.lit 5) (.lit 4) (.ctrl (.lit 0) (.Rz (.lit 1) (.var "k"))) = none
#guard (ctrlOneG noSlots (.lit 5) (.lit 4) (.Rz (.lit 1) (.var "k"))).isSome = true
-- ⚠ …and a measurement under any number of controls stays refused.
#guard elimCtrlG noSlots supDemo 0
        (.ctrl (.lit 0) (.ctrl (.lit 1) (.measure (.lit 2) (.lit 3)))) = none

end FormalRV.Descent.CtrlGadget
