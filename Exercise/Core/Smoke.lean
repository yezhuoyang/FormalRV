/-
  Exercise.Core.Smoke — the elaborator, PINNED.
  ═══════════════════════════════════════════════════════════════════════════════════════════════
  Every claim the two core modules make about themselves is a theorem here, closed by `rfl` (the
  elaborator is structurally recursive on fuel, exactly so that it reduces definitionally) and
  gated by `#verify_clean`.  Nothing here is an `#eval`: an `#eval` that reads the world can
  replay a stale verdict, and this file exists to make the elaborator's behaviour checkable.

  WHAT IS PINNED
    §1  the derived forms really are definitions (`CX`, `mz`, `unless`, `forDown`, `inv`)
    §2  `swap[2] @ pair(1,4)` and an H-layer elaborate to the expected `Circ`
    §3  the map is applied to WIRE slots ONLY — and a slot-blind remap corrupts two of them
    §4  capture: a callee's `for i` under a caller's `for i` is α-renamed, not captured
    §5  the checker DISCHARGES what it can and RETURNS what it cannot, as data
    §6  the pathology the design exists to catch (`ctrl q (X q)` from a non-injective map)
    §9  FIX 1 — explicit loop bounds: the Grover shape `lo = 1`, the `<` sugar, the printer
    §10 FIX 2 — the compile-time `if` really resolves (true arm, false arm, undecidable arm)
    §11 FIX 3 — the opaque call: `Circ.call` emitted, and what it costs

  EVERY fix carries an ATTRIBUTABLE NEGATIVE CONTROL — the twin that does NOT fire, differing from
  the positive case in exactly one place, so the theorem can only be about that place.
-/
import Exercise.Core.Elab
-- §9 quotes `andChain`'s loop header out of the frozen library rather than retyping it, so the
-- FIX-1 claim is about the gadget Grover actually reaches and not about a shape chosen to fit.
import Exercise.Oracles
import FormalRV.Verifier.ProofGate

namespace Exercise.Core.Smoke

open FormalRV.Shor.Program.GateLang
open Exercise.Core

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## §0. A tiny library: three maps, six gadgets -/

def coreMaps : SMapEnv :=
  [ { name := "shift",      params := ["a"],     body := shiftMap (.var "a")
    , doc := "map shift(a)(i) = a + i" }
  , { name := "pair",       params := ["x","y"], body := pairMap (.var "x") (.var "y")
    , doc := "map pair(x,y)(i) = if i = 0: x else: y" }
  , { name := "interleave", params := ["k"],     body := interleaveMap (.var "k")
    , doc := "map interleave(k)(i) = 3·i + k" } ]

/-- `gadget swap[2]: CX(0,1) ; CX(1,0) ; CX(0,1)` — LANGUAGE.md §3, verbatim. -/
def swapG : SGadgetDef :=
  { name := "swap", params := [], width := .lit 2
  , body := SCirc.CX (.lit 0) (.lit 1) ⨟ SCirc.CX (.lit 1) (.lit 0) ⨟ SCirc.CX (.lit 0) (.lit 1) }

/-- `gadget hLayer[n]: for 0 <= i < n: H(i)` — a parametric width. -/
def hLayerG : SGadgetDef :=
  { name := "hLayer", params := ["n"], width := .var "n"
  , body := .for_ "i" (.lit 0) (.var "n") (SCirc.H (.var "i")) }

/-- A gadget whose ROTATION INDEX must not be remapped. -/
def rzG : SGadgetDef :=
  { name := "rzG", params := [], width := .lit 1, body := SCirc.Rz (.lit 0) (.lit 3) }

/-- A gadget that measures — the classical-slot discipline. -/
def measG : SGadgetDef :=
  -- ONE declared record: `mzRecord` binds `s[0]`.  ⚠ Without `cwidth` the elaborator now REFUSES
  -- this body (`ElabErr.slotUndeclared`) — the fixture has to be ported like any other gadget.
  { name := "measG", params := [], width := .lit 2, cwidth := .lit 1
  , body := SCirc.mzRecord (.lit 0) (.lit 1) }

/-- Not a palindrome, so `inv` is visible in the output. -/
def asymG : SGadgetDef :=
  { name := "asym", params := [], width := .lit 2
  , body := SCirc.CX (.lit 0) (.lit 1) ⨟ SCirc.X (.lit 0) }

/-- ⚠ THE CAPTURE TEST: this gadget's loop binder is `i`, and it calls a gadget whose loop binder
    is ALSO `i`, through a map that MENTIONS the caller's `i`. -/
def twoLayerG : SGadgetDef :=
  { name := "twoLayer", params := ["n"], width := .var "n"
  , body := .for_ "i" (.lit 0) (.var "n")
      (.callG "hLayer" [.lit 1] (.inline (shiftMap (.var "i")))) }

/-- `unless bit 0 of s: X(0)` — the surface predicate `not`, which `GPred` cannot express. -/
def unlessG : SGadgetDef :=
  { name := "unlessG", params := ["s"], width := .lit 1
  , body := SCirc.unless_ (.testBit (.var "s") (.lit 0)) (SCirc.X (.lit 0)) }

def coreGadgets : SGadgetEnv := [swapG, hLayerG, rzG, measG, asymG, twoLayerG, unlessG]

/-- Elaborate at top width 8. -/
private def E (p : SCirc) : Except ElabErr Circ := elabCirc coreGadgets coreMaps (.lit 8) p
/-- Elaborate at top width 8, keeping the obligations. -/
private def R (p : SCirc) : Except ElabErr CheckReport := elabProgram coreGadgets coreMaps (.lit 8) p

/-! ## §1. THE DERIVED FORMS ARE DEFINITIONS

Nine constructors; everything in LANGUAGE.md §2 is built from them.  These are `rfl`, which is the
point: if any of them were a constructor, the statement would not typecheck. -/

theorem cx_derived (a b : GExpr) : SCirc.CX a b = .ctrl a (.gate .X b) := rfl
theorem ccx_derived (a b c : GExpr) :
    SCirc.CCX a b c = .ctrl a (.ctrl b (.gate .X c)) := rfl
theorem cz_derived (a b : GExpr) : SCirc.CZ a b = .ctrl a (.gate (.Rz (.lit 0)) b) := rfl
theorem z_derived (q : GExpr) : SCirc.Z q = .gate (.Rz (.lit 0)) q := rfl
theorem mz_derived (q : GExpr) :
    SCirc.mz q = .seq (.measure q slotVar) (.when_ slotVar (.gate .X q)) := rfl
theorem unless_derived (p : SPred) (b : SCirc) : SCirc.unless_ p b = .ite (.not p) b .skip := rfl

/-- `forDown` is INDEX REVERSAL on the one loop, not a second loop constructor.  ⚠ FIX 1 changed
    the mirror to `(lo + hi) - 1 - i`, which is `Circ.reverse`'s own (GateLang.lean:893-899);
    before, only the `lo = 0` special case `hi - 1 - i` could be written. -/
theorem forDown_derived :
    SCirc.forDown "i" (.lit 1) (.lit 3) (SCirc.X (.var "i"))
      = .for_ "i" (.lit 1) (.lit 3)
          (SCirc.X (.sub (.sub (.add (.lit 1) (.lit 3)) (.lit 1)) (.var "i"))) := rfl

/-- `inv` on a CALL defers: it marks the callee, so the inliner can do `reverse ∘ inline` — the
    only correct order, and the reason `Circ.inv` had to be a constructor in the frozen tree. -/
theorem revC_call_defers (as : List GExpr) (m : SMap) :
    SCirc.revC (.callG "asym" as m) = .callG "!rev!asym" as m := rfl

/-- …and the marker is an involution, so `inv (inv c) = c` on a call. -/
theorem revC_call_involutive (as : List GExpr) (m : SMap) :
    SCirc.revC (SCirc.revC (.callG "asym" as m)) = .callG "asym" as m := rfl

/-- `revOk` mirrors `Circ.reverseOk`: `Rz` is not self-inverse, so a body containing one is
    REFUSED rather than silently reversed to itself. -/
theorem revOk_rejects_rz : SCirc.revOk rzG.body = false := rfl
theorem revOk_accepts_asym : SCirc.revOk asymG.body = true := rfl

/-! ## §2. THE TWO SMOKE CIRCUITS -/

/-- `swap[2] @ pair(1,4)`.  Local wires 0,1 land on 1,4; `CX` is `ctrl`+`X`, as derived. -/
theorem elab_swap :
    E (.callG "swap" [] (.named "pair" [.lit 1, .lit 4]))
      = .ok (.seq (.ctrl (.lit 1) (.X (.lit 4)))
                  (.seq (.ctrl (.lit 4) (.X (.lit 1)))
                        (.ctrl (.lit 1) (.X (.lit 4))))) := rfl

/-- `hLayer[3] @ shift(5)` — a parametric-width gadget placed by a named map. -/
theorem elab_hlayer :
    E (.callG "hLayer" [.lit 3] (.named "shift" [.lit 5]))
      = .ok (.forRange "i@" (.lit 0) (.lit 3) (.H (.add (.lit 5) (.var "i@")))) := rfl

/-- `inv(asym) @ shift(3)`: `CX(0,1) ; X(0)` reverses to `X(0) ; CX(0,1)`, placed at 3. -/
theorem elab_inv_asym :
    E (.callG (SCirc.toggleRev "asym") [] (.named "shift" [.lit 3]))
      = .ok (.seq (.X (.add (.lit 3) (.lit 0)))
                  (.ctrl (.add (.lit 3) (.lit 0)) (.X (.add (.lit 3) (.lit 1))))) := rfl

/-- ⚠ `inv` IS ENFORCED, NOT ADVISORY.  `rzG`'s body is an `Rz`, whose inverse is the CONJUGATE
    phase, so reversing it would silently produce the FORWARD gate.  `Circ.reverseOk` states this
    and is advisory; here the elaborator REFUSES. -/
theorem elab_inv_rz_is_refused :
    E (.callG (SCirc.toggleRev "rzG") [] (.named "shift" [.lit 0]))
      = .error (.notReversible "rzG") := rfl

/-! ## §3. THE MAP TOUCHES WIRE SLOTS ONLY

`Circ.substE` is slot-blind — it rewrites every `GExpr` field with the same substitution — so it
cannot be the function that applies a wire map.  These two theorems are the evidence, not the
claim: the SAME gadget, elaborated correctly and remapped blindly, differ. -/

/-- `rzG @ shift(5)`: the WIRE moves, the ROTATION INDEX does not. -/
theorem elab_rz_keeps_angle :
    E (.callG "rzG" [] (.named "shift" [.lit 5]))
      = .ok (.Rz (.add (.lit 5) (.lit 0)) (.lit 3)) := rfl

/-- The slot-blind remap: every `GExpr` field, uniformly — `Circ.substE`'s discipline applied to
    the job of placing a gadget.  Given only on the fragment the elaborator produces. -/
def blindRemap (f : GExpr → GExpr) : Circ → Circ
  | .skip               => .skip
  | .X q                => .X (f q)
  | .H q                => .H (f q)
  | .Rz q k             => .Rz (f q) (f k)
  | .measure q c        => .measure (f q) (f c)
  | .cif c b            => .cif (f c) (blindRemap f b)
  | .ctrl c b           => .ctrl (f c) (blindRemap f b)
  | .ite p a b          => .ite p (blindRemap f a) (blindRemap f b)
  | .seq a b            => .seq (blindRemap f a) (blindRemap f b)
  | .forRange v lo hi b => .forRange v (f lo) (f hi) (blindRemap f b)
  | c                   => c

private def shift5 : GExpr → GExpr := fun e => .add (.lit 5) e

/-- ⚠ A slot-blind remap turns `Rz q 3` into `Rz q' 8`: the phase `exp(-iπ/2³)` becomes
    `exp(-iπ/2⁸)`.  A wrong gate, and invisible in the wire layout. -/
theorem blind_corrupts_rotation_index :
    blindRemap shift5 (Circ.Rz (.lit 0) (.lit 3)) ≠ Circ.Rz (.add (.lit 5) (.lit 0)) (.lit 3) := by
  intro h
  injection h with h1 h2
  exact GExpr.noConfusion h2

/-- ⚠ …and it turns `for i < 3` into `for i < 5+3`: a loop bound is not a wire either. -/
theorem blind_corrupts_loop_bound :
    blindRemap shift5 (Circ.forRange "i" (.lit 0) (.lit 3) (Circ.H (.var "i")))
      ≠ Circ.forRange "i" (.lit 0) (.lit 3) (Circ.H (.add (.lit 5) (.var "i"))) := by
  intro h
  injection h with h1 h2 h3 h4
  exact GExpr.noConfusion h2

/-! ## §4. CAPTURE

`twoLayer[n]`'s body is `for i < n: hLayer[1] @ shift(i)`, and `hLayer`'s own binder is also `i`.
A capture-unsafe inliner produces `for i: for i: H(i+i)` — the inner binder shadows the map's
argument and the placement silently collapses onto the diagonal.  α-renaming by inline depth gives
`i@1` and `i@2`, and the wire is `0 + (i@1 + i@2)`. -/

theorem elab_capture_avoided :
    E (.callG "twoLayer" [.lit 3] (.named "shift" [.lit 0]))
      = .ok (.forRange "i@" (.lit 0) (.lit 3)
              (.forRange "i@@" (.lit 0) (.lit 1)
                (.H (.add (.lit 0) (.add (.var "i@") (.var "i@@")))))) := rfl

/-! ## §4b. CAPTURE, THE CLASSICAL HALF — a callee's RECORD must not capture a caller's

⚠⚠ **THIS WAS A LIVE DEFECT, AND §4 IS EXACTLY THE ASYMMETRY THAT HID IT.**  `inlineS` α-renamed
LOOP BINDERS by inline depth (§4 above) and passed `measure q -> s` / `when s:` through UNTOUCHED.
`elabCore`'s slot table is keyed by the bare name and `find?` returns the INNERMOST binding, so a
callee that measured into `#m` shadowed a caller's live `#m` and the caller's `when` read the
CALLEE's wire.

★ WHY NOTHING CAUGHT IT: `Circ.classicalOK` is `true` on the captured term.  Its invariant is
"`measure q c` stores into the slot named by its own wire" (`q == c`), which the elaborator
guarantees by CONSTRUCTION at every `measure` — and a captured `cif` is a different node, on a
wire that is a perfectly legitimate measured slot.  The one invariant guarding the classical
fragment is blind to this by design.

The fix is one `++ depthTag ctx.depth` on each of the two arms, i.e. the treatment §4 already
gives loop binders.  ⚠ Siblings need no tag of their own: two calls at the same depth share a
suffix, but `elabCore` threads `slots` left-to-right through `seq`, so a later sibling's `measure`
shadows an earlier one only after the earlier one's `when` has resolved.

⚠ THE PROGRAMS SHIPPED HERE WERE NEVER BITTEN — every release form (`mz`, `mzRecord`,
`measANDNReleaseG`) puts its `when` syntactically adjacent to its `measure`.  That adjacency was a
property of three derived definitions, not an invariant anyone enforced; it is enforced now. -/

/-- A callee that measures its OWN wire 9 and resets it — i.e. it binds a record internally. -/
private def innerMzG : SGadgetDef :=
  { name := "innerMz", params := [], width := .lit 10, cwidth := .lit 1, body := SCirc.mz (.lit 9) }

private def capGenv : SGadgetEnv := [innerMzG]

/-- `measure 0 -> s ⨟ innerMz[] ⨟ when s: X 1`, parameterised by the caller's record NAME. -/
private def capCaller (s : String) : SCirc :=
  .seq (.measure (.lit 0) s)
    (.seq (.callG "innerMz" [] (.inline MapExpr.idM))
          (.when_ s (SCirc.X (.lit 1))))

private def CE (p : SCirc) : Except ElabErr Circ := elabCirc capGenv [] (.lit 10) p

/-- ★★ **THE FIX.**  Sharing the callee's record name changes NOTHING: the caller's program
    elaborates to the same `Circ` whether or not it collides.  This is the attributable form —
    the two sides differ in exactly one place, the caller's record name. -/
theorem classical_name_capture_is_fixed :
    CE (capCaller slotVar) = CE (capCaller "z") := rfl

/-- …and the NEGATIVE CONTROL that makes the equality mean something: neither side is an error or
    a degenerate term.  The caller's `when` conditions on wire `0` — its OWN measured wire — while
    the callee's conditions on wire `9`.  ⚠ Before the fix the shared-name side ended
    `cif 9 (X 1)`: the read landed on the callee's wire, and this exact pin is what would have
    caught it. -/
theorem classical_capture_control_is_attributable :
    (CE (capCaller slotVar)).map Circ.pretty
      = .ok "measure(0) → c[0]\nmeasure(9) → c[9]\nif c[9]:\n  X(9)\nif c[0]:\n  X(1)" := rfl

/-- The captured term would have satisfied `Circ.classicalOK`, so that invariant is NOT the guard
    here — compiled, so the claim in the section header is not prose. -/
theorem classical_capture_is_invisible_to_classicalOK :
    (CE (capCaller slotVar)).map Circ.classicalOK = .ok true := rfl

/-! ## §5. THE CLASSICAL SLOT, AND THE OBLIGATIONS AS DATA -/

/-- `measG @ shift(2)`: `measure q -> s` picks the slot ITSELF, and it picks the measured wire, so
    `Circ.classicalOK` holds.  (`elabCore_classicalOK` proves this for EVERY surface program; this
    is the concrete instance.) -/
theorem elab_meas_slot_is_wire :
    E (.callG "measG" [] (.named "shift" [.lit 2]))
      = .ok (.seq (.measure (.add (.lit 2) (.lit 0)) (.add (.lit 2) (.lit 0)))
                  (.cif (.add (.lit 2) (.lit 0))
                    (.seq (.ctrl (.add (.lit 2) (.lit 0)) (.X (.add (.lit 2) (.lit 1))))
                          (.X (.add (.lit 2) (.lit 0)))))) := rfl

theorem elab_meas_classicalOK :
    (E (.callG "measG" [] (.named "shift" [.lit 2]))).map Circ.classicalOK = .ok true := rfl

theorem elab_meas_inFragment :
    (E (.callG "measG" [] (.named "shift" [.lit 2]))).map inFragment = .ok true := rfl

/-- A `shift` map is DISCHARGED — affine with coefficient 1 — and nothing is left over. -/
theorem hlayer_no_residual :
    (R (.callG "hLayer" [.lit 3] (.named "shift" [.lit 5]))).map (fun r => r.residual) = .ok [] := rfl

/-- A `pair` map of distinct closed entries is DISCHARGED too. -/
theorem swap_no_residual :
    (R (.callG "swap" [] (.named "pair" [.lit 1, .lit 4]))).map (fun r => r.residual) = .ok [] := rfl

/-- ⚠ AND HERE IS THE HONEST PART.  `hLayer[1] @ shift(i)` inside `for i < n` is injective (the
    coefficient is 1) but its IMAGE bound is not decidable by inspection, so the checker RETURNS
    it.  LANGUAGE.md §3 predicted exactly this; a checker that silently discharged it would be
    the defect, not the feature. -/
theorem twoLayer_residual_is_the_image_bound :
    (R (.callG "twoLayer" [.lit 3] (.named "shift" [.lit 0]))).map (fun r => r.residual)
      = .ok [Obligation.fits "hLayer" (.lit 1) (.gen (.add (.var "i@") (.var idxVar))) (.lit 3)] :=
  rfl

/-- …and the obligation is not an opaque token: it stands for a `Prop` anyone can discharge. -/
example : (Obligation.fits "hLayer" (.lit 1) (.gen (.add (.var "i@") (.var idxVar))) (.lit 3)).holds
            [("i@", 2)] [] := by
  intro i hi
  simp [MapExpr.evalAt, GExpr.eval, idxVar] at hi ⊢
  omega

/-! ## §6. THE PATHOLOGY THE DESIGN EXISTS TO CATCH

`ctrl q (X q)` is not reversible, and LANGUAGE.md §3 records that all five shipped guards accept
it.  Under widths + maps it arises in exactly one way — a NON-INJECTIVE map — and the checker
reports it.  Note the circuit is still produced: the checker returns an obligation, it does not
crash, so the caller decides. -/

private def progBad : SCirc := .callG "swap" [] (.named "pair" [.lit 3, .lit 3])

/-- The non-injective placement collapses `swap[2]` onto ONE wire. -/
theorem bad_elaborates_to_ctrl_self :
    E progBad = .ok (.seq (.ctrl (.lit 3) (.X (.lit 3)))
                          (.seq (.ctrl (.lit 3) (.X (.lit 3)))
                                (.ctrl (.lit 3) (.X (.lit 3))))) := rfl

/-- …and injectivity is REPORTED, not assumed. -/
theorem bad_reports_injectivity :
    (R progBad).map (fun r => r.residual)
      = .ok [Obligation.injective "swap" (.lit 2) (.table [.lit 3, .lit 3])] := rfl

/-- The obligation the checker returned is FALSE at this instantiation — so the report is not
    merely conservative bookkeeping, it is the actual defect. -/
theorem bad_obligation_is_false :
    ¬ (Obligation.injective "swap" (.lit 2) (.table [.lit 3, .lit 3])).holds [] [] := by
  intro h
  have := h 0 1 (by simp [GExpr.eval]) (by simp [GExpr.eval]) (by simp [MapExpr.evalAt, GExpr.eval])
  exact absurd this (by simp)

/-- ⚠ WIDTHS AND MAPS DO NOT CATCH EVERYTHING.  A gadget body may name the same wire twice all by
    itself (`ctrl 0 (X 0)` at width 1), which no map can prevent.  `aliasViolations` is the
    syntactic complement, run on the INLINED term; here it finds all three collapsed `ctrl`s. -/
theorem bad_alias_violations :
    (inlineS (Ctx.top coreGadgets coreMaps (.lit 8)) 64 progBad).map
      (fun r => (aliasViolations r.circ).length) = .ok 3 := rfl

/-- ⚠ NEGATIVE CONTROL for the LOCAL-WIRE check, and it is ATTRIBUTABLE: this gadget declares
    width 2 and touches wire 5, so "a gadget body may mention only local wires `0 … w-1`" is
    NOT true by construction — it is a checked condition, and here is the check firing.  Nothing
    else about the program changes, so the obligation can only come from the out-of-width wire. -/
def outOfWidthG : SGadgetDef :=
  { name := "outOfWidth", params := [], width := .lit 2, body := SCirc.X (.lit 5) }

private def E2 (p : SCirc) : Except ElabErr CheckReport :=
  elabProgram (coreGadgets ++ [outOfWidthG]) coreMaps (.lit 8) p

theorem outOfWidth_is_reported :
    (E2 (.callG "outOfWidth" [] (.named "shift" [.lit 0]))).map (fun r => r.residual)
      = .ok [Obligation.localWire "outOfWidth" [] (.lit 5) (.lit 2)] := rfl

/-- The control's twin: the SAME gadget shape inside its width raises nothing. -/
theorem inWidth_is_not_reported :
    (E2 (.callG "swap" [] (.named "shift" [.lit 0]))).map (fun r => r.residual) = .ok [] := rfl

/-- The `localWire` obligation is a real `Prop`, and this one is FALSE — `5 < 2` is not a
    bookkeeping nicety. -/
theorem outOfWidth_obligation_is_false :
    ¬ (Obligation.localWire "outOfWidth" [] (.lit 5) (.lit 2)).holds [] [] := by
  intro h
  simp only [Obligation.holds, inRangeProp, GExpr.eval] at h
  omega

/-! ### The soundness theorems are not vacuous — they apply to the maps actually used -/

/-- `shift(5)` on a width-3 gadget: injectivity DISCHARGED, and here is the proof object. -/
example : (Obligation.injective "hLayer" (.lit 3) (shiftMap (.lit 5))).holds [] [] :=
  injectiveDischarge_gen_sound "hLayer" (.lit 3) (.add (.lit 5) (.var idxVar)) [] [] rfl

/-- `interleave(1)` — the MeasAdder layout, `3·i + 1` — is injective too, by the same theorem. -/
example : (Obligation.injective "andCell" (.lit 4) (interleaveMap (.lit 1))).holds [] [] :=
  injectiveDischarge_gen_sound "andCell" (.lit 4)
    (.add (.mul (.lit 3) (.var idxVar)) (.lit 1)) [] [] rfl

/-- …and its image lands inside width 16. -/
example : (Obligation.fits "andCell" (.lit 4) (interleaveMap (.lit 1)) (.lit 16)).holds [] [] :=
  fitsDischarge_gen_sound "andCell" (.lit 4)
    (.add (.mul (.lit 3) (.var idxVar)) (.lit 1)) (.lit 16) [] [] rfl

/-! ## §7. `not` ON PREDICATES

`unless p: b` needs a negation `GPred` does not have.  `SPred.toG` elaborates it away into a
BRANCH SWAP, and `SPred.toG_eval` proves that rewriting meaning-preserving, so the frozen `GPred`
is untouched. -/

/-- `unless bit 0 of s: X(0)` elaborates to `ite (bit 0 of s) skip (X 0)` — branches swapped, no
    `not` in the output. -/
theorem elab_unless_swaps_branches :
    E (.callG "unlessG" [.var "s"] (.named "shift" [.lit 0]))
      = .ok (.ite (GPred.testBit (.var "s") (.lit 0)) .skip (.X (.add (.lit 0) (.lit 0)))) := rfl

/-! ## §9. FIX 1 — EXPLICIT LOOP BOUNDS

The owner: "I do not like `..<`, delete it.  If you need lower and upper bounds, add them
explicitly, e.g. `for 0 < i < n`."  The constructor used to hard-code `lo = .lit 0`, which made
`Exercise.Oracles.andChain` — `forRange "j" 1 (n-2)`, and therefore all of Grover — unexpressible.

Canonical form `for lo <= i < hi:`; `for lo < i < hi:` is SUGAR for `(lo+1) <= i < hi`.  The upper
side stays half-open because that is what `Circ.forRange` MEANS (see `Syntax.lean`'s header). -/

/-- The first `forRange` bounds in a term.  A two-field probe, so every theorem below is
    ATTRIBUTABLE to the bounds and to nothing else about the circuit. -/
def loopBounds : Circ → Option (GExpr × GExpr)
  | .forRange _ lo hi _ => some (lo, hi)
  | .seq a b => match loopBounds a with
                | some p => some p
                | none   => loopBounds b
  | .cif _ b | .ctrl _ b | .ite _ b _ => loopBounds b
  | _ => none

/-- ★ **THE GROVER SHAPE, `lo = 1`.**  `for 1 <= j < n-2: X(j)` elaborates to
    `Circ.forRange "j" 1 (n-2)` — the loop `Exercise.Oracles.andChain` needs and the surface could
    not previously emit.  Top level, so the binder is not renamed (depth 0). -/
theorem elab_lo_one_is_the_grover_shape :
    E (.for_ "j" (.lit 1) (.sub (.var "n") (.lit 2)) (SCirc.X (.var "j")))
      = .ok (.forRange "j" (.lit 1) (.sub (.var "n") (.lit 2)) (.X (.var "j"))) := rfl

/-- …and the bound really is the frozen library's: `andChain`'s own loop header, read out of
    `Exercise.Oracles.exerciseGadgets`, has exactly these two bounds. -/
theorem frozen_andChain_bounds :
    (GadgetEnv.find Exercise.Oracles.exerciseGadgets "andChain").map (fun d => loopBounds d.body)
      = some (some ((.lit 1 : GExpr), (.sub (.var "n") (.lit 2) : GExpr))) := rfl

/-- ★ …so the surface now emits the frozen loop header VERBATIM. -/
theorem surface_matches_frozen_andChain_bounds :
    (E (.for_ "j" (.lit 1) (.sub (.var "n") (.lit 2)) (SCirc.X (.var "j")))).map loopBounds
      = .ok ((GadgetEnv.find Exercise.Oracles.exerciseGadgets "andChain").bind
              (fun d => loopBounds d.body)) := rfl

/-- ⚠ ATTRIBUTABLE NEGATIVE CONTROL — THE TWIN THAT DOES NOT FIRE.  The SAME loop, differing in the
    lower bound alone, elaborates to `lo = 0`.  So `lo` is carried through verbatim rather than
    being invented, and the previous behaviour is the `lo = 0` case of the new one. -/
theorem elab_lo_zero_is_still_zero :
    E (.for_ "j" (.lit 0) (.sub (.var "n") (.lit 2)) (SCirc.X (.var "j")))
      = .ok (.forRange "j" (.lit 0) (.sub (.var "n") (.lit 2)) (.X (.var "j"))) := rfl

/-- …and the two are DIFFERENT CIRCUITS, so the theorem above is not satisfied vacuously by an
    elaborator that ignores `lo`. -/
theorem lo_one_and_lo_zero_differ :
    E (.for_ "j" (.lit 1) (.sub (.var "n") (.lit 2)) (SCirc.X (.var "j")))
      ≠ E (.for_ "j" (.lit 0) (.sub (.var "n") (.lit 2)) (SCirc.X (.var "j"))) := by
  intro h
  rw [elab_lo_one_is_the_grover_shape, elab_lo_zero_is_still_zero] at h
  injection h with h1
  injection h1 with _ h3 _ _
  exact absurd h3 (by simp)

/-- ★ **`for lo < i < hi` DESUGARS TO `lo+1`** — a definition, checked by `rfl`, not a second
    constructor.  Note the `+1` is SYMBOLIC (`.add lo (.lit 1)`), so it survives a parametric `lo`. -/
theorem forLt_desugars_to_lo_plus_one (v : String) (lo hi : GExpr) (b : SCirc) :
    SCirc.forLt v lo hi b = .for_ v (.add lo (.lit 1)) hi b := rfl

/-- …and `for 0 < j < n` therefore elaborates to `Circ.forRange "j" (0+1) n`.  ⚠ The `+ 0` / `+ 1`
    is KEPT, exactly as `GExpr.prettyP`'s header demands: a printer or a desugaring that quietly
    normalises `0+1` to `1` hides which form the program actually wrote. -/
theorem elab_forLt_zero :
    E (SCirc.forLt "j" (.lit 0) (.var "n") (SCirc.X (.var "j")))
      = .ok (.forRange "j" (.add (.lit 0) (.lit 1)) (.var "n") (.X (.var "j"))) := rfl

/-- ⚠ NEGATIVE CONTROL for the sugar: `for 0 <= j < n` is NOT the same term as `for 0 < j < n`.
    ATTRIBUTABLE — only the lower-bound spelling differs. -/
theorem forLe_and_forLt_differ :
    SCirc.forLe "j" (.lit 0) (.var "n") (SCirc.X (.var "j"))
      ≠ SCirc.forLt "j" (.lit 0) (.var "n") (SCirc.X (.var "j")) := by
  intro h
  injection h with _ h2 _ _
  exact GExpr.noConfusion h2

/-- **`..<` IS GONE FROM THE PRINTER TOO.**  The surface's own renderer writes both bounds.  Pinned
    on VARIABLE bounds because `GExpr.pretty` calls `toString` on a literal and `Nat.repr` does not
    reduce in the kernel (`Elab.lean`'s `depthTag` note records the same trap). -/
theorem pretty_writes_both_bounds :
    SCirc.pretty (.for_ "j" (.var "lo") (.var "hi") (SCirc.X (.var "j")))
      = "for lo <= j < hi:\n  X j" := rfl

/-! ## §10. FIX 2 — THE COMPILE-TIME `if` ACTUALLY RESOLVES

`LANGUAGE.md` §1 row 7 claims the compile-time `if` is "resolved during elaboration".  It was not:
`inlineS` elaborated BOTH branches unconditionally, so a gadget guarding its own recursion with
`ite` (`unaryQROMSeg`, `grayWalkOneHot`, and the minimal `recG`) had no base case at all.

The rule now: evaluate the predicate against the substitution in force; if it is CLOSED, keep only
the taken branch; if it is not, KEEP the `ite` and guess nothing. -/

/-- `gadget cond1[k]: if k = 0: H(0) else: X(0)` — one gadget, two arms, so the two pins below
    differ in the ARGUMENT and in nothing else. -/
def cond1G : SGadgetDef :=
  { name := "cond1", params := ["k"], width := .lit 1
  , body := .ite (.isZero (.var "k")) (SCirc.H (.lit 0)) (SCirc.X (.lit 0)) }

/-- `unless bit 0 of s: X(0)` at a LITERAL `s` — the surface's `not`, now also resolved. -/
def unlessLitG : SGadgetDef :=
  { name := "unlessLit", params := ["s"], width := .lit 1
  , body := SCirc.unless_ (.testBit (.var "s") (.lit 0)) (SCirc.X (.lit 0)) }

private def EI (p : SCirc) : Except ElabErr Circ :=
  elabCirc (coreGadgets ++ [cond1G, unlessLitG]) coreMaps (.lit 8) p
private def RI (p : SCirc) : Except ElabErr CheckReport :=
  elabProgram (coreGadgets ++ [cond1G, unlessLitG]) coreMaps (.lit 8) p

/-- ★ **TRUE ARM KEPT, false arm GONE.**  `cond1[0]` is `H`, with no `ite` in the output. -/
theorem elab_ite_true_keeps_then :
    EI (.callG "cond1" [.lit 0] (.named "shift" [.lit 4]))
      = .ok (.H (.add (.lit 4) (.lit 0))) := rfl

/-- ★ **FALSE ARM KEPT, true arm GONE** — the twin, differing only in the argument `1` vs `0`. -/
theorem elab_ite_false_keeps_else :
    EI (.callG "cond1" [.lit 1] (.named "shift" [.lit 4]))
      = .ok (.X (.add (.lit 4) (.lit 0))) := rfl

/-- ⚠ ATTRIBUTABLE NEGATIVE CONTROL — THE UNDECIDABLE TWIN.  The SAME gadget at a SYMBOLIC argument
    keeps the `ite`, with BOTH arms present: the elaborator does not guess a branch.  Only the
    argument changed between this and the two theorems above. -/
theorem elab_ite_symbolic_keeps_the_ite :
    EI (.callG "cond1" [.var "p"] (.named "shift" [.lit 4]))
      = .ok (.ite (GPred.isZero (.var "p"))
              (.H (.add (.lit 4) (.lit 0))) (.X (.add (.lit 4) (.lit 0)))) := rfl

/-- …and the resolved and unresolved forms are DIFFERENT CIRCUITS, so "resolved" is not vacuous. -/
theorem ite_resolution_is_observable :
    EI (.callG "cond1" [.lit 0] (.named "shift" [.lit 4]))
      ≠ EI (.callG "cond1" [.var "p"] (.named "shift" [.lit 4])) := by
  intro h
  rw [elab_ite_true_keeps_then, elab_ite_symbolic_keeps_the_ite] at h
  injection h with h1
  exact Circ.noConfusion h1

/-- The `not` the surface adds is resolved too — `unless (bit 0 of 5)`: bit 0 of 5 IS set, so the
    body is DROPPED.  (`SPred.toG`'s branch swap only applies when the `ite` survives.) -/
theorem elab_unless_lit_true_drops_body :
    EI (.callG "unlessLit" [.lit 5] (.named "shift" [.lit 0])) = .ok .skip := rfl

/-- …and at `s = 4`, bit 0 is clear, so the body is KEPT.  ATTRIBUTABLE: only `s` changed. -/
theorem elab_unless_lit_false_keeps_body :
    EI (.callG "unlessLit" [.lit 4] (.named "shift" [.lit 0]))
      = .ok (.X (.add (.lit 0) (.lit 0))) := rfl

/-- ★★ **THE RECURSION NOW TERMINATES.**  `recG[d]` is the shape every QROM in the repo has —
    `if d ≠ 0: X(0) ; recG[d-1] else: skip`.  With both arms elaborated it had no base case and
    `inlineS` ran out of fuel at a LITERAL depth of 2 (the port lane pinned exactly that).  With the
    guard folded it unrolls to `X(0) ; (X(0) ; skip)`. -/
def recG : SGadgetDef :=
  { name := "recG", params := ["d"], width := .lit 1
  , doc := "if d ≠ 0: X(0) ; recG[d-1]  else: skip — the unary-iteration recursion, minimised"
  , body := .ite (.nonzero (.var "d"))
      (SCirc.X (.lit 0) ⨟ .callG "recG" [.sub (.var "d") (.lit 1)] (.inline idMap)) .skip }

private def ER (p : SCirc) : Except ElabErr Circ :=
  elabCirc (coreGadgets ++ [recG]) coreMaps (.lit 8) p

/-- ⚠ The wire grows a `0 +` per level: the map stack composes at every inline depth, and
    `GExpr.prettyP`'s header forbids simplifying `0 + x` away.  That is the honest output. -/
theorem elab_recursion_terminates :
    ER (.callG "recG" [.lit 2] (.inline idMap))
      = .ok (.seq (.X (.add (.lit 0) (.lit 0)))
                  (.seq (.X (.add (.lit 0) (.add (.lit 0) (.lit 0)))) .skip)) := rfl

/-- …and at depth 3 it is one `X` longer, so the unrolling really follows the argument. -/
theorem elab_recursion_depth_three :
    ER (.callG "recG" [.lit 3] (.inline idMap))
      = .ok (.seq (.X (.add (.lit 0) (.lit 0)))
                  (.seq (.X (.add (.lit 0) (.add (.lit 0) (.lit 0))))
                        (.seq (.X (.add (.lit 0) (.add (.lit 0) (.add (.lit 0) (.lit 0)))))
                              .skip))) := rfl

set_option maxRecDepth 8000 in
/-- ⚠ ATTRIBUTABLE NEGATIVE CONTROL FOR THE RECURSION.  The SAME gadget at a SYMBOLIC depth still
    runs out of fuel — and that is CORRECT, not a residual bug: `recG[d]` with `d` unknown has no
    finite unrolling, so the honest verdict is a LOUD failure.  Only the argument changed. -/
theorem elab_recursion_symbolic_still_out_of_fuel :
    ER (.callG "recG" [.var "d"] (.inline idMap)) = .error (.outOfFuel "inlineS") := rfl

/-- The untaken branch contributes NO OBLIGATIONS either — it is not part of the program.  `cond1`
    at a literal argument raises only the two placement obligations of its own call site. -/
theorem elab_ite_resolved_drops_untaken_obligations :
    (RI (.callG "cond1" [.lit 0] (.named "shift" [.lit 4]))).map (fun r => r.residual)
      = .ok [] := rfl

/-! ## §11. FIX 3 — THE OPAQUE CALL

`Exercise.Programs.shor`'s middle stage is `ctrl j (embed m (call "modMulMCP" …))`: the frozen
program deliberately holds the gadget at GADGET level, which is what `Circ.call` is FOR.  The
surface always inlined, so that stage was unexpressible.

SYNTAX: the reserved-name marker `!hold!`, written `SCirc.hold g args m` — one line of
justification: it reuses the mechanism `!rev!` already established, so the language stays at NINE
constructors and no existing `callG` pattern in the tree has to change.

PLACEMENT, HONESTLY: an opaque call is placed by an ARBITRARY map, because `Circ.call` carries a
`MapExpr` field.  Nothing is substituted into a body that is not there — the site's map is COMPOSED
with the ambient stack and rides on the node.  The old refusal (`heldNeedsIdentityMap`) is DELETED;
`elab_hold_under_shift_is_placed` below is the theorem that replaces it. -/

/-- ★ **AN OPAQUE CALL EMITS `Circ.call` WITH THE RIGHT ARGUMENTS** — and the gadget is NOT
    expanded, even though `swap`'s body is right there in `coreGadgets`. -/
theorem elab_hold_emits_call :
    E (SCirc.hold "hLayer" [.lit 3] (.inline idMap))
      = .ok (.call "hLayer" [.lit 3] (shiftMap (.lit 0))) := rfl

/-- ⚠ ATTRIBUTABLE NEGATIVE CONTROL — THE INLINE TWIN DOES NOT.  Same gadget, same arguments, same
    map; the ONLY difference is the `!hold!` marker, and the body is expanded. -/
theorem elab_inline_does_not_emit_call :
    E (.callG "hLayer" [.lit 3] (.inline idMap))
      = .ok (.forRange "i@" (.lit 0) (.lit 3) (.H (.add (.lit 0) (.var "i@")))) := rfl

theorem hold_and_inline_differ :
    E (SCirc.hold "hLayer" [.lit 3] (.inline idMap))
      ≠ E (.callG "hLayer" [.lit 3] (.inline idMap)) := by
  intro h
  rw [elab_hold_emits_call, elab_inline_does_not_emit_call] at h
  injection h with h1
  exact Circ.noConfusion h1

/-- The held call is `.call` and therefore IN the eleven-constructor image… -/
theorem elab_hold_inFragment :
    (E (SCirc.hold "hLayer" [.lit 3] (.inline idMap))).map inFragment = .ok true := rfl

/-- …and OUT of the ten-constructor one.  These two theorems together are what "the opaque call is
    the only enlargement" means; `elabCore_inFragmentNoCall` proves the general statement. -/
theorem elab_hold_not_inFragmentNoCall :
    (E (SCirc.hold "hLayer" [.lit 3] (.inline idMap))).map inFragmentNoCall = .ok false := rfl

theorem elab_inline_inFragmentNoCall :
    (E (.callG "hLayer" [.lit 3] (.inline idMap))).map inFragmentNoCall = .ok true := rfl

/-- ⚠ **THE PRICE OF THE OPAQUE CALL, STATED AS A THEOREM.**  `Circ.classicalOK` returns `false` on
    `.call` BY DESIGN (GateLang.lean:717-721 — returning `true` made the check vacuous on any
    program that is a chain of calls).  So a held program does NOT satisfy it, and that is why
    `elabCore_classicalOK` now carries a `holdFree` hypothesis instead of being quietly weakened. -/
theorem elab_hold_is_not_classicalOK :
    (E (SCirc.hold "measG" [] (.inline idMap))).map Circ.classicalOK = .ok false := rfl

/-- …and the guarantee is recovered where it belongs: the HELD gadget's own body, elaborated
    standalone, satisfies `classicalOK`.  `measG` is the measuring gadget, so this is not vacuous. -/
theorem elab_held_body_is_classicalOK :
    (E (.callG "measG" [] (.inline idMap))).map Circ.classicalOK = .ok true := rfl

/-- The surface term is `holdFree` exactly when it has no held call — the hypothesis of
    `elabCore_classicalOK` is decidable and these are its two sides. -/
theorem holdFree_true_on_inline :
    SCirc.holdFree (.callG "hLayer" [.lit 3] (.inline idMap)) = true := rfl

theorem holdFree_false_on_hold :
    SCirc.holdFree (SCirc.hold "hLayer" [.lit 3] (.inline idMap)) = false := rfl

/-! ### ★★★ AN OPAQUE CALL UNDER AN ARBITRARY MAP — the restriction this file used to pin

`elab_hold_shift_is_refused` used to read

    E (hold "hLayer" [3] @ shift(3)) = .error (.heldNeedsIdentityMap "hLayer" …)

and its justification was "there is no body to substitute `3 + i` into".  That justification was
sound and the conclusion followed only because `Circ.call` had nowhere to PUT the map.  It has a
`MapExpr` field now, so the map is kept and the refusal is gone. -/

/-- ★★★ **A NON-IDENTITY MAP ON A HELD CALL IS HONOURED.**  Replaces `elab_hold_shift_is_refused`. -/
theorem elab_hold_under_shift_is_placed :
    E (SCirc.hold "hLayer" [.lit 3] (.named "shift" [.lit 3]))
      = .ok (.call "hLayer" [.lit 3] (shiftMap (.lit 3))) := rfl

/-- ★ …AND SO IS A `table` MAP, which no offset field could ever express.  `pair(7,4)` places local
    wire 0 at 7 and local wire 1 at 4 — NOT a contiguous block, and not increasing. -/
theorem elab_hold_under_pair_is_placed :
    E (SCirc.hold "hLayer" [.lit 3] (.named "pair" [.lit 7, .lit 4]))
      = .ok (.call "hLayer" [.lit 3] (pairMap (.lit 7) (.lit 4))) := rfl

/-- ⚠ **NEGATIVE CONTROL 1 — THE MAP IS LOAD-BEARING, NOT DECORATION.**  The same gadget, the same
    arguments and the same `!hold!` marker under `shift(3)` and under `id` are DIFFERENT circuits.
    ATTRIBUTABLE: the two surface terms differ in ONE field, and the two `Circ` terms differ in the
    ONE field this change added. -/
theorem hold_shift_differs_from_hold_id :
    E (SCirc.hold "hLayer" [.lit 3] (.named "shift" [.lit 3]))
      ≠ E (SCirc.hold "hLayer" [.lit 3] (.inline idMap)) := by
  intro h
  rw [elab_hold_under_shift_is_placed, elab_hold_emits_call] at h
  injection h with h1
  injection h1 with _ _ h3
  simp only [shiftMap, idMap] at h3
  injection h3 with h4
  injection h4 with h5 _
  injection h5 with h6
  exact absurd h6 (by omega)

/-- ⚠ **NEGATIVE CONTROL 2 — TWO DIFFERENT MAPS GIVE TWO DIFFERENT CIRCUITS.**  Without this the
    first control would be consistent with "any non-identity map collapses to one placed call". -/
theorem two_maps_two_circuits :
    E (SCirc.hold "hLayer" [.lit 3] (.named "shift" [.lit 3]))
      ≠ E (SCirc.hold "hLayer" [.lit 3] (.named "shift" [.lit 5])) := by
  intro h
  have hr : E (SCirc.hold "hLayer" [.lit 3] (.named "shift" [.lit 5]))
      = .ok (.call "hLayer" [.lit 3] (shiftMap (.lit 5))) := rfl
  rw [elab_hold_under_shift_is_placed, hr] at h
  injection h with h1
  injection h1 with _ _ h3
  simp only [shiftMap] at h3
  injection h3 with h4
  injection h4 with h5 _
  injection h5 with h6
  exact absurd h6 (by omega)

/-- ⚠ **NEGATIVE CONTROL 3 — a `gen` map and a `table` map are not interchangeable either.** -/
theorem shift_and_pair_differ :
    E (SCirc.hold "hLayer" [.lit 3] (.named "shift" [.lit 3]))
      ≠ E (SCirc.hold "hLayer" [.lit 3] (.named "pair" [.lit 7, .lit 4])) := by
  intro h
  rw [elab_hold_under_shift_is_placed, elab_hold_under_pair_is_placed] at h
  injection h with h1
  injection h1 with _ _ h3
  simp only [shiftMap, pairMap] at h3
  exact MapExpr.noConfusion h3

/-- …and the identity recogniser is still SOUND, and still used — by `Circ.expand1`, to decide
    whether a placement pass is needed at all. -/
example (env : VarEnv) (aenv : ArrEnv) (i : Nat) : (shiftMap (.lit 0)).evalAt env aenv i = i :=
  isIdentityMap_evalAt (shiftMap (.lit 0)) rfl env aenv i

/-- ⚠ **`inv` OF A HELD CALL IS REFUSED.**  Reversing an un-expanded call is precisely the
    silent-identity defect `Circ.inv` had to be a constructor to avoid, and the surface has no
    `.inv` in its image — so it refuses rather than emitting `Circ.call "!rev!hLayer"`, a gadget
    that does not exist. -/
theorem elab_inv_of_hold_is_refused :
    E (SCirc.revC (SCirc.hold "asym" [] (.inline idMap))) = .error (.notReversible "asym") := rfl

/-- …while `inv` of the INLINE twin is fine.  ATTRIBUTABLE: only the marker differs. -/
theorem elab_inv_of_inline_is_accepted :
    E (SCirc.revC (.callG "asym" [] (.inline idMap)))
      = .ok (.seq (.X (.add (.lit 0) (.lit 0)))
                  (.ctrl (.add (.lit 0) (.lit 0)) (.X (.add (.lit 0) (.lit 1))))) := rfl

/-- An unknown gadget is still refused when held: holding suppresses the BODY, not the LOOKUP. -/
theorem elab_hold_unknown_is_refused :
    E (SCirc.hold "noSuchGadget" [] (.inline idMap))
      = .error (.unknownGadget "noSuchGadget") := rfl

/-- …and so is a wrong arity. -/
theorem elab_hold_arity_is_refused :
    E (SCirc.hold "hLayer" [] (.inline idMap)) = .error (.gadgetArity "hLayer" 1 0) := rfl

/-- **WHAT IS NOT CHECKED, REPORTED AS DATA.**  A held gadget's body is not visited, so its
    `localWire` obligations are not collected here; `CheckReport.held` names the bodies that were
    skipped rather than letting the residual list look shorter than it is. -/
theorem hold_is_reported_in_the_ledger :
    (R (SCirc.hold "hLayer" [.lit 3] (.inline idMap))).map (fun r => r.held)
      = .ok [("hLayer", [.lit 3])] := rfl

theorem inline_is_not_reported_in_the_ledger :
    (R (.callG "hLayer" [.lit 3] (.inline idMap))).map (fun r => r.held) = .ok [] := rfl

/-- ⚠ …and here is the finding that makes the ledger worth having.  `outOfWidth` touches wire 5 at
    declared width 2; INLINED, the checker reports it (`outOfWidth_is_reported`, §6).  HELD, the
    residual list is EMPTY — the defect is still there, it is simply not this call site's to see. -/
theorem held_body_defect_is_not_reported_here :
    (E2 (SCirc.hold "outOfWidth" [] (.inline idMap))).map (fun r => (r.residual, r.held))
      = .ok ([], [("outOfWidth", [])]) := rfl

/-- The placement obligation IS still raised for a held call — `fits` at the identity map is
    `w ≤ outer`, which is the caller's half of the contract and is checkable without the body.
    Here `2 ≤ 8` is discharged. -/
theorem hold_placement_is_discharged :
    (E2 (SCirc.hold "outOfWidth" [] (.inline idMap))).map (fun r => r.discharged.length)
      = .ok 2 := rfl

/-! ## §11b. `Circ.place` — the placement FUNCTION, exercised

⚠ ANTI-VACUITY.  `Circ.place` is what realises a non-identity placement when a call is finally
inlined, and every path that calls it is guarded by `MapExpr.isId`.  A reader is entitled to ask
whether the `else` branch is ever anything but dead code, so the function is pinned directly here:
the wire slots move, the PARAMETER slots do not, a `prim` is refused rather than corrupted, an
`embed` is consumed, and an OPAQUE CALL takes the composition on its placement field. -/

/-- `place` moves a wire. -/
theorem place_moves_a_wire :
    Circ.place (MapExpr.shift (.lit 5)) (Circ.X (.lit 1))
      = some (Circ.X (.add (.lit 5) (.lit 1))) := rfl

/-- ★ …AND IT IS NOT SLOT-BLIND: `Rz`'s ANGLE index is a parameter and is left alone.  A slot-blind
    traversal (`Circ.substE`) gives `Rz (5+1) (5+3)`; this gives `Rz (5+1) 3`. -/
theorem place_maps_the_wire_not_the_angle :
    Circ.place (MapExpr.shift (.lit 5)) (Circ.Rz (.lit 1) (.lit 3))
      = some (Circ.Rz (.add (.lit 5) (.lit 1)) (.lit 3)) := rfl

/-- …and a LOOP BOUND is not a wire either. -/
theorem place_leaves_loop_bounds_alone :
    Circ.place (MapExpr.shift (.lit 5)) (Circ.forRange "i" (.lit 0) (.lit 2) (Circ.X (.var "i")))
      = some (Circ.forRange "i" (.lit 0) (.lit 2) (Circ.X (.add (.lit 5) (.var "i")))) := rfl

/-- ★★★ **AN OPAQUE CALL TAKES THE COMPOSITION, AND ITS ARGUMENTS ARE UNTOUCHED.**  `args` is a
    PARAMETER list (`[bits, N, a]` is a width, a modulus and a residue); remapping it is the
    corruption the placement field exists to avoid.  Only the third field changes. -/
theorem place_composes_on_an_opaque_call :
    Circ.place (MapExpr.shift (.lit 5)) (Circ.call "g" [.var "bits", .lit 17] (MapExpr.shift (.lit 2)))
      = some (Circ.call "g" [.var "bits", .lit 17]
                (.gen (.add (.lit 5) (.add (.lit 2) (.var idxVar))))) := rfl

/-- ★ …and a `table` placement composes too — which no offset field could express. -/
theorem place_composes_on_a_table :
    Circ.place (MapExpr.shift (.lit 5)) (Circ.call "g" [] (MapExpr.pair (.lit 7) (.lit 4)))
      = some (Circ.call "g" [] (.table [.add (.lit 5) (.lit 7), .add (.lit 5) (.lit 4)])) := rfl

/-- ⚠ **A `prim` IS REFUSED, NOT SILENTLY REMAPPED.**  A primitive's arguments mix wires with
    parameters exactly as a call's do and `prim` has NO placement field, so there is nothing to
    compose into.  `none` is the honest answer; returning the term unchanged would drop the
    placement, which is the defect this whole field removes. -/
theorem place_refuses_a_prim :
    Circ.place (MapExpr.shift (.lit 5)) (Circ.prim "QFTinv" [.var "m"]) = none := rfl

/-- ★ **`embed` IS CONSUMED BY COMPOSITION** — `place m (embed o b) = place (m ∘ shift o) b`. -/
theorem place_consumes_an_embed :
    Circ.place (MapExpr.shift (.lit 5)) (Circ.embed (.lit 2) (Circ.X (.lit 1)))
      = some (Circ.X (.add (.lit 5) (.add (.lit 2) (.lit 1)))) := rfl

/-- ⚠ ATTRIBUTABLE — `place` is not a constant function: two maps, two circuits. -/
theorem place_is_not_constant :
    Circ.place (MapExpr.shift (.lit 5)) (Circ.X (.lit 1))
      ≠ Circ.place (MapExpr.shift (.lit 7)) (Circ.X (.lit 1)) := by
  intro h
  rw [place_moves_a_wire] at h
  have hr : Circ.place (MapExpr.shift (.lit 7)) (Circ.X (.lit 1))
      = some (Circ.X (.add (.lit 7) (.lit 1))) := rfl
  rw [hr] at h
  injection h with h1
  injection h1 with h2
  injection h2 with h3 _
  injection h3 with h4
  exact absurd h4 (by omega)

/-! ## §12. Verifier gate — every theorem above, and the two core modules' guarantees. -/

#verify_clean Exercise.Core.Smoke.classical_name_capture_is_fixed
#verify_clean Exercise.Core.Smoke.classical_capture_control_is_attributable
#verify_clean Exercise.Core.Smoke.classical_capture_is_invisible_to_classicalOK
#verify_clean Exercise.Core.Smoke.place_moves_a_wire
#verify_clean Exercise.Core.Smoke.place_maps_the_wire_not_the_angle
#verify_clean Exercise.Core.Smoke.place_leaves_loop_bounds_alone
#verify_clean Exercise.Core.Smoke.place_composes_on_an_opaque_call
#verify_clean Exercise.Core.Smoke.place_composes_on_a_table
#verify_clean Exercise.Core.Smoke.place_refuses_a_prim
#verify_clean Exercise.Core.Smoke.place_consumes_an_embed
#verify_clean Exercise.Core.Smoke.place_is_not_constant
#verify_clean FormalRV.Shor.Program.GateLang.MapExpr.gen_comp_isSome
#verify_clean Exercise.Core.SPred.toG_eval
#verify_clean Exercise.Core.SPred.closed_eval
#verify_clean Exercise.Core.SPred.decide?_eval
#verify_clean Exercise.Core.isIdentityMap_evalAt
#verify_clean Exercise.Core.elabCore_inFragmentNoCall
#verify_clean Exercise.Core.affineOf_eval
#verify_clean Exercise.Core.affine_injective
#verify_clean Exercise.Core.affine_image_lt
#verify_clean FormalRV.Shor.Program.GateLang.closedE_eval
#verify_clean Exercise.Core.litWidth_eval
#verify_clean Exercise.Core.ltB_lt
#verify_clean Exercise.Core.elabCore_classicalOK
#verify_clean Exercise.Core.elabCore_inFragment
#verify_clean Exercise.Core.injectiveDischarge_gen_sound
#verify_clean Exercise.Core.fitsDischarge_gen_sound

#verify_clean cx_derived
#verify_clean ccx_derived
#verify_clean cz_derived
#verify_clean z_derived
#verify_clean mz_derived
#verify_clean unless_derived
#verify_clean forDown_derived
#verify_clean revC_call_defers
#verify_clean revC_call_involutive
#verify_clean revOk_rejects_rz
#verify_clean revOk_accepts_asym
#verify_clean elab_swap
#verify_clean elab_hlayer
#verify_clean elab_inv_asym
#verify_clean elab_rz_keeps_angle
#verify_clean blind_corrupts_rotation_index
#verify_clean blind_corrupts_loop_bound
#verify_clean elab_capture_avoided
#verify_clean elab_meas_slot_is_wire
#verify_clean elab_meas_classicalOK
#verify_clean elab_meas_inFragment
#verify_clean hlayer_no_residual
#verify_clean swap_no_residual
#verify_clean twoLayer_residual_is_the_image_bound
#verify_clean bad_elaborates_to_ctrl_self
#verify_clean bad_reports_injectivity
#verify_clean bad_obligation_is_false
#verify_clean bad_alias_violations
#verify_clean elab_unless_swaps_branches
#verify_clean outOfWidth_is_reported
#verify_clean inWidth_is_not_reported
#verify_clean outOfWidth_obligation_is_false
#verify_clean elab_inv_rz_is_refused

-- §9 — FIX 1, explicit loop bounds
#verify_clean elab_lo_one_is_the_grover_shape
#verify_clean frozen_andChain_bounds
#verify_clean surface_matches_frozen_andChain_bounds
#verify_clean elab_lo_zero_is_still_zero
#verify_clean lo_one_and_lo_zero_differ
#verify_clean forLt_desugars_to_lo_plus_one
#verify_clean elab_forLt_zero
#verify_clean forLe_and_forLt_differ
#verify_clean pretty_writes_both_bounds

-- §10 — FIX 2, the compile-time `if` resolves
#verify_clean elab_ite_true_keeps_then
#verify_clean elab_ite_false_keeps_else
#verify_clean elab_ite_symbolic_keeps_the_ite
#verify_clean ite_resolution_is_observable
#verify_clean elab_unless_lit_true_drops_body
#verify_clean elab_unless_lit_false_keeps_body
#verify_clean elab_recursion_terminates
#verify_clean elab_recursion_depth_three
#verify_clean elab_recursion_symbolic_still_out_of_fuel
#verify_clean elab_ite_resolved_drops_untaken_obligations

-- §11 — FIX 3, the opaque call
#verify_clean elab_hold_emits_call
#verify_clean elab_inline_does_not_emit_call
#verify_clean hold_and_inline_differ
#verify_clean elab_hold_inFragment
#verify_clean elab_hold_not_inFragmentNoCall
#verify_clean elab_inline_inFragmentNoCall
#verify_clean elab_hold_is_not_classicalOK
#verify_clean elab_held_body_is_classicalOK
#verify_clean holdFree_true_on_inline
#verify_clean holdFree_false_on_hold
#verify_clean elab_hold_under_shift_is_placed
#verify_clean elab_hold_under_pair_is_placed
#verify_clean hold_shift_differs_from_hold_id
#verify_clean two_maps_two_circuits
#verify_clean shift_and_pair_differ
#verify_clean elab_inv_of_hold_is_refused
#verify_clean elab_inv_of_inline_is_accepted
#verify_clean elab_hold_unknown_is_refused
#verify_clean elab_hold_arity_is_refused
#verify_clean hold_is_reported_in_the_ledger
#verify_clean inline_is_not_reported_in_the_ledger
#verify_clean held_body_defect_is_not_reported_here
#verify_clean hold_placement_is_discharged

end Exercise.Core.Smoke
