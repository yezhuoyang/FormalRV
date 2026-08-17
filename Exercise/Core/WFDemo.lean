/-
  Exercise.Core.WFDemo — THE THREE WIRE CONDITIONS, DEMONSTRATED ON THE REAL PROGRAMS.
  ═══════════════════════════════════════════════════════════════════════════════════════════════
  `LANGUAGE.md` §3 justifies widths and wire maps with one table: three conditions that are
  UNSTATABLE today become CHECKABLE.  This file is the evidence — a POSITIVE and a NEGATIVE case
  for each, on the gadgets of `Exercise/Oracles.lean` re-expressed in local wires, with the
  negative cases carrying a CHECKED WITNESS (`Exercise/Core/WF.lean`) rather than a shrug.

    §1  INDEX IN RANGE     positive: 20 local-wire occurrences of 7 real gadgets, all discharged
                           negative: `X(5)` at width 2 · `for i<5: X(i)` at width 2
                           ★ and an UNSOUND DISCHARGE in lane CORE's own checker
    §2  WIRE DISJOINTNESS  positive: `swap[2] @ pair(1,4)`
                           ★ negative: `swap[2] @ pair(3,3)` ⟹ `ctrl 3 (X 3)`, REFUSED
                           and the census: eight shipped guards accept `CX q q`, which is proved
                           here NOT to be reversible
    §3  CALL ARITY         positive: every call in the ported library
                           negative: a 2-argument call to a 3-parameter gadget, REFUSED — beside
                           the frozen tree's `expand1`, which accepts it and mis-costs it 16×
    §4  THE HONEST LEDGER  what is discharged SYNTACTICALLY, what stays RESIDUAL, and why

  ⚠ `Refusal.pretty` is displayed by `#eval`, not pinned by `rfl`: it contains `toString` on a
  `Nat`, and `Nat.repr` does not reduce definitionally.  What the theorems pin is the structured
  `Refusal` VALUE — the thing a caller acts on.  The message is derived from it by a total
  function, so pinning the value is the stronger claim.
-/
import Exercise.Core.WF
import FormalRV.Verifier.ProofGate

namespace Exercise.Core.WFDemo

open FormalRV.Shor.Program.GateLang
open Exercise.Core
open Exercise.Core.WF

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## §0. THE REAL PROGRAMS, IN LOCAL WIRES

Every gadget below is `Exercise/Oracles.lean`'s, re-expressed under LANGUAGE.md §3: the `base` /
`anc` / `rec` PLACEMENT parameters are gone from the bodies, wires are local, and placement is the
caller's map.  Nothing else changed — the gate sequences are the same. -/

def wfMaps : SMapEnv :=
  [ { name := "shift",      params := ["a"],     body := shiftMap (.var "a")
    , doc := "map shift(a)(i) = a + i" }
  , { name := "pair",       params := ["x","y"], body := pairMap (.var "x") (.var "y")
    , doc := "map pair(x,y)(i) = if i = 0: x else: y" }
  , { name := "interleave", params := ["k"],     body := interleaveMap (.var "k")
    , doc := "map interleave(k)(i) = 3·i + k" } ]

/-- `gadget swap[2]` — `Oracles.lean`'s `swapW`, whose two GLOBAL parameters `a`,`b` become two
    LOCAL wires placed by the caller's map.  This is the `embed`-deletion in miniature. -/
def gSwap : SGadgetDef :=
  { name := "swap", params := [], width := .lit 2
  , doc := "SWAP(0,1) = CX 0 1 ⨟ CX 1 0 ⨟ CX 0 1"
  , body := SCirc.CX (.lit 0) (.lit 1) ⨟ SCirc.CX (.lit 1) (.lit 0) ⨟ SCirc.CX (.lit 0) (.lit 1) }

/-- `gadget hLayer[n]` — `Oracles.lean`'s `nparH n base`, minus `base`. -/
def gHLayer : SGadgetDef :=
  { name := "hLayer", params := ["n"], width := .var "n"
  , doc := "H on every local wire"
  , body := .for_ "i" (.lit 0) (.var "n") (SCirc.H (.var "i")) }

/-- ★ `gadget qftInv[n]` — `Oracles.lean`'s `qftInv n base`, bit reversal included.  The bit
    reversal is the LANGUAGE.md §3 example verbatim: `swap[2] @ pair(i, n-1-i)`. -/
def gQftInv : SGadgetDef :=
  { name := "qftInv", params := ["n"], width := .var "n"
  , doc := "inverse QFT on local wires 0…n-1, INCLUDING the bit reversal"
  , body :=
      .for_ "i" (.lit 0) (.var "n")
        ( .for_ "t" (.lit 0) (.var "i") (SCirc.cphase (.var "t") (.var "i") (.sub (.var "i") (.var "t")))
          ⨟ SCirc.H (.var "i") )
      ⨟ .for_ "i" (.lit 0) (.div (.var "n") (.lit 2))
          (.callG "swap" []
            (.inline (pairMap (.var "i") (.sub (.sub (.var "n") (.lit 1)) (.var "i"))))) }

/-- `gadget djOracle[n,a]` at width `n+1` — inputs `0…n-1`, target `n`. -/
def gDjOracle : SGadgetDef :=
  { name := "djOracle", params := ["n","a"], width := .add (.var "n") (.lit 1)
  , doc := "phase oracle for f_a(x) = a·x mod 2"
  , body := .for_ "i" (.lit 0) (.var "n")
              (.ite (.testBit (.var "a") (.var "i")) (SCirc.CX (.var "i") (.var "n")) .skip) }

/-- `gadget measurePhase[n,rec]` at width `rec+n` — data `0…n-1`, records `rec…rec+n-1`.

    ⚠ THE RECORD BAND IS WHY `rec` SURVIVES AS A PARAMETER.  A two-block layout is
    `i ↦ if i < n then i else rec + (i-n)`, and `MapExpr` cannot express it: `gen` is a `GExpr`,
    which has no conditional, and `table` needs a LITERAL width.  So the two bands must live inside
    ONE gadget of width `rec+n` rather than being placed by one map.  That is a real gap in the map
    language, found here, not a defect in this gadget. -/
def gMeasurePhase : SGadgetDef :=
  -- ONE declared record: `mzRecord` binds `s[0]`, rebound each loop trip.  ⚠ Required now —
  -- the elaborator REFUSES an undeclared slot (`ElabErr.slotUndeclared`).
  { name := "measurePhase", params := ["n","rec"], width := .add (.var "rec") (.var "n")
  , cwidth := .lit 1
  , doc := "measure the data band into the record band"
  , body := .for_ "i" (.lit 0) (.var "n") (SCirc.mzRecord (.var "i") (.add (.var "rec") (.var "i"))) }

/-- `gadget andCell[3]` — the MeasAdder cell, placed by `interleave(i)` = `3i+k`. -/
def gAndCell : SGadgetDef :=
  { name := "andCell", params := [], width := .lit 3
  , doc := "one temporary-AND cell: a_i, b_i, and_i at local 0,1,2"
  , body := SCirc.CCX (.lit 0) (.lit 1) (.lit 2) }

/-- A STAND-IN for the modular multiplier.  `Exercise/Programs.lean`'s `modMulMCP` is NOT ported
    here; this gadget has the right WIDTH and nothing else, and exists only to exercise the
    placement `@ shift(m)` that replaces `Circ.embed m`. -/
def gModMul : SGadgetDef :=
  { name := "modMul", params := ["bits"], width := .var "bits"
  , doc := "STAND-IN: correct width, placeholder body"
  , body := .for_ "k" (.lit 0) (.var "bits") (SCirc.X (.var "k")) }

def wfGadgets : SGadgetEnv :=
  [gSwap, gHLayer, gQftInv, gDjOracle, gMeasurePhase, gAndCell, gModMul]

/-- ★ VANILLA SHOR'S TOP LEVEL, in the surface.  `Circ.embed (v "m") (call "modMulMCP" …)` —
    one of the 87 `embed` sites — becomes `modMul[bits] @ shift(m)`. -/
def shorTop : SCirc :=
    .callG "hLayer" [.var "m"] (.named "shift" [.lit 0])
  ⨟ .for_ "j" (.lit 0) (.var "m")
      (.ctrl (.var "j") (.callG "modMul" [.var "bits"] (.named "shift" [.var "m"])))
  ⨟ .callG "qftInv" [.var "m"] (.named "shift" [.lit 0])
  ⨟ .callG "measurePhase" [.var "m", .var "rec"] (.named "shift" [.lit 0])


/-! ## §1. ITEM 1 — INDEX IN RANGE

`LANGUAGE.md` §3: "A gadget body may mention only local wires `0 … w-1`.  That single rule makes
the index-range obligation disappear: it is true by construction."

⚠ IT IS NOT TRUE BY CONSTRUCTION — lane CORE established that, and §1b re-establishes it.  What IS
true is that the obligation becomes DECIDABLE on the shapes the real programs actually use. -/

/-! ### §1a. POSITIVE — the ported library discharges every local wire it has -/

/-- `qftInv[n]`: three wire occurrences (`t` and `i` in the rotation, `i` in the H), all
    discharged.  ⚠ `t`'s bound is `i`, NOT the width — lane CORE's `Ctx.localOK` discharges only a
    binder whose bound IS the width, so the rotation ladder's control wire comes back as a residual
    obligation (`core_residual_on_qftInv`, §2d, pins it).  The chain `t < i ≤ n` closes it. -/
theorem qftInv_all_wires_discharged : wireLedger [gQftInv] = (3, 0, 0) := rfl

/-- `djOracle[n,a]` at width `n+1`: the inputs need `i < n+1` and the target needs `n < n+1`. -/
theorem djOracle_all_wires_discharged : wireLedger [gDjOracle] = (2, 0, 0) := rfl

/-- `measurePhase[n,rec]` at width `rec+n`: four occurrences, including the record wire
    `rec+i < rec+n`, which needs the componentwise rule. -/
theorem measurePhase_all_wires_discharged : wireLedger [gMeasurePhase] = (4, 0, 0) := rfl

/-- ★ THE WHOLE PORTED LIBRARY: 20 local-wire occurrences, 20 discharged, 0 refuted, 0 residual.
    (`swap` 6, `hLayer` 1, `qftInv` 3, `djOracle` 2, `measurePhase` 4, `andCell` 3, `modMul` 1.) -/
theorem library_all_wires_discharged : wireLedger wfGadgets = (20, 0, 0) := rfl

/-- …and the discharge is not bookkeeping: it is `WireInWidth`, proved.  `qftInv`'s inner
    rotation control `t` really is below the width `n` in every environment respecting the two
    loop bounds. -/
example : WireInWidth (aenv := []) [("i", .var "n"), ("t", .var "i")] (.var "t") (.var "n") :=
  wireInWidth_of_ltSyn rfl

/-- …and `measurePhase`'s record wire really is below `rec+n`. -/
example : WireInWidth (aenv := []) [("i", .var "n")]
    (.add (.var "rec") (.var "i")) (.add (.var "rec") (.var "n")) :=
  wireInWidth_of_ltSyn rfl

/-! ### §1b. NEGATIVE — a body outside its width, REFUSED with a witness -/

/-- `gadget outOfWidth[2]: X(5)`. -/
def gOutOfWidth : SGadgetDef :=
  { name := "outOfWidth", params := [], width := .lit 2, body := SCirc.X (.lit 5) }

/-- `gadget badLoop[2]: for i < 5: X(i)` — the loop form, which no literal check catches. -/
def gBadLoop : SGadgetDef :=
  { name := "badLoop", params := [], width := .lit 2
  , body := .for_ "i" (.lit 0) (.lit 5) (SCirc.X (.var "i")) }

/-- REFUSED, and the refusal names the wire and the width. -/
theorem outOfWidth_refused :
    gadgetRefusals gOutOfWidth = [.wireOutOfWidth "outOfWidth" (.lit 5) (.lit 2) [] 5 2] := rfl

/-- REFUSED, and the refusal carries the BINDING at which the wire escapes: `i = 4`. -/
theorem badLoop_refused :
    gadgetRefusals gBadLoop
      = [.wireOutOfWidth "badLoop" (.var "i") (.lit 2) [("i", 4)] 4 2] := rfl

/-- The refusal is not merely "undischarged": the condition it stands for is FALSE. -/
theorem badLoop_condition_is_false :
    ¬ WireInWidth (aenv := []) [("i", .lit 5)] (.var "i") (.lit 2) :=
  refutesWire_sound (env := [("i", 4)]) rfl

/-- …and FALSE in lane CORE's own nested-quantifier form too, so nothing here depends on the
    unproved bridge between the two statements. -/
theorem badLoop_coreForm_is_false :
    ¬ (Obligation.localWire "badLoop" [("i", .lit 5)] (.var "i") (.lit 2)).holds [] [] :=
  witnessEnv_refutes [] [("i", .lit 5)] [4] [] [("i", 4)] (.var "i") (.lit 2) rfl (by simp [GExpr.eval])

/-- The twin control: the SAME shape inside its width raises nothing.  Attributable — only the
    width changed. -/
def gGoodLoop : SGadgetDef :=
  { name := "goodLoop", params := [], width := .lit 5
  , body := .for_ "i" (.lit 0) (.lit 5) (SCirc.X (.var "i")) }

theorem goodLoop_accepted : gadgetRefusals gGoodLoop = [] := rfl
theorem goodLoop_discharged : wireLedger [gGoodLoop] = (1, 0, 0) := rfl

/-! ### §1c. ★ AN UNSOUND DISCHARGE IN LANE CORE'S OWN CHECKER

`Ctx.localOK` (Elab.lean:235) resolves a loop binder with `ctx.binders.find?`, and `ctx.binders` is
built OUTERMOST-FIRST (`binders := ctx.binders ++ [(v', n')]`, Elab.lean:321).  `find?` therefore
returns the OUTERMOST binder of that name.  Under shadowing the binder in force is the INNERMOST,
so the check reads the wrong bound — and DISCHARGES a wire that is out of range. -/

/-- `gadget shadowed[2]: for i < 2: for i < 8: X(i)`.  The wire ranges over `0…7`; the width is 2. -/
def gShadowed : SGadgetDef :=
  { name := "shadowed", params := [], width := .lit 2
  , body := .for_ "i" (.lit 0) (.lit 2) (.for_ "i" (.lit 0) (.lit 8) (SCirc.X (.var "i"))) }

/-- ⚠ LANE CORE DISCHARGES IT.  `Ctx.localOK` finds the OUTER `(i, 2)`, sees `2 = width`, and
    raises no obligation at all: the elaborated program is reported clean. -/
theorem core_wrongly_discharges_the_shadowed_wire :
    (elabProgram (wfGadgets ++ [gShadowed]) wfMaps (.lit 64)
        (.callG "shadowed" [] (.named "shift" [.lit 0]))).map (fun r => r.residual) = .ok [] := rfl

/-- ★ …and the condition it discharged is FALSE. -/
theorem shadowed_condition_is_false :
    ¬ WireInWidth (aenv := []) [("i", .lit 2), ("i", .lit 8)] (.var "i") (.lit 2) :=
  refutesWire_sound (env := [("i", 7), ("i", 1)]) rfl

/-- …FALSE in lane CORE's own form as well. -/
theorem shadowed_coreForm_is_false :
    ¬ (Obligation.localWire "shadowed" [("i", .lit 2), ("i", .lit 8)] (.var "i") (.lit 2)).holds
        [] [] :=
  witnessEnv_refutes [] [("i", .lit 2), ("i", .lit 8)] [1, 7] [] [("i", 7), ("i", 1)]
    (.var "i") (.lit 2) rfl (by simp [GExpr.eval])

/-- ★ THIS LANE'S CHECKER REFUSES IT — the innermost bound is the one it reads. -/
theorem wf_refuses_the_shadowed_wire :
    gadgetRefusals gShadowed
      = [.wireOutOfWidth "shadowed" (.var "i") (.lit 2) [("i", 7), ("i", 1)] 7 2] := rfl

/-! ### §1d. THE HONEST LIMIT — a wire whose condition is TRUE ONLY UNDER A CALLER'S GUARD

`Exercise/Oracles.lean`'s `mcz` calls `andChain` under `ite (nonzero (n-2))`, because the chain's
ancilla wires are out of range at `n = 2`.  Lane CORE's `inlineS` descends into BOTH arms of a
compile-time `ite` and emits their obligations UNCONDITIONALLY, and `Obligation` has no hypothesis
field — so the obligation raised for the `n = 2` case is FALSE for a program that is correct.

This lane's answer is deliberately conservative: a wire under a compile-time guard is never
REFUTED, only left RESIDUAL (`WireSite.guards`).  Recording the guard properly needs a hypothesis
field on `Obligation`, which is a change to lane CORE's data type. -/

/-- `gadget andChain[n]` at width `n + (n-2)`: inputs `0…n-1`, ancillas `n…2n-3`. -/
def gAndChain : SGadgetDef :=
  { name := "andChain", params := ["n"], width := .add (.var "n") (.sub (.var "n") (.lit 2))
  , doc := "conjunction of the input band into the ancilla band — WELL-FORMED ONLY FOR n ≥ 3"
  , body := SCirc.CCX (.lit 0) (.lit 1) (.var "n")
            ⨟ .for_ "j" (.lit 0) (.sub (.var "n") (.lit 3))
                (SCirc.CCX (.add (.var "j") (.lit 2))
                           (.add (.var "n") (.var "j"))
                           (.add (.add (.var "n") (.var "j")) (.lit 1))) }

/-- RESIDUAL, not refuted and not discharged: six occurrences the checker leaves open. -/
theorem andChain_is_residual : wireLedger [gAndChain] = (0, 0, 6) := rfl

/-- ⚠ AND NOT REFUTED FOR A REASON.  The refuter would have "refuted" `0 < n + (n-2)` by reading
    the unbound `n` as 0 — `GExpr.eval`'s missing-variable arm (GateLang.lean:57), the hazard
    `GExpr.freeVars` exists to catch.  `groundedUnder` blocks it: a witness may only be believed
    when it DETERMINES every variable in the wire and the width. -/
theorem andChain_refuter_is_blocked :
    groundedUnder [] (.add (.var "n") (.sub (.var "n") (.lit 2))) = false := rfl

theorem andChain_no_refusals : gadgetRefusals gAndChain = [] := rfl

/-! ## §2. ITEM 2 ★ — WIRE DISJOINTNESS

`LANGUAGE.md` §3: injectivity of the map "is *exactly* the wire-disjointness condition that today
is unstatable and unchecked — the one whose absence lets `ctrl q (X q)` produce `CX q q`, which is
**not reversible** and which all five shipped guards accept." -/

/-! ### §2a. POSITIVE — an injective placement is accepted, and the discharge is proved -/

def progGoodSwap : SCirc := .callG "swap" [] (.named "pair" [.lit 1, .lit 4])

theorem goodSwap_accepted : wfCounts wfGadgets wfMaps (.lit 8) progGoodSwap = (0, 2, 0) := rfl

theorem goodSwap_circuit :
    (wfCheck wfGadgets wfMaps (.lit 8) progGoodSwap).map (fun r => r.circ)
      = .ok (.seq (.ctrl (.lit 1) (.X (.lit 4)))
                  (.seq (.ctrl (.lit 4) (.X (.lit 1)))
                        (.ctrl (.lit 1) (.X (.lit 4))))) := rfl

/-! ### §2b. ★ NEGATIVE — a NON-INJECTIVE placement, REFUSED

`swap[2] @ pair(3,3)` sends both of the gadget's local wires to global wire 3.  The elaborated
term is `ctrl 3 (X 3)` three times over — the exact pathology. -/

def progBadSwap : SCirc := .callG "swap" [] (.named "pair" [.lit 3, .lit 3])

/-- The circuit lane CORE happily builds. -/
theorem badSwap_elaborates :
    (elabCirc wfGadgets wfMaps (.lit 8) progBadSwap)
      = .ok (.seq (.ctrl (.lit 3) (.X (.lit 3)))
                  (.seq (.ctrl (.lit 3) (.X (.lit 3)))
                        (.ctrl (.lit 3) (.X (.lit 3))))) := rfl

/-- ★ THE VERDICT: REFUSED.  Four refusals — the non-injective map, with the colliding pair and
    the global wire they collide on, plus the three `ctrl q (X q)` sites it produced. -/
theorem badSwap_refused :
    wfCheck wfGadgets wfMaps (.lit 8) progBadSwap
      = .error [ .mapNotInjective "swap" (.lit 2) (pairMap (.lit 3) (.lit 3)) 0 1 3
               , .selfControl "3", .selfControl "3", .selfControl "3" ] := rfl

/-- ★ …and the injectivity condition really is FALSE, by the checked collision certificate. -/
theorem badSwap_injectivity_is_false :
    ¬ (Obligation.injective "swap" (.lit 2) (pairMap (.lit 3) (.lit 3))).holds [] [] :=
  isCollision_refutes "swap" (W := .lit 2) (n := 2) rfl (pairMap (.lit 3) (.lit 3))
    (i := 0) (j := 1) rfl [] []

/-- The image bound is refutable in the same way: `hLayer[3] @ shift(6)` reaches wire 8 in a
    program of width 8. -/
theorem escape_refused :
    wfCheck wfGadgets wfMaps (.lit 8) (.callG "hLayer" [.lit 3] (.named "shift" [.lit 6]))
      = .error [.mapEscapes "hLayer" (.lit 3) (shiftMap (.lit 6)) (.lit 8) 2 8 8] := rfl

theorem escape_condition_is_false :
    ¬ (Obligation.fits "hLayer" (.lit 3) (shiftMap (.lit 6)) (.lit 8)).holds [] [] :=
  isEscape_refutes "hLayer" (W := .lit 3) (outer := .lit 8) (n := 3) (o := 8) rfl rfl
    (shiftMap (.lit 6)) (i := 2) (v := 8) rfl [] []

/-! ### §2c. THE CENSUS — what the shipped guards say about `CX q q`

LANGUAGE.md says "all five shipped guards accept it".  I could not find a list of exactly five, so
here is every `Circ → Bool` guard in `GateLang.lean` that applies to a gate-level term, run on the
two spellings of the pathology.  EIGHT of them accept it, including `reverseOk`, whose docstring
is "`Circ.reverse` really is the inverse here". -/

private def cxSelf : Circ := Circ.CX (.var "q") (.var "q")
private def ctrlSelf : Circ := Circ.ctrl (.var "q") (Circ.X (.var "q"))

theorem guard1_reverseOk        : cxSelf.reverseOk = true := rfl
theorem guard2_classicalOK      : cxSelf.classicalOK = true := rfl
theorem guard3_basisDefined     : cxSelf.basisDefined = true := rfl
theorem guard4_applyNatDefined  : cxSelf.applyNatDefined = true := rfl
theorem guard5_noCall           : cxSelf.noCall = true := rfl
theorem guard6_callsWellFormed  : cxSelf.callsWellFormed [] = true := rfl
theorem guard7_costDefined      : Circ.costDefined [("q", 0)] [] cxSelf = true := rfl
theorem guard8_wellScoped       : cxSelf.wellScoped ["q"] [] = true := rfl

theorem guard1_reverseOk_ctrl       : ctrlSelf.reverseOk = true := rfl
theorem guard4_applyNatDefined_ctrl : ctrlSelf.applyNatDefined = true := rfl
theorem guard7_costDefined_ctrl     : Circ.costDefined [("q", 0)] [] ctrlSelf = true := rfl

/-- Two basis states differing only at wire 0. -/
private def f1 : Nat → Bool := fun i => i == 0
private def f0 : Nat → Bool := fun _ => false

/-- ★ **`CX q q` IS NOT REVERSIBLE** — two distinct basis states with the same image.  LANGUAGE.md
    asserts this; I found no proof of it in the repo, so here is one, in the repo's own
    basis-state semantics (`Circ.applyNat`).  `CX a b` sets `b := b ⊕ a`; at `a = b` that is
    `b := 0`, a two-to-one map. -/
theorem cxSelf_is_not_reversible :
    f1 ≠ f0 ∧ Circ.applyNat [("q", 0)] cxSelf f1 = Circ.applyNat [("q", 0)] cxSelf f0 := by
  constructor
  · intro h
    have h0 : f1 0 = f0 0 := by rw [h]
    simp [f1, f0] at h0
  · funext i
    by_cases hi : i = 0
    · subst hi; simp [cxSelf, Circ.applyNat, setBit, f1, f0, GExpr.eval]
    · simp [cxSelf, Circ.applyNat, setBit, f1, f0, GExpr.eval, hi]

/-- …and so is the surface spelling `ctrl q (X q)`, which is what a non-injective map produces. -/
theorem ctrlSelf_is_not_reversible :
    f1 ≠ f0 ∧ Circ.applyNat [("q", 0)] ctrlSelf f1 = Circ.applyNat [("q", 0)] ctrlSelf f0 := by
  constructor
  · intro h
    have h0 : f1 0 = f0 0 := by rw [h]
    simp [f1, f0] at h0
  · funext i
    by_cases hi : i = 0
    · subst hi; simp [ctrlSelf, Circ.applyNat, setBit, f1, f0, GExpr.eval]
    · simp [ctrlSelf, Circ.applyNat, setBit, f1, f0, GExpr.eval, hi]

/-! ### §2d. THE HONEST PART — `pair(i, n-1-i)` is NEITHER discharged NOR refuted

LANGUAGE.md §3 predicts exactly this: "`pair(i, n-1-i)` is injective only when `i < n/2` — which is
the loop bound.  The checker will discharge the easy shapes syntactically and **emit the rest as
proof obligations**."  `qftInv`'s bit reversal is that case, at real scale. -/

/-- The bit-reversal map, as the elaborator produces it (`i` α-renamed to `i@` at inline depth 1). -/
def bitRevMap : MapExpr :=
  pairMap (.var "i@") (.sub (.sub (.var "n") (.lit 1)) (.var "i@"))

/-- ⚠ LANE CORE LEAVES FOUR OBLIGATIONS OPEN on `qftInv`, and one of them is the ROTATION LADDER:
    `Ctx.localOK` discharges a binder only when its bound IS the width, and the inner ladder's
    binder `t@` is bounded by `i@`. -/
theorem core_residual_on_qftInv :
    (elabProgram wfGadgets wfMaps (.var "W")
        (.callG "qftInv" [.var "n"] (.named "shift" [.lit 0]))).map (fun r => r.residual)
      = .ok [ Obligation.fits "qftInv" (.var "n") (shiftMap (.lit 0)) (.var "W")
            , Obligation.localWire "qftInv" [("i@", .var "n"), ("t@", .var "i@")]
                (.var "t@") (.var "n")
            , Obligation.injective "swap" (.lit 2) bitRevMap
            , Obligation.fits "swap" (.lit 2) bitRevMap (.var "n") ] := rfl

/-- ★ THIS LANE CLOSES THE LADDER and leaves exactly the two the design PREDICTED would stay open,
    plus the caller-side image bound.  Nothing about the bit reversal is swept under the rug. -/
theorem wf_residual_on_qftInv :
    (wfCheck wfGadgets wfMaps (.var "W")
        (.callG "qftInv" [.var "n"] (.named "shift" [.lit 0]))).toOption.map (fun r => r.residual)
      = some [ Obligation.fits "qftInv" (.var "n") (shiftMap (.lit 0)) (.var "W")
             , Obligation.injective "swap" (.lit 2) bitRevMap
             , Obligation.fits "swap" (.lit 2) bitRevMap (.var "n") ] := rfl

/-- …and the checker does NOT refute them: no witness exists, because the map is symbolic.
    A checker that "refuted" here would be reporting a defect in a correct program. -/
theorem qftInv_bitReversal_not_refuted :
    adjudicate (Obligation.injective "swap" (.lit 2) bitRevMap) = none := rfl

/-- The obligation is DISCHARGEABLE — under the loop bound `i < n/2` it is true.  At `n = 8,
    i@ = 2` the two local wires land on 2 and 5. -/
theorem bitReversal_holds_under_the_loop_bound :
    (Obligation.injective "swap" (.lit 2) bitRevMap).holds [("i@", 2), ("n", 8)] [] := by
  intro i j hi hj hij
  have h2 : (GExpr.lit 2).eval [("i@", 2), ("n", 8)] [] = 2 := rfl
  rw [h2] at hi hj
  have e0 : MapExpr.evalAt [("i@", 2), ("n", 8)] [] bitRevMap 0 = 2 := rfl
  have e1 : MapExpr.evalAt [("i@", 2), ("n", 8)] [] bitRevMap 1 = 5 := rfl
  have hi' : i = 0 ∨ i = 1 := by omega
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
  · rfl
  · rw [e0, e1] at hij; exact absurd hij (by omega)
  · rw [e0, e1] at hij; exact absurd hij (by omega)
  · rfl

/-- ★ …and FALSE outside it: at `i@ = 4` with `n = 9` (`i ≥ n/2`) BOTH local wires land on 4, so
    the bit reversal would SWAP a qubit with itself.  The residual is a genuine CONDITION, not a
    formality — which is why leaving it residual is the correct verdict, not a weakness. -/
theorem bitReversal_false_outside_the_loop_bound :
    ¬ (Obligation.injective "swap" (.lit 2) bitRevMap).holds [("i@", 4), ("n", 9)] [] := by
  intro h
  have h2 : (GExpr.lit 2).eval [("i@", 4), ("n", 9)] [] = 2 := rfl
  have h01 : MapExpr.evalAt [("i@", 4), ("n", 9)] [] bitRevMap 0
           = MapExpr.evalAt [("i@", 4), ("n", 9)] [] bitRevMap 1 := rfl
  have := h 0 1 (by rw [h2]; omega) (by rw [h2]; omega) h01
  exact absurd this (by omega)

/-! ## §3. ITEM 3 — CALL ARITY

`LANGUAGE.md` §3: "call arity | `zip` truncates *silently* | width mismatch = parse error". -/

/-! ### §3a. POSITIVE — the ported library, swept -/

theorem library_arity_clean : envArityRefusals wfGadgets wfMaps = [] := rfl

/-! ### §3b. ★ NEGATIVE — and the frozen tree beside it

⚠ THE PREMISE NEEDS ONE CORRECTION.  The frozen tree DOES have an arity checker:
`Circ.callsWellFormed` (GateLang.lean:669), whose docstring records the very bug.  What it does not
have is a checker that RUNS: `Circ.expand1` / `Circ.instantiate` never consult it
(`FormalRV/Lang/SPECS.md:122`, `FormalRV/Lang/NORM.md:89`).  So the difference the redesign makes
is not "a check exists" but "the check is on the only path to a circuit". -/

/-- A three-parameter gadget in the FROZEN language whose cost is proportional to its MIDDLE
    parameter — the shape of `gModExpIdealLoaded`, where `numWinMul` was inserted mid-list. -/
def frozenLayer : GadgetDef :=
  { name := "layer", params := ["n", "w", "base"]
  , doc := "H on [base, base+w) — cost is w Cliffords"
  , body := Circ.forRange "i" (.lit 0) (.var "w") (Circ.H (.add (.var "base") (.var "i"))) }

def frozenEnv : GadgetEnv := [frozenLayer]

/-- The CORRECT call. -/
def goodCall : Circ := Circ.call "layer" [.lit 8, .lit 2, .lit 32] MapExpr.idM
/-- The STALE transcription: written before `w` was inserted, so it has two arguments. -/
def staleCall : Circ := Circ.call "layer" [.lit 8, .lit 32] MapExpr.idM

/-- ⚠ `Circ.expand1` ACCEPTS IT AND MIS-BINDS.  `d.params.zip args` truncates: `w` takes `base`'s
    argument (32), and `base` is left free to fall through to the ambient environment. -/
theorem frozen_expand_silently_misbinds :
    Circ.expand1 frozenEnv staleCall
      = Circ.forRange "i" (.lit 0) (.lit 32) (Circ.H (.add (.var "base") (.var "i"))) := rfl

theorem frozen_expand_good :
    Circ.expand1 frozenEnv goodCall
      = Circ.forRange "i" (.lit 0) (.lit 2) (Circ.H (.add (.lit 32) (.var "i"))) := rfl

/-- ★ …AND THE COST RECORD IS 16× TOO BIG, with no complaint — the same factor and the same cause
    as the `numWinMul` incident of 2026-08-13 (`GE2021SpecBackbone.lean:936`), where a
    17-argument call against an 18-parameter gadget bound `numWinMul := tSize = 32` and inflated
    stage 4 from `{t 2016}` to `{t 8064}`. -/
theorem frozen_cost_is_sixteen_times_wrong :
    ((Circ.expand1 frozenEnv staleCall).cost? [] []).map (fun c => c.cliff) = some 32
    ∧ ((Circ.expand1 frozenEnv goodCall).cost? [] []).map (fun c => c.cliff) = some 2 :=
  ⟨rfl, rfl⟩

/-- The frozen guard would have caught it — it is simply not on the path. -/
theorem frozen_guard_would_have_caught_it :
    Circ.callsWellFormed frozenEnv staleCall = false := rfl
theorem frozen_guard_accepts_the_good_call :
    Circ.callsWellFormed frozenEnv goodCall = true := rfl

/-- The surface twin: `layer[n,w]`, two parameters. -/
def sLayer : SGadgetDef :=
  { name := "layer", params := ["n", "w"], width := .var "n"
  , body := .for_ "i" (.lit 0) (.var "w") (SCirc.H (.var "i")) }

/-- ★ THE SAME MISTAKE, REFUSED — and refused on the ONLY path to a circuit, because
    `elabProgram` returns `Except` and there is no other way to obtain the `Circ`. -/
theorem surface_refuses_the_stale_call :
    wfCheck [sLayer] wfMaps (.lit 64) (.callG "layer" [.lit 8] (.named "shift" [.lit 0]))
      = .error [ .gadgetArity "«program»" "layer" 2 1
               , .elabFailed (.gadgetArity "layer" 2 1) ] := rfl

/-- …and the well-formed call is accepted. -/
theorem surface_accepts_the_good_call :
    wfCounts [sLayer] wfMaps (.lit 64) (.callG "layer" [.lit 8, .lit 4] (.named "shift" [.lit 0]))
      = (0, 3, 0) := rfl

/-- The environment-level sweep catches a miscall inside a gadget BODY, before any program is
    written — the surface analogue of `GadgetEnv.wellFormed`, but mandatory. -/
def sCaller : SGadgetDef :=
  { name := "caller", params := ["n"], width := .var "n"
  , body := .callG "layer" [.var "n"] (.named "shift" [.lit 0]) }

theorem env_sweep_catches_body_miscall :
    envArityRefusals [sLayer, sCaller] wfMaps = [.gadgetArity "caller" "layer" 2 1] := rfl

/-! ### §3c. ARITY ON WIRES — a map that does not cover the callee's width

The third arity is the one LANGUAGE.md's table calls "width mismatch": a `pair` map has two
entries, so it can place a width-2 gadget and nothing wider. -/

/-- `gadget triple[3]` placed by a TWO-entry table: local wire 2 has nowhere to go. -/
def gTriple : SGadgetDef :=
  { name := "triple", params := [], width := .lit 3
  , body := SCirc.X (.lit 0) ⨟ SCirc.X (.lit 1) ⨟ SCirc.X (.lit 2) }

theorem tableTooNarrow_refused :
    callArityRefusals [gTriple] wfMaps "«program»"
        (.callG "triple" [] (.named "pair" [.lit 1, .lit 4]))
      = [.mapTooNarrow "«program»" "triple" 3 2] := rfl

/-- ⚠ AND WHAT LANE CORE DOES INSTEAD.  Elaboration fails — but with `tableNeedsClosedWire`, which
    blames the WIRE for not being closed.  The wire `2` is perfectly closed; the TABLE is too
    short.  A misattributed error sends the reader to the wrong file. -/
theorem core_misattributes_the_narrow_table :
    elabCirc [gTriple] wfMaps (.lit 8) (.callG "triple" [] (.named "pair" [.lit 1, .lit 4]))
      = .error (.tableNeedsClosedWire "triple" "2") := rfl

/-- The map's own parameter arity. -/
theorem mapArity_refused :
    callArityRefusals [gSwap] wfMaps "«program»" (.callG "swap" [] (.named "pair" [.lit 1]))
      = [.mapArity "«program»" "pair" 2 1] := rfl

/-! ## §4. THE LEDGER — the whole ported library and vanilla Shor's top level -/

private def shorW : GExpr := .add (.var "rec") (.var "m")
private def bitRevM : MapExpr :=
  pairMap (.var "i@") (.sub (.sub (.var "m") (.lit 1)) (.var "i@"))

/-- Vanilla Shor's top level is ACCEPTED: 10 obligations discharged syntactically, 6 residual. -/
theorem shorTop_accepted : wfCounts wfGadgets wfMaps shorW shorTop = (0, 10, 6) := rfl

/-- ★ WHAT IS RESIDUAL, EXACTLY.  Four image bounds — every `fits` against a SYMBOLIC caller width
    — plus the QFT's bit reversal (injectivity + image).  Nothing else.

    Every `shift` map's INJECTIVITY is discharged, and that is the whole `embed` class: 87 sites in
    the frozen tree, none of which can state the condition at all today. -/
theorem shorTop_residual :
    (wfCheck wfGadgets wfMaps shorW shorTop).toOption.map (fun r => r.residual)
      = some [ Obligation.fits "hLayer" (.var "m") (shiftMap (.lit 0)) shorW
             , Obligation.fits "modMul" (.var "bits") (shiftMap (.var "m")) shorW
             , Obligation.fits "qftInv" (.var "m") (shiftMap (.lit 0)) shorW
             , Obligation.injective "swap" (.lit 2) bitRevM
             , Obligation.fits "swap" (.lit 2) bitRevM (.var "m")
             , Obligation.fits "measurePhase" shorW (shiftMap (.lit 0)) shorW ] := rfl

/-- The item-1 ledger for the library plus Shor's top level: 21 local-wire occurrences, all
    discharged, none refuted, none residual. -/
theorem full_wire_ledger :
    wireLedger (wfGadgets ++ [programAsGadget shorW shorTop]) = (21, 0, 0) := rfl

/-! ### The refusal messages, as text.  `#eval` because `Nat.repr` does not reduce under `rfl`. -/

#eval IO.println (refusalReport (gadgetRefusals gOutOfWidth))
#eval IO.println (refusalReport (gadgetRefusals gBadLoop))
#eval IO.println (refusalReport (gadgetRefusals gShadowed))
#eval IO.println (wfVerdict wfGadgets wfMaps (.lit 8) progBadSwap)
#eval IO.println (wfVerdict wfGadgets wfMaps (.lit 8) (.callG "hLayer" [.lit 3] (.named "shift" [.lit 6])))
#eval IO.println (wfVerdict [sLayer] wfMaps (.lit 64) (.callG "layer" [.lit 8] (.named "shift" [.lit 0])))
#eval IO.println (refusalReport (callArityRefusals [gTriple] wfMaps "«program»"
        (.callG "triple" [] (.named "pair" [.lit 1, .lit 4]))))
#eval IO.println (wfVerdict wfGadgets wfMaps (.add (.var "rec") (.var "m")) shorTop)

/-! ## §5. Verifier gate -/

#verify_clean Exercise.Core.WF.leSyn_sound
#verify_clean Exercise.Core.WF.ltSyn_sound
#verify_clean Exercise.Core.WF.wireInWidth_of_ltSyn
#verify_clean Exercise.Core.WF.boundsCheck_sound
#verify_clean Exercise.Core.WF.refutesWire_sound
#verify_clean Exercise.Core.WF.witnessEnv_refutes
#verify_clean Exercise.Core.WF.closedAtIdx_eval
#verify_clean Exercise.Core.WF.closedImage_eval
#verify_clean Exercise.Core.WF.isCollision_refutes
#verify_clean Exercise.Core.WF.isEscape_refutes

#verify_clean qftInv_all_wires_discharged
#verify_clean djOracle_all_wires_discharged
#verify_clean measurePhase_all_wires_discharged
#verify_clean library_all_wires_discharged
#verify_clean outOfWidth_refused
#verify_clean badLoop_refused
#verify_clean badLoop_condition_is_false
#verify_clean badLoop_coreForm_is_false
#verify_clean goodLoop_accepted
#verify_clean goodLoop_discharged
#verify_clean core_wrongly_discharges_the_shadowed_wire
#verify_clean shadowed_condition_is_false
#verify_clean shadowed_coreForm_is_false
#verify_clean wf_refuses_the_shadowed_wire
#verify_clean andChain_is_residual
#verify_clean andChain_refuter_is_blocked
#verify_clean andChain_no_refusals

#verify_clean goodSwap_accepted
#verify_clean goodSwap_circuit
#verify_clean badSwap_elaborates
#verify_clean badSwap_refused
#verify_clean badSwap_injectivity_is_false
#verify_clean escape_refused
#verify_clean escape_condition_is_false
#verify_clean guard1_reverseOk
#verify_clean guard2_classicalOK
#verify_clean guard3_basisDefined
#verify_clean guard4_applyNatDefined
#verify_clean guard5_noCall
#verify_clean guard6_callsWellFormed
#verify_clean guard7_costDefined
#verify_clean guard8_wellScoped
#verify_clean guard1_reverseOk_ctrl
#verify_clean guard4_applyNatDefined_ctrl
#verify_clean guard7_costDefined_ctrl
#verify_clean cxSelf_is_not_reversible
#verify_clean ctrlSelf_is_not_reversible
#verify_clean core_residual_on_qftInv
#verify_clean wf_residual_on_qftInv
#verify_clean bitReversal_holds_under_the_loop_bound
#verify_clean bitReversal_false_outside_the_loop_bound
#verify_clean qftInv_bitReversal_not_refuted

#verify_clean library_arity_clean
#verify_clean frozen_expand_silently_misbinds
#verify_clean frozen_expand_good
#verify_clean frozen_cost_is_sixteen_times_wrong
#verify_clean frozen_guard_would_have_caught_it
#verify_clean frozen_guard_accepts_the_good_call
#verify_clean surface_refuses_the_stale_call
#verify_clean surface_accepts_the_good_call
#verify_clean env_sweep_catches_body_miscall
#verify_clean tableTooNarrow_refused
#verify_clean core_misattributes_the_narrow_table
#verify_clean mapArity_refused

#verify_clean shorTop_accepted
#verify_clean shorTop_residual
#verify_clean full_wire_ledger

end Exercise.Core.WFDemo
