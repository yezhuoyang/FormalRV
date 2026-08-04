import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMzFragment
import FormalRV.Shor.Program.Gidney2025Direct
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Layout
import FormalRV.Verifier.ProofGate

/-!
# ★★★★★ THE DENSITY FRAGMENT'S COVERAGE OF THE FROZEN G25 PROGRAM — measured, not asserted

`CircMzFragment` states a general rule (`dFrag_channel_dSem`): on the guard `dFrag`, with the wire
conditions `dSafe`, a gadget's density channel on a basis state is its `dSem` semantics.

⚠ **A GUARD IS WORTH EXACTLY WHAT IT ACCEPTS.**  This module is the measurement: it evaluates
`dFrag` on the FULLY INLINED bodies of the frozen `envD` gadgets, at the shipped call shapes, and
pins the answer at build time.  Nothing here is a model or a transcription — every term is
`Circ.expand envD fuel (Circ.call "<the shipped name>" args)`, so the object measured is the frozen
AST and no other.

★ WHY THE PINS ARE SELF-CERTIFYING ABOUT INLINING.  `dFrag (.call _ _) = false`
(`CircMzFragment.lean` §7, the catch-all arm), so `dFrag c = true` ALREADY implies no `Circ.call`
survives in `c`.  A `true` pin therefore cannot be an artefact of too little fuel.  The converse is
not automatic, so every `false` pin below is accompanied by its `hasCall = false` witness — without
that, a `false` would be indistinguishable from "ran out of fuel", which is exactly the
mis-attribution that cost a cycle earlier in this development.

★ `#guard` only, never `decide`: these are evaluations of a `Bool`-valued program on closed terms,
not proofs, and the repo's rule is that `#guard`/`rfl` are the right form for that.

## THE MEASUREMENT

★★★★★ **ALL NINETEEN** shipped gadgets reachable from the three step gadgets are in the fragment,
`gLoop4Step` and `gUnloop3Step` included (§4).  The last two came in only when the carrier changed
from an `EGate`-valued translation to `dSem` (`CircMzFragment` §7c) — `EGate` has no conditional
constructor, and those two carry a `Circ.cif` whose body moves amplitude.

⚠ STRUCTURAL COVERAGE IS NOT CLOSURE.  `dFrag` is one of `dFrag_channel_dSem`'s two hypotheses; the
other is `dSafe`, the wire conditions, which §5 discharges for ONE gadget and only MEASURES for the
step gadgets.  §5.4/§5.5 say exactly which is which.
-/

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.DensityFragment

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.EGateShift
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircMzFragment
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Shor.Program.Gidney2025Direct (envD)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Layout (cfg3)

set_option autoImplicit false

/-- A shipped gadget, fully inlined from the frozen environment. -/
def inl (nm : String) (args : List GExpr) (fuel : Nat) : Circ :=
  Circ.expand envD fuel (Circ.call nm args)

private def L (n : Nat) : GExpr := GExpr.lit n

/-! ## §1. THE LEAF AND VOCABULARY GADGETS -/

#guard dFrag (inl "cxCascade" [L 2, L 3, L 0, L 1, L 8] 16)
#guard dFrag (inl "accYSwapG" [L 3, L 1, L 3, L 20, L 3] 16)
#guard dFrag (inl "powerProduct" [L 2, L 0, L 8] 16)
#guard dFrag (inl "mzDescending" [L 3, L 0, L 3, L 0] 16)
#guard dFrag (inl "mxDescending" [L 3, L 0, L 3] 16)
#guard dFrag (inl "conditionalAddPNC" [L 3, L 20, L 5, L 0] 16)
#guard dFrag (inl "addConstMeasured" [L 3, L 5, L 0] 16)
#guard dFrag (inl "gidneyModAddSub" [L 3, L 0] 16)
#guard dFrag (inl "gidneyModAddBack" [L 3, L 5, L 0] 16)
#guard dFrag (inl "gidneyCompare" [L 3, L 0] 16)

/-! ## §2. ★★★★★ THE THREE THIS SESSION UNLOCKED

`powerProductRelease` is the paper's `mx_rz` release, and it is the reason `lookupPP` — hence
`gLoop3Step` — was out of the fragment.  It needs BOTH constructs added this session:
`forRangeDown` (its outer loop) and `isMxRz` (its cell, whose `cif` body is `CZ ⨾ X q`).

`maskedPhaseFlips` needs `dPhase`'s `.ite` arm; `ventPhaseup` needs that plus the phase-bodied
`.cif` arm. -/

#guard dFrag (inl "powerProductRelease" [L 2, L 0, L 8] 16)
#guard dFrag (inl "maskedPhaseFlips" [L 2, L 2, L 8, L 12, L 0] 16)
#guard dFrag (inl "lookupPP" [L 2, L 3, L 0, L 8, L 30, L 3, L 0] 16)
#guard dFrag (inl "ventPhaseup" [L 4, L 3, L 0, L 8, L 24, L 0, L 40, L 3] 16)

/-! ### ⚠ ATTRIBUTION — each of the three additions is INDIVIDUALLY load-bearing

Not a re-statement of the pins above: these exhibit the exact sub-shapes, so a future edit that
removes one arm fails HERE, at the construct responsible, rather than at a 3000-gate gadget. -/

/-! `powerProductRelease`'s outer loop is a `forRangeDown`, which `dFrag` refused before. -/
#guard (match inl "powerProductRelease" [L 2, L 0, L 8] 16 with
        | .seq (.forRangeDown _ _ _) _ => true
        | _ => false)

/-! …and its cell is an `mx_rz`, which `CircEGateBridge.mzPeep?` does NOT recognise while
`CircMzFragment.isMxRz` does.  THIS is the carrier gap the session closed. -/
#guard (match inl "powerProductRelease" [L 2, L 0, L 8] 16 with
        | .seq (.forRangeDown _ _ (.forRange _ _ _ cell)) _ =>
            (isMxRz cell).isSome && (CircEGateBridge.mzPeep? cell).isNone
        | _ => false)

/-! `ventPhaseup`'s middle loop is a `cif` on a measurement-record slot whose body is a PHASE
network — the arm added for it.  ⚠ `dPhase` on that body is `true` ONLY because `dPhase` gained an
`.ite` arm this session; `maskedPhaseFlips` is `forRange / forRange / ite`. -/
#guard (match inl "ventPhaseup" [L 4, L 3, L 0, L 8, L 24, L 0, L 40, L 3] 16 with
        | .seq _ (.seq _ (.seq (.forRange _ _ _ (.cif _ body)) _)) => dPhase body
        | _ => false)

/-! ## §3. ★★★★★ THE STEP GADGETS -/

#guard dFrag (inl "gLoop2Step" [L 3, L 1, L 5, L 0, L 0] 20)
#guard dFrag (inl "gUnloop2Step" [L 3, L 1, L 5, L 0, L 0] 20)

/-! ★★★★★ **`gLoop3Step` IS IN THE FRAGMENT.**  The headline of this increment: the first of the
three open step gadgets to be admitted, and it is admitted structurally — no gadget-specific
argument, only the `forRangeDown` and `isMxRz` arms. -/
#guard dFrag (inl "gLoop3Step"
  [L 1, L 3, L 5, L 0, L 10, L 20, L 24, L 40, L 2, L 0, L 0, L 0] 20)

/-! ## §4. ★★★★★ THE LAST TWO — and the carrier change that admitted them

`gLoop4Step` and `gUnloop3Step` were the only shipped gadgets outside the fragment.  Each carries a
top-level `Circ.cif <slot>` whose body MOVES AMPLITUDE (`lookupPP ⨾ embed _ gidneyCompare ⨾
mxDescending`), and no `Circ → EGate` translation can be sound on that: `EGate` has no conditional
constructor.  `CircMzFragment` §7c replaced the `EGate`-valued carrier with `dSem`, a FUNCTION with
a conditional arm — and both gadgets came in.

⚠ The density rail was never the obstruction: `CircMeasuredRailBridge.cif_channel_pureOf` already
handled a universally quantified body.  The obstruction was the TARGET. -/

#guard dFrag (inl "gLoop4Step" [L 2, L 3, L 5, L 0, L 10, L 20, L 24, L 1, L 0, L 0] 20)
#guard dFrag (inl "gUnloop3Step"
  [L 1, L 3, L 5, L 0, L 10, L 20, L 24, L 40, L 2, L 0, L 0, L 0] 20)

/-- The FIRST sub-term `dFrag` refuses, reported by constructor.  Mirrors `dFrag` arm for arm, so a
refusal is ATTRIBUTABLE to a node rather than inferred from a `false`. -/
def dWhy : Circ → List String
  | .skip | .X _ | .CX _ _ | .CCX _ _ _ | .Rz _ _ => []
  | .ctrl _ (.Rz _ _) => []
  | .seq a b =>
      if (isMz (Circ.seq a b)).isSome || (isMx (Circ.seq a b)).isSome
         || (isMxRz (Circ.seq a b)).isSome then [] else dWhy a ++ dWhy b
  | .ite _ a b => dWhy a ++ dWhy b
  | .cif _ b | .forRange _ _ _ b | .forRangeDown _ _ b | .embed _ b => dWhy b
  | .H _ => ["H(bare)"]
  | .measure _ _ => ["measure(bare)"]
  | .ctrl _ _ => ["ctrl(non-Rz)"]
  | .prim n _ => ["prim:" ++ n]
  | .call n _ => ["call:" ++ n]
  | .inv _ => ["inv"]
  | .forRangeH _ _ _ b => "forRangeH" :: dWhy b

private def causes (c : Circ) : List String :=
  (dWhy c).foldl (fun acc s => if acc.contains s then acc else acc ++ [s]) []

/-! ★★★★★ **THE GAP IS CLOSED.**  Every one of the three step gadgets has an EMPTY cause list — no
residue of `H`, bare `measure`, `forRangeH`, `ctrl`, `prim`, `inv` or un-inlined `call`. -/
#guard causes (inl "gLoop3Step"
  [L 1, L 3, L 5, L 0, L 10, L 20, L 24, L 40, L 2, L 0, L 0, L 0] 20) == []
#guard causes (inl "gLoop4Step" [L 2, L 3, L 5, L 0, L 10, L 20, L 24, L 1, L 0, L 0] 20) == []
#guard causes (inl "gUnloop3Step"
  [L 1, L 3, L 5, L 0, L 10, L 20, L 24, L 40, L 2, L 0, L 0, L 0] 20) == []

/-! ⚠★★★★ AND `dWhy` IS NOT VACUOUSLY EMPTY — the negative control, without which "all empty"
would be indistinguishable from a broken reporter.  `dFrag` still refuses a bare `H`, a bare
`measure`, a `forRangeH` and an un-inlined `call`, and `dWhy` names each. -/
#guard causes (Circ.seq (Circ.H (L 0)) (Circ.X (L 1))) == ["H(bare)"]
#guard causes (Circ.forRangeH "k" (L 0) (L 3) (Circ.call "nope" [])) == ["forRangeH", "call:nope"]
#guard !dFrag (Circ.seq (Circ.H (L 0)) (Circ.X (L 1)))
#guard !dFrag (Circ.forRangeH "k" (L 0) (L 3) (Circ.X (L 0)))

/-! ## §5. ★★★★★ A FROZEN GADGET'S DENSITY CHANNEL AT THE SHIPPED LAYOUT

`dFrag_channel_dSem`'s first consumer over the frozen program.

### ⚠ WHERE THE LAYOUT FACTS COME FROM — the plan's route does not exist

`HANDOFF_G25_L5.md` §4 STEP 2 says to discharge `dSafe` "from `Spec.LoopThreeStepCfg.Valid`".
**That is not possible, and the reason is structural:** a `dim` grep over the Direct spec tower
returns 0 hits for `Spec.lean`, `Layout.lean`, `Certified.lean`, `Ancilla.lean` and `Cost.lean`.
`Valid`'s clauses are all RELATIVE — strides, counts, pairwise span-disjointness, table coverage —
and not one is absolute against a device width.  `Release.lean` does not mention `Spec`/`Valid`/`cfg`
at all; `gLoop3Step_limb5_release` takes a raw band hypothesis instead.

⇒ An absolute wire bound must come from elsewhere.  Here it comes from REFLECTION at the shipped
layout `Layout.cfg3` (`CircMzFragment` §7b), and §5.4 names the parametric bridge that is missing.

### ⚠ AND THE `dSafe` OBLIGATION HAS AN `aenv`-SHAPED TRAP

`dSafe (.ite p a b) = if p then dSafe a else dSafe b` — it constrains only the branch TAKEN.
`lookupPP`'s emitted CXs sit under `ite (testBit (idx "Tanf" …) …)`, and an unbound array symbol
evaluates to `0` silently, so at `aenv = []` every one of those `ite`s takes the `skip` branch and
`dSafe` never looks at the lookup's wires.  A discharge at the empty table would be true and nearly
empty.  §5.3 pins that the predicate really does flip, and §5.4 measures at a saturated table. -/

/-- ★★★★★ `powerProductRelease` at the SHIPPED layout — the paper's `mx_rz` release column, at
`cfg3`'s address and power-product registers.

★ ANCHORING: `a`, `addrBase`, `ppBase` are FIELDS of `cfg3` (`addr = ⟨41,6,1⟩`, `pp = ⟨47,64,1⟩`,
`a = 2*w3 = 6`), not hand-typed numerals; and the body is `Circ.expand envD`, so this is the frozen
AST, not a transcription.  This is the gadget the `mx_rz` carrier gap kept OUT of the fragment
before this session. -/
def ppr3 : Circ :=
  inl "powerProductRelease" [L (2 * cfg3.w3), L cfg3.addr.base, L cfg3.pp.base] 16

/-- ★ The device width, taken from the layout rather than chosen: the top of the power-product
register.  §5.3 shows it is EXACTLY what the wire conditions need — one less fails. -/
def dimPP : Nat := cfg3.pp.hi

theorem dimPP_eq : dimPP = 111 := rfl

theorem dimPP_pos : 0 < dimPP := by rw [dimPP_eq]; omega

/-! ### §5.1 The two hypotheses, discharged -/

set_option maxRecDepth 10000

/-- The syntactic half. -/
theorem ppr3_dFrag : dFrag ppr3 = true := by rfl

/-- The wire conditions, by REFLECTION (`CircMzFragment` §7b): the kernel evaluates `dSafeB`, and
`dSafeB_iff` — an ordinary induction, not a `Decidable` instance — lifts the result to `dSafe`. -/
theorem ppr3_dSafe : dSafe dimPP 0 ppr3 [] [] :=
  dSafe_of_dSafeB (by rfl)

/-! ### §5.2 ★★★★★ THE THEOREM -/

/-- ★★★★★ **A FROZEN G25 GADGET'S DENSITY CHANNEL, AT THE SHIPPED LAYOUT.**

The fully-inlined frozen `powerProductRelease` lowers, and its density channel on a computational
basis state is exactly its `dSem` semantics.  No gadget-specific argument: `dFrag_channel_dSem`
supplies all of it from §5.1's two hypotheses.

★ WHY THIS GADGET.  It is the one the `mx_rz` carrier gap kept out — `CircEGateBridge.toEGate`
returns the IDENTITY on its release cell while the channel CLEARS the wire.  So this statement is
FALSE on the `toEGate` rail and true on `dSem`, which is exactly what the carrier swap bought.

⚠ SCOPE, stated because the shape invites over-reading:
* `pureOf → pureOf` pins the channel's computational-basis DIAGONAL.  It carries no coherence, and
  it is NOT a claim that the gadget computes any particular value.
* ONE layout.  `rfl` pins an instance exactly as `decide` would; the parametric statement is a
  separate obligation (§5.5). -/
theorem ppr3_channel (f : Nat → Bool) :
    ∃ C : BaseCom dimPP, ppr3.toBaseCom [] dimPP [] 0 = some C
      ∧ c_eval C (pureOf dimPP f) = pureOf dimPP (dSem [] 0 ppr3 [] f) := by
  obtain ⟨C, hC, hv⟩ :=
    dFrag_channel_dSem dimPP dimPP_pos ppr3 ppr3_dFrag [] [] 0 ppr3_dSafe
  exact ⟨C, hC, hv f⟩

/-! ### §5.3 ⚠ CONTROLS — attributable, at the shipped parameters, in this increment -/

/-- ⚠★★★★★ NEGATIVE, ATTRIBUTABLE TO THE BAND: one qubit fewer and the wire conditions are FALSE.
So `dimPP` is not slack, and `ppr3_dSafe` is not certifying a hypothesis every device satisfies.
★ This is a REFUTATION, not a failed proof attempt — possible only because the reflection bridge is
an `Iff`, so `not_dSafe_of_dSafeB` turns a `false` evaluation into `¬ dSafe`. -/
theorem ppr3_dSafe_refuses_110 : ¬ dSafe 110 0 ppr3 [] [] :=
  not_dSafe_of_dSafeB (by rfl)

/-- ⚠★★★★★ THE `aenv` TRAP IS REAL — the lookup predicate genuinely flips.  At the empty table it
is `false`, so a `dSafe` discharge for a table-reading gadget there would skip every emitted CX; at
a saturated table it is `true`. -/
theorem lookup_predicate_flips :
    (GPred.testBit (GExpr.idx "Tanf" (L 0)) (L 3)).eval [] [] = false
    ∧ (GPred.testBit (GExpr.idx "Tanf" (L 0)) (L 3)).eval []
        [("Tanf", fun _ => 2 ^ 70 - 1)] = true :=
  ⟨rfl, rfl⟩

/-! ⚠ …and why `ppr3_dSafe` is unaffected by that trap: `ppr3` reads NO table at all, so its `ite`s
carry no array symbol.  Stated rather than assumed. -/
#guard ppr3.arrSyms.isEmpty

/-! ### §5.4 ⚠ `gLoop3Step` — MEASURED, NOT PROVED

`gLoop3Step` at `cfg3` is in the fragment (§3), and its wire conditions EVALUATE to true at
`dim = 129` and false at `128`.  ★ `129` is exactly `cfg3.help.hi` (`help = ⟨111,18,1⟩`): the width
the fragment needs equals the layout's own footprint top.  Two independent computations agreeing,
and it is what the parametric route would predict.

⚠ **THE LINES BELOW ARE `#guard`s, NOT THEOREMS, AND THE DIFFERENCE IS THE POINT.**  Lifting them to
`dSafe` needs a kernel `rfl` over a ~2000-leaf evaluation, which exceeded practical build budget
here (measured: it did not complete).  So, precisely:

* PROVED: `dFrag gLoop3Step` (§3); `ppr3`'s wire conditions and full channel (§5.1–§5.2).
* MEASURED ONLY: `gLoop3Step`'s wire conditions.  ⇒ `dFrag_channel_dSem` does NOT yet apply to
  `gLoop3Step`, and nothing in this file claims it does.

The fix is not a bigger reflection budget, it is the parametric route: `LoopOneCfg` has an aggregate
width (`Spec.lean:423` `def hi`, `:450` `def footprint`, `:452` `mem_lt_hi`) and `LoopThreeStepCfg`
has none.  Build that analogue, then discharge `dSafe` structurally per limb from `Valid` plus
`help.hi ≤ dim`. -/

def g3 (j k : Nat) : Circ :=
  inl "gLoop3Step"
    [ L cfg3.w3, L cfg3.ell, L 13, L cfg3.dlog.base, L cfg3.res.base, L cfg3.addr.base
    , L cfg3.pp.base, L cfg3.help.base, L j, L k, L cfg3.tOff, L 0 ] 20

/-- The saturated table: every `ite` takes the ON branch, so every emitted CX is examined. -/
def satAenv : ArrEnv := [("Tanf", fun _ => 2 ^ 70 - 1)]

#guard cfg3.help.hi == 129
#guard dSafeB cfg3.help.hi 0 (g3 2 0) [] satAenv
#guard dSafeB cfg3.help.hi 0 (g3 2 1) [] satAenv
#guard !dSafeB 128 0 (g3 2 0) [] satAenv
#guard dSafeB cfg3.help.hi 0 (g3 2 0) [] []
#guard !dSafeB 128 0 (g3 2 0) [] []

/-! ### §5.5 ⚠ WHAT IS STILL OPEN

1. **PARAMETRIC `dSafe`** — see §5.4.  `ppr3_dSafe` is `rfl` at ONE layout, which pins one instance
   exactly as `decide` would.
2. **`gLoop3Step`'s wire conditions as a THEOREM** — §5.4.
3. **`gLoop4Step` / `gUnloop3Step`** — outside `dFrag` (§4), blocked on a target-carrier extension,
   not on wire conditions.
4. **Coherence** — everything here is diagonal-only, by construction.
5. **Value correctness** — nothing here says any gadget computes anything; it says what its channel
   IS. -/

end FormalRV.Shor.ProgramAdapters.Gidney2025.DensityFragment

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityFragment.dimPP_eq
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityFragment.dimPP_pos
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityFragment.ppr3_dFrag
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityFragment.ppr3_dSafe
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityFragment.ppr3_channel
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityFragment.ppr3_dSafe_refuses_110
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.DensityFragment.lookup_predicate_flips
