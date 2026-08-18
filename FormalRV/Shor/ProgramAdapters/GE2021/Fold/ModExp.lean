/-
  FormalRV.Shor.ProgramAdapters.GE2021.Fold.ModExp
  ═══════════════════════════════════════════════
  CERTIFICATE tier.  ★★★ **STEP 10 — the modular-exponentiation fold, and the precise sense in which
  its exponent arm cannot be spoken about on this rail.**

  ## The object

  `gModExpRwLoaded` (`GE2021Paper.lean:419-433`) is

      forRange "m" 0 numMults ( gExpWindowPrep ⨾ gMultiplicationRwLoaded ⨾ gExpWindowMeasure )

  — the recycled semi-classical QFT interleaved with the carry-runway windowed multiplications.  §0
  anchors that shape to the frozen program by `rfl`, so nothing below is about a transcription.

  ## ★★★ What Step 10 was told not to do, and why it is a THEOREM here

  The plan's instruction is: *"State ∀ basis value of the exponent window wires.  Do NOT fold the
  exponent across `m` on a basis rail."*  §1 turns the prohibition into a fact instead of a
  convention:

  > **`gExpWindowPrep` is the IDENTITY under `Circ.denote`.**

  Its body is `cif`, `Rz` and `H` and nothing else (`GE2021Paper.lean:398-408`; `cphaseC c q k` is
  `cif c (Rz q k)` by definition, `GateLang.lean:206`), and `denote` sends `.H` and `.Rz` to the
  identity (`GateLang.lean:936-937`) while a `cif` whose body is the identity is the identity in both
  branches (`:940`).  So on this rail the exponent register is never put into superposition and never
  receives a correction — **there is no per-`m` exponent contribution to state.**  That is why a
  basis-rail fold across `m` would not be merely weak but empty.

  ⚠ This is the same finding as `Unlookup/Workspace.lean` §2 (`flipStage_denote`) one level up, and
  the same standing rule: *the phase layer is invisible to value guards.*  It has now appeared at the
  release, at the exponent arm, and — by the same two `denote` equations — at every gadget between.

  ## …and the measure stage is NOT invisible, which is the useful half

  `gExpWindowMeasure` is `mzRecord`, i.e. `measure ; cif (CX ; X)` (`GateLang.lean:222`), all of which
  `denote` acts on.  §2 exhibits a state it changes.  So the exponent arm splits exactly in two, and
  the visible half is the half that carries no quantum content: the recorded outcome bits.

  ## Scope, stated once

  §0–§5 give: the shape anchor, the prep-stage identity, the measure-stage non-identity, the loop rule
  at the modexp level, and the consequence that on `Circ.denote` the modexp fold acts as
  `forRange m (mult ⨾ meas)`.  §6 adds the TOTALITY half on `toBaseCom` — the H-faithful rail — and the
  contrast theorem that makes §1 a statement about the rail rather than about the program.

  ⚠ **No amplitude is computed in this module and the QPE interference argument is untouched.**  §6's
  results are `isSome`/term-level; `isSome` says a term lowers, not that its channel acts.

  ⚠⚠⚠ **And §6b is the reason that distinction is not pedantry.**  A survey pass found that at the
  THEN-shipped ordering the exponent corrections fired on a `|0⟩`-supported wire — BEFORE the `H` that
  would superpose it — so they were the identity channel on the density rail too.

  ✅ **BOTH DEFECTS WERE REPAIRED 2026-07-31, and this header is written after the fact.**
  (i) The ORDERING repair split `gExpWindowPrep` (opening `H` only) from `gExpWindowRead`
      (ladder ⨾ closing `H` ⨾ record), so the corrections now fire on a superposed wire.
  (ii) The CROSS-BLOCK repair moved the ladder's `t` lower bound from `0` to the block base
      `(m·wExp / nA)·nA`; the pre-repair read was non-deterministic (worst branch probability `0.5`,
      `.recycle_design/validate_program_read_two_block.py`).
  Read `expReadBody` (§0) and `expRead_t_loop_starts_at_the_block_base` for the shipped terms.  ⚠ Do not
  plan against this paragraph's history — a reviewer who read the pre-repair narration concluded the
  oracle obligation was unprovable pending a repair that had already landed.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.TwoPass
-- §6: the H-faithful rail, and the lowering theorems for the two exponent stages.
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComBridge
-- §7: the gate-fragment collapse, for the ARITHMETIC half of the modexp fold.
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComGateFragment
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021FoldModExp

open FormalRV.Shor.Program.GateLang
open FormalRV.Contract.CircIR
open FormalRV.Framework
open FormalRV.BQAlgo (Gate.toUCom)

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## §0. THE OBJECTS, anchored to the frozen program by `rfl` -/

/-- The exponent group's PREP stage: semi-classical phase corrections from every previously recorded
outcome, then `H`.  `GE2021Paper.lean:401-408`. -/
def expPrepBody (wExpE expWireE recBaseE mE : GExpr) : Circ :=
  Circ.forRange "i" (.lit 0) wExpE (Circ.H (.add expWireE (.var "i")))

/-- The exponent group's READ stage — ★ ADDED by the 2026-07-31 QPE ordering repair: the
semi-classical ladder, the CLOSING Hadamard, then the record, all AFTER the multiply.

Before the repair the ladder sat in the prep stage (before the opening `H` and before the kickback)
and there was no closing `H` at all, so the Z-basis `mzRecord` read a fair coin.  See
`GE2021Paper.lean`'s `gExpWindowPrep` header. -/
def expReadBody (wExpE expWireE recBaseE mE nAE : GExpr) : Circ :=
  Circ.forRange "i" (.lit 0) wExpE
    (Circ.seq
      (Circ.forRange "t" (.mul (.div (.mul mE wExpE) nAE) nAE) (.add (.mul mE wExpE) (.var "i"))
        (Circ.cphaseC (.add recBaseE (.var "t")) (.add expWireE (.var "i"))
          (.sub (.add (.mul mE wExpE) (.var "i")) (.var "t"))))
      (Circ.seq (Circ.H (.add expWireE (.var "i")))
        (Circ.mzRecord (.add expWireE (.var "i"))
          (.add (.add recBaseE (.mul mE wExpE)) (.var "i")))))

/-- The exponent group's MEASURE stage: measure the live group and record each outcome.
`GE2021Paper.lean:413-417`. -/
def expMeasBody (wExpE expWireE recBaseE mE : GExpr) : Circ :=
  Circ.forRange "i" (.lit 0) wExpE
    (Circ.mzRecord (.add expWireE (.var "i"))
      (.add (.add recBaseE (.mul mE wExpE)) (.var "i")))

/-- **The modexp fold, with its three factors abstracted** — the same shape `Fold/Bodies.mulAddFold`
gives the window fold, one level up. -/
def modExpFold (numMultsE : GExpr) (prep mult meas : Circ) : Circ :=
  Circ.forRange "m" (.lit 0) numMultsE (Circ.seq prep (Circ.seq mult meas))

/-- ★★★ **The prep stage IS the library term**, by `rfl`. -/
theorem expPrepBody_is_library :
    ((FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gExpWindowPrep").map (·.body))
      = some (expPrepBody (.var "wExp") (.var "expWire") (.var "recBase") (.var "m")) := rfl

/-- ★★★ …and the READ stage (the repaired ladder+H+record). -/
theorem expReadBody_is_library :
    ((FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gExpWindowRead").map (·.body))
      = some (expReadBody (.var "wExp") (.var "expWire") (.var "recBase") (.var "m")
                (.var "nA")) := rfl

/-- ★★★ …and the (now unused by the fold) measure stage. -/
theorem expMeasBody_is_library :
    ((FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gExpWindowMeasure").map (·.body))
      = some (expMeasBody (.var "wExp") (.var "expWire") (.var "recBase") (.var "m")) := rfl

/-- ★★★★ **…and `gModExpRwLoaded` IS `modExpFold` of the three calls**, by `rfl`.

⚠ Note the eleventh argument of the multiplication call: `.lit 0`, the exponent WINDOW index.  It is
hard-wired, and `modexp_reads_one_exponent_group` below is what that costs. -/
theorem gModExpRwLoaded_is_modExpFold :
    ((FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gModExpRwLoaded").map (·.body))
      = some (modExpFold (.var "numMults")
          (Circ.call "gExpWindowPrep"
            [.var "wExp", .var "expWire", .var "recBase", .var "m"] MapExpr.idM)
          (Circ.call "gMultiplicationRwLoaded"
            [ .var "wExp", .var "wMul", .var "W", .var "bits", .var "gSep", .var "pieceLen"
            , .var "pBase", .var "wBase", .var "addrZone", .var "expWire", .lit 0, .var "m"
            , .var "numWin", .var "numWinMul", .var "tSize", .var "ctrl", .var "cb" ] MapExpr.idM)
          (Circ.call "gExpWindowRead"
            [.var "wExp", .var "expWire", .var "recBase", .var "m", .var "nA"] MapExpr.idM)) := rfl

/-- ⚠★★★ **THE EXPONENT WINDOW INDEX IS HARD-WIRED TO `0`.**

So every multiplication reads the SAME `wExp` exponent wires; `m` reaches the arithmetic only as the
table-slice index and the register parity (`TwoPass.ldTOffE`, `TwoPass.srcBase`/`tgtBase`).  The
program says why in its own comment (`GE2021Paper.lean:423-426`): there is one live group, at
`expWire`, and the distinction between the two Ekerå–Håstad exponents is classical table data rather
than circuit structure.

This is worth a theorem because it is the fact that makes the exponent arm's `m`-dependence live
ENTIRELY in the prep and measure stages — the two stages §1 and §2 characterise.

★ And it is provable by `rfl`, on `Fold/TwoPass.copyBody` — GE2021's OWN address copy, anchored to the
frozen `copyWindowTo` gadget by `copyBody_is_library`.  With `eWin = .lit 0` its wire list never looks
`"m"` up, so the group binding is stepped past by `iota` reduction. -/
theorem modexp_reads_one_exponent_group (m m2 : Nat) :
    (GE2021FoldTwoPass.copyBody (.var "wExp") (.var "expWire") (.lit 0) (.lit 40)).wires
      (("m", m) :: GE2021FoldPreservation.shipEnv) []
    = (GE2021FoldTwoPass.copyBody (.var "wExp") (.var "expWire") (.lit 0) (.lit 40)).wires
      (("m", m2) :: GE2021FoldPreservation.shipEnv) [] := rfl

/-- ⚠★ **…and it would NOT be `m`-independent at a live window index.**  At `eWin = .var "m"` the copy
reads a different group for each `m`, so the theorem above is a fact about the shipped `.lit 0` and not
a triviality about `copyBody`. -/
theorem modexp_window_index_would_matter :
    (GE2021FoldTwoPass.copyBody (.var "wExp") (.var "expWire") (.var "m") (.lit 40)).wires
      (("m", 0) :: GE2021FoldPreservation.shipEnv) []
    ≠ (GE2021FoldTwoPass.copyBody (.var "wExp") (.var "expWire") (.var "m") (.lit 40)).wires
      (("m", 1) :: GE2021FoldPreservation.shipEnv) [] := by decide

/-! ## §1. ★★★★★ THE PREP STAGE IS THE IDENTITY ON `Circ.denote`

Three lemmas, each the shape `Unlookup/Workspace.lean` §2 already used for the release's phase layer:
a leaf, its loop, and the outer loop. -/

/-- A classically-controlled `Rz` moves nothing: `denote` sends `.Rz` to the identity, so both
branches of the `cif` return the entry state. -/
theorem cphaseC_denote (env : VarEnv) (aenv : ArrEnv) (c b k : GExpr) (s : DState) :
    Circ.denote env aenv (Circ.cphaseC c b k) s = s := by
  show (if s.2 (c.eval env aenv) then Circ.denote env aenv (Circ.Rz b k) s else s) = s
  split <;> rfl

/-- ★ `A ⨾ H q` moves nothing whenever `A` does — `denote` sends `.H` to the identity, so the `H`
contributes nothing on either side.  Factored out so §1's outer loop never has to `show` the whole
body, which is what an earlier draft tried and could not elaborate. -/
theorem denote_seq_H_of_id (env : VarEnv) (aenv : ArrEnv) (A : Circ) (qE : GExpr) (s : DState)
    (hA : Circ.denote env aenv A s = s) :
    Circ.denote env aenv (Circ.seq A (Circ.H qE)) s = s := by
  calc Circ.denote env aenv (Circ.seq A (Circ.H qE)) s
      = Circ.denote env aenv (Circ.H qE) (Circ.denote env aenv A s) := rfl
    _ = Circ.denote env aenv (Circ.H qE) s := by rw [hA]
    _ = s := rfl

/-- The whole correction cascade for one exponent qubit moves nothing. -/
theorem expPrepInner_denote (env : VarEnv) (aenv : ArrEnv) (hiE recBaseE expWireE kE : GExpr)
    (s : DState) :
    Circ.denote env aenv
      (Circ.forRange "t" (.lit 0) hiE
        (Circ.cphaseC (.add recBaseE (.var "t")) expWireE kE)) s = s := by
  refine denote_forRange_invariant env aenv "t" (.lit 0) hiE _ (fun u => u = s) ?_ s rfl
  intro u t hu
  rw [cphaseC_denote]
  exact hu

/-- **★★★★★ THE PREP STAGE IS THE IDENTITY** — every parameter tuple, every environment, every state.

This is Step 10's instruction ("do not fold the exponent across `m` on a basis rail") as a theorem
rather than a convention: on `Circ.denote` there is nothing to fold. -/
theorem expPrep_denote_id (env : VarEnv) (aenv : ArrEnv) (wExpE expWireE recBaseE mE : GExpr)
    (s : DState) :
    Circ.denote env aenv (expPrepBody wExpE expWireE recBaseE mE) s = s := by
  refine denote_forRange_invariant env aenv "i" (.lit 0) wExpE _ (fun t => t = s) ?_ s rfl
  intro t i ht
  rw [← ht]
  rfl

/-! ## §2. ⚠★★ …AND THE MEASURE STAGE IS NOT

`mzRecord q rec = measure q ; cif q (CX q rec ; X q)` (`GateLang.lean:222`) — `denote` acts on all
three.  Without this the section above would be a statement about a stage that does nothing, which is
the vacuity mode the repo's standing rules warn about: **an invisibility result needs a visible
sibling.** -/

/-- ★★ **The measure stage really acts**: fed a live exponent qubit it writes the record wire and
clears the qubit.  So the exponent arm is exactly half-visible on this rail, and §1 is a statement
about the phase half rather than about an empty loop. -/
theorem expMeas_denote_acts :
    (Circ.denote [("wExp", 1)] []
      (expMeasBody (.var "wExp") (.lit 0) (.lit 10) (.lit 0))
      (fun p => decide (p = 0), fun _ => false)).1 10 = true
    ∧ (Circ.denote [("wExp", 1)] []
        (expMeasBody (.var "wExp") (.lit 0) (.lit 10) (.lit 0))
        (fun p => decide (p = 0), fun _ => false)).1 0 = false := by
  refine ⟨by decide, by decide⟩

/-- ★ …and it is not acting merely because the loop is empty — `wExp = 1` really runs one trip, and at
`wExp = 0` the same term IS the identity.  The contrast is the control. -/
theorem expMeas_loop_is_nonempty :
    (Circ.denote [("wExp", 0)] []
      (expMeasBody (.var "wExp") (.lit 0) (.lit 10) (.lit 0))
      (fun p => decide (p = 0), fun _ => false)).1 10 = false
    ∧ (Circ.denote [("wExp", 0)] []
        (expMeasBody (.var "wExp") (.lit 0) (.lit 10) (.lit 0))
        (fun p => decide (p = 0), fun _ => false)).1 0 = true := by
  -- ⚠ Stated POINTWISE.  Equality of two `DState`s is equality of functions, which is not
  -- `Decidable` — the whole-state version failed to elaborate.  The two wires §2 checks are the ones
  -- that carry the contrast, so pointwise is not a weakening here.
  refine ⟨by decide, by decide⟩

/-! ## §3. ★★ THE LOOP RULE AT THE MODEXP LEVEL

`Fold/Workspace.mulAddFold_preserves_lt` is the window fold's; this is the same rule one level up, and
it is again the bounded form, because a per-group step will in general need `m < numMults`. -/

/-- **★★ The modexp fold re-establishes any invariant every GROUP re-establishes.** -/
theorem modExpFold_preserves_lt (env : VarEnv) (aenv : ArrEnv) (numMultsE : GExpr)
    (prep mult meas : Circ) (inv : DState → Prop)
    (hstep : ∀ s m, m < numMultsE.eval env aenv → inv s →
      inv (Circ.denote (("m", (0 : Nat) + m) :: env) aenv (Circ.seq prep (Circ.seq mult meas)) s)) :
    ∀ s, inv s → inv (Circ.denote env aenv (modExpFold numMultsE prep mult meas) s) :=
  denote_forRange_invariant_lt env aenv "m" (.lit 0) numMultsE _ inv
    (fun s m hm hs => hstep s m (by simpa using hm) hs)

/-! ## §4. ★★★★ THE CONSEQUENCE — the prep stage drops out of the fold

Combining §1 and §3: on `Circ.denote` the modexp fold acts as `forRange m (mult ⨾ meas)`.  This is the
honest form of "the modexp fold, ∀ exponent" on a basis rail — and it makes visible that the statement
carries no exponent information, which is exactly what Step 11 must supply instead. -/

/-- The fold congruence: pointwise-equal step functions give equal folds.

⚠ Kept LOCAL rather than added beside `Contract.CircIR.foldl_invariant_mem`, which is where it belongs
if a second consumer appears — `CircIR` is imported by most of `ProgramAdapters`, and this is the only
caller today.  Recorded so the decision is visible rather than silent. -/
theorem foldl_congr_step {S : Type} (f g : S → Nat → S) (h : ∀ x k, f x k = g x k) :
    ∀ (ks : List Nat) (x : S), ks.foldl f x = ks.foldl g x := by
  intro ks
  induction ks with
  | nil => intro x; rfl
  | cons k ks ih =>
      intro x
      show ks.foldl f (f x k) = ks.foldl g (g x k)
      rw [h x k]
      exact ih (g x k)

/-- **★★★★ ONE GROUP, with the prep stage removed.**  `denote` of `prep ⨾ rest` is `denote` of `rest`
whenever the prep is the identity — so the exponent corrections and the `H` contribute nothing. -/
theorem group_denote_drops_prep (env : VarEnv) (aenv : ArrEnv)
    (wExpE expWireE recBaseE mE : GExpr) (rest : Circ) (s : DState) :
    Circ.denote env aenv (Circ.seq (expPrepBody wExpE expWireE recBaseE mE) rest) s
      = Circ.denote env aenv rest s := by
  show Circ.denote env aenv rest (Circ.denote env aenv (expPrepBody _ _ _ _) s) = _
  rw [expPrep_denote_id]

/-- **★★★★★ THE WHOLE MODEXP FOLD, with the exponent PREP removed** — equal as states, at every
group count, every environment and every entry state.

⇒ On this rail `gModExpRwLoaded` is `forRange m (mult ⨾ meas)`.  The `H`s that create the exponent
superposition and the semi-classical corrections that make the QFT work are all on the left-hand side
and none of them changes the right. -/
theorem modExpFold_denote_drops_prep (env : VarEnv) (aenv : ArrEnv) (numMultsE : GExpr)
    (wExpE expWireE recBaseE mE : GExpr) (mult meas : Circ) (s : DState) :
    Circ.denote env aenv
        (modExpFold numMultsE (expPrepBody wExpE expWireE recBaseE mE) mult meas) s
      = Circ.denote env aenv (modExpFold numMultsE Circ.skip mult meas) s := by
  show (List.range _).foldl
      (fun acc m => Circ.denote (("m", (GExpr.lit 0).eval env aenv + m) :: env) aenv
        (Circ.seq (expPrepBody wExpE expWireE recBaseE mE) (Circ.seq mult meas)) acc) s
    = (List.range _).foldl
      (fun acc m => Circ.denote (("m", (GExpr.lit 0).eval env aenv + m) :: env) aenv
        (Circ.seq Circ.skip (Circ.seq mult meas)) acc) s
  refine foldl_congr_step _ _ (fun acc m => ?_) _ s
  rw [group_denote_drops_prep]
  rfl

/-! ## §5. ⚠⚠⚠ WHAT THIS DOES NOT SAY, as theorems rather than prose

The scope note in the header is a claim; these are its content. -/

/-- ⚠★★★★ **The exponent register is untouched by the whole fold, on this rail.**

Every wire of the exponent group is left exactly as it entered by the PREP stage, at every group — so
no `denote`-level statement can distinguish the real circuit from one that never prepares an exponent
at all.  **This is the precise reason a QPE/interference claim needs `toBaseCom`, and the reason Step
10 cannot be more than this.** -/
theorem exponent_register_untouched_by_prep (env : VarEnv) (aenv : ArrEnv)
    (wExpE expWireE recBaseE mE : GExpr) (s : DState) (p : Nat) :
    (Circ.denote env aenv (expPrepBody wExpE expWireE recBaseE mE) s).1 p = s.1 p
    ∧ (Circ.denote env aenv (expPrepBody wExpE expWireE recBaseE mE) s).2 p = s.2 p := by
  rw [expPrep_denote_id]
  exact ⟨rfl, rfl⟩

/-- ⚠★★ **…and the prep stage is not empty.**  At `wExp = 2, m = 1` it emits real gates, so §1 and §5
are facts about the phase layer's invisibility rather than about a loop that never runs — the same
control `Unlookup/Workspace.flipStage_denote` needed. -/
theorem expPrep_emits_real_gates :
    2 ≤ ((expPrepBody (.var "wExp") (.lit 400) (.lit 500) (.lit 1)).wires
          [("wExp", 2)] []).length := by decide

/-! ## §6. ★★★★★ THE SAME OBJECT ON THE H-FAITHFUL RAIL — Step 11's first increment

§1 proved the exponent arm is the identity under `Circ.denote`.  That is a statement about a rail, not
about the circuit, and the only way to say so is to exhibit the circuit on a rail that keeps its
content.  `Circ.toBaseCom` is that rail (`GateLangLower.lean:64`): it has arms for `.H`, `.Rz`,
`.measure`, `.cif` and — since the repair recorded in `CircBaseComBridge.lean`'s header — for
`.ctrl (.Rz)`.

★★★ **So §6 is the pair.**  The same term, at the same parameters: erased on `denote`, and lowering to a
`Com.useq` chain of two-branch `Com.meas`es and an `H` on `toBaseCom`.  That is what makes §1 a fact
about the RAIL rather than about the program.

⚠⚠⚠ **CORRECTED after a survey pass — the first version of this paragraph overclaimed, in exactly the
way this development keeps recording.**  It said the density rail "really is carrying structure the basis
rail dropped".  The theorems below support the TERM-level half of that (`isSome`, and a `Com.useq` head)
and **not** the action-level half, and the two come apart here for a reason that matters:

> **At the shipped ordering the corrections act on a `|0⟩`-supported wire, so they are the identity
> CHANNEL as well — see `expPrep_corrections_target_the_pre_H_wire` and the note on it.**

`isSome` says the term lowers.  It does not say the channel acts, and no theorem in §6 says the channel
acts.  Keeping those apart is the whole discipline: the emitted term is genuinely non-trivial, and its
extensional action on the states that actually arise is a separate question with a worse answer.

⚠ What §6 is NOT, restated.  Nothing here computes an amplitude and the QPE interference argument is
untouched.  §6 is the TOTALITY half of the weld, which has to come first — `toBaseCom!` is
`.getD Com.cskip`, so a claim through a `none` is a claim about the identity
(`CircBaseComBridge.comReady_not_sound`).

★ **Where the next increment starts, and it is not here.**  `ProgramAdapters/CircRecordChannel.lean`
already identifies both of this arm's leaves with the objects the repo's density theory is stated about,
by `rfl`: `cphaseC_toBaseCom_scCPhase` (`:106`) and `mzRecord_toBaseCom_record` (`:55`), plus
`mzRecord_ctrl_reset` (`:73`) and `cphaseC_c_eval` (`:116`).  So §6's per-stage `isSome` results are
weaker than what exists at the leaves; what they add is the ∀-parameter COMPOSITION over the two folds.
A follow-up should compose the `scCPhase` identification through `toBaseCom_forRange_foldl` to get a
∀-parameter term identity, which is the first thing on this rail that would not be an `isSome`. -/

/-- A bare `H` lowers.  Local because `toBaseCom_keeps_H` is stated at `off = 0`. -/
theorem h_toBaseCom_isSome (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (q : GExpr) :
    ((Circ.H q).toBaseCom aenv dim env off).isSome = true := rfl

/-- ★ One exponent qubit's correction cascade lowers, at every length. -/
theorem expPrepInner_toBaseCom_isSome (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (hiE recBaseE bE kE : GExpr) :
    ((Circ.forRange "t" (.lit 0) hiE
        (Circ.cphaseC (.add recBaseE (.var "t")) bE kE)).toBaseCom aenv dim env off).isSome
      = true :=
  CircBaseComBridge.toBaseCom_forRange_isSome_of_body dim aenv env off "t" (.lit 0) hiE _
    (fun k => CircBaseComBridge.cphaseC_toBaseCom_isSome dim aenv _ off _ _ _)

/-- **★★★★★ THE PREP STAGE LOWERS — at every width, every environment, every offset.**

The stage `Circ.denote` erases is fully present here.  Every leaf is accounted for: the corrections are
`cphaseC`, whose lowering is the two-branch `Com.meas` with `Rz (-(π/2^k))` on the `|1⟩` branch
(`CircBaseComBridge.cphaseC_toBaseCom`), and the sweep is `H`, which lowers to `BaseUCom.H`. -/
theorem expPrepBody_toBaseCom_isSome (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (wExpE expWireE recBaseE mE : GExpr) :
    ((expPrepBody wExpE expWireE recBaseE mE).toBaseCom aenv dim env off).isSome = true := by
  refine CircBaseComBridge.toBaseCom_forRange_isSome_of_body dim aenv env off "i" (.lit 0) wExpE
    _ (fun i => ?_)
  exact h_toBaseCom_isSome dim aenv _ off _

/-- ★★ **…and the measure stage lowers too**, via `mzRecord`'s two-branch channel. -/
theorem expMeasBody_toBaseCom_isSome (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (wExpE expWireE recBaseE mE : GExpr) :
    ((expMeasBody wExpE expWireE recBaseE mE).toBaseCom aenv dim env off).isSome = true :=
  CircBaseComBridge.toBaseCom_forRange_isSome_of_body dim aenv env off "i" (.lit 0) wExpE _
    (fun i => CircBaseComBridge.mzRecord_toBaseCom_isSome dim aenv _ off _ _)

/-- **★★★★ THE WHOLE MODEXP FOLD LOWERS, given its three factors do.**

The `toBaseCom` analogue of §3's loop rule, and the shape any density-rail claim about the shipped
modexp has to go through. -/
theorem modExpFold_toBaseCom_isSome (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (numMultsE : GExpr) (prep mult meas : Circ)
    (hprep : ∀ m : Nat, (prep.toBaseCom aenv dim
      (("m", (GExpr.lit 0).eval env aenv + m) :: env) off).isSome = true)
    (hmult : ∀ m : Nat, (mult.toBaseCom aenv dim
      (("m", (GExpr.lit 0).eval env aenv + m) :: env) off).isSome = true)
    (hmeas : ∀ m : Nat, (meas.toBaseCom aenv dim
      (("m", (GExpr.lit 0).eval env aenv + m) :: env) off).isSome = true) :
    ((modExpFold numMultsE prep mult meas).toBaseCom aenv dim env off).isSome = true :=
  CircBaseComBridge.toBaseCom_forRange_isSome_of_body dim aenv env off "m" (.lit 0) numMultsE _
    (fun m => CircBaseComBridge.toBaseCom_seq_isSome dim aenv _ off _ _ (hprep m)
      (CircBaseComBridge.toBaseCom_seq_isSome dim aenv _ off _ _ (hmult m) (hmeas m)))

/-- **★★★★★ THE CONTRAST, as one theorem.**

The same term, the same parameters: the identity on `Circ.denote`, and a term that lowers on
`Circ.toBaseCom`.  ⇒ §1 is a fact about the RAIL, not about the exponent arm — and Step 11 is therefore
not a transcription of Steps 4–10 onto another rail but the first work on the only rail that can see the
program's phase content. -/
theorem expPrep_erased_on_denote_but_lowers_on_density (dim : Nat) (aenv : ArrEnv) (env : VarEnv)
    (off : Nat) (wExpE expWireE recBaseE mE : GExpr) (s : DState) :
    Circ.denote env aenv (expPrepBody wExpE expWireE recBaseE mE) s = s
    ∧ ((expPrepBody wExpE expWireE recBaseE mE).toBaseCom aenv dim env off).isSome = true :=
  ⟨expPrep_denote_id env aenv wExpE expWireE recBaseE mE s,
   expPrepBody_toBaseCom_isSome dim aenv env off wExpE expWireE recBaseE mE⟩

/-! ⚠⚠⚠⚠ **A CONTROL WAS RETIRED HERE, because it certified the wrong thing.**

`expPrep_density_is_not_the_identity` stood here and claimed that "the lowered TERM is not `cskip`"
because its image has a `Com.useq` head.  An audit showed the head comes from the FOLD SEED, not from
the body: `toBaseCom`'s `forRange` arm seeds at `some Com.cskip` and steps with `Com.useq acc cell`
(`GateLangLower.lean:126-132`), so **every non-empty loop has a `useq` head whatever its body lowers
to** — including a body that lowered to `cskip`.  It was the repo's recorded "guard oracle restates its
own input" failure mode: right shape, no content.

It is deleted rather than replaced, and the honest position is stated instead:

* what is proved about the prep stage on this rail is `expPrepBody_toBaseCom_isSome` — the term LOWERS,
  ∀ width/env/offset.  That is all.
* a stronger ACTION-level claim is not merely unproved but **false at the shipped ordering** (§6b): the
  corrections fire on a `|0⟩`-supported wire, so the channel is the identity.

So there is nothing here for a control to certify, and inventing one would be worse than saying so. -/

/-! ### §6b. ⚠⚠⚠⚠⚠ AN OWNER-FACING DEFECT: the corrections fire BEFORE the `H`, on `|0⟩`

Found by a survey pass over this module, and it is the sharper form of the plan's own note C-1
(`HANDOFF_GE2021_PLAN.md:393-396`).  The theorem below is the syntactic half — what I can establish —
and the consequence is spelled out under it because it is a PROGRAM defect, not a proof gap.

★ The syntactic fact: in `expPrepBody` the correction fold's target and the `H`'s target are the **same
expression**, `expWire + i`, and the fold comes FIRST in the `Circ.seq`.

⚠ The consequence, which is why it matters: at that point `expWire + i` is `|0⟩`-supported — fresh at
`m = 0`, and reset by the previous group's `mzRecord` at `m > 0`, which is exactly what
`CircRecordChannel.mzRecord_ctrl_reset` (`:73`) proves.  An `Rz θ` on a computational-basis-supported
wire multiplies by a global phase, so as a CHANNEL (`ρ ↦ UρU†`) every correction is the identity —
**on the density rail as well as on the basis rails.**  A semi-classical QFT applies its corrections to
an already-superposed wire; this program applies them to `|0⟩` and then superposes.

⇒ **The exponent arm's phase corrections are dead as shipped, for a different reason on each rail.**
On `denote` because `.Rz` lowers to the identity (§1); on `toBaseCom` because the target is an `Rz`
eigenstate when they fire.  §1 is therefore true but not the whole story, and the density rail does NOT
rescue this arm.

⚠ **NOT REPAIRED HERE.**  Fixing it edits the FROZEN program (reorder to `H` then corrections, and per
the plan's C-3 the angle index `(g−t)+1` is off by one against `ladderAngleAt`, emitting half the
required angle).  That is plan Step 12 — an owner decision, explicitly not to be taken unsolicited.
Recorded as a theorem rather than a comment because a comment is what let the analogous
`comReady`/`CZ` defect survive (`CircBaseComBridge.lean:18-34`). -/

/-- ★★★★★ **REPAIRED 2026-07-31 — the ladder now runs AFTER the kickback, and there is a CLOSING
`H` before the record.**

This theorem previously read `expPrep_corrections_target_the_pre_H_wire` and pinned, by `rfl`, that
the corrections were the FIRST factor — i.e. that they targeted a wire the `H` had not yet
superposed.  Its own docstring recorded the defect and deferred the repair as "plan Step 12 — an
owner decision, explicitly not to be taken unsolicited".  The owner has now taken it.

The ladder, the closing `H` and the record are one stage, `gExpWindowRead`, and it runs after the
multiply — matching this repo's own `SemiClassicalTwoRegIQFT.scStageAt` (`ladder ⨾ H ⨾ measure`). -/
theorem expRead_is_ladder_then_H_then_record (wExpE expWireE recBaseE mE nAE : GExpr) :
    expReadBody wExpE expWireE recBaseE mE nAE
      = Circ.forRange "i" (.lit 0) wExpE
          (Circ.seq
            (Circ.forRange "t" (.mul (.div (.mul mE wExpE) nAE) nAE)
                (.add (.mul mE wExpE) (.var "i"))
              (Circ.cphaseC (.add recBaseE (.var "t")) (.add expWireE (.var "i"))
                (.sub (.add (.mul mE wExpE) (.var "i")) (.var "t"))))
            (Circ.seq (Circ.H (.add expWireE (.var "i")))
              (Circ.mzRecord (.add expWireE (.var "i"))
                (.add (.add recBaseE (.mul mE wExpE)) (.var "i"))))) := rfl

/-- ⚠★★★★★ **THE PREP STAGE NO LONGER CARRIES THE LADDER** — it is the opening `H` alone.

Negative control for the repair: if anyone moves the corrections back into the prep stage this line
fails, because the prep body would stop being a bare `H`-loop. -/
theorem expPrep_is_the_opening_H_only (wExpE expWireE recBaseE mE : GExpr) :
    expPrepBody wExpE expWireE recBaseE mE
      = Circ.forRange "i" (.lit 0) wExpE (Circ.H (.add expWireE (.var "i"))) := rfl

/-- ★★★★★ **THE ANGLE IS NOW CORRECT — validated on a statevector before it was changed.**

The retired docstring recorded a SECOND defect beside the ordering: the angle index `(g − t) + 1`
was off by one against `SemiClassicalTwoRegIQFT.ladderAngleAt`, "emitting half the required angle".

⚠ VALIDATED NUMERICALLY BEFORE THE EDIT, per `diagonal-phases-are-decidable`.
`.recycle_design/validate_scqft_angle.py` compares the semi-classical outcome distribution against
the coherent IQFT at `w = 3,4,5` and four phases:

    angle -(π/2^d)      max deviation 1.3e-15   ← EXACT (the reference convention, now shipped)
    angle -(π/2^(d+1))  max deviation 5.2e-01   ← the retired index; discriminatingly WRONG

so the check is a real control, not a tautology.  ★ The validation also exposed the "direction
mirror" a prior audit suspected: the semi-classical readout is BIT-REVERSED relative to the coherent
IQFT, which is why only the palindromic outcome matched before the reversal was applied.

⚠⚠ **THE PREVIOUS VERSION OF THIS THEOREM WAS A TAUTOLOGY.**  It read
`Circ.cphaseC A B C = Circ.cphaseC A B C` — the two sides were the SAME expression, so it was `rfl` on
`X = X` and would still have elaborated had the angle been changed to anything at all.  It pinned
nothing while claiming to, and it passed `#verify_clean` like a proof.  That is the repo's own
`guard-oracle-must-not-restate-input` failure mode; the replacement below anchors against the SHIPPED
`expReadBody` instead of restating its argument. -/
theorem expRead_angle_index_is_g_minus_t (wExpE expWireE recBaseE mE nAE : GExpr) :
    expReadBody wExpE expWireE recBaseE mE nAE
      = Circ.forRange "i" (.lit 0) wExpE
          (Circ.seq
            (Circ.forRange "t" (.mul (.div (.mul mE wExpE) nAE) nAE) (.add (.mul mE wExpE) (.var "i"))
              (Circ.cphaseC (.add recBaseE (.var "t")) (.add expWireE (.var "i"))
                (.sub (.add (.mul mE wExpE) (.var "i")) (.var "t"))))
            (Circ.seq (Circ.H (.add expWireE (.var "i")))
              (Circ.mzRecord (.add expWireE (.var "i"))
                (.add (.add recBaseE (.mul mE wExpE)) (.var "i"))))) := rfl

/-- ⚠★★★★ **ATTRIBUTABLE CONTROL FOR THE ANGLE ANCHOR.**  The retired index `(g − t) + 1` gives a
    DIFFERENT `Circ`, so the anchor above genuinely pins the angle: had the shipped body still carried
    the `+1`, the `rfl` would have failed.  Written in the same increment as the anchor, per
    `negative-control-must-be-attributable`. -/
theorem expRead_angle_plus_one_is_a_different_circuit (recBaseE expWireE mE wExpE : GExpr) :
    Circ.cphaseC (.add recBaseE (.var "t")) (.add expWireE (.var "i"))
        (.sub (.add (.mul mE wExpE) (.var "i")) (.var "t"))
      ≠ Circ.cphaseC (.add recBaseE (.var "t")) (.add expWireE (.var "i"))
          (.add (.sub (.add (.mul mE wExpE) (.var "i")) (.var "t")) (.lit 1)) := by
  intro h
  exact absurd (Circ.cif.inj h).2 (by simp [Circ.Rz.injEq])

/-- ⚠⚠★★★★★ **AND THE ANGLE BEING RIGHT DOES NOT MAKE THE READ RIGHT.**

`.recycle_design/validate_program_read_two_block.py` shows the shipped `t`-loop lower bound of `0`
makes the read apply CROSS-BLOCK corrections that the reference `scTwoRegIQFT` (per-block ladders,
`SemiClassicalTwoRegIQFT.lean:674-675, :99`) does not:

```
  a=2,b=2   reference 16/16 worstP 1.000000 | FROZEN 10/16 worstP 0.500000 | repaired 16/16 worstP 1.0
  a=2,b=3   reference 32/32 worstP 1.000000 | FROZEN 16/32 worstP 0.500000 | repaired 32/32 worstP 1.0
  a=3,b=2   reference 32/32 worstP 1.000000 | FROZEN 18/32 worstP 0.500000 | repaired 32/32 worstP 1.0
```

worstP `0.5` = NON-DETERMINISTIC, so this WAS a real defect, not an outcome relabelling.

✅ **REPAIRED 2026-07-31.**  The theorem below pins the SHIPPED body, and its `t` lower bound is the
block base `(m·wExp / nA)·nA` — read the term, not this prose.  Kept next to the angle anchor so the two
are never confused: the ANGLE was always correct; the CONTROL RANGE was the defect, and it is fixed. -/
theorem expRead_t_loop_starts_at_the_block_base (wExpE expWireE recBaseE mE nAE : GExpr) :
    expReadBody wExpE expWireE recBaseE mE nAE
      = Circ.forRange "i" (.lit 0) wExpE
          (Circ.seq
            (Circ.forRange "t" (.mul (.div (.mul mE wExpE) nAE) nAE) (.add (.mul mE wExpE) (.var "i"))
              (Circ.cphaseC (.add recBaseE (.var "t")) (.add expWireE (.var "i"))
                (.sub (.add (.mul mE wExpE) (.var "i")) (.var "t"))))
            (Circ.seq (Circ.H (.add expWireE (.var "i")))
              (Circ.mzRecord (.add expWireE (.var "i"))
                (.add (.add recBaseE (.mul mE wExpE)) (.var "i"))))) := rfl

/-- ⚠★★ **…and a paper-order stage would put the `H` first.**  The two orderings are DIFFERENT circuits,
so §6b is a statement about the shipped one and not about `Circ.seq`. -/
theorem expPrep_paper_order_is_a_different_circuit (wExpE expWireE recBaseE mE : GExpr) :
    Circ.seq (Circ.H (.add expWireE (.lit 0)))
        (Circ.cphaseC (.add recBaseE (.lit 0)) (.add expWireE (.lit 0)) (.lit 1))
      ≠ Circ.seq
          (Circ.cphaseC (.add recBaseE (.lit 0)) (.add expWireE (.lit 0)) (.lit 1))
          (Circ.H (.add expWireE (.lit 0))) := by
  intro h
  exact Circ.noConfusion h (fun h1 _ => Circ.noConfusion h1)

/-- ⚠★★★★ **THE NEXT OBLIGATION, named.**  The shipped modexp fold's three factors are un-inlined
`Circ.call`s, and `toBaseCom` is `none` on a `call` — so `modExpFold_toBaseCom_isSome`'s hypotheses are
NOT satisfied by `gModExpRwLoaded` as written.

⇒ **Step 11's first real obligation is INSTANTIATION**: `Circ.instantiate` the program at
`ge2021Gadgets`, then discharge the three `isSome`s on the inlined bodies (for which §6 already supplies
the prep and measure halves — only the multiplication subtree is open).  Recorded as a theorem so the
obligation is visible rather than assumed away; the trap here is loud rather than silent, but
`toBaseCom!`'s `.getD Com.cskip` turns it silent again downstream.

★ **UPDATE 2026-07-31 — the INSTANTIATION obligation is now discharged generically.**
`CircBaseComCongr.beta_call_instantiate_toBaseCom` gives the density-rail β-rule: one
`Circ.instantiate` step turns a call into the callee body with its parameters bound, with no side
conditions.  ⇒ This theorem remains TRUE of the un-instantiated fold and is no longer a dead end. -/
theorem modexp_call_factors_do_not_lower (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    (Circ.call "gExpWindowPrep"
        [.var "wExp", .var "expWire", .var "recBase", .var "m"] MapExpr.idM).toBaseCom aenv dim env off = none
    ∧ (Circ.call "gExpWindowMeasure"
        [.var "wExp", .var "expWire", .var "recBase", .var "m"] MapExpr.idM).toBaseCom aenv dim env off
        = none := by
  refine ⟨rfl, rfl⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.h_toBaseCom_isSome
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.expPrepInner_toBaseCom_isSome
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.expPrepBody_toBaseCom_isSome
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.expMeasBody_toBaseCom_isSome
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.modExpFold_toBaseCom_isSome
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.expPrep_erased_on_denote_but_lowers_on_density
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.expRead_is_ladder_then_H_then_record
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.expPrep_is_the_opening_H_only
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.expRead_angle_index_is_g_minus_t
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.expRead_angle_plus_one_is_a_different_circuit
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.expRead_t_loop_starts_at_the_block_base
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.expPrep_paper_order_is_a_different_circuit
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.modexp_call_factors_do_not_lower
/-! ## §7. ★★★★★ THE DOOR OPENS ON A GE2021 GADGET

§6 is about the exponent arm, which is `cif`/`Rz`/`H` — outside the reversible fragment by construction.
§7 is the other half: GE2021's **arithmetic**, which is exactly what
`CircBaseComGateFragment.straightLine_collapses` was built for.

★ `copyBody` (`Fold/TwoPass` §9) is the address copy — `forRange "i" 0 w (CX …)` — and it is
`rfl`-anchored to the frozen `copyWindowTo` gadget by `copyBody_is_library`.  It is in the fragment, so
its density image collapses to ONE embedded `Gate`.

⇒ This is a density-rail fact about a GE2021 gadget, and membership of the fragment is decidable, so
applying it to another gadget is a `rfl` plus an application.

⚠⚠⚠ **CORRECTED after an audit: it does NOT extend to the ARITHMETIC yet.**  An earlier version of this
paragraph said the pattern "generalises to every arithmetic gadget in the chain".  It does not:
`cuccaroAdder` is `cuccaroMajChain ⨾ cuccaroUmaChainRev` (`GidneyPrograms.lean:482`), whose bodies are
`forRangeH` (`:466`) and `forRangeDown` (`:476`) — both OUTSIDE `straightLine`, and both on the shipped
path under `gRunwayAdd` (`GE2021Paper.lean:135`).  `powerProductRelease` is a second `forRangeDown`
(`:321`).  So what §7 reaches is the address COPY and gadgets shaped like it; the adder and the release
need the two remaining loop arms. -/

/-- **★★★★★ GE2021's ADDRESS COPY HAS A COLLAPSING DENSITY IMAGE**, at every width, base, window index,
environment and offset.

⚠ Scope: this says the lowered CHANNEL is the embedded `Gate`'s channel.  It does not say what that
channel computes — the `Gate`-level content is `copyWindowTo_loads` / `copyWindowTo_involutive`
(`Fold/TwoPass` §10b), and connecting those two is the next step, not this one. -/
theorem copyBody_toBaseCom_collapses (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (env : VarEnv)
    (off w yBase j addrBase : Nat) :
    ∃ g, (GE2021FoldTwoPass.copyBody (.lit w) (.lit yBase) (.lit j) (.lit addrBase)).toGate?
            env aenv = some g
      ∧ BaseCom.c_equiv
          (((GE2021FoldTwoPass.copyBody (.lit w) (.lit yBase) (.lit j) (.lit addrBase)).toBaseCom
            aenv dim env off).getD Com.cskip)
          (Com.embedU (Gate.toUCom dim (gateShift off g))) :=
  CircBaseComGateFragment.straightLine_collapses dim hd aenv _ rfl env off

/-- ★ **Membership of the fragment is a `rfl`** — recorded so the mechanism is visible: `copyBody` is a
`forRange` over a `CX`, and both are in `straightLine`. -/
theorem copyBody_is_in_the_fragment (w yBase j addrBase : Nat) :
    CircBaseComGateFragment.straightLine
      (GE2021FoldTwoPass.copyBody (.lit w) (.lit yBase) (.lit j) (.lit addrBase)) = true := rfl

/-! ### §7b. ★★★★★ WHICH `Gate` — and therefore the PROVED content

`copyBody_toBaseCom_collapses` binds the `Gate` existentially, which is enough to say "the density image
is one embedding" and not enough to use it: a consumer wants the `Gate` that
`copyWindowTo_loads` / `copyWindowTo_involutive` are stated about.

★ Naming it is `toGate_forRange_foldl` plus the same fold comparison `copyBody_toGate` already does for
the TOTAL `Circ.toGate` — and the two are different functions (`Circ.toGate` is lossy-total and takes no
`ArrEnv`; `toGate?` is the honest partial one), so this is a second identification rather than a
restatement. -/

/-- **★★★★★ GE2021's ADDRESS COPY TRANSLATES TO `copyWindowTo` ON THE HONEST RAIL.**

`copyBody_toGate` (§10) is the same fact for `Circ.toGate`; this is the `toGate?` version, which is the
one the density collapse consumes. -/
theorem copyBody_toGate_option (env : VarEnv) (aenv : ArrEnv) (w yBase j addrBase : Nat) :
    (GE2021FoldTwoPass.copyBody (.lit w) (.lit yBase) (.lit j) (.lit addrBase)).toGate? env aenv
      = some (FormalRV.Audit.Gidney2025.RealModexpPerWindow.copyWindowTo w yBase j
          (fun i => addrBase + i)) := by
  simp only [GE2021FoldTwoPass.copyBody]
  rw [CircBaseComGateFragment.toGate_forRange_foldl env aenv "i" (.lit 0) (.lit w) _
    (fun k => Gate.CX (yBase + j * w + (0 + k)) (addrBase + (0 + k))) (fun _ => rfl)]
  congr 1
  simp only [FormalRV.Audit.Gidney2025.RealModexpPerWindow.copyWindowTo, GExpr.eval,
    Nat.zero_add, Nat.sub_zero]

/-- **★★★★★ THE PAYOFF — the density image of GE2021's address copy IS the embedding of the exact
`Gate` whose load/unload behaviour is already proved.**

⇒ `copyWindowTo_loads` (on a clean address zone the copy writes the source verbatim) and
`copyWindowTo_involutive` (re-applying uncopies) are now one `rw` from the H-faithful rail.  That is what
"Steps 4–9's arithmetic can enter the density rail" means concretely, on one gadget.

⚠ Still scope: this identifies the CHANNEL with an embedded unitary.  Turning `Gate.applyNat` facts into
`c_eval` facts additionally needs a `Gate.applyNat` ⇄ `uc_eval (Gate.toUCom …)` bridge; that is a separate
link and is NOT claimed here. -/
theorem copyBody_density_is_the_proved_gate (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv)
    (env : VarEnv) (off w yBase j addrBase : Nat) :
    BaseCom.c_equiv
      (((GE2021FoldTwoPass.copyBody (.lit w) (.lit yBase) (.lit j) (.lit addrBase)).toBaseCom
        aenv dim env off).getD Com.cskip)
      (Com.embedU (Gate.toUCom dim (gateShift off
        (FormalRV.Audit.Gidney2025.RealModexpPerWindow.copyWindowTo w yBase j
          (fun i => addrBase + i))))) :=
  CircBaseComGateFragment.toBaseCom_c_equiv_embedU_toGate dim hd aenv _ rfl env off _
    (copyBody_toGate_option env aenv w yBase j addrBase)

/-! ### §7c. ★★★★★ THE CARRY-RUNWAY ADDER IS IN THE FRAGMENT — after inlining

The audit that found `forRangeH`/`forRangeDown` on the shipped path is answered: both are now in
`straightLine`, so the adder's two halves are reachable.  §7c makes the last step checkable rather than
asserted.

`cuccaroMAJ = CX ⨾ CX ⨾ CCX` and `cuccaroUMA = CCX ⨾ CX ⨾ CX` (`GidneyPrograms.lean:438`, `:442`) — pure
straight-line reversible.  `cuccaroMajChain` wraps the first in a `forRangeH` (`:466`),
`cuccaroUmaChainRev` the second in a `forRangeDown` (`:476`), `cuccaroAdder` is their `seq` (`:482`), and
`gRunwayAdd` is a `forRange` over that (`GE2021Paper.lean:135`).  **Every constructor in that tower is in
the fragment.**

⚠ **Modulo inlining, and that obligation is shared, not new.**  The shipped bodies reach the leaves
through `Circ.call`, which `straightLine` rejects and `toBaseCom` sends to `none` — the same obligation
`modexp_call_factors_do_not_lower` already names for the exponent stages.  The last conjunct below pins
it so "the adder is in the fragment" cannot be read as "the shipped term is".

⚠ `powerProductRelease` (the second `forRangeDown` the audit found) stays OUT, and correctly: its body
contains `H` (`GidneyPrograms.lean:321-323`).  It is the measured power-product release — a phase gadget,
so it belongs on the channel side with the exponent arm, not in the reversible fragment. -/

/-- **★★★★★ THE ADDER'S TOWER IS IN THE FRAGMENT** — leaves, both chain shapes, and their `seq`.

The final conjunct is the honest limit: the UN-inlined `Circ.call` is out, so this is a statement about
the instantiated term. -/
theorem cuccaro_tower_is_in_the_fragment :
    CircBaseComGateFragment.straightLine
        (Circ.seq (Circ.CX (.lit 2) (.lit 1))
          (Circ.seq (Circ.CX (.lit 2) (.lit 0)) (Circ.CCX (.lit 0) (.lit 1) (.lit 2)))) = true
    ∧ CircBaseComGateFragment.straightLine
        (Circ.forRangeH "k" (.lit 0) (.var "n")
          (Circ.seq (Circ.CX (.lit 2) (.lit 1))
            (Circ.seq (Circ.CX (.lit 2) (.lit 0)) (Circ.CCX (.lit 0) (.lit 1) (.lit 2))))) = true
    ∧ CircBaseComGateFragment.straightLine
        (Circ.forRangeDown "k" (.var "n")
          (Circ.seq (Circ.CCX (.lit 0) (.lit 1) (.lit 2))
            (Circ.seq (Circ.CX (.lit 2) (.lit 0)) (Circ.CX (.lit 0) (.lit 1))))) = true
    ∧ CircBaseComGateFragment.straightLine (Circ.call "cuccaroMAJ" [] MapExpr.idM) = false := by
  refine ⟨by decide, rfl, rfl, by decide⟩

/-- ⚠★★ **…and the power-product release stays out, because it is a PHASE gadget.**  Its body contains
`H`, so it belongs with the exponent arm on the channel side.  Recorded so the fragment's boundary is not
mistaken for "everything reversible-looking". -/
theorem power_product_release_is_a_phase_gadget :
    CircBaseComGateFragment.straightLine
      (Circ.forRangeDown "i" (.var "k")
        (Circ.forRange "S" (.lit 1) (.pow (.lit 2) (.var "i"))
          (Circ.H (.add (.add (.var "ppBase") (.var "S")) (.pow (.lit 2) (.var "i")))))) = false :=
  rfl

/-- ⚠★★ **…and the exponent arm is NOT in the fragment**, on both stages.  So §6 and §7 partition the
modexp fold's factors by rail-visibility, and the partition is machine-checked rather than asserted:
the arithmetic collapses to a `Gate`, the exponent arm cannot and needs the channel theory. -/
theorem exponent_arm_is_outside_the_fragment :
    CircBaseComGateFragment.straightLine
      (expPrepBody (.lit 2) (.lit 400) (.lit 500) (.lit 0)) = false
    ∧ CircBaseComGateFragment.straightLine
      (expMeasBody (.lit 2) (.lit 400) (.lit 500) (.lit 0)) = false := by
  refine ⟨rfl, rfl⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.copyBody_toBaseCom_collapses
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.copyBody_toGate_option
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.copyBody_density_is_the_proved_gate
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.copyBody_is_in_the_fragment
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.cuccaro_tower_is_in_the_fragment
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.power_product_release_is_a_phase_gadget
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.exponent_arm_is_outside_the_fragment
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.expPrepBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.expMeasBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.gModExpRwLoaded_is_modExpFold
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.modexp_reads_one_exponent_group
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.modexp_window_index_would_matter
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.denote_seq_H_of_id
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.foldl_congr_step
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.cphaseC_denote
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.expPrepInner_denote
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.expPrep_denote_id
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.expMeas_denote_acts
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.expMeas_loop_is_nonempty
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.modExpFold_preserves_lt
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.group_denote_drops_prep
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.modExpFold_denote_drops_prep
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.exponent_register_untouched_by_prep
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldModExp.expPrep_emits_real_gates

end FormalRV.Shor.ProgramAdapters.GE2021FoldModExp
