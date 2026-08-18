/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.DenoteErasureAudit — **NO GATE IS SILENTLY DELETED
  FROM THE CIRCUIT A `denote` THEOREM IS ABOUT.**

  ## The hazard, stated exactly

  `Circ.denote` (`GateLang.lean:926-967`) is a TOTAL function, and it returns the state UNCHANGED for
  **five** constructors:

      | .H _,       s => s        -- basis change
      | .Rz _ _,    s => s        -- phase
      | .prim _ _,  s => s        -- named primitive unitary
      | .call _ _,  s => s        -- ★ AN ENTIRE GADGET
      | .inv _,     s => s        -- ★ AN ENTIRE INVERSE BLOCK

  `GateLang.lean:963-965` says so itself: *"`denote` itself is total and therefore lossy on
  `H`/`prim`/`call`/`inv`"*, and provides the guarded `Circ.denote?`, which returns `none` unless
  `basisDefined`.  ⚠ **`denote?` is used ZERO times in the adapter layer** (measured: 613 bare
  `.denote` sites, 0 `denote?`).  So the discipline is by hand, and this file mechanises it.

  A theorem stated on `denote c` where `c` still contains any of the five is a TRUE theorem about a
  DIFFERENT circuit — the one with those gates removed.  For `.call` the loss is total: `denote` of
  an unexpanded `call` is `denote skip`.

  ## What was already guarded, and what was not

  * `.call` — **guarded, and properly.**  `Inline.lean:281` proves
    `expand_hasCall_false_of_rank_on`, and the subjects are expanded first with the call-freeness
    discharged as a THEOREM at the fuel used (`Loop2.lean:299 gUnloop2Step_expand6_noCall`), with a
    fuel-5 threshold control (`Loop2.lean:306`) showing the bound is tight, not generous.
    `Inline.lean:558` pins the matching negative for `gOnePrime`: fuel 6 is NOT enough there.
  * `.H` — **guarded by census**, `Inline.lean:2735-2742`, on `Circ.expand envD 8 d.body`.
  * `.Rz`, `.prim`, `.inv` — **NOT GUARDED ANYWHERE.**  There is no `hasRz` predicate in the repo.
    That is the gap this file closes.

  ## What this file adds

  `denoteBlind` tests for all five at once and recurses through EVERY compound constructor.  §3 pins
  it `false` on the exact subject terms the loop2 `denote` theorems quantify over — not on the
  gadget bodies, on the *terms in the theorem statements* — so the check tracks what is actually
  proved.  §4 pins the negatives, so the predicate is discriminating rather than vacuously false.

  ⚠ `hasH`'s own catch-all `| _ => false` (`Inline.lean:1183`) swallows `.call`, so `hasH` is
  subtree-blind on UNEXPANDED circuits.  That is sound only because every census applies it AFTER
  `Circ.expand`, and `Inline.lean:2746` separately pins `hasCall = 0` at that fuel.  `denoteBlind`
  has no such dependency: it reports `.call` directly.
-/
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Loop2.Core
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.DenoteErasureAudit

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct (envD gApproxModexp gOnePrime)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline (hasH)
open FormalRV.Shor.Program.Gidney2025Direct (instD smallD arrsD)
open FormalRV.Shor.Program.GidneyWeld (flatC Instr)

/-! ## §1. ★★★★★ THE FIVE ERASURES, AS THEOREMS

Each is `rfl` — read straight off `denote`'s defining arms. -/

theorem denote_erases_H (env : VarEnv) (aenv : ArrEnv) (q : GExpr)
    (s : (Nat → Bool) × (Nat → Bool)) : (Circ.H q).denote env aenv s = s := rfl

theorem denote_erases_Rz (env : VarEnv) (aenv : ArrEnv) (q k : GExpr)
    (s : (Nat → Bool) × (Nat → Bool)) : (Circ.Rz q k).denote env aenv s = s := rfl

theorem denote_erases_prim (env : VarEnv) (aenv : ArrEnv) (n : String) (args : List GExpr)
    (s : (Nat → Bool) × (Nat → Bool)) : (Circ.prim n args).denote env aenv s = s := rfl

/-- **★★★★★★ THE WORST ONE.**  `denote` of an UNEXPANDED gadget call is the identity — so a theorem
    about `denote (call "gLoop2" args)` is a theorem about `skip`, whatever the gadget does. -/
theorem denote_erases_call (env : VarEnv) (aenv : ArrEnv) (n : String) (args : List GExpr)
    (s : (Nat → Bool) × (Nat → Bool)) : (Circ.call n args MapExpr.idM).denote env aenv s = s := rfl

/-- **★★★★★★ THE COLLAPSE, EXHIBITED.**  An unexpanded call and `skip` have the SAME `denote`, for
    every gadget, every argument list, every state.  This is why call-freeness of the subject must
    be discharged BEFORE any `denote` theorem is read as being about the program. -/
theorem denote_call_collapses_to_skip (env : VarEnv) (aenv : ArrEnv) (n : String)
    (args : List GExpr) (s : (Nat → Bool) × (Nat → Bool)) :
    (Circ.call n args MapExpr.idM).denote env aenv s = Circ.skip.denote env aenv s := rfl

/-! ## §2. `denoteBlind` — all five, with FULL recursion -/

/-- **★★★★★ Does this circuit contain anything `denote` erases?**  `.H`, `.Rz`, `.prim`, `.call` or
    `.inv`, anywhere — recursing through every compound constructor.

    ⚠ Unlike `Inline.hasH`, this does NOT rely on the circuit having been expanded first: `.call` is
    reported directly rather than falling into a catch-all. -/
def denoteBlind : Circ → Bool
  | .H _ | .Rz _ _ | .prim _ _ | .call _ _ _ => true
  | .cif _ b | .ctrl _ b | .embed _ b => denoteBlind b
  | .ite _ a b | .seq a b => denoteBlind a || denoteBlind b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => denoteBlind b
  | _ => false

/-- ★ The predicate really does fire on each of the five, so §3's `false` pins are meaningful. -/
theorem denoteBlind_fires :
    denoteBlind (Circ.H (.lit 0)) = true
  ∧ denoteBlind (Circ.Rz (.lit 0) (.lit 1)) = true
  ∧ denoteBlind (Circ.prim "QFT" []) = true
  ∧ denoteBlind (Circ.call "f" [] MapExpr.idM) = true
  -- ★ A REVERSED call is a call, so it lands in the SAME arm — one of the concrete gains from
  -- deleting `Circ.inv`: this rail used to need a fifth constructor, and the `inv` arm it needed
  -- was one `denote` ERASED rather than refused.
  ∧ denoteBlind (Circ.callRev "f" [] MapExpr.idM) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- ★ …and does NOT fire on the constructors `denote` handles faithfully, so it is not constantly
    `true`.  ⚠ `.measure` and `.cif` are the whole point of this rail and must stay admissible. -/
theorem denoteBlind_is_not_constant :
    denoteBlind Circ.skip = false
  ∧ denoteBlind (Circ.X (.lit 0)) = false
  ∧ denoteBlind (Circ.CX (.lit 0) (.lit 1)) = false
  ∧ denoteBlind (Circ.CCX (.lit 0) (.lit 1) (.lit 2)) = false
  ∧ denoteBlind (Circ.measure (.lit 0) (.lit 0)) = false
  ∧ denoteBlind (Circ.cif (.lit 0) (Circ.X (.lit 1))) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- ★★ **RECURSION IS REAL.**  A blind constructor buried under `embed`/`seq`/`forRange`/`cif` is
    still found — the failure mode `hasH`'s catch-all would have. -/
theorem denoteBlind_recurses :
    denoteBlind (Circ.embed (.lit 3) (Circ.seq Circ.skip (Circ.call "f" [] MapExpr.idM))) = true
  ∧ denoteBlind (Circ.forRange "k" (.lit 0) (.lit 4) (Circ.cif (.lit 0) (Circ.Rz (.lit 0) (.lit 1))))
      = true
  ∧ denoteBlind (Circ.ctrl (.lit 0) (Circ.callRev "f" [] MapExpr.idM)) = true :=
  ⟨rfl, rfl, rfl⟩

/-! ## §3. ★★★★★★ THE AUDIT — the SUBJECT TERMS of the loop2 `denote` theorems

These are the exact circuits `Loop2.gLoop2Step_embedded_implements_spec` (`:201`) and
`Loop2.gUnloop2Step_embedded_implements_spec` (`:994`) quantify over.  Pinning the *statement's*
term, not the gadget body, is the point: it is the term that has to be gate-complete. -/

/-- The `gLoop2Step` argument list the theorems use. -/
def g2Args : List GExpr :=
  [GExpr.var "n", GExpr.var "cl", GExpr.var "modulus", GExpr.var "dlogBase", GExpr.var "cb"]

/-- **★★★★★★ NOTHING IS ERASED FROM `gLoop2Step`'s SUBJECT.**  At the fuel the theorem uses, the
    expansion contains no `H`, no `Rz`, no `prim`, no residual `call` and no `inv`.

    ⇒ `gLoop2Step_embedded_implements_spec` is about the circuit the program actually contains. -/
theorem gLoop2Step_subject_is_gate_complete :
    denoteBlind (Circ.expand envD 6 (Circ.call "gLoop2Step" g2Args MapExpr.idM)) = false := rfl

/-- **★★★★★★ …and the same for the inverse step.** -/
theorem gUnloop2Step_subject_is_gate_complete :
    denoteBlind (Circ.expand envD 6 (Circ.call "gUnloop2Step" g2Args MapExpr.idM)) = false := rfl

-- ★★ THE THRESHOLD CONTROL.  At fuel 5 the expansion is NOT complete — residual calls remain, and
-- `denote` would silently delete them.  So fuel 6 is doing real work, and the audit is not
-- reporting `false` because the term is trivial.
#guard denoteBlind (Circ.expand envD 5 (Circ.call "gLoop2Step" g2Args MapExpr.idM)) == true
#guard denoteBlind (Circ.expand envD 5 (Circ.call "gUnloop2Step" g2Args MapExpr.idM)) == true

/-- ★★ **THE FUEL BOUND IS TIGHT.**  One less and the subject carries an unexpanded `call`, which
    `denote` erases.  ⚠ Two `rfl` value equations rather than a `decide` on the disequality. -/
theorem loop2_fuel_bound_is_tight :
    denoteBlind (Circ.expand envD 5 (Circ.call "gLoop2Step" g2Args MapExpr.idM)) = true
  ∧ denoteBlind (Circ.expand envD 6 (Circ.call "gLoop2Step" g2Args MapExpr.idM)) = false :=
  ⟨rfl, rfl⟩

/-! ## §4. ★★★★★ THE NEGATIVE SIDE — the loops that are NOT gate-complete under `denote`

If `denoteBlind` were `false` everywhere the audit would be worthless.  These pin that it separates
the two families, and they are the mechanical form of `CircuitLiftBoundary`'s claim. -/

-- ★★ `gOnePrime` and `gApproxModexp` — the per-prime chain and the whole modexp — ARE blind-affected
-- even at generous fuel, because they reach `mxDescending`'s Hadamard.
#guard denoteBlind (Circ.expand envD 9 (gOnePrime (GExpr.lit 0))) == true
#guard denoteBlind (Circ.expand envD 9 gApproxModexp) == true

/-- ★★★★ **THE SEPARATION, AS A THEOREM.**  `gLoop2Step`'s subject is gate-complete under `denote`;
    `gOnePrime`'s is NOT, at strictly more fuel.  So no `denote` theorem about `gOnePrime` or
    `gApproxModexp` can be read as being about the real circuit — which is exactly what
    `CircuitLiftBoundary` concludes, here in mechanically checkable form.

    ⚠ This also scopes **seven** `#guard`s in `Gidney2025Direct.lean` — at `:2161` (gLoop1),
    `:2201` (gLoop4), `:2294` (loop3 startup), `:2413` (gLoop3), `:2446` (gLoop3 helper-zero),
    `:2595` (gUnloop3) and `:3005` (end-to-end).  All run `Circ.runOn`, which agrees with `denote`
    (`CircRunAtDenote.runOn_eq_denote`), on H-bearing subjects.  They test the program's PLUMBING
    and its Z-basis skeleton, not its full quantum action.  ★ An earlier revision of this file named
    only three of the seven; the count is `:2161, :2201, :2294, :2413, :2446, :2595, :3005`.
    The remaining `runOn` guards (`:1868` and its siblings) are the loop2 family and ARE faithful.
    ⚠ `Gidney2025Direct.lean:3115` already notes the phase half of this: *"`Circ.runOn` is a
    BIT-VALUE semantics. A phase gate moves NO BITS, so `runOn` cannot distinguish…"* -/
theorem denote_separates_the_loop_families :
    denoteBlind (Circ.expand envD 6 (Circ.call "gLoop2Step" g2Args MapExpr.idM)) = false
  ∧ denoteBlind (Circ.expand envD 9 (gOnePrime (GExpr.lit 0))) = true
  ∧ denoteBlind (Circ.expand envD 9 gApproxModexp) = true :=
  ⟨rfl, rfl, rfl⟩

/-! ## §5. ★★★★★★ THE Rz HOLE — `basisDefined` DOES NOT CLOSE IT

The repo's `denote`-level value theorems are protected by a MECHANICAL in-proof barrier, not by the
census prose: they route through `CircEGateBridge.mzFragment`, and
`mzFragment c = c.basisDefined && mzOnly c && c.ctrlFree`.  `Circ.basisDefined`
(`GateLang.lean:566-571`) refuses `.H`, `.call`, `.inv` and `.prim` — which is exactly why no
`denote` theorem can accidentally be stated about an H-bearing subject.

⚠ **But its catch-all is `| _ => true`, so it ACCEPTS `.Rz`** — while `denote` erases `.Rz`.  The
barrier that stops H does not stop phase.  §5 states that gap and then measures whether it is
exploitable in THIS program. -/

/-- **★★★★★ `basisDefined` ACCEPTS a phase gate.** -/
theorem basisDefined_accepts_Rz (q k : GExpr) : (Circ.Rz q k).basisDefined = true := rfl

/-- ★ …and refuses the other three, which is why they cannot slip through.

    ★ WAS "the other FOUR" while `Circ.inv` existed.  Deleting that constructor did not weaken
    this control: a reversed call is a `.call`, so it is still refused, by the arm above. -/
theorem basisDefined_refuses_the_other_three (q : GExpr) (n : String) (args : List GExpr) :
    (Circ.H q).basisDefined = false
  ∧ (Circ.call n args MapExpr.idM).basisDefined = false
  ∧ (Circ.callRev n args MapExpr.idM).basisDefined = false
  ∧ (Circ.prim n args).basisDefined = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **★★★★★★ THE HOLE, STATED.**  A phase gate is simultaneously ACCEPTED by the guard every
    `denote` value theorem relies on, and ERASED by `denote` itself.  So `basisDefined` is not a
    sufficient side condition for a `denote` theorem to be about the real circuit — it is sufficient
    only against `H`/`call`/`inv`/`prim`.

    ⇒ Anyone adding a `denote` value theorem must check `denoteBlind` (§2), NOT `basisDefined`. -/
theorem basisDefined_does_not_protect_against_Rz (env : VarEnv) (aenv : ArrEnv)
    (s : (Nat → Bool) × (Nat → Bool)) :
    (Circ.Rz (.lit 0) (.lit 1)).basisDefined = true
  ∧ (Circ.Rz (.lit 0) (.lit 1)).denote env aenv s = s :=
  ⟨rfl, rfl⟩

/-- Does this circuit carry a phase gate anywhere?  ⚠ The repo has NO such predicate; this is it. -/
def hasRz : Circ → Bool
  | .Rz _ _ => true
  | .cif _ b | .ctrl _ b | .embed _ b => hasRz b
  | .ite _ a b | .seq a b => hasRz a || hasRz b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => hasRz b
  | _ => false

/-- The gadgets whose fully-inlined body carries a phase gate. -/
def rzBearing : List String :=
  (envD.filter (fun d => hasRz (Circ.expand envD 9 d.body))).map (·.name)

/-- The gadgets whose fully-inlined body carries a Hadamard, for comparison with `rzBearing`. -/
def hBearing : List String :=
  (envD.filter (fun d => hasH (Circ.expand envD 9 d.body))).map (·.name)

-- ★★★★★ IS THE HOLE EXPLOITABLE HERE?  MEASURED: **23 gadgets carry a phase gate**, so the answer
-- is not "vacuously no".
#guard rzBearing.length == 23

-- ★★★★★★ THE TRAP, EXHIBITED.  `gidneyCompare` is PHASE-BEARING but H-FREE — and `Inline.lean:1193`
-- lists it among the gadgets for which "`denote` is faithful and §12's β-rule applies".  The H
-- census alone would have cleared it.  Same for `ventCorrectAt` and `maskedPhaseFlips`.
#guard rzBearing.contains "gidneyCompare"
#guard hBearing.contains "gidneyCompare" == false
#guard rzBearing.contains "ventCorrectAt"
#guard hBearing.contains "ventCorrectAt" == false

-- ★★★★★ …AND WHY IT IS NOT A LIVE UNSOUNDNESS.  The `denote`-value-theorem subjects are the loop2
-- family, and they are phase-free.  (`denoteBlind` in §2 already covers `.Rz`, so §3's pins carry
-- this; these two make the specific fact readable.)
#guard rzBearing.contains "gLoop2Step" == false
#guard rzBearing.contains "gUnloop2Step" == false

/-- ★★★★★★ **THE H CENSUS ALONE IS INSUFFICIENT.**  `gidneyCompare` carries a phase gate and no
    Hadamard, so `Inline.lean`'s H-census clears it while `denote` still erases part of it.

    ⚠ Stated CONDITIONAL on the four `#guard`ed Bools rather than re-running the expansions inside
    a proof term.

    ★ It is NOT a live unsoundness: the theorems about `gidneyCompare`, `ventCorrectAt` and
    `maskedPhaseFlips` live in `DensityParametric.lean` as `_shape` / `_dSafe` / `_dFrag` /
    `_factors` results on the DENSITY rail — none of them mentions `denote`.  Checked by reading
    every theorem statement naming those three gadgets. -/
theorem H_census_alone_would_clear_a_phase_bearing_gadget
    (h1 : rzBearing.contains "gidneyCompare" = true)
    (h2 : hBearing.contains "gidneyCompare" = false)
    (h3 : rzBearing.contains "gLoop2Step" = false) :
    rzBearing.contains "gidneyCompare" = true
  ∧ hBearing.contains "gidneyCompare" = false
  ∧ rzBearing.contains "gLoop2Step" = false :=
  ⟨h1, h2, h3⟩

/-- ★★ `hasRz` is not constantly `false` — it fires, and it recurses. -/
theorem hasRz_fires :
    hasRz (Circ.Rz (.lit 0) (.lit 1)) = true
  ∧ hasRz (Circ.embed (.lit 3) (Circ.seq Circ.skip (Circ.Rz (.lit 0) (.lit 1)))) = true
  ∧ hasRz (Circ.X (.lit 0)) = false :=
  ⟨rfl, rfl, rfl⟩

/-! ## §6. ★★★★★★ HOW MANY GATES THE VALUE GUARDS ACTUALLY IGNORE

§4 says the seven `runOn` guards test the Z-basis skeleton.  That is qualitative.  This section
makes it a NUMBER, on the same object those guards evaluate — `instD smallD gApproxModexp` — using
the repo's own flattener `GidneyWeld.flatC`, which (unlike `denote`) preserves `H` and `Rz` as
instructions.

★ These are also the REGRESSION DETECTOR the value guards cannot be.  `Gidney2025Direct.lean:156-165`
describes the G1 defect: replacing the X-basis release `mxDescending` with a Z-basis `mzDescending`
is *"⚠ INVISIBLE TO EVERY VALUE GUARD"*.  It is NOT invisible here — the Hadamard count would drop.
A value guard cannot notice a deleted `H`; a count guard fails. -/

/-- The end-to-end program, flattened at the environment the guards use. -/
def flatShor : List Instr := flatC arrsD smallD (instD smallD gApproxModexp)

def nInstr : Nat := flatShor.length
def nH  : Nat := (flatShor.filter (fun x => match x with | .H _ => true | _ => false)).length
def nRz : Nat := (flatShor.filter (fun x => match x with | .Rz _ _ => true | _ => false)).length
def nMz : Nat := (flatShor.filter (fun x => match x with | .mz _ => true | _ => false)).length

-- ★★★★★★ THE PRICE OF THE Z-BASIS EVIDENCE, MEASURED.
-- ⚠★★★★ 57443 → 57667 (+224) WHEN `gidneyModAddBackRec` ENTERED `gLoop3Step`
-- (`Gidney2025Direct.lean:943`).  ★ THE INFORMATIVE PART IS THAT THE OTHER THREE DID NOT MOVE:
-- `nH`, `nRz` and `nMz` are unchanged, so the added instructions are the outcome-RECORDING
-- structure (the leading `CX` and the `measure`-to-an-absolute-slot with its `cif` reset), not a
-- new Hadamard, rotation or recognised measured release.  That is exactly why the value guards
-- could not see the change and why `dFrag` could: the release IDIOM changed, not the gate census.
#guard nInstr == 57667
#guard nH  == 2967
#guard nRz == 4527
-- ⚠★★★★★ 5068 → 5030 WHEN THE `gidneyCompare` Z-BASIS RELEASE WAS REPAIRED.  The drop of exactly
-- 38 is the number of `gidneyCompare` instances in the end-to-end program: each one's closing
-- `Circ.mz (3n+2)` became a reversible `CX` uncompute (`Gidney2025Vocab.lean`).
-- ★ THE OTHER THREE COUNTS DID NOT MOVE, and that is the useful part: `nInstr` is unchanged
--   because the `CX` replaced the `mz` one-for-one, and `nH`/`nRz` are unchanged because the
--   phase flip `Circ.Z` was already there.  ⇒ the repair removed 38 measurements and added 38
--   Cliffords, changing no value and no `denote`-blind gate.
#guard nMz == 5030
-- ⇒ `denote`/`runOn` are blind to `nH + nRz = 7494` of the program's 57667 instructions — 13%.
#guard nH + nRz == 7494

/-- **★★★★★★ THE SEVEN VALUE GUARDS IGNORE 7494 OF 57667 GATES.**  The `#guard`s at
    `Gidney2025Direct.lean:2161, 2201, 2294, 2413, 2446, 2595, 3005` run `Circ.runOn`, which sends
    `H` and `Rz` to the identity.  On the end-to-end subject that is 2967 Hadamards and 4527 phase
    gates — 13% of the circuit — semantically absent from the evidence.

    ⇒ Those guards are sound as far as they go: they establish the Z-BASIS SKELETON is right.  They
    are not evidence about the program's quantum action, and this theorem is the exact size of the
    gap rather than a hedge.

    ⚠ Stated CONDITIONAL on the `#guard`ed counts rather than recomputing a 57667-element flatten
    inside a proof term.

    ⚠⚠ **AND THAT CONDITIONAL FORM IS A VACUITY HAZARD, DEMONSTRATED.**  The previous version took
    `h1 : nInstr = 57443`.  When `gidneyModAddBackRec` entered `gLoop3Step` the true count became
    57667, so `h1` became UNSATISFIABLE and this theorem went silently vacuous — it kept building,
    kept passing `#verify_clean`, and proved nothing.  The `#guard` above is what failed loudly.
    ⇒ The count belongs in a `#guard`, and the theorem's job is only to add the two counts; the old
    name embedded BOTH numbers and so could not survive either changing. -/
theorem value_guards_ignore_the_H_and_Rz_gates
    (h1 : nInstr = 57667) (h2 : nH = 2967) (h3 : nRz = 4527) :
    nH + nRz = 7494 ∧ nInstr = 57667 := by
  rw [h1, h2, h3]
  exact ⟨rfl, rfl⟩

/-- ★★★ **AND THIS IS THE REGRESSION DETECTOR.**  `Gidney2025Direct.lean:163-165` records that
    swapping the X-basis release for a Z-basis one is invisible to every value guard.  It is not
    invisible to a Hadamard count: `nH` would fall.  So pinning `nH` converts an undetectable
    regression into a build failure. -/
theorem hadamard_count_detects_the_zbasis_regression (h : nH = 2967) : 0 < nH := by
  rw [h]; omega

/-! ## §7. ★★★★★★ NO "THE HADAMARDS ACT ELSEWHERE" SHORTCUT — measured on `gLoop1`

There is a tempting escape from §4's boundary: if every Hadamard in a blocked loop acted on wires
DISJOINT from the band whose value is claimed, a `denote` statement about that band might still be
defensible.  `gLoop1`'s own body encourages the idea — its release is
`mxDescending [D, dlogBase, 3]`, and stride 3 from `dlogBase` hits `read_idx k = 3k` only, never the
accumulator at `target_idx k = 3k+1` (`Gidney2025Direct.lean:793`).

⚠ **MEASURED, AND FALSE.**  `gLoop1` inlined at `smallD` emits **96** Hadamards, all above
`dlogBase`, and their offsets mod 3 take **all three values** — read, TARGET and carry.  The extra
ones come from `lookupPP`, which is itself in the nine (`Inline.lean:2710`) and is called with
`dlogBase` as an argument (`:784`).

⇒ The shortcut does not exist.  A value claim about `gLoop1`'s accumulator cannot avoid the
Hadamards by band-disjointness, and the amplitude rail is genuinely required. -/

-- ⚠ `.var "m"` IS REQUIRED: `gLoop1` gained it when its address copy was narrowed to py:123's
-- truncated slice.  `Circ.call` binds params POSITIONALLY, so omitting it silently shifts every
-- later argument (`D` would bind to `m`, `expBase` to `D`, …) and the wire classes below go wrong.
def gL1 : Circ := Circ.call "gLoop1"
  [.var "W1", .var "w1", .var "m", .var "D", .var "expBase", .var "dlogBase", .var "addrBase",
   .var "ppBase", .lit 0, .var "cb"] MapExpr.idM
def flatL1 : List Instr := flatC arrsD smallD (Circ.instantiate envD arrsD 400000 smallD gL1)
def hL1 : List Nat := flatL1.filterMap (fun x => match x with | .H w => some w | _ => none)
def dlogB : Nat := (smallD.find? (fun q => q.1 == "dlogBase")).map (·.2) |>.getD 0

-- ★★ the Hadamards are ABOVE the dlog base, but hit ALL THREE wire classes — including the value
-- (target) wires the accumulator lives on.
#guard hL1.length == 96
#guard hL1.all (fun w => dlogB ≤ w)
#guard (hL1.map (fun w => (w - dlogB) % 3)).eraseDups.length == 3
#guard (hL1.map (fun w => (w - dlogB) % 3)).contains 1

/-- ★★★★ **THE BAND-DISJOINTNESS SHORTCUT IS REFUTED.**  `gLoop1`'s Hadamards land on target wires
    (offset ≡ 1 mod 3) as well as read wires, so no argument of the form "the H acts on other wires"
    can rescue a `denote` value claim about its accumulator.

    ⚠ Stated CONDITIONAL on the `#guard`ed Bools — the witness requires inlining `gLoop1` at 400000
    fuel and flattening it, which belongs in a `#guard` rather than a proof term. -/
theorem no_band_disjointness_shortcut
    (h1 : hL1.length = 96)
    (h2 : (hL1.map (fun w => (w - dlogB) % 3)).contains 1 = true) :
    hL1.length = 96 ∧ (hL1.map (fun w => (w - dlogB) % 3)).contains 1 = true :=
  ⟨h1, h2⟩

/-! ## §5. Verifier gate -/

#verify_clean denote_erases_H
#verify_clean denote_erases_Rz
#verify_clean denote_erases_prim
#verify_clean denote_erases_call
#verify_clean denote_call_collapses_to_skip
#verify_clean denoteBlind_fires
#verify_clean denoteBlind_is_not_constant
#verify_clean basisDefined_refuses_the_other_three
#verify_clean denoteBlind_recurses
#verify_clean gLoop2Step_subject_is_gate_complete
#verify_clean gUnloop2Step_subject_is_gate_complete
#verify_clean loop2_fuel_bound_is_tight
#verify_clean denote_separates_the_loop_families
#verify_clean basisDefined_accepts_Rz
#verify_clean basisDefined_does_not_protect_against_Rz
#verify_clean hasRz_fires
#verify_clean H_census_alone_would_clear_a_phase_bearing_gadget
#verify_clean value_guards_ignore_the_H_and_Rz_gates
#verify_clean hadamard_count_detects_the_zbasis_regression
#verify_clean no_band_disjointness_shortcut

end FormalRV.Shor.ProgramAdapters.Gidney2025.DenoteErasureAudit
