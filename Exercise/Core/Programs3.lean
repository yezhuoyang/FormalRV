/-
  Exercise.Core.Programs3 — THE RE-PORT: all five programs in the CORRECTED surface.
  ═══════════════════════════════════════════════════════════════════════════════════════════════
  Lane: PORT (re-run).  `Exercise/Core/Programs2.lean` ported the five against the surface as it
  stood BEFORE the three corrections, and three of its results were REFUTATIONS OF THE SURFACE:
  Grover needed a loop lower bound, Lookup needed the compile-time `if` to actually fold, Shor
  needed an opaque call.  The FIX lane changed the surface.  This file re-ports on top of that and
  does NOT re-derive anything: `nSeq`, `expandTag`, `desugarD`, `refC`, `progMaps`, `progGadgets`,
  `swapG2`, `measurePhaseG`, `oblCounts` are all consumed from `Programs2`.

  ⚠ WHICH OBJECT IS ON THE RIGHT-HAND SIDE, AND WHY (the brief's warning, taken literally).
  The frozen programs are held at GADGET level: four of the five are, syntactically, a `Circ.call`
  or contain one, and `Programs2.frozen_*_has_a_call` pins that.  An INLINING elaborator can never
  equal such a term, and `elabCore_inFragmentNoCall` had already proved it.  So there are exactly
  TWO honest comparisons, and every theorem below says which one it is making:

    (H) HELD — against the FROZEN TERM ITSELF, with the callee left un-expanded on BOTH sides.
        Available since FIX 3.  This is the strongest available statement and it needs no
        normaliser at all: `elabCirc … = .ok Exercise.Programs.<p>`, on the nose.
    (R) RESOLVED — against `refF genv fuel <p>`, the frozen program AFTER the FROZEN language's
        own gadget resolution and the 18 → 11 constructor map.  This is the comparison that
        exercises the surface's gadget library, its wire maps and its loop bounds.

  A program that reaches (H) has been ported as a PROGRAM; a program that reaches (R) has been
  ported as a PROGRAM *and* a LIBRARY.  Neither subsumes the other and both are reported.

  ★ THE FOURTH NORMALISER (§1).  `Programs2.refC` = `desugarD ∘ expandTag` cannot resolve a
  RECURSIVE gadget: `expandTag` never looks at an `ite` guard, so `unaryQROMSeg` re-expands through
  its own base case until the fuel runs out.  `refF` = `desugarD ∘ expandFold` adds exactly one
  arm — fold an `ite` whose guard is CLOSED — which is
    * what the frozen language's own `Circ.instantiate` does (`GateLang.lean:1253-1255`), and
    * what FIX 2 made the surface do (`SPred.decide?`).
  It is a `Circ → Circ` transformation, so it adds no semantics and no rail; `closedP_eval` proves
  the folded branch is the taken branch in EVERY environment, which is the same standard
  `SPred.decide?_eval` meets on the surface side.  Where no guard is closed `refF` IS `refC`
  (`refF_is_refC_on_dj`), so nothing that already held is being restated against a weaker object.

  SCORECARD — every line is a theorem in THIS file (Programs2's own scorecard is unchanged):

    §2  GROVER     PORTS EXACTLY (R).   `grover_is_the_frozen_circuit`      — was REFUTED [FIX 1]
                   The `lo = 1` loop of `andChain` is emitted verbatim; the `inv`-uncompute of the
                   AND chain matches `Circ.reverse` including its `(lo+hi)-1-v` index mirror; the
                   `n = 2` edge stays an `ite` because its guard is NOT closed.
    §3  LOOKUP     PORTS EXACTLY (H).   `lookup_frozen_program_is_expressible`          [FIX 3]
                   PORTS EXACTLY (R) at every LITERAL window depth 0/1/2 —
                   `lookup_resolved_at_depth_two` etc.                                  [FIX 2]
                   ⚠ NOT at symbolic depth, and that is CORRECT, not a gap: `unaryQROMSeg[d]` has
                   no finite unrolling.  Both roads fail there, loudly and identically.
    §4  SHOR       ALL FOUR STAGES PORT (R).  ★ 2026-08-14: stage 2 is no longer refuted.
                   `Circ.call` carries a `MapExpr` PLACEMENT FIELD, so an OPAQUE call is placed by
                   composing maps and `wireShiftC` composes an `embed`'s offset onto it instead of
                   dropping it.  `shor_is_the_frozen_circuit` therefore constrains stage 2, and
                   `surfShor_placement_is_load_bearing` proves it does.
                   ⚠ THE COMPARISON IS (R), NOT (H), AND THAT IS STATED IN §4d:
                   `no_surface_program_is_the_frozen_stage_two` IS STILL TRUE AND STILL PROVED —
                   the surface still cannot emit `Circ.embed`, so it cannot equal the UNRESOLVED
                   frozen term.  What it now equals is `desugarD frozenShorStage2`, i.e. that term
                   after the FROZEN language's own embed resolution — and that resolution no longer
                   loses the placement, which is exactly what changed.
    §5  DJ         unchanged — PORTS EXACTLY (R), `Programs2.dj_is_the_frozen_circuit`.
        MEASADDER  unchanged — (H) exactly, (R) up to `seq`-association.
-/
import Exercise.Core.Programs2
import FormalRV.Shor.Program.Gadgets

namespace Exercise.Core.Programs3

open FormalRV.Shor.Program.GateLang
open Exercise.Core
open Exercise.Core.Programs2

set_option autoImplicit false
set_option relaxedAutoImplicit false

private def V (s : String) : GExpr := .var s
private def L (n : Nat) : GExpr := .lit n

/-! ## §1. `refF` — `refC` plus the ONE arm that resolves a recursive gadget -/

/-- Is every expression in a FROZEN predicate structurally closed?  The `GPred` twin of
    `SPred.closed`; `closedE` is reused verbatim, so the two roads answer the same question. -/
def closedP : GPred → Bool
  | .testBit c n => closedE c && closedE n
  | .isZero e    => closedE e
  | .nonzero e   => closedE e

/-- **A closed frozen predicate means the same thing in every environment** — so folding its `ite`
    at elaboration cannot change the program at any instantiation.  This is the obligation
    `SPred.decide?_eval` discharges on the surface side, discharged again on the frozen side, and
    it is why `expandFold` is a normaliser rather than a guess. -/
theorem closedP_eval : ∀ (p : GPred), closedP p = true →
    ∀ (env : VarEnv) (aenv : ArrEnv), p.eval env aenv = p.eval [] [] := by
  intro p
  cases p with
  | testBit c n =>
      intro h env aenv
      simp only [closedP, Bool.and_eq_true] at h
      simp only [GPred.eval, closedE_eval c h.1 env aenv, closedE_eval n h.2 env aenv]
  | isZero e =>
      intro h env aenv
      simp only [closedP] at h
      simp only [GPred.eval, closedE_eval e h env aenv]
  | nonzero e =>
      intro h env aenv
      simp only [closedP] at h
      simp only [GPred.eval, closedE_eval e h env aenv]

/-- **`expandTag` + FOLD A CLOSED GUARD.**  Identical to `Programs2.expandTag` in every arm but
    `.ite`, where a guard that is closed selects ONE branch and the other is dropped.

    ⚠ WITHOUT THIS ARM A RECURSIVE GADGET CANNOT BE RESOLVED AT ALL.  `unaryQROMSeg`'s body is
    `ite (d ≠ 0) (… two self-calls …) (…)`; `expandTag` expands both arms unconditionally, so the
    base case is re-expanded as a node and the term doubles at every step until the fuel runs out.
    That is the SAME defect FIX 2 removed from the surface (`Elab.inlineS` used to do exactly
    this), and it is fixed here the same way and with the same soundness argument. -/
def expandFold (genv : GadgetEnv) : Nat → Nat → Circ → Circ
  | 0,      _, c => c
  | fuel+1, d, c =>
    match c with
    | .call n args m =>
        match genv.find n with
        | some g =>
            let body := tagLoops [] (depthTag (d+1)) (g.body.substE (g.params.zip args))
            expandFold genv fuel (d+1)
              (if m.isId then body else (Circ.place m body).getD (.call n args m))
        | none   => .call n args m
    | .ite p a b =>
        if closedP p then
          (if p.eval [] [] then expandFold genv fuel d a else expandFold genv fuel d b)
        else .ite p (expandFold genv fuel d a) (expandFold genv fuel d b)
    | .seq a b     => .seq (expandFold genv fuel d a) (expandFold genv fuel d b)
    | .ctrl c b    => .ctrl c (expandFold genv fuel d b)
    | .cif c b     => .cif c (expandFold genv fuel d b)
    | .embed o b   => .embed o (expandFold genv fuel d b)
    | .inv b       => .inv (expandFold genv fuel d b)
    | .forRange v lo hi b  => .forRange v lo hi (expandFold genv fuel d b)
    | .forRangeH v lo hi b => .forRangeH v lo hi (expandFold genv fuel d b)
    | .forRangeDown v hi b => .forRangeDown v hi (expandFold genv fuel d b)
    | c            => c

/-- The reference lowering of a frozen program: resolve its gadgets (folding closed guards), then
    expand the constructors LANGUAGE.md §2 deletes.  The (R) right-hand side of this file. -/
def refF (genv : GadgetEnv) (fuel : Nat) (c : Circ) : Circ := desugarD (expandFold genv fuel 0 c)

/-- ⚠ ATTRIBUTABLE: on a program with NO closed guard, `refF` and `refC` are the SAME TERM — so
    the new arm is not quietly doing other work, and `Programs2`'s results are not being restated
    against a different object.  (`djOracle`'s guard is `testBit a i`: both `a` and `i` are
    variables, so nothing folds.) -/
theorem refF_is_refC_on_dj :
    refF Exercise.Oracles.exerciseGadgets 64 Exercise.Programs.dj
      = refC Exercise.Oracles.exerciseGadgets 64 Exercise.Programs.dj := rfl

/-- …and DJ therefore still ports EXACTLY against the new right-hand side. -/
theorem dj_is_the_frozen_circuit_refF :
    elabCirc progGadgets progMaps djWidth surfDJ
      = .ok (refF Exercise.Oracles.exerciseGadgets 64 Exercise.Programs.dj) := rfl

/-! ## §2. GROVER — PORTS EXACTLY (R).  The `lo` obstruction is gone and the whole program follows.

`Programs2` §6 could only pin the loop SHAPE (`surface_emits_the_grover_loop`), because
`groverOracle`, `groverDiffusion` and `mcz` were unported.  They are ported here, so the claim is
now about `Exercise.Programs.grover` itself.

THREE things had to line up, and each is a separate consequence of FIX 1:
  * `andChain`'s loop is `forRange "j" 1 (n-2)` — LOWER BOUND 1, previously unstatable;
  * `mcz` uncomputes that chain with `Circ.inv`, whose resolution is `Circ.reverse`, whose loop
    index mirror is `(lo + hi) - 1 - v` — a term the surface could not write before either;
  * the `n = 2` edge is an `ite` whose guard `nonzero (n-2)` is NOT closed, so FIX 2 correctly
    KEEPS it and elaborates both arms.  The frozen `desugarD` keeps it too.  Both roads agree
    because both refuse to guess, not because both guessed the same way. -/

/-- `gadget andChain[anc + (n-2)](n, anc)` — the AND chain, with the LOWER BOUND 1 that made this
    gadget unexpressible before FIX 1. -/
def andChainG : SGadgetDef :=
  { name := "andChain", params := ["n","anc"], width := .add (V "anc") (.sub (V "n") (L 2))
  , doc := "conjunction of wires [0,n−1) into ancillas [anc, anc+n−2) — `for 1 <= j < n-2`"
  , body := SCirc.CCX (L 0) (L 1) (V "anc")
          ⨟ .for_ "j" (L 1) (.sub (V "n") (L 2))
              (SCirc.CCX (.add (V "j") (L 1))
                         (.sub (.add (V "anc") (V "j")) (L 1))
                         (.add (V "anc") (V "j"))) }

/-- `gadget mcz[(anc+n)-2](n, anc)` — the (n−1)-controlled Z.  The uncompute is `SCirc.revC`, which
    at a call site flips the deferred-reversal marker and lets the inliner do `reverse ∘ inline`. -/
def mczG : SGadgetDef :=
  { name := "mcz", params := ["n","anc"], width := .sub (.add (V "anc") (V "n")) (L 2)
  , doc := "(n−1)-controlled Z on [0,n) — AND chain, one ctrl-Z, chain uncomputed by `inv`"
  , body := .ite (.nonzero (.sub (V "n") (L 2)))
      ( .callG "andChain" [V "n", V "anc"] idM
      ⨟ .ctrl (.sub (.add (V "anc") (V "n")) (L 3)) (SCirc.Z (.sub (V "n") (L 1)))
      ⨟ SCirc.revC (.callG "andChain" [V "n", V "anc"] idM) )
      (SCirc.CZ (L 0) (L 1)) }

/-- `gadget groverOracle[…](n, s, anc)` — X-mask, multi-controlled Z, unmask. -/
def groverOracleG : SGadgetDef :=
  { name := "groverOracle", params := ["n","s","anc"]
  , width := .sub (.add (V "anc") (V "n")) (L 2)
  , doc := "U_s|x⟩ = (−1)^[x=s]|x⟩ — the mask is a compile-time `if` on `testBit s i`"
  , body := .for_ "i" (L 0) (V "n") (.ite (.testBit (V "s") (V "i")) .skip (SCirc.X (V "i")))
          ⨟ .callG "mcz" [V "n", V "anc"] idM
          ⨟ .for_ "i" (L 0) (V "n") (.ite (.testBit (V "s") (V "i")) .skip (SCirc.X (V "i"))) }

/-- The diffusion — INLINE in the frozen program (it is a `Circ` definition, not a gadget), so it
    is inline here too: a gadget call would change the inline depth and rename the binders. -/
def surfGroverDiffusion : SCirc :=
    .for_ "i" (L 0) (V "n") (SCirc.H (V "i"))
  ⨟ .for_ "i" (L 0) (V "n") (SCirc.X (V "i"))
  ⨟ .callG "mcz" [V "n", V "anc"] idM
  ⨟ .for_ "i" (L 0) (V "n") (SCirc.X (V "i"))
  ⨟ .for_ "i" (L 0) (V "n") (SCirc.H (V "i"))

/-- Grover in the minimal surface. -/
def surfGrover : SCirc :=
    .for_ "i" (L 0) (V "n") (SCirc.H (V "i"))
  ⨟ .for_ "t" (L 0) (V "k")
      (.callG "groverOracle" [V "n", V "s", V "anc"] idM ⨟ surfGroverDiffusion)
  ⨟ .for_ "i" (L 0) (V "n") (SCirc.mzRecord (V "i") (.add (V "rec") (V "i")))

/-- The gadget library Grover needs, on top of `Programs2.progGadgets`. -/
def groverGadgets : SGadgetEnv := progGadgets ++ [andChainG, mczG, groverOracleG]

/-- Top-level width: inputs [0,n), ancillas, records [rec, rec+n). -/
def groverWidth : GExpr := .add (V "rec") (V "n")

/-- ★★★ **THE DECISIVE THEOREM FOR GROVER.**  The surface program elaborates to EXACTLY the frozen
    `Exercise.Programs.grover` with its four gadgets resolved and its derived constructors expanded.
    No `nSeq`: inlining a chain into a chain re-associates identically on both roads here, because
    `Exercise.Oracles`'s bodies are right-nested (the shipped `gidneyGadgets` are not, which is why
    `measAdder` needs `nSeq` and this does not). -/
theorem grover_is_the_frozen_circuit :
    elabCirc groverGadgets progMaps groverWidth surfGrover
      = .ok (refF Exercise.Oracles.exerciseGadgets 64 Exercise.Programs.grover) := rfl

/-- ⚠ ATTRIBUTABLE — the port really does hinge on FIX 1.  The SAME program with `andChain`'s lower
    bound moved to 0 is a DIFFERENT circuit, and `Programs2.zeroLo` is the one-field probe that
    separates them.  So `grover_is_the_frozen_circuit` is not an equality that would have held
    anyway. -/
def andChainG_lo0 : SGadgetDef :=
  { name := "andChain", params := ["n","anc"], width := .add (V "anc") (.sub (V "n") (L 2))
  , doc := "⚠ NEGATIVE CONTROL — `andChain` with the lower bound moved to 0"
  , body := SCirc.CCX (L 0) (L 1) (V "anc")
          ⨟ .for_ "j" (L 0) (.sub (V "n") (L 2))
              (SCirc.CCX (.add (V "j") (L 1))
                         (.sub (.add (V "anc") (V "j")) (L 1))
                         (.add (V "anc") (V "j"))) }

theorem grover_at_lo_zero_is_not_the_frozen_circuit :
    elabCirc (progGadgets ++ [andChainG_lo0, mczG, groverOracleG]) progMaps groverWidth surfGrover
      ≠ (.ok (refF Exercise.Oracles.exerciseGadgets 64 Exercise.Programs.grover)
          : Except ElabErr Circ) := by
  intro h
  have hl : Except.map zeroLo
      (elabCirc (progGadgets ++ [andChainG_lo0, mczG, groverOracleG]) progMaps groverWidth
        surfGrover) = .ok true := rfl
  have hr : Except.map zeroLo
      (.ok (refF Exercise.Oracles.exerciseGadgets 64 Exercise.Programs.grover)
        : Except ElabErr Circ) = .ok false := rfl
  have h2 := congrArg (Except.map zeroLo) h
  rw [hl, hr] at h2
  exact absurd h2 (by simp)

/-- …and the elaborated Grover is in the ten-constructor fragment (no held call anywhere) and
    satisfies `Circ.classicalOK`. -/
theorem grover_elab_inFragmentNoCall :
    (elabCirc groverGadgets progMaps groverWidth surfGrover).map inFragmentNoCall
      = .ok true := rfl

theorem grover_elab_classicalOK :
    (elabCirc groverGadgets progMaps groverWidth surfGrover).map Circ.classicalOK
      = .ok true := rfl

/-- Count the compile-time branches a term still carries. -/
def iteCount : Circ → Nat
  | .ite _ a b            => 1 + iteCount a + iteCount b
  | .seq a b              => iteCount a + iteCount b
  | .ctrl _ b | .cif _ b | .inv b | .embed _ b => iteCount b
  | .forRange _ _ _ b     => iteCount b
  | .forRangeH _ _ _ b    => iteCount b
  | .forRangeDown _ _ b   => iteCount b
  | _                     => 0

/-- `#eval`-only probe used to CALIBRATE the pinned counts below (the pins are `rfl` theorems; this
    is how their numbers were obtained rather than guessed). -/
def iteCountOf (r : Except ElabErr Circ) : Nat := match r with | .ok c => iteCount c | .error _ => 0

/-- ⚠ AND THE `ite`s SURVIVE — the `n = 2` edge and the two `testBit s i` masks are NOT resolved,
    because their guards mention the parameters `n` and `s`.  That is FIX 2's honest half: the
    elaborator KEEPS the branch rather than guessing one, and the frozen `desugarD` keeps it too.
    Counted on the ELABORATED term, so it is a fact about the output and not about the source. -/
theorem grover_keeps_its_compile_time_branches :
    (elabCirc groverGadgets progMaps groverWidth surfGrover).map iteCount = .ok 4 := rfl

/-- The obligation ledger for Grover: FOUR call sites (`groverOracle`, two `mcz`, and `andChain`
    twice — the forward chain and its `inv`), SEVEN injectivity discharges (`id` is affine with
    coefficient 1) and FIFTY residual, every one of them a `fits` or a `localWire` needing a
    LITERAL width, which no real program has.  Same shape as `Programs2.measAdder_obligation_counts`
    and pinned so a later change to the checker cannot move it silently. -/
theorem grover_obligation_counts :
    (elabProgram groverGadgets progMaps groverWidth surfGrover).map
        (fun r => (r.residual.length, r.discharged.length, r.held.length))
      = .ok (50, 7, 0) := rfl

/-- …and the breakdown: ZERO injectivity residual — the one mechanism that is decidable fires on
    every call site — with the rest split `fits` / `localWire`. -/
theorem grover_residual_breakdown :
    (elabProgram groverGadgets progMaps groverWidth surfGrover).map
        (fun r => (oblCounts r.residual, oblCounts (r.discharged.map (fun p => p.1))))
      = .ok ((0, 7, 43), (7, 0, 0)) := rfl

/-! ## §3. LOOKUP — PORTS EXACTLY, TWICE: (H) the frozen program, (R) the resolved read

`Programs2` §7 could only pin a two-line MINIMAL recursion (`recG`), because `unaryQROM` was
unported and the objection to porting it as a HELD stub was correct: an env entry whose body is a
lie is an unchecked claim.  So the gadget is ported for real here — `unaryQROMSeg`'s twelve
parameters, its two self-calls, its Z-basis release and its segment-major leaf — and BOTH
comparisons are then available from the SAME library entry.

★★ **THE RELEASE IS THE X-BASIS MEASURED AND-UNCOMPUTE, AND THAT IS NOW THE SHIPPED PROGRAM.**
This block used to read *"⚠ THE Z-BASIS RELEASE IS PORTED AS WRITTEN, DEFECT INCLUDED … a port that
silently substituted `unaryQROMSegCoh` would be a different program"*, and it was RIGHT while the
program called `unaryQROM`.  On 2026-08-16 `Exercise/programs/Lookup.qprog` was repointed at
`unaryQROMCoh` / `unaryQROMSegCoh` (`GidneyPrograms.lean`) — the Z-basis `Circ.mz` on an
address-dependent ancilla MEASURES THE ADDRESS BIT and makes `Exercise/Spec/Lookup.lean`'s `S`
FALSE, which is now proved both ways in that file.  So the surface still reproduces exactly what is
shipped; what is shipped changed.  ⚠ The port is checked against the frozen library by
`lookup_frozen_program_is_expressible` (`rfl`), so a drift on either side is a build error. -/

/-- `gadget unaryQROMSeg[…](d, W, addrBase, ancBase, posBase, posStride, segLen, segStride, ctrl,
    base, tOff, cb)` — the unary-iteration QROM read, RECURSIVE.  Only elaborable at all because
    FIX 2 folds the `d ≠ 0` guard: with both arms elaborated the base case is re-expanded as a node
    and the term doubles at every step. -/
def unaryQROMSegCohG : SGadgetDef :=
  { name := "unaryQROMSegCoh"
  , params := ["d","W","addrBase","ancBase","posBase","posStride","segLen","segStride"
              ,"ctrl","base","tOff","cb"]
  , width := .add (V "posBase") (.mul (V "posStride") (V "W"))
  , cwidth := L 1
  , doc := "unary-iteration QROM read onto a SEGMENT-MAJOR output layout; 2^d - 1 Toffoli"
  , body :=
      .ite (.nonzero (V "d"))
        ( SCirc.CCX (V "ctrl") (.add (V "addrBase") (.sub (V "d") (L 1)))
                    (.add (V "ancBase") (.sub (V "d") (L 1)))
        ⨟ .callG "unaryQROMSegCoh"
            [ .sub (V "d") (L 1), V "W", V "addrBase", V "ancBase", V "posBase", V "posStride"
            , V "segLen", V "segStride"
            , .add (V "ancBase") (.sub (V "d") (L 1))
            , .add (V "base") (.pow (L 2) (.sub (V "d") (L 1))), V "tOff", V "cb" ] idM
        ⨟ SCirc.CX (V "ctrl") (.add (V "ancBase") (.sub (V "d") (L 1)))
        ⨟ .callG "unaryQROMSegCoh"
            [ .sub (V "d") (L 1), V "W", V "addrBase", V "ancBase", V "posBase", V "posStride"
            , V "segLen", V "segStride"
            , .add (V "ancBase") (.sub (V "d") (L 1)), V "base", V "tOff", V "cb" ] idM
        ⨟ SCirc.CX (V "ctrl") (.add (V "ancBase") (.sub (V "d") (L 1)))
        -- ★ the X-basis measured AND-uncompute release.  ⚠ `H b ⨟ CX a b ⨟ H b`, NOT `SCirc.CZ`:
        -- the frozen gadget writes the correction that way on purpose (`GidneyPrograms.lean`), so
        -- the port must too or `lookup_frozen_program_is_expressible` is about a lookalike.
        ⨟ SCirc.H (.add (V "ancBase") (.sub (V "d") (L 1)))
        ⨟ .measure (.add (V "ancBase") (.sub (V "d") (L 1))) slotVar
        ⨟ .when_ slotVar
            ( ( SCirc.H (.add (V "addrBase") (.sub (V "d") (L 1)))
                ⨟ SCirc.CX (V "ctrl") (.add (V "addrBase") (.sub (V "d") (L 1)))
                ⨟ SCirc.H (.add (V "addrBase") (.sub (V "d") (L 1))) )
              ⨟ SCirc.X (.add (V "ancBase") (.sub (V "d") (L 1))) ) )
        ( .for_ "j" (L 0) (V "W")
            (.ite (.testBit (.idx "T" (.add (V "tOff") (V "base")))
                            (.sub (.sub (V "W") (L 1)) (V "j")))
              (SCirc.CX (V "ctrl")
                 (.add (.add (V "posBase")
                             (.mul (V "segStride")
                                   (.div (.sub (.sub (V "W") (L 1)) (V "j")) (V "segLen"))))
                       (.mul (V "posStride")
                             (.mod (.sub (.sub (V "W") (L 1)) (V "j")) (V "segLen")))))
              .skip) ) }

/-- `gadget unaryQROM[…](…)` — the FLAT layout: `segLen := W`, `segStride := 0`. -/
def unaryQROMCohG : SGadgetDef :=
  { name := "unaryQROMCoh"
  , params := ["d","W","addrBase","ancBase","posBase","posStride","ctrl","base","tOff","cb"]
  , width := .add (V "posBase") (.mul (V "posStride") (V "W"))
  , doc := "unary-iteration QROM read; 2^d - 1 Toffoli.  The TABLE is an array parameter."
  , body := .callG "unaryQROMSegCoh"
      [ V "d", V "W", V "addrBase", V "ancBase", V "posBase", V "posStride"
      , V "W", L 0, V "ctrl", V "base", V "tOff", V "cb" ] idM }

def lookupGadgets : SGadgetEnv := progGadgets ++ [unaryQROMSegCohG, unaryQROMCohG]
def lookupWidth : GExpr := .add (V "posBase") (.mul (V "posStride") (V "W"))

/-- The ten arguments the frozen program passes, at window depth `d`. -/
def lookupArgs (d : GExpr) : List GExpr :=
  [ d, V "W", V "addrBase", V "ancBase", V "posBase", V "posStride", V "ctrl", L 0, L 0, V "cb" ]

/-- Lookup in the minimal surface — INLINE form. -/
def surfLookup (d : GExpr) : SCirc :=
  SCirc.X (V "ctrl") ⨟ .callG "unaryQROMCoh" (lookupArgs d) idM

/-- …and HELD at gadget level, which is how the frozen program holds it (FIX 3). -/
def surfLookupHeld (d : GExpr) : SCirc :=
  SCirc.X (V "ctrl") ⨟ SCirc.hold "unaryQROMCoh" (lookupArgs d) idM

/-- ★★★ **(H) THE DECISIVE THEOREM FOR LOOKUP.**  `X ctrl ; hold unaryQROM[…] @ id` elaborates to
    `Exercise.Programs.lookup` ON THE NOSE — no normaliser, no `nSeq`, no `refF`, at SYMBOLIC depth
    `d`.  This is the second of the five frozen programs the surface reaches verbatim.

    ⚠ AND THE GADGET IS REALLY DEFINED (`unaryQROMCohG`, `unaryQROMSegCohG` above), so holding it is not
    a way of avoiding the definition — which was the standing objection to porting `lookup` this
    way.  `lookup_resolved_at_depth_two` elaborates that very definition. -/
theorem lookup_frozen_program_is_expressible :
    elabCirc lookupGadgets progMaps lookupWidth (surfLookupHeld (V "d"))
      = .ok Exercise.Programs.lookup := rfl

/-- ⚠ ATTRIBUTABLE NEGATIVE CONTROL — the INLINE twin at the same SYMBOLIC depth does NOT reach it;
    it exhausts its fuel, loudly.  Only the `!hold!` marker differs between the two surface terms.
    ★ THIS IS THE CORRECT ANSWER, not a limitation: `unaryQROMSeg[d]` with `d` unknown has no finite
    unrolling, so there is no circuit to produce and the honest verdict is a refusal. -/
theorem lookup_inline_at_symbolic_depth_is_out_of_fuel :
    elabCirc lookupGadgets progMaps lookupWidth (surfLookup (V "d")) 64
      = .error (.outOfFuel "inlineS") := rfl

/-- Does the term still contain an un-inlined `call`? -/
def hasCall : Circ → Bool
  | .call _ _ _             => true
  | .seq a b | .ite _ a b => hasCall a || hasCall b
  | .ctrl _ b | .cif _ b | .inv b | .embed _ b => hasCall b
  | .forRange _ _ _ b     => hasCall b
  | .forRangeH _ _ _ b    => hasCall b
  | .forRangeDown _ _ b   => hasCall b
  | _                     => false

/-- ⚠ …and the FROZEN road fails at symbolic depth in the same way: after eight units of fuel the
    resolution still contains un-inlined `unaryQROMSeg` calls, and it will at any fuel.  So the
    surface is not weaker than the language it elaborates into — both refuse, for the same reason. -/
theorem frozen_lookup_at_symbolic_depth_does_not_resolve :
    hasCall (refF FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets 8
              Exercise.Programs.lookup) = true := rfl

/-- ★★★ **(R) THE RESOLVED READ, AT A LITERAL WINDOW DEPTH.**  At `d = 2` the recursion terminates —
    FIX 2 folds the `d ≠ 0` guard on BOTH roads — and the surface's own gadget definition elaborates
    to EXACTLY the frozen resolution.  Everything except `d` stays SYMBOLIC (`W`, `addrBase`,
    `posStride`, the table `T`), so this is a family, not a circuit. -/
theorem lookup_resolved_at_depth_two :
    elabCirc lookupGadgets progMaps lookupWidth (surfLookup (L 2)) 128
      = .ok (refF FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets 256
              (Exercise.Programs.lookup.substE [("d", L 2)])) := rfl

/-- …and at depth 1, and at depth 0 (the bare leaf read), so the unrolling follows the ARGUMENT and
    not the fuel. -/
theorem lookup_resolved_at_depth_one :
    elabCirc lookupGadgets progMaps lookupWidth (surfLookup (L 1)) 128
      = .ok (refF FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets 256
              (Exercise.Programs.lookup.substE [("d", L 1)])) := rfl

theorem lookup_resolved_at_depth_zero :
    elabCirc lookupGadgets progMaps lookupWidth (surfLookup (L 0)) 128
      = .ok (refF FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets 256
              (Exercise.Programs.lookup.substE [("d", L 0)])) := rfl

/-- Count the measurement sites of a term. -/
def mzCount : Circ → Nat
  | .measure _ _          => 1
  | .seq a b | .ite _ a b => mzCount a + mzCount b
  | .ctrl _ b | .cif _ b | .inv b | .embed _ b => mzCount b
  | .forRange _ _ _ b     => mzCount b
  | .forRangeH _ _ _ b    => mzCount b
  | .forRangeDown _ _ b   => mzCount b
  | _                     => 0

/-- ⚠ ATTRIBUTABLE: the three depths are DIFFERENT circuits — depth 0 has no release at all, depth 1
    has one, depth 2 has three (`2^d − 1`, the gadget's own cost claim).  So the three theorems
    above are not one equality checked three times. -/
theorem lookup_release_count_is_two_to_the_d_minus_one :
    ( (elabCirc lookupGadgets progMaps lookupWidth (surfLookup (L 0)) 128).map mzCount
    , (elabCirc lookupGadgets progMaps lookupWidth (surfLookup (L 1)) 128).map mzCount
    , (elabCirc lookupGadgets progMaps lookupWidth (surfLookup (L 2)) 128).map mzCount )
      = (.ok 0, .ok 1, .ok 3) := rfl

/-! ## §4. VANILLA SHOR — THREE OF FOUR STAGES PORT EXACTLY; STAGE 2 IS REFUTED

`Programs2` §8 ported stages 1 and 4 and left stage 3 (`qftInv`) with a pinned DIFFERENCE
(`bitreversal_differs`) and stage 2 blocked.  Both verdicts are revisited here, and one of them
changes:

  * STAGE 3 PORTS EXACTLY.  `bitreversal_differs` compared the surface gadget written WITHOUT a
    base parameter (placed by `shift(base)`) against the frozen one, which bakes the base INSIDE
    its index arithmetic — `(base + n) - 1 - i` versus `base + ((n-1) - i)`, different FUNCTIONS in
    `Nat`.  That theorem is untouched and still true.  What it refutes is the claim "the wire map
    REPLACES the base parameter", not the claim "`qftInv` is portable": with `base` KEPT as a
    parameter and the call placed by `id` — the same shape `measurePhase` already needed — the
    surface reproduces the frozen wires verbatim, bit reversal included.  So the honest scorecard
    entry is PORTS EXACTLY, with the finding recorded next to it.

  * STAGE 2 IS REFUTED, and now for a REASON THAT IS PROVED RATHER THAN OBSERVED (§4d). -/

/-! ### §4a. Stage 1 and stage 3 — the two gadgets that keep their `base` parameter -/

/-- `gadget nparH[base+n](n, base)` — H on every wire of `[base, base+n)`. -/
def nparHBG : SGadgetDef :=
  { name := "nparH", params := ["n","base"], width := .add (V "base") (V "n")
  , doc := "⚠ KEEPS `base` as a PARAMETER — see §4a"
  , body := .for_ "i" (L 0) (V "n") (SCirc.H (.add (V "base") (V "i"))) }

/-- `gadget qftInv[base+n](n, base)` — the inverse QFT INCLUDING the bit reversal.  The reversal is
    `swap[2] @ pair(base+i, (base+n)-1-i)`: the `pair` map places the two wires, and because `base`
    is a PARAMETER of this gadget the index arithmetic is the frozen library's own. -/
def qftInvG : SGadgetDef :=
  { name := "qftInv", params := ["n","base"], width := .add (V "base") (V "n")
  , doc := "inverse QFT on [base, base+n), bit reversal included"
  , body :=
      .for_ "i" (L 0) (V "n")
        ( .for_ "t" (L 0) (V "i")
            (SCirc.cphase (.add (V "base") (V "t")) (.add (V "base") (V "i"))
                          (.sub (V "i") (V "t")))
        ⨟ SCirc.H (.add (V "base") (V "i")) )
    ⨟ .for_ "i" (L 0) (.div (V "n") (L 2))
        (.callG "swap" [] (pairM (.add (V "base") (V "i"))
                                 (.sub (.sub (.add (V "base") (V "n")) (L 1)) (V "i")))) }

/-- ⚠ ARITY DECLARATION ONLY.  `modMulMCP` is HELD at gadget level by the frozen program and by the
    surface, so only its NAME and ARITY are consumed; its body cannot be ported (§4d proves why).
    The body is `skip`, which is VISIBLY not the modular multiplier — `modMulMCP_stub_inlines_to_skip`
    pins that, so the entry cannot be mistaken for a port of the gadget. -/
def modMulMCPG : SGadgetDef :=
  { name := "modMulMCP", params := ["bits","N","a","ainv"], width := V "bits"
  , doc := "⚠ ARITY DECLARATION ONLY — the real body carries a `Circ.embed`; see §4d"
  , body := .skip }

def shorGadgetsS : SGadgetEnv :=
  [nparHBG, qftInvG, swapG2, measurePhaseG, modMulMCPG]

def shorWidth : GExpr := .add (V "rec") (V "m")

/-- ★ **STAGE 1 PORTS EXACTLY.** -/
theorem shor_stage1_nparH_is_the_frozen_circuit :
    elabCirc shorGadgetsS progMaps shorWidth (.callG "nparH" [V "m", L 0] idM)
      = .ok (refF Exercise.Oracles.exerciseGadgets 64 (Circ.call "nparH" [V "m", L 0] MapExpr.idM)) := rfl

/-- ★★ **STAGE 3 PORTS EXACTLY — bit reversal included.**  This is the entry `Programs2` left open.
    The `pair` map does place the swap (LANGUAGE.md §3's example), and with `base` kept as a
    parameter the arithmetic is the frozen library's, so nothing is off by the truncation
    `base_inside_vs_outside_is_not_the_same_wire` measures. -/
theorem shor_stage3_qftInv_is_the_frozen_circuit :
    elabCirc shorGadgetsS progMaps shorWidth (.callG "qftInv" [V "m", L 0] idM)
      = .ok (refF Exercise.Oracles.exerciseGadgets 64 (Circ.call "qftInv" [V "m", L 0] MapExpr.idM)) := rfl

/-- ★ **STAGE 4 PORTS EXACTLY** — `Programs2.measurePhase_stage_is_the_frozen_circuit`, restated
    against `refF` and inside this file's gadget environment so the composite below can use it. -/
theorem shor_stage4_measurePhase_is_the_frozen_circuit :
    elabCirc shorGadgetsS progMaps shorWidth (.callG "measurePhase" [V "m", L 0, V "rec"] idM)
      = .ok (refF Exercise.Oracles.exerciseGadgets 64
              (Circ.call "measurePhase" [V "m", L 0, V "rec"] MapExpr.idM)) := rfl

/-- ⚠ ATTRIBUTABLE — stage 3 really does depend on the RETAINED base parameter.  `Programs2`'s
    map-placed `bitRev` gadget produces `0 + ((m-1) - i)` where the frozen library produces
    `((0+m)-1) - i`; `Programs2.bitreversal_differs` is that refutation and it is UNCHANGED.  So the
    theorem above is not the earlier one restated — the two gadgets differ, and the difference is
    exactly where the base sits. -/
theorem stage3_map_placed_bitrev_still_differs :
    elabCirc [swapG2, bitRevG] progMaps (V "dim") (.callG "bitRev" [V "m"] (shiftM (L 0)))
      ≠ (.ok (refC Exercise.Oracles.exerciseGadgets 64 frozenBitRev) : Except ElabErr Circ) :=
  bitreversal_differs

/-! ### §4b. The whole program -/

/-- The PLACEMENT on the first `call` in a term — a one-field probe, so the negative control below
    is attributable to the placement and to nothing else. -/
def stage2Place : Circ → Option MapExpr
  | .call _ _ m => some m
  | .seq a b | .ite _ a b => match stage2Place a with
                             | some r => some r
                             | none   => stage2Place b
  | .ctrl _ b | .cif _ b | .inv b | .embed _ b => stage2Place b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => stage2Place b
  | _ => none

/-- The multiplier's exponent argument at loop index `j`: `a^(2^(m-1-j)) mod N`. -/
def shorArg (base : String) : GExpr :=
  .mod (.pow (V base) (.pow (L 2) (.sub (.sub (V "m") (L 1)) (V "j")))) (V "N")

/-- Vanilla Shor in the minimal surface.  Stages 1, 3, 4 are INLINE gadget calls; stage 2 is a HELD
    call PLACED BY `@ shift(m)` — exactly the placement the frozen program writes as
    `embed m (call "modMulMCP" …)`, and exactly what this file used to prove UNREACHABLE. -/
def surfShor : SCirc :=
    .callG "nparH" [V "m", L 0] idM
  ⨟ .for_ "j" (L 0) (V "m")
      (.ctrl (V "j")
        (SCirc.hold "modMulMCP" [V "bits", V "N", shorArg "a", shorArg "ainv"] (shiftM (V "m"))))
  ⨟ .callG "qftInv" [V "m", L 0] idM
  ⨟ .callG "measurePhase" [V "m", L 0, V "rec"] idM

/-- ⚠ NEGATIVE CONTROL FOR THE WHOLE PROGRAM — the SAME program with stage 2 held at the IDENTITY
    instead.  One field differs.  `surfShor_placement_is_load_bearing` separates them. -/
def surfShorIdPlaced : SCirc :=
    .callG "nparH" [V "m", L 0] idM
  ⨟ .for_ "j" (L 0) (V "m")
      (.ctrl (V "j")
        (SCirc.hold "modMulMCP" [V "bits", V "N", shorArg "a", shorArg "ainv"] idM))
  ⨟ .callG "qftInv" [V "m", L 0] idM
  ⨟ .callG "measurePhase" [V "m", L 0, V "rec"] idM

/-- ★★★ **THE WHOLE PROGRAM, ON THE NOSE — AND STAGE 2 IS NOW LOAD-BEARING.**

    This theorem's statement is unchanged; what changed is that its RIGHT-HAND SIDE no longer
    throws stage 2's placement away.  It used to be called
    `shor_is_the_frozen_circuit_up_to_the_lost_offset`, and the caveat was real: `desugarD` resolves
    `embed o (call …)` with `wireShiftC`, whose `call` arm returned `.call n as` and dropped `o` on
    the floor.  So the old equality held at stage 2 for the WRONG REASON — both sides had forgotten
    where the multiplier goes.  `wireShiftC` now composes the shift onto the call's placement field
    (`wireShiftC_composes_the_offset_onto_a_call`), so the equality constrains stage 2, and
    `surfShor_placement_is_load_bearing` proves it does. -/
theorem shor_is_the_frozen_circuit :
    elabCirc shorGadgetsS progMaps shorWidth surfShor 128
      = .ok (refF Exercise.Oracles.exerciseGadgets 128 Exercise.Programs.shor) := rfl

/-- ★★★ **THE CAVEAT IS GONE, AND THIS IS THE ONE-LINE WITNESS.**  This theorem used to read
    `wireShiftC (L 5) (Circ.call "g" [L 0]) = Circ.call "g" [L 0]` — the offset discarded.  It now
    lands on the call's PLACEMENT FIELD instead, and `MapExpr.shiftAfter` is total, so there is no
    branch left for a placement to be dropped into. -/
theorem wireShiftC_composes_the_offset_onto_a_call :
    wireShiftC (L 5) (Circ.call "g" [L 0] MapExpr.idM)
      = Circ.call "g" [L 0] (.gen (.add (L 5) (.var idxVar))) := rfl

/-- ⚠ ATTRIBUTABLE — and it really is `shift(5)`, not `shift(0)`: a different offset gives a
    different term, so the arm above is not a constant. -/
theorem wireShiftC_offset_is_not_constant :
    wireShiftC (L 5) (Circ.call "g" [L 0] MapExpr.idM)
      ≠ wireShiftC (L 7) (Circ.call "g" [L 0] MapExpr.idM) := by
  intro h
  rw [wireShiftC_composes_the_offset_onto_a_call] at h
  have hr : wireShiftC (L 7) (Circ.call "g" [L 0] MapExpr.idM)
      = Circ.call "g" [L 0] (.gen (.add (L 7) (.var idxVar))) := rfl
  rw [hr] at h
  injection h with _ _ h3
  injection h3 with h4
  injection h4 with h5 _
  injection h5 with h6
  exact absurd h6 (by omega)

/-- ★★★ **THE PLACEMENT IS LOAD-BEARING.**  The same four-stage program with stage 2 held at the
    IDENTITY is NOT the frozen circuit.  ATTRIBUTABLE: `surfShor` and `surfShorIdPlaced` differ in
    exactly one field — the map on the held call — and this is what makes
    `shor_is_the_frozen_circuit` a statement about stage 2 rather than an equality that would have
    held however stage 2 was placed. -/
theorem surfShor_placement_is_load_bearing :
    elabCirc shorGadgetsS progMaps shorWidth surfShorIdPlaced 128
      ≠ (.ok (refF Exercise.Oracles.exerciseGadgets 128 Exercise.Programs.shor)
          : Except ElabErr Circ) := by
  intro h
  have hl : Except.map stage2Place
      (elabCirc shorGadgetsS progMaps shorWidth surfShorIdPlaced 128)
      = .ok (some MapExpr.idM) := rfl
  have hr : Except.map stage2Place
      (.ok (refF Exercise.Oracles.exerciseGadgets 128 Exercise.Programs.shor)
        : Except ElabErr Circ)
      = .ok (some (.gen (.add (V "m") (.var idxVar)))) := rfl
  have h2 := congrArg (Except.map stage2Place) h
  rw [hl, hr] at h2
  injection h2 with h3
  injection h3 with h4
  -- `idM` is `i ↦ #i`; the frozen placement is `i ↦ m + #i`.  Different CONSTRUCTORS of `GExpr`.
  simp only [MapExpr.idM] at h4
  injection h4 with h5
  exact GExpr.noConfusion h5

/-! ### §4c. `embed` IS the wire map — when the callee can be inlined

Before refuting stage 2 it is worth pinning what DOES work, so the refutation is attributable to the
opacity of the callee and not to the surface's lack of an `embed`.  A gadget whose frozen body is
`embed o (call inner)` ports as a nested call under `shift(o)`: `wireShiftC o` produces `.add o q`
and `shiftMap o` applied to a local wire produces `.add o q` — the same term, and they compose in
the same order (innermost map first). -/

def innerWG : SGadgetDef :=
  { name := "innerW", params := [], width := L 2, doc := "two X gates on local wires 0,1"
  , body := SCirc.X (L 0) ⨟ SCirc.X (L 1) }

def outerWG : SGadgetDef :=
  { name := "outerW", params := ["o"], width := .add (V "o") (L 2)
  , doc := "the surface form of `embed o (call innerW)` — a nested call under `shift(o)`"
  , body := .callG "innerW" [] (.inline (shiftMap (V "o"))) }

/-- The same two gadgets in the FROZEN language, with a real `Circ.embed`. -/
def embedWitnessEnv : GadgetEnv :=
  [ { name := "innerW", params := [], body := Circ.X (L 0) ⨾ Circ.X (L 1) }
  , { name := "outerW", params := ["o"], body := Circ.embed (V "o") (Circ.call "innerW" [] MapExpr.idM) } ]

/-- ★ **`embed` IS EXPRESSIBLE — as a wire map, on an INLINABLE callee.**  So the stage-2
    refutation below is about the callee being HELD, not about the surface missing a placement
    mechanism. -/
theorem embed_is_a_wire_map :
    elabCirc [innerWG, outerWG] progMaps (V "dim") (.callG "outerW" [L 5] idM)
      = .ok (refF embedWitnessEnv 64 (Circ.call "outerW" [L 5] MapExpr.idM)) := rfl

/-! ### §4d. ⚠ STAGE 2 — REFUTED, and the missing feature named

`Exercise.Programs.shor`'s middle stage is `ctrl j (embed m (call "modMulMCP" …))`.  Two facts,
both proved:

  1. NO surface program elaborates to that term, at any gadget library, because the elaborator
     cannot emit `Circ.embed` at all (`elabCore_inFragment`).  This is universal, and it is
     attributable to ONE constructor.
  2. The gadget cannot be inlined instead, because `modMulMCP`'s own body carries an `embed` over
     a chain of further calls — its resolution needs the whole 25-gadget closure of
     `FormalRV.Shor.Program.Gadgets.shorGadgets`, and §4c shows the mechanism that would then apply.

THE MISSING FEATURE, NAMED PRECISELY: **a placement for an OPAQUE call.**  A wire map is applied by
SUBSTITUTION into the callee's body (`MapExpr.apply` = `GExpr.subst`); a held call has no body here,
so `Elab.inlineS` restricts it to the identity (`heldNeedsIdentityMap`).  `Circ` solves this with
`embed`, which this fragment excludes on purpose — the `.embed` slot convention is what splits three
rails in the frozen tree.  The alternative, and the one every ported gadget in this file uses, is for
the callee to take its base as a PARAMETER; `modMulMCP` as shipped does not. -/

/-- Does the term contain a register embedding? -/
def hasEmbed : Circ → Bool
  | .embed _ _            => true
  | .seq a b | .ite _ a b => hasEmbed a || hasEmbed b
  | .ctrl _ b | .cif _ b | .inv b => hasEmbed b
  | .forRange _ _ _ b     => hasEmbed b
  | .forRangeH _ _ _ b    => hasEmbed b
  | .forRangeDown _ _ b   => hasEmbed b
  | _                     => false

/-- Everything in the surface's image is embed-free — a corollary of `Elab.inFragment`, stated
    separately so the stage-2 refutation is attributable to ONE constructor. -/
theorem inFragment_no_embed : ∀ (c : Circ), inFragment c = true → hasEmbed c = false := by
  intro c
  induction c <;> intro h <;> simp_all [inFragment, hasEmbed]

/-- …hence no elaborated program contains one. -/
theorem elabCore_no_embed (c : SCirc) (slots : List (String × GExpr)) (out : Circ)
    (s' : List (String × GExpr)) (h : elabCore slots c = .ok (out, s')) :
    hasEmbed out = false :=
  inFragment_no_embed out (elabCore_inFragment c slots out s' h)

/-- Stage 2 of the frozen program, verbatim. -/
def frozenShorStage2 : Circ :=
  Circ.ctrl (V "j")
    (Circ.embed (V "m")
      (Circ.call "modMulMCP" [V "bits", V "N", shorArg "a", shorArg "ainv"] MapExpr.idM))

/-- ★★★ **STAGE 2, RESOLVED — AND THE PLACEMENT SURVIVES THE RESOLUTION.**  `desugarD` consumes the
    `embed` with `wireShiftC`, which now composes the offset onto the call's placement field.  So
    the resolved stage 2 is a PLACED OPAQUE CALL, a term that did not exist before this change. -/
def resolvedShorStage2 : Circ :=
  Circ.ctrl (V "j")
    (Circ.call "modMulMCP" [V "bits", V "N", shorArg "a", shorArg "ainv"]
      (.gen (.add (V "m") (.var idxVar))))

theorem frozen_stage_two_resolves_to_a_placed_call :
    desugarD frozenShorStage2 = resolvedShorStage2 := rfl

/-- ★★★ **AND THE SURFACE REACHES IT.**  `ctrl j: hold modMulMCP[…] @ shift(m)` elaborates to
    EXACTLY the resolved stage 2 — on the nose, no normaliser on the left.  This is the theorem
    `no_surface_program_is_the_frozen_stage_two` (still true, below) does NOT contradict: the
    surface still cannot emit `Circ.embed`, so it cannot equal the UNRESOLVED frozen term; what it
    can now equal is that term's resolution WITH THE PLACEMENT INTACT, which is the object the
    frozen program's own normaliser produces. -/
theorem surface_reaches_the_resolved_stage_two :
    elabCirc shorGadgetsS progMaps shorWidth
        (.ctrl (V "j") (SCirc.hold "modMulMCP" [V "bits", V "N", shorArg "a", shorArg "ainv"]
                          (shiftM (V "m"))))
      = .ok resolvedShorStage2 := rfl

/-- …and it really is a subterm of `Exercise.Programs.shor`: the program's second stage is the
    loop whose body is exactly this. -/
theorem frozen_shor_stage_two_is_this_term :
    Exercise.Programs.shor
      = ( Circ.call "nparH" [V "m", L 0] MapExpr.idM
        ⨾ Circ.forRange "j" (L 0) (V "m") frozenShorStage2
        ⨾ Circ.call "qftInv" [V "m", L 0] MapExpr.idM
        ⨾ Circ.call "measurePhase" [V "m", L 0, V "rec"] MapExpr.idM ) := rfl

theorem frozen_stage_two_has_an_embed : hasEmbed frozenShorStage2 = true := rfl

/-- ★★★ **NO SURFACE PROGRAM ELABORATES TO STAGE 2.**  Universally quantified over the surface term,
    the slot environment and the gadget library — the library does not even appear, because the
    obstruction is in pass 2.  ATTRIBUTABLE: the sole witness is `Circ.embed`. -/
theorem no_surface_program_is_the_frozen_stage_two
    (c : SCirc) (slots s' : List (String × GExpr)) :
    elabCore slots c ≠ .ok (frozenShorStage2, s') := by
  intro h
  have he := elabCore_no_embed c slots frozenShorStage2 s' h
  rw [frozen_stage_two_has_an_embed] at he
  exact Bool.noConfusion he

/-- ⚠ …and the frozen `modMulMCP` cannot be inlined out of the problem either: its own body carries
    an `embed`.  Read out of the shipped library rather than retyped. -/
theorem frozen_modMulMCP_body_has_an_embed :
    (FormalRV.Shor.Program.Gadgets.shorGadgets.find "modMulMCP").map (fun g => hasEmbed g.body)
      = some true := rfl

/-- ⚠ …and the arity-only entry this file declares is VISIBLY not that gadget: inlining it gives
    `skip`.  So `shorGadgetsS` contains no unchecked claim — the entry is used for its name and
    arity by a HELD call and for nothing else. -/
theorem modMulMCP_stub_inlines_to_skip :
    elabCirc shorGadgetsS progMaps shorWidth
        (.callG "modMulMCP" [V "bits", V "N", L 0, L 0] idM) = .ok .skip := rfl

/-- ⚠ …and the IDENTITY placement gives a DIFFERENT circuit, so the map on the held call is doing
    the work.  ATTRIBUTABLE: only the map differs between this and
    `surface_reaches_the_resolved_stage_two`. -/
theorem shor_stage2_at_identity_is_not_the_resolved_stage_two :
    elabCirc shorGadgetsS progMaps shorWidth
        (.ctrl (V "j") (SCirc.hold "modMulMCP" [V "bits", V "N", shorArg "a", shorArg "ainv"] idM))
      ≠ (.ok resolvedShorStage2 : Except ElabErr Circ) := by
  intro h
  have hl : elabCirc shorGadgetsS progMaps shorWidth
      (.ctrl (V "j") (SCirc.hold "modMulMCP" [V "bits", V "N", shorArg "a", shorArg "ainv"] idM))
      = .ok (Circ.ctrl (V "j")
              (Circ.call "modMulMCP" [V "bits", V "N", shorArg "a", shorArg "ainv"]
                MapExpr.idM)) := rfl
  rw [hl] at h
  injection h with h1
  injection h1 with _ h3
  injection h3 with _ _ h6
  simp only [MapExpr.idM] at h6
  injection h6 with h7
  exact GExpr.noConfusion h7

/-- The report says which body went unchecked: ONE held gadget, named. -/
theorem shor_held_ledger :
    (elabProgram shorGadgetsS progMaps shorWidth surfShor 128).map
        (fun r => (r.residual.length, r.discharged.length, r.held.length))
      = .ok (15, 4, 1) := rfl

/-- ★ AND THE ONE INJECTIVITY THAT STAYS RESIDUAL IS THE ONE `LANGUAGE.md` §3 PREDICTS.  Of the four
    call sites, three are placed by `id` (affine, coefficient 1 — discharged) and the fourth is the
    bit reversal's `pair(base+i, (base+n)-1-i)`, which is injective only under the loop bound
    `i < n/2` and therefore comes back as an obligation rather than a guess.  `(1, 5, 9)` residual =
    (injective, fits, localWire); `(4, 0, 0)` discharged. -/
theorem shor_residual_breakdown :
    (elabProgram shorGadgetsS progMaps shorWidth surfShor 128).map
        (fun r => (oblCounts r.residual, oblCounts (r.discharged.map (fun q => q.1))))
      = .ok ((1, 5, 9), (4, 0, 0)) := rfl

/-! ## §5. THE RIGHT-HAND SIDES ARE REAL RESOLUTIONS — the anti-vacuity check

An equality against `refF genv fuel p` proves nothing if `refF` ran out of fuel and handed back a
term that is still a bare `call`: the surface would then be matching an un-expanded name.  So every
(R) right-hand side is checked for leftover calls, and the ONE that legitimately keeps one is the
ONE with a held gadget. -/

/-- ⚠ …and Grover's right-hand side does not depend on the new normaliser arm AT ALL: neither of its
    guards (`nonzero (n-2)`, `testBit s i`) is closed, so `refF` and `refC` are the SAME TERM here.
    The Grover port is therefore a result about `Programs2`'s own reference lowering, unchanged. -/
theorem refF_is_refC_on_grover :
    refF Exercise.Oracles.exerciseGadgets 64 Exercise.Programs.grover
      = refC Exercise.Oracles.exerciseGadgets 64 Exercise.Programs.grover := rfl

/-- …and neither does Shor's.  So the new normaliser arm is load-bearing for EXACTLY ONE of the
    five — `lookup`, the only recursive gadget in the suite — and every other (R) result in this
    file and in `Programs2` is against the same right-hand side as before. -/
theorem refF_is_refC_on_shor :
    refF Exercise.Oracles.exerciseGadgets 128 Exercise.Programs.shor
      = refC Exercise.Oracles.exerciseGadgets 128 Exercise.Programs.shor := rfl

theorem dj_rhs_is_fully_resolved :
    hasCall (refF Exercise.Oracles.exerciseGadgets 64 Exercise.Programs.dj) = false := rfl

theorem grover_rhs_is_fully_resolved :
    hasCall (refF Exercise.Oracles.exerciseGadgets 64 Exercise.Programs.grover) = false := rfl

theorem lookup_rhs_at_depth_two_is_fully_resolved :
    hasCall (refF FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets 256
              (Exercise.Programs.lookup.substE [("d", L 2)])) = false := rfl

/-- ⚠ …and Shor's keeps EXACTLY the one call it is supposed to keep — `modMulMCP`, held on both
    roads.  Stages 1, 3 and 4 are resolved. -/
theorem shor_rhs_keeps_only_the_held_call :
    hasCall (refF Exercise.Oracles.exerciseGadgets 128 Exercise.Programs.shor) = true := rfl

/-- Count un-inlined calls, so "exactly one" is a number rather than an impression. -/
def callCount : Circ → Nat
  | .call _ _ _             => 1
  | .seq a b | .ite _ a b => callCount a + callCount b
  | .ctrl _ b | .cif _ b | .inv b | .embed _ b => callCount b
  | .forRange _ _ _ b     => callCount b
  | .forRangeH _ _ _ b    => callCount b
  | .forRangeDown _ _ b   => callCount b
  | _                     => 0

theorem shor_rhs_has_exactly_one_call :
    callCount (refF Exercise.Oracles.exerciseGadgets 128 Exercise.Programs.shor) = 1 := rfl

/-- …and the surface program that reaches it holds exactly that one gadget and nothing else:
    `holdFree` is TRUE for Grover and Lookup's inline form, FALSE for Shor.  This is what makes
    `grover_elab_inFragmentNoCall` the STRONGER fragment statement and Shor's the weaker one. -/
theorem holdFree_census :
    ( surfGrover.holdFree
    , (surfLookup (L 2)).holdFree
    , (surfLookupHeld (V "d")).holdFree
    , surfShor.holdFree )
      = (true, true, false, false) := rfl

/-! ## §6. THE FIVE VERDICTS

  | # | program   | verdict                                              | theorem |
  |---|-----------|------------------------------------------------------|---------|
  | 1 | DJ        | PORTS EXACTLY (R)                                    | `Programs2.dj_is_the_frozen_circuit`, `dj_is_the_frozen_circuit_refF` |
  | 2 | GROVER    | PORTS EXACTLY (R)                                    | `grover_is_the_frozen_circuit` |
  | 3 | MEASADDER | PORTS EXACTLY (H); (R) UP TO `seq`-ASSOCIATION       | `Programs2.measAdder_frozen_program_is_expressible`, `Programs2.measAdder_is_the_frozen_circuit` |
  | 4 | LOOKUP    | PORTS EXACTLY (H); (R) at every LITERAL depth        | `lookup_frozen_program_is_expressible`, `lookup_resolved_at_depth_two` |
  | 5 | SHOR      | ALL 4 stages (R); stage 2 via a PLACED OPAQUE CALL   | `shor_is_the_frozen_circuit`, `surface_reaches_the_resolved_stage_two`, `surfShor_placement_is_load_bearing` |

★ THE FORMER REFUTATION, AND WHAT REPLACED IT.  Until 2026-08-14 this section read "THE ONE
REMAINING REFUTATION": `Exercise.Programs.shor`'s middle stage places an OPAQUE gadget, and the
surface had two placement mechanisms, neither of which reached it —
  * a WIRE MAP was applied by substitution into the callee's body, and a held call has no body, so
    `Elab.inlineS` restricted a held call to the identity (`ElabErr.heldNeedsIdentityMap`);
  * a BASE PARAMETER worked, but `modMulMCP` as shipped has none.
The named missing feature was "a placement for an OPAQUE call".  It is now present, and NOT as an
offset field: `Circ.call` carries a `MapExpr`, `Circ.place` generalises `wireShiftC`/`pushEmbed`
from a shift to an arbitrary map, and `MapExpr.comp` composes.  `shift(o)` is one `gen` map among
many and has no privileged syntax; `pair` and `table` placements are equally expressible on a held
call (`Smoke.elab_hold_under_pair_is_placed`), which no offset field could do.

⚠ WHAT IS STILL NOT REACHED, STATED PLAINLY.  The surface emits no `Circ.embed`
(`elabCore_no_embed`), so comparison (H) against the UNRESOLVED frozen stage 2 remains impossible
and `no_surface_program_is_the_frozen_stage_two` is retained, unweakened.  The honest claim is (R):
the surface reaches `desugarD frozenShorStage2` on the nose.  That is the right comparison because
`desugarD` is the FROZEN language's own resolution of `embed`, and — unlike before — it now
preserves the placement rather than discarding it. -/

/-! ## §7. Verifier gate -/

#verify_clean Exercise.Core.Programs3.closedP_eval
#verify_clean Exercise.Core.Programs3.refF_is_refC_on_dj
#verify_clean Exercise.Core.Programs3.dj_is_the_frozen_circuit_refF
#verify_clean Exercise.Core.Programs3.grover_is_the_frozen_circuit
#verify_clean Exercise.Core.Programs3.grover_at_lo_zero_is_not_the_frozen_circuit
#verify_clean Exercise.Core.Programs3.grover_elab_inFragmentNoCall
#verify_clean Exercise.Core.Programs3.grover_elab_classicalOK
#verify_clean Exercise.Core.Programs3.grover_keeps_its_compile_time_branches
#verify_clean Exercise.Core.Programs3.grover_obligation_counts
#verify_clean Exercise.Core.Programs3.grover_residual_breakdown
#verify_clean Exercise.Core.Programs3.lookup_frozen_program_is_expressible
#verify_clean Exercise.Core.Programs3.lookup_inline_at_symbolic_depth_is_out_of_fuel
#verify_clean Exercise.Core.Programs3.frozen_lookup_at_symbolic_depth_does_not_resolve
#verify_clean Exercise.Core.Programs3.lookup_resolved_at_depth_two
#verify_clean Exercise.Core.Programs3.lookup_resolved_at_depth_one
#verify_clean Exercise.Core.Programs3.lookup_resolved_at_depth_zero
#verify_clean Exercise.Core.Programs3.lookup_release_count_is_two_to_the_d_minus_one
#verify_clean Exercise.Core.Programs3.shor_stage1_nparH_is_the_frozen_circuit
#verify_clean Exercise.Core.Programs3.shor_stage3_qftInv_is_the_frozen_circuit
#verify_clean Exercise.Core.Programs3.shor_stage4_measurePhase_is_the_frozen_circuit
#verify_clean Exercise.Core.Programs3.stage3_map_placed_bitrev_still_differs
#verify_clean Exercise.Core.Programs3.shor_is_the_frozen_circuit
#verify_clean Exercise.Core.Programs3.surfShor_placement_is_load_bearing
#verify_clean Exercise.Core.Programs3.frozen_stage_two_resolves_to_a_placed_call
#verify_clean Exercise.Core.Programs3.surface_reaches_the_resolved_stage_two
#verify_clean Exercise.Core.Programs3.wireShiftC_composes_the_offset_onto_a_call
#verify_clean Exercise.Core.Programs3.wireShiftC_offset_is_not_constant
#verify_clean Exercise.Core.Programs3.embed_is_a_wire_map
#verify_clean Exercise.Core.Programs3.inFragment_no_embed
#verify_clean Exercise.Core.Programs3.elabCore_no_embed
#verify_clean Exercise.Core.Programs3.frozen_shor_stage_two_is_this_term
#verify_clean Exercise.Core.Programs3.frozen_stage_two_has_an_embed
#verify_clean Exercise.Core.Programs3.no_surface_program_is_the_frozen_stage_two
#verify_clean Exercise.Core.Programs3.frozen_modMulMCP_body_has_an_embed
#verify_clean Exercise.Core.Programs3.modMulMCP_stub_inlines_to_skip
#verify_clean Exercise.Core.Programs3.shor_stage2_at_identity_is_not_the_resolved_stage_two
#verify_clean Exercise.Core.Programs3.shor_held_ledger
#verify_clean Exercise.Core.Programs3.shor_residual_breakdown
#verify_clean Exercise.Core.Programs3.refF_is_refC_on_grover
#verify_clean Exercise.Core.Programs3.refF_is_refC_on_shor
#verify_clean Exercise.Core.Programs3.dj_rhs_is_fully_resolved
#verify_clean Exercise.Core.Programs3.grover_rhs_is_fully_resolved
#verify_clean Exercise.Core.Programs3.lookup_rhs_at_depth_two_is_fully_resolved
#verify_clean Exercise.Core.Programs3.shor_rhs_keeps_only_the_held_call
#verify_clean Exercise.Core.Programs3.shor_rhs_has_exactly_one_call
#verify_clean Exercise.Core.Programs3.holdFree_census

/-! ## §12. ★★★ THE CLASSICAL REGISTER, ENFORCED ACROSS ALL FIVE PROGRAMS

`SGadgetDef.cwidth` (`Syntax.lean` §6b) makes the classical register a DECLARATION.  "Available"
is not "enforced", so this is the guard, at the point where the five programs are assembled.
Every gadget environment any of the five elaborates against must be violation-free.

★ **PORT FIRST, THEN GUARD.**  Exactly five gadgets in the whole suite bind a record, and all five
now declare `cwidth := L 1`: `gidneyMeasLastRev`, `gidneyMeasInteriorRev`, `gidneyMeasFirstRev`
(shared, `Programs2`), `measurePhase` (`Programs2`, Shor stage 4) and `unaryQROMSegCoh` (Lookup).
Before they were declared, this guard produced five ATTRIBUTABLE refusals of the form
`"gidneyMeasLastRev: declares c:0 but binds 1 record(s): #m"` — a guard shipped before the port
would have been a red build that taught nothing.

⚠ `measurePhase` is the one worth reading: its body is `for i < n: mzRecord (base+i) (rec+i)`, so
it MEASURES `n` times but binds ONE record, rebound each trip.  `cwidth` counts DISTINCT RECORDS
LIVE, not measurements — which is the whole reason it is a width and not a count.

⚠ THE GUARD IS NOT VACUOUS, and `cwidth_guard_is_attributable` below is the control: a gadget that
binds a record it did not declare IS refused, and the refusal names it.

★★ **HOW THIS RELATES TO THE ELABORATOR'S CHECK (§12b) — they are NOT two rails.**
`cwidthViolations` is a STATIC census over a gadget LIBRARY; `Ctx.slotErr` is a check on the path
`elabCirc` actually walks.  The division is exact and neither subsumes the other:

  * `Ctx.slotErr` sees only gadgets that are REACHED.  A library gadget that is never called is
    never elaborated, so only the census can audit it.  That is why the census quantifies over the
    four gadget ENVIRONMENTS and not over the five programs' elaborates.
  * The census's over-width arm is, for anything that DOES elaborate, unreachable — the elaborator
    refuses first.  It is kept as the library-level audit, not as a second enforcement.
  * The census's read-without-bind arm is the one the elaborator does NOT have: `Ctx.slotErr`
    checks a slot against the DECLARATION, and `elabCore.unboundSlot` checks it against what is
    live at that point, but neither asks whether a gadget BODY is self-contained.

⇒ Read them as: the census audits the DECLARATION LIBRARY, the elaborator enforces the DECLARATION
AT USE.  If you ever find a third check on this, it is a rail and should be merged into one of
these two. -/

-- ★ THE ENFORCEMENT POINT.  Red build if any of the five programs' gadgets smuggles a record.
#guard (progGadgets.cwidthViolations
          ++ groverGadgets.cwidthViolations
          ++ lookupGadgets.cwidthViolations
          ++ shorGadgetsS.cwidthViolations).isEmpty

/-- ⚠ **ATTRIBUTABLE NEGATIVE CONTROL.**  Undeclare `gidneyMeasFirstRev`'s register and the guard
    fires, naming the gadget, the declared number and the record — not merely `false`.
    `Core/WF.lean:22`'s standard, applied here. -/
theorem cwidth_guard_is_attributable :
    ({ gidneyMeasFirstRevG with cwidth := L 0 } : SGadgetDef).cwidthViolations
      = ["gidneyMeasFirstRev: declares c:0 but binds 1 record(s): #s"] := rfl

/-- ⚠ …and the SECOND check is separating too: a gadget that READS a record it never BOUND is
    refused on its own, independently of the width.  Before the α-renaming fix in `Elab.lean`
    such a read RESOLVED against whatever the caller had live (`Core/Smoke.lean` §4b). -/
theorem cwidth_guard_catches_read_without_bind :
    ({ name := "leak", params := [], width := L 2, cwidth := L 1
     , body := SCirc.when_ (slotAt 0) (SCirc.X (L 0)) } : SGadgetDef).cwidthViolations
      = ["leak: reads record `#s` that it does not bind"] := rfl

/-- ★ …and the five that DO measure are exactly the five named above — a census, so the guard's
    scope is a measured fact and not an assumption about which gadgets matter. -/
theorem cwidth_measuring_gadget_census :
    List.eraseDups
        (((progGadgets ++ groverGadgets ++ lookupGadgets ++ shorGadgetsS).filter
            (fun d => !d.body.boundSlots.isEmpty)).map (fun d => d.name))
      = ["gidneyMeasLastRev", "gidneyMeasInteriorRev", "gidneyMeasFirstRev",
         "unaryQROMSegCoh", "measurePhase"] := rfl

/-! ### §12b. ★★★ DECLARED, NOT INFERRED — the ELABORATOR refuses an undeclared slot

§12's `cwidthViolations` is a CENSUS: it reads the body and compares.  A census can only ever
report what a body did; it cannot say the body exceeded what it was entitled to, and it is not
consulted by elaboration.  The declaration becomes load-bearing only when `elabCirc` itself
REFUSES — `Ctx.slotErr` (`Elab.lean`) checks every `measure`/`when` against the enclosing
`SGadgetDef.cwidth`, and `ElabErr.slotUndeclared` carries the gadget, the slot, the declared width
AND the slots that width provides.

★ THAT IS THE DIFFERENCE BETWEEN DECLARED AND INFERRED, and the three theorems below are the
compiled form of it: reaching past the declaration is an ELABORATION ERROR, staying inside it is
not, and the error names the witness. -/

/-- A gadget declaring `c:1` that reaches `s[1]`. -/
private def overreachG : SGadgetDef :=
  { name := "overreach", params := [], width := L 4, cwidth := L 1
  , body := SCirc.seq (.measure (L 0) (slotAt 1)) (.when_ (slotAt 1) (SCirc.X (L 1))) }

/-- …and its twin that stays inside the declaration.  ONE character apart. -/
private def inreachG : SGadgetDef :=
  { name := "inreach", params := [], width := L 4, cwidth := L 1
  , body := SCirc.seq (.measure (L 0) (slotAt 0)) (.when_ (slotAt 0) (SCirc.X (L 1))) }

/-- ★★ **THE ENFORCEMENT.**  `s[1]` under `c:1` is REFUSED BY THE ELABORATOR, attributably: the
    error names the gadget, the offending slot, the declared width and what it provides. -/
theorem slot_beyond_the_declaration_is_refused :
    elabCirc [overreachG] progMaps (L 4) (.callG "overreach" [] idM)
      = .error (.slotUndeclared "overreach" "#s'" 1 ["#s"]) := rfl

/-- ⚠ **THE ATTRIBUTABLE CONTROL.**  The same gadget with `s[0]` instead of `s[1]` elaborates —
    so the refusal above is about the DECLARATION, not about the shape of the body. -/
theorem slot_within_the_declaration_is_accepted :
    (elabCirc [inreachG] progMaps (L 4) (.callG "inreach" [] idM)).isOk = true := rfl

/-- …and widening the DECLARATION admits the very slot that was refused — the third leg, which is
    what shows the check reads `cwidth` rather than hard-coding slot 0. -/
theorem widening_the_declaration_admits_the_slot :
    (elabCirc [{ overreachG with cwidth := L 2 }] progMaps (L 4)
      (.callG "overreach" [] idM)).isOk = true := rfl

/-- ★ TWO SIMULTANEOUSLY LIVE RECORDS — so `cwidth` is a genuine WIDTH, not a boolean. -/
private def twoRecG : SGadgetDef :=
  { name := "twoRec", params := [], width := L 4, cwidth := L 2
  , body := SCirc.seq (SCirc.mzAt 0 (L 0)) (SCirc.mzAt 1 (L 1)) }

theorem two_live_records_elaborate_at_width_two :
    (elabCirc [twoRecG] progMaps (L 4) (.callG "twoRec" [] idM)).isOk = true := rfl

/-- ⚠ …and the SAME body at `c:1` is refused, naming `s[1]`.  Without this pair, every theorem in
    §12b would be consistent with `cwidth` being read as "measures / does not measure". -/
theorem two_live_records_are_refused_at_width_one :
    elabCirc [{ twoRecG with cwidth := L 1 }] progMaps (L 4) (.callG "twoRec" [] idM)
      = .error (.slotUndeclared "twoRec" "#s'" 1 ["#s"]) := rfl

/-! ### §12c. ★★★ THE FIVE PROGRAMS, UNDER THE DECLARATION

The three theorems above are about a probe gadget.  These are about the shipped programs: each of
the five elaborates to the SAME frozen circuit whether or not the top-level classical width is
declared, and declaring it TOO SMALL is refused.

⚠ DJ and Grover measure at TOP LEVEL (`surfDJ` / `surfGrover` both end in
`for i < n: mzRecord i (rec+i)`), so their records are the top-level program's, not a gadget's.
That is why `elabCirc` grew an optional `cw` argument rather than the discipline stopping at the
gadget boundary.

★ THE ACCEPTANCE: declaring costs NOTHING — the emitted `Circ` is unchanged, so every
ports-exactly `rfl` in this file stands as written. -/

/-- ★ Declaring DJ's top-level register changes nothing about the circuit. -/
theorem dj_is_the_frozen_circuit_declared :
    elabCirc progGadgets progMaps djWidth surfDJ 64 (some (L 1))
      = elabCirc progGadgets progMaps djWidth surfDJ := rfl

/-- ★ …and Grover's. -/
theorem grover_is_the_frozen_circuit_declared :
    elabCirc groverGadgets progMaps groverWidth surfGrover 64 (some (L 1))
      = elabCirc groverGadgets progMaps groverWidth surfGrover := rfl

/-- ⚠ **AND THE DECLARATION BITES ON THE SHIPPED PROGRAMS TOO** — `c:0` refuses DJ's own record
    band, naming it.  Without this the two theorems above would be satisfied by a check that never
    fires. -/
theorem dj_top_level_record_needs_a_declaration :
    elabCirc progGadgets progMaps djWidth surfDJ 64 (some (L 0))
      = .error (.slotUndeclared "" "#s" 0 []) := rfl

theorem grover_top_level_record_needs_a_declaration :
    elabCirc groverGadgets progMaps groverWidth surfGrover 64 (some (L 0))
      = .error (.slotUndeclared "" "#s" 0 []) := rfl

#verify_clean Exercise.Core.Programs3.cwidth_guard_is_attributable
#verify_clean Exercise.Core.Programs3.cwidth_guard_catches_read_without_bind
#verify_clean Exercise.Core.Programs3.cwidth_measuring_gadget_census
#verify_clean Exercise.Core.Programs3.two_live_records_elaborate_at_width_two
#verify_clean Exercise.Core.Programs3.two_live_records_are_refused_at_width_one
#verify_clean Exercise.Core.Programs3.slot_beyond_the_declaration_is_refused
#verify_clean Exercise.Core.Programs3.slot_within_the_declaration_is_accepted
#verify_clean Exercise.Core.Programs3.widening_the_declaration_admits_the_slot
#verify_clean Exercise.Core.Programs3.dj_is_the_frozen_circuit_declared
#verify_clean Exercise.Core.Programs3.grover_is_the_frozen_circuit_declared
#verify_clean Exercise.Core.Programs3.dj_top_level_record_needs_a_declaration
#verify_clean Exercise.Core.Programs3.grover_top_level_record_needs_a_declaration

end Exercise.Core.Programs3
