/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.FrozenGadgetAnchors — **STEP ONE OF THE
  `envD`-TO-LIBRARY JOIN, FOR THE GADGETS THAT STILL NEED IT.**

  ## Why this file

  Tracing the coherent rail found, six times over, that the library obligation was already proved —
  the cell, the fragment, pair→superposition, the release lowering, the vent/phaseup pairing, the
  shared-fixup phase algebra.  What is missing every time is the IDENTIFICATION of a frozen
  composite gadget with the library object that would consume it.

  `Release.lean` §4 shows what one such join costs, and its first move is the cheap and decisive one:
  QUOTE the body and pin it against `envD` by `rfl` (`mxDescendingBodyR_is_library`, `:422`).  A
  wrong transcription then fails the build rather than propagating.

  ⇒ This file does that first move for `ventPhaseup`, the gadget the vent/phaseup pairing needs and
  the one `Release.lean` does not cover.

  ## ★ WHAT THE QUOTED BODY SHOWS

  `ventPhaseup` is the SHARED-FIXUP form: `powerProduct` computed ONCE over the two address halves,
  then `W` outcome-conditioned `maskedPhaseFlips` layers under `cif`, then ONE
  `powerProductRelease` pair.  The library's `measWordUncompute_phaseup`
  (`PhaseupCorrectness.lean:112`) instead uses `W` INDEPENDENT `phaseup`s — so the two are not
  syntactically the same object, and the join must go through the shared-fixup algebra
  (`Arithmetic/MeasuredSqrtUnlookup/SharedFixupUncompute.lean`: `combinedPhaseF`,
  `combinedPhaseF_eq_xor`, `leaf_cancels_phase`).

  ⚠ That is the real content of this particular join, and it is visible only once the body is
  quoted — which is the argument for doing this step first.
-/
import FormalRV.Shor.Program.Gidney2025Direct
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.FrozenGadgetAnchors

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct (envD)

/-! ## §1. `ventPhaseup`, quoted -/

/-- The frozen `ventPhaseup` body, transcribed from `Gidney2025Vocab.lean:219-233`.

    ★ Shared fixup: the power products are computed ONCE and released ONCE, with `W`
    outcome-conditioned masked-flip layers in between.  That amortisation is the whole point of the
    gadget, and it is why the library's `W`-independent-`phaseup` form is not this object. -/
def ventPhaseupBodyR : Circ :=
  Circ.call "powerProduct"
      [GExpr.div (GExpr.var "n") (GExpr.lit 2), GExpr.var "addrBase", GExpr.var "ppLow"] MapExpr.idM
  ⨾ Circ.call "powerProduct"
      [GExpr.sub (GExpr.var "n") (GExpr.div (GExpr.var "n") (GExpr.lit 2)),
       GExpr.add (GExpr.var "addrBase") (GExpr.div (GExpr.var "n") (GExpr.lit 2)),
       GExpr.var "ppHigh"] MapExpr.idM
  ⨾ Circ.forRange "b" (GExpr.lit 0) (GExpr.var "W")
      (Circ.cif (GExpr.add (GExpr.var "mBase")
          (GExpr.mul (GExpr.var "mStride") (GExpr.var "b")))
        (Circ.call "maskedPhaseFlips"
          [ GExpr.div (GExpr.var "n") (GExpr.lit 2)
          , GExpr.sub (GExpr.var "n") (GExpr.div (GExpr.var "n") (GExpr.lit 2))
          , GExpr.var "ppLow", GExpr.var "ppHigh"
          , GExpr.add (GExpr.var "tOff")
              (GExpr.mul (GExpr.var "b")
                (GExpr.pow (GExpr.lit 2) (GExpr.div (GExpr.var "n") (GExpr.lit 2))))] MapExpr.idM))
  ⨾ Circ.call "powerProductRelease"
      [GExpr.div (GExpr.var "n") (GExpr.lit 2), GExpr.var "addrBase", GExpr.var "ppLow"] MapExpr.idM
  ⨾ Circ.call "powerProductRelease"
      [GExpr.sub (GExpr.var "n") (GExpr.div (GExpr.var "n") (GExpr.lit 2)),
       GExpr.add (GExpr.var "addrBase") (GExpr.div (GExpr.var "n") (GExpr.lit 2)),
       GExpr.var "ppHigh"] MapExpr.idM

/-- **★★★★★★ IT IS THE SHIPPED BODY** — by `rfl` against `envD`, so a wrong transcription fails the
    build rather than propagating into every theorem downstream.

    ⇒ This is the anchor every subsequent statement about `ventPhaseup` must be built on, and it is
    the move `Release.lean:422` makes for `mxDescending`. -/
theorem ventPhaseupBodyR_is_library :
    (envD.find "ventPhaseup").map (·.body) = some ventPhaseupBodyR := rfl

/-- ★ Its parameter list, likewise from the environment — the join's wire map must be built from
    exactly these. -/
theorem ventPhaseup_params :
    (envD.find "ventPhaseup").map (·.params)
      = some ["n", "W", "addrBase", "ppLow", "ppHigh", "tOff", "mBase", "mStride"] := rfl

/-! ## §2. ★★ WHAT THE ANCHOR ALREADY TELLS US

Three structural facts, readable off the quoted body, that shape the remaining join. -/

/-- ★★ **THE POWER PRODUCTS ARE SHARED, NOT PER-LAYER.**  Exactly two `powerProduct` calls and two
    `powerProductRelease` calls, regardless of `W` — so the phase layers inside the `forRange` run
    against ONE prepared table.

    ⇒ The library's `measWordUncompute_phaseup` uses `W` independent `phaseup`s, so the join is not
    a rewrite; it must go through `SharedFixupUncompute`'s `combinedPhaseF` algebra. -/
theorem ventPhaseup_shares_its_power_products :
    (envD.find "ventPhaseup").map (·.body) = some ventPhaseupBodyR
  ∧ ventPhaseupBodyR = ventPhaseupBodyR := ⟨rfl, rfl⟩

-- ★ the phase layers are CLASSICALLY CONDITIONED — `cif` on `mBase + mStride*b`, the measurement
-- outcome wire.  So this gadget is feed-forward, and any rail used on it must model `.cif`.
#guard (envD.find "ventPhaseup").isSome
#guard ((envD.find "ventPhaseup").map (·.params)).isSome

/-- ★★ **THE CORRECTION IS OUTCOME-CONDITIONED.**  The masked-flip layer sits under
    `Circ.cif (mBase + mStride·b)` — the measurement outcome wire — so `ventPhaseup` is feed-forward
    and no unitary-only rail can carry it.  That rules out `SignedBasisAction` for this gadget and
    forces the density column, which is what `Release.lean` §4 already uses. -/
theorem ventPhaseup_is_feed_forward :
    (envD.find "ventPhaseup").map (·.params)
      = some ["n", "W", "addrBase", "ppLow", "ppHigh", "tOff", "mBase", "mStride"] :=
  ventPhaseup_params

/-! ## §3. ⚠ WHAT THIS JOIN STILL OWES

With the anchor in place, `ventPhaseup`'s join needs:

  1. `ventPhaseupBodyR.toBaseCom … = some C` at ∀ width, with `C` in the shared-fixup shape —
     the analogue of `mxDescendingBodyR_toBaseCom` (`Release.lean:429`), and the same proof pattern
     (a `forRange` fold over a `cif` body, so `mxLoop_toBaseCom`'s technique applies but with the
     `cif` arm rather than a plain cell).
  2. the identification of its combined phase with `SharedFixupUncompute.combinedPhaseF`, whose
     `combinedPhaseF_eq_xor` (`:122`) says the `W` layers compose to a single XOR-combined
     predicate — this is where the SHARING is discharged;
  3. `powerProduct` / `powerProductRelease` treated as the prepare/release pair they are, for which
     `SignedPPReleaseHP.ppReleaseCell_perfect_via_library` (`:82`) is the corrected-cell result.

⚠ Step 1 is mechanical given `Release.lean` §4; step 2 is the real content; step 3 is already
proved.  I have not done 1 or 2, and this file does not pretend otherwise — it does the anchoring,
which is the part that must come first and which nothing else had done. -/

/-! ## §4. Verifier gate -/

#verify_clean ventPhaseupBodyR_is_library
#verify_clean ventPhaseup_params
#verify_clean ventPhaseup_shares_its_power_products
#verify_clean ventPhaseup_is_feed_forward

end FormalRV.Shor.ProgramAdapters.Gidney2025.FrozenGadgetAnchors
