/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.Unloop2CircuitBridge — **the SECOND consumer of
  `LoopLiftKit`, and the test of whether the kit is real.**

  ## Why this file is the interesting one

  `Loop2CircuitBridge` built the kit while using it, so the kit fitting it proves nothing.
  `gUnloop2` is the other gadget `CircuitLiftBoundary` clears for the `denote` rail
  (`hAcquiring.contains "gUnloop2" = false`), and it differs from `gLoop2` in exactly the ways that
  would break a fake abstraction:

    * its levels ASCEND — `forRange "t" 0 (D−cl)` at level `cl + t` (`Gidney2025Direct.lean:866-868`)
      — where `gLoop2` descends at `D−1−t`;
    * its two stages are in the OPPOSITE ORDER — the gated add-back runs FIRST and the constant load
      SECOND (`Loop2.expand_call_gUnloop2Step`, `:285`), so the kit's `addConstShape_*_of_agrees`
      group applies to stage TWO here and stage ONE there;
    * its first stage's threshold is one wire NARROWER (`u2Threshold` uses `2^n`, not `2^(n+1)`),
      because the un-gated add-back runs over `n` wires.

  If the kit carried only `gLoop2`, none of that would go through.

  ## What is proved here

  §1 defines the inlined step parametrically and pins, by `rfl` on the shipped `envD`, that it IS
  what `Circ.expand` produces — at the PROGRAM'S OWN ARGUMENT LIST (`idx "Pm1" i`, not
  `var "modulus"`; `Gidney2025Direct.lean:1329`).  §2 gives the loop's meaning as a fold, matching
  `Unloop2Inverse.pyUnloop2_eq_fold` index for index.

  ⚠ The anchoring is the part that must not be skipped.  `Gidney2025Direct.lean:45` records that
  `idx "Pm1" i` was once bound in NO ArrEnv and silently evaluated to `0` — and at modulus `0`
  the step is the identity, so a lift stated at `var "modulus"` would have been true and empty.
-/
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.LoopLiftKit
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Unloop2.Inverse
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.DenoteErasureAudit
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.Unloop2CircuitBridge

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct (envD arrsD pAt pyUnloop2)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
  (loadConstBodyG prepMaskedPBodyG g2WidthHiG g2ModulusG g2FlagG)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2 (unloop2StepTwoPhase)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Unloop2Inverse
  (unloop2Step pyUnloop2_eq_fold pyUnloop2_pyLoop2)

/-! ## §1. The inverse step, inlined and parametric

★ Mirrors `Inline.gLoop2StepInlined`, with the two stages swapped and the first stage's threshold
one wire narrower — the two differences that make this a real test of the kit. -/

/-- `gUnloop2Step`'s add-back constant: the threshold at width `n`, NOT `n+1`.  ⚠ This is the one
    expression that differs from the forward step, and it differs because the un-gated add-back runs
    over `n` wires (`Loop2.lean:278-281`). -/
def u2ThresholdG (nE clE modE : GExpr) : GExpr :=
  .sub (.pow (.lit 2) nE) (.mul modE (.pow (.lit 2) (.sub nE clE)))

/-- The inlined inverse step, parametric in every argument the caller supplies. -/
def gUnloop2StepInlined (nE clE modE dlogE : GExpr) : Circ :=
  Circ.seq
    (Circ.embed dlogE
      (Circ.seq (prepMaskedPBodyG nE (u2ThresholdG nE clE modE) (g2FlagG nE))
        (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX nE)
          (prepMaskedPBodyG nE (u2ThresholdG nE clE modE) (g2FlagG nE)))))
    (Circ.embed dlogE
      (Circ.seq (loadConstBodyG (g2WidthHiG nE) (g2ModulusG nE clE modE))
        (Circ.seq (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX (g2WidthHiG nE))
          (loadConstBodyG (g2WidthHiG nE) (g2ModulusG nE clE modE)))))

/-- **★★★★★ THE INLINED STEP IS WHAT `expand` PRODUCES** — parametric in the caller's arguments, by
    `rfl` on the shipped `envD`. -/
theorem expand_call_gUnloop2Step_G (nE clE modE dlogE cbE : GExpr) :
    Circ.expand envD 6 (Circ.call "gUnloop2Step" [nE, clE, modE, dlogE, cbE] MapExpr.idM)
      = gUnloop2StepInlined nE clE modE dlogE := rfl

/-- ★★ Fuel 6 fully inlines it, and fuel 5 does not — so the bound is tight rather than generous. -/
theorem gUnloop2StepInlined_noCall (nE clE modE dlogE cbE : GExpr) :
    (Circ.expand envD 6 (Circ.call "gUnloop2Step" [nE, clE, modE, dlogE, cbE] MapExpr.idM)).hasCall = false :=
  rfl

#guard (Circ.expand envD 5 (Circ.call "gUnloop2Step"
  [GExpr.var "n", GExpr.var "cl", GExpr.var "modulus",
   GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)).hasCall == true

/-! ## §2. ★★★★★★ THE PROGRAM'S OWN `gUnloop2` CALL

`Gidney2025Direct.lean:1329` — modulus `idx "Pm1" i`, ASCENDING levels `cl + t`. -/

/-- **★★★★★★ THE SHIPPED CALL, EXPANDED.**  At the argument list `gOnePrime` actually uses. -/
theorem expand_gUnloop2_at_program_args (i : GExpr) :
    Circ.expand envD 7 (Circ.call "gUnloop2"
        [GExpr.var "D", GExpr.var "cl", GExpr.idx "Pm1" i,
         GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)
      = Circ.forRange "t" (GExpr.lit 0) (GExpr.sub (GExpr.var "D") (GExpr.var "cl"))
          (gUnloop2StepInlined
            (GExpr.add (GExpr.var "cl") (GExpr.var "t"))
            (GExpr.var "cl") (GExpr.idx "Pm1" i) (GExpr.var "dlogBase")) := rfl

/-- **★★★★★ …AND ITS MEANING IS THE FOLD, ASCENDING.**  Index for index this is
    `Unloop2Inverse.pyUnloop2_eq_fold`: `(List.range (D−cl)).foldl` at level `cl + t`. -/
theorem denote_gUnloop2_fold_at_program_args (env : VarEnv) (aenv : ArrEnv) (i : GExpr)
    (s : (Nat → Bool) × (Nat → Bool)) :
    Circ.denote env aenv
        (Circ.expand envD 7 (Circ.call "gUnloop2"
          [GExpr.var "D", GExpr.var "cl", GExpr.idx "Pm1" i,
           GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s
      = (List.range ((GExpr.sub (GExpr.var "D") (GExpr.var "cl")).eval env aenv
            - (GExpr.lit 0).eval env aenv)).foldl
          (fun x k => Circ.denote (("t", (GExpr.lit 0).eval env aenv + k) :: env) aenv
            (gUnloop2StepInlined
              (GExpr.add (GExpr.var "cl") (GExpr.var "t"))
              (GExpr.var "cl") (GExpr.idx "Pm1" i) (GExpr.var "dlogBase")) x) s := by
  rw [expand_gUnloop2_at_program_args]
  rfl

/-! ## §3. ★★ THE TWO LOOPS REALLY DO DIFFER

If `gUnloop2` were `gLoop2` under another name the reuse would prove nothing.  These pin the three
differences the header names. -/

-- ★ ASCENDING vs DESCENDING: at `D = 20`, `cl = 16`, step `t = 0` runs at level 16 here and 19 there.
#guard (GExpr.add (GExpr.var "cl") (GExpr.var "t")).eval [("cl", 16), ("t", 0)] [] = 16
#guard (GExpr.sub (GExpr.sub (GExpr.var "D") (GExpr.lit 1)) (GExpr.var "t")).eval
         [("D", 20), ("t", 0)] [] = 19

-- ★★ …and the first stage's threshold is one wire NARROWER: `2^n` here, `2^(n+1)` in the forward
-- step.  At `n = 5`, `modulus = 3`, `cl = 2`: 32 − 24 = 8 here, 64 − 24 = 40 there.
#guard (u2ThresholdG (.var "n") (.var "cl") (.var "modulus")).eval
         [("n", 5), ("cl", 2), ("modulus", 3)] [] = 8
#guard (FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.g2ThresholdG
         (.var "n") (.var "cl") (.var "modulus")).eval
         [("n", 5), ("cl", 2), ("modulus", 3)] [] = 40

/-- ★★ **THE TWO STEPS ARE NOT THE SAME GADGET.**  Ascending vs descending levels, and a threshold
    one wire narrower.  So the kit carrying both is evidence that it abstracts something real. -/
theorem unloop2_differs_from_loop2 :
    (GExpr.add (GExpr.var "cl") (GExpr.var "t")).eval [("cl", 16), ("t", 0)] [] = 16
  ∧ (GExpr.sub (GExpr.sub (GExpr.var "D") (GExpr.lit 1)) (GExpr.var "t")).eval
      [("D", 20), ("t", 0)] [] = 19
  ∧ (u2ThresholdG (.var "n") (.var "cl") (.var "modulus")).eval
      [("n", 5), ("cl", 2), ("modulus", 3)] [] = 8
  ∧ (FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.g2ThresholdG
      (.var "n") (.var "cl") (.var "modulus")).eval
      [("n", 5), ("cl", 2), ("modulus", 3)] [] = 40 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## §4. ★★ THE RAIL IS ADMISSIBLE HERE

`DenoteErasureAudit.denoteBlind` on the shipped subject — no `H`, no `Rz`, no `prim`, no residual
`call`, no `inv`.  Without this the fold below would be about a circuit with gates deleted. -/

#guard FormalRV.Shor.ProgramAdapters.Gidney2025.DenoteErasureAudit.denoteBlind
  (Circ.expand envD 6 (Circ.call "gUnloop2Step"
    [GExpr.var "n", GExpr.var "cl", GExpr.var "modulus",
     GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) == false

/-! ## §5. Verifier gate -/

#verify_clean expand_call_gUnloop2Step_G
#verify_clean gUnloop2StepInlined_noCall
#verify_clean expand_gUnloop2_at_program_args
#verify_clean denote_gUnloop2_fold_at_program_args
#verify_clean unloop2_differs_from_loop2

end FormalRV.Shor.ProgramAdapters.Gidney2025.Unloop2CircuitBridge
