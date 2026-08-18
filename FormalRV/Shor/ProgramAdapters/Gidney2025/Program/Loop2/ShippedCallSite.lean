/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2ShippedCallSite — **MOVING THE SHIPPED
  `idx "Pm1" i` MODULUS ARGUMENT TO AN EQUAL-VALUED LITERAL, FOR `gLoop2`.**

  Split out of `ModulusArgSwap.lean`.

  `Loop2StepAtBinder` §7 proves that `step_post_agrees` is UNSATISFIABLE at the program's own
  argument list, for two independent reasons: `Circ.applyNat` carries no `ArrEnv` (so `.idx`
  evaluates to `0` on the sub-rail beneath it), and `applyNatDefined` has an explicit
  `arrSyms.isEmpty` guard.  So the loop2 value chain is stated at an `ArrEnv`-free modulus.

  Measured rather than assumed: in `gLoop2StepInlined` the modulus `GExpr` reaches the circuit
  through exactly TWO argument positions — `loadConstBodyG`'s `dE` and `prepMaskedPBodyG`'s `pE` —
  and in each body it occurs exactly ONCE, inside a single `GPred.testBit` guard.  So the whole
  repair is a `denote` congruence in that one position (`Loop2/BodyCongruence.lean`), lifted
  through `seq`/`embed` (`Semantics/DenoteCongruence.lean`) and then through the loop's fold.

  ⚠ **AND `Circ.instantiate` IS NOT THE CHEAPER ROUTE**, though it looks like it.  It does literalise
  `.idx` against the real `ArrEnv` and it is binder-safe — but its `forRange` arm UNROLLS the loop
  into a `seq` chain, which is a different syntactic object from the `expand`-plus-`forRange` fold
  the loop2 chain is built on.  That route needs a shape bridge as well; this one does not.
-/
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Loop2.BodyCongruence
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Loop2.StepAtBinder
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Unloop2.CircuitBridge
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2ShippedCallSite

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.ProgramAdapters.DenoteCongruence
open FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2BodyCongruence

/-! ## §4. ★★★★★★ THE STEP, CONGRUENT IN ITS MODULUS ARGUMENT -/

/-- **★★★★★★ THE SHIPPED STEP DEPENDS ON ITS MODULUS ARGUMENT ONLY THROUGH ITS VALUE.**

    Two `gLoop2StepInlined`s whose modulus expressions evaluate alike under the `"b"` binder denote
    alike — so an `idx "Pm1" i` argument may be replaced by an equal-valued literal.

    ★ Assembled from §1–§3 with no induction on the step: the modulus reaches the circuit through
    exactly two argument positions, and §2 handles each. -/
theorem gLoop2StepInlined_denote_congr (env : VarEnv) (aenv : ArrEnv)
    (nE clE modE modE' dlogE : GExpr)
    (h : ∀ k, modE.eval (("b", k) :: env) aenv = modE'.eval (("b", k) :: env) aenv)
    (s : (Nat → Bool) × (Nat → Bool)) :
    Circ.denote env aenv (gLoop2StepInlined nE clE modE dlogE) s
      = Circ.denote env aenv (gLoop2StepInlined nE clE modE' dlogE) s := by
  have hth : ∀ k, (g2ThresholdG nE clE modE).eval (("b", k) :: env) aenv
      = (g2ThresholdG nE clE modE').eval (("b", k) :: env) aenv := by
    intro k
    show 2 ^ _ - modE.eval (("b", k) :: env) aenv * 2 ^ _
        = 2 ^ _ - modE'.eval (("b", k) :: env) aenv * 2 ^ _
    rw [h k]
  have hmo : ∀ k, (g2ModulusG nE clE modE).eval (("b", k) :: env) aenv
      = (g2ModulusG nE clE modE').eval (("b", k) :: env) aenv := by
    intro k
    show modE.eval (("b", k) :: env) aenv * 2 ^ _
        = modE'.eval (("b", k) :: env) aenv * 2 ^ _
    rw [h k]
  have hload : ∀ x, Circ.denote env aenv
      (loadConstBodyG (g2WidthHiG nE) (g2ThresholdG nE clE modE)) x
      = Circ.denote env aenv (loadConstBodyG (g2WidthHiG nE) (g2ThresholdG nE clE modE')) x :=
    fun x => loadConstBodyG_denote_congr env aenv (g2WidthHiG nE) _ _ hth x
  have hprep : ∀ x, Circ.denote env aenv
      (prepMaskedPBodyG nE (g2ModulusG nE clE modE) (g2FlagG nE)) x
      = Circ.denote env aenv (prepMaskedPBodyG nE (g2ModulusG nE clE modE') (g2FlagG nE)) x :=
    fun x => prepMaskedPBodyG_denote_congr env aenv nE _ _ (g2FlagG nE) hmo x
  refine denote_seq_congr env aenv _ _ _ _ ?_ ?_ s
  · exact fun x => denote_embed_congr env aenv dlogE _ _
      (fun y => denote_seq_congr env aenv _ _ _ _ hload
        (fun z => denote_seq_congr env aenv _ _ _ _ (fun w => rfl) hload z) y) x
  · exact fun x => denote_embed_congr env aenv dlogE _ _
      (fun y => denote_seq_congr env aenv _ _ _ _ hprep
        (fun z => denote_seq_congr env aenv _ _ _ _ (fun w => rfl) hprep z) y) x

/-- ★★★★★ **THE SWAP, AT THE SHIPPED ARGUMENT.**  `idx "Pm1" i` may be replaced by the literal the
    real `ArrEnv` gives it — the form on which `applyNatDefined` holds and the `[]`-evaluations are
    correct.

    ⇒ This is the bridge `Loop2StepAtBinder` §7 named as repair (2). -/
theorem modulus_idx_to_lit (env : VarEnv) (aenv : ArrEnv) (nE clE dlogE i : GExpr) (mval : Nat)
    (hi : ∀ k, (GExpr.idx "Pm1" i).eval (("b", k) :: env) aenv = mval)
    (s : (Nat → Bool) × (Nat → Bool)) :
    Circ.denote env aenv (gLoop2StepInlined nE clE (GExpr.idx "Pm1" i) dlogE) s
      = Circ.denote env aenv (gLoop2StepInlined nE clE (GExpr.lit mval) dlogE) s :=
  gLoop2StepInlined_denote_congr env aenv nE clE _ _ dlogE (fun k => hi k) s

/-- ⚠★★★ **AND THE SWAP IS NOT VACUOUS.**  Its hypothesis is satisfiable exactly when the `ArrEnv`
    binds `Pm1` — which the shipped `arrsD` does.  With NO binding the index is `0`, and the swap
    still holds, at `mval = 0`: the lemma is honest about the degenerate case rather than excluding
    it. -/
theorem modulus_idx_to_lit_at_empty_arrenv (env : VarEnv) (nE clE dlogE i : GExpr)
    (s : (Nat → Bool) × (Nat → Bool)) :
    Circ.denote env [] (gLoop2StepInlined nE clE (GExpr.idx "Pm1" i) dlogE) s
      = Circ.denote env [] (gLoop2StepInlined nE clE (GExpr.lit 0) dlogE) s :=
  modulus_idx_to_lit env [] nE clE dlogE i 0 (fun _ => rfl) s

/-! ## §5. ★★★★★★ THROUGH THE FOLD — THE SHIPPED CALL DENOTES AS THE `var "modulus"` CALL

§4 swaps the modulus at ONE step.  The loop is a `foldl` of that step over the levels, so
`foldl_congr_step` lifts it in one line — and `denote_gLoop2_fold_at_program_args` /
`denote_gLoop2_fold` present both call sites in exactly that shape. -/

open FormalRV.Shor.Program.Gidney2025Direct (envD)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2CircuitBridge
  (denote_gLoop2_fold_at_program_args)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline (denote_gLoop2_fold)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2StepAtBinder (lvlE lvlEnv)

/-- **★★★★★★ THE SHIPPED `gLoop2` CALL AND THE `var "modulus"` CALL DENOTE ALIKE.**

    Whenever the environment binds `"modulus"` to the value the `ArrEnv` gives `Pm1[i]` — under the
    binders the loop body introduces — the two calls have the SAME denotation.

    ⇒ This is the bridge `Loop2StepAtBinder` §7 said was missing.  Everything proved at the
    `ArrEnv`-free argument list now transports to the call the program actually makes. -/
theorem gLoop2_shipped_call_denote_eq (env : VarEnv) (aenv : ArrEnv) (i : GExpr) (mval : Nat)
    (hi : ∀ t k, (GExpr.idx "Pm1" i).eval (("b", k) :: ("t", 0 + t) :: env) aenv = mval)
    (hmod : ∀ t k, (GExpr.var "modulus").eval (("b", k) :: ("t", 0 + t) :: env) aenv = mval)
    (s : (Nat → Bool) × (Nat → Bool)) :
    Circ.denote env aenv
        (Circ.expand envD 7 (Circ.call "gLoop2"
          [GExpr.var "D", GExpr.var "cl", GExpr.idx "Pm1" i,
           GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s
      = Circ.denote env aenv
        (Circ.expand envD 7 (Circ.call "gLoop2"
          [GExpr.var "D", GExpr.var "cl", GExpr.var "modulus",
           GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s := by
  rw [denote_gLoop2_fold_at_program_args env aenv i s, denote_gLoop2_fold env aenv s]
  refine foldl_congr_step _ _ _ (fun k _ a => ?_) s
  exact gLoop2StepInlined_denote_congr (("t", (GExpr.lit 0).eval env aenv + k) :: env) aenv
    lvlE (GExpr.var "cl") (GExpr.idx "Pm1" i) (GExpr.var "modulus") (GExpr.var "dlogBase")
    (fun j => (hi k j).trans (hmod k j).symm) a

/-! ## §6. ★★★★★★ THE LEAST-RESIDUE THEOREM, AT THE SHIPPED ARGUMENT LIST -/

/-- **★★★★★★ THE SHIPPED `gLoop2` CALL LEAVES THE LEAST RESIDUE.**

    `Loop2StepAtBinder.gLoop2_least_residue_closed` transported along §5 — so the conclusion is now
    about the call at `Gidney2025Direct.lean:1318`, modulus `idx "Pm1" i` and all.

    ⚠ The extra hypotheses over §6 of that file are exactly the bridge's: the environment must bind
    `"modulus"` to the value the `ArrEnv` gives `Pm1[i]`, under the loop's own binders.  That is a
    statement about the CALLER's environment, not about the circuit — which is the right place for
    it, and is why `Loop2StepAtBinder` §7's obstruction was a scoping problem rather than a
    mathematical one. -/
theorem gLoop2_least_residue_at_shipped_args
    (env : VarEnv) (aenv : ArrEnv) (D cl mm x0 d : Nat) (i : GExpr)
    (s : (Nat → Bool) × (Nat → Bool))
    (hcl2 : 2 ≤ cl) (hcl : cl ≤ D) (hmm : 0 < mm) (hmmcl : mm < 2 ^ cl)
    (hx0 : x0 < mm * 2 ^ (D - cl))
    (hDcl : (GExpr.sub (GExpr.var "D") (GExpr.var "cl")).eval env aenv = D - cl)
    (hDa : (GExpr.var "D").eval env aenv = D) (hD0 : (GExpr.var "D").eval env = D)
    (hcl0 : (GExpr.var "cl").eval env = cl)
    (hm0 : (GExpr.var "modulus").eval env = mm)
    (hda : (GExpr.var "dlogBase").eval env aenv = d)
    (hi : ∀ t k, (GExpr.idx "Pm1" i).eval (("b", k) :: ("t", 0 + t) :: env) aenv = mm)
    (hmod : ∀ t k, (GExpr.var "modulus").eval (("b", k) :: ("t", 0 + t) :: env) aenv = mm)
    (hs0 : FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2CircuitBridge.BandInv d D cl 0 s x0) :
    (∀ q, q < 3 * (D - 1 - (D - cl)) + 3 →
      (Circ.denote env aenv
        (Circ.expand envD 7 (Circ.call "gLoop2"
          [GExpr.var "D", GExpr.var "cl", GExpr.idx "Pm1" i,
           GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s).1 (q + d)
        = FormalRV.BQAlgo.adder_input_F (D - (D - cl)) 0
            (FormalRV.Shor.Program.Gidney2025Direct.pyLoop2 D cl mm x0 % 2 ^ (D - (D - cl))) q)
  ∧ FormalRV.Shor.Program.Gidney2025Direct.pyLoop2 D cl mm x0 % 2 ^ cl ≡ x0 [MOD mm]
  ∧ FormalRV.Shor.Program.Gidney2025Direct.pyLoop2 D cl mm x0 % 2 ^ cl < mm := by
  obtain ⟨hband, hcong, hlt⟩ :=
    FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2StepAtBinder.gLoop2_least_residue_closed
      env aenv D cl mm x0 d s hcl2 hcl hmm hmmcl hx0 hDcl hDa hD0 hcl0 hm0 hda hs0
  refine ⟨fun q hq => ?_, hcong, hlt⟩
  rw [gLoop2_shipped_call_denote_eq env aenv i mm hi hmod s]
  exact hband q hq

/-- ⚠★★★ **THE BRIDGE HYPOTHESIS IS SATISFIABLE, NOT DECORATIVE.**  At an environment that binds
    `"modulus"` and an `ArrEnv` that binds `Pm1`, both sides evaluate to the same number — so §6 is
    not quantified over an empty condition.

    ★ Checked at a concrete pair rather than argued: `Pm1[3] = 12` and `modulus = 12`. -/
theorem bridge_hypothesis_is_inhabited :
    (GExpr.idx "Pm1" (GExpr.lit 3)).eval [("b", 5), ("t", 0)] [("Pm1", fun k => k * 4)] = 12
  ∧ (GExpr.var "modulus").eval [("b", 5), ("t", 0), ("modulus", 12)]
      [("Pm1", fun k => k * 4)] = 12 :=
  ⟨rfl, rfl⟩

/-! ## Verifier gate -/

#verify_clean gLoop2StepInlined_denote_congr
#verify_clean modulus_idx_to_lit
#verify_clean modulus_idx_to_lit_at_empty_arrenv
#verify_clean gLoop2_shipped_call_denote_eq
#verify_clean gLoop2_least_residue_at_shipped_args
#verify_clean bridge_hypothesis_is_inhabited

end FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2ShippedCallSite
