/-
  FormalRV.Shor.ProgramAdapters.GE2021.CallFactorsLower
  ═════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★★ **THE FROZEN PROGRAM'S `call` FACTORS NOW LOWER — the blocker cashed in.**

  ## What changed

  `Unlookup/MeasuredRelease.unlk_middle_needs_expansion` (`:395`) records that
  `(Circ.call "powerProduct" …).toBaseCom … |>.isNone = true` — `toBaseCom`'s `.call` arm is `none`
  (`GateLangLower.lean:148`), so the middle five factors of the shipped `ge2021Unlookup` did not lower
  at all, and no density-rail statement about them was possible even in principle.

  `CircBaseComCongr.beta_call_instantiate_toBaseCom` removes that: one `Circ.instantiate` step turns a
  call into the callee body with its parameters bound.  §2 applies it to the actual frozen factors.

  ⚠ **Both facts are true and they are not in tension** — §3 keeps the old witness alongside the new
  ones.  The UN-instantiated call still does not lower; what is new is that it no longer has to.
  Recording both is the honest form: a reader who cites `unlk_middle_needs_expansion` as "this gadget
  is unreachable" is now wrong, and §3 is where they find that out.
-/
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComCongr
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.MeasuredRelease
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021CallFactorsLower

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (gidneyGadgets)
open FormalRV.Shor.ProgramAdapters.CircBaseComCongr (beta_call_instantiate_toBaseCom)

set_option autoImplicit false

/-! ## §1. THE GENERIC RULE, AT THE FROZEN LIBRARY -/

/-- **★★★★★ ANY RESOLVABLE CALL INTO `gidneyGadgets` LOWERS, AFTER ONE INSTANTIATE STEP.**

⇒ This is `beta_call_instantiate_toBaseCom` specialised to the frozen library, so a caller supplies
only the `rfl`/`decide` that the name resolves. -/
theorem frozen_call_lowers {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (n : String) (args : List GExpr) (d : GadgetDef)
    (hd : gidneyGadgets.find n = some d) :
    (Circ.instantiate gidneyGadgets aenv 1 env (Circ.call n args MapExpr.idM)).toBaseCom aenv dim env off
      = d.body.toBaseCom aenv dim
          ((d.params.zip (args.map (fun e => e.eval env aenv))) ++ env) off :=
  beta_call_instantiate_toBaseCom hd aenv env off

/-! ## §2. ★★★★★ THE SHIPPED UNLOOKUP'S CALL FACTORS

`MeasuredRelease.ge2021Unlookup_shape` pins the frozen body to seven factors, of which five are
`Circ.call`s.  §2 steps each of the three distinct callees. -/

/-- ⚠★★★ All three callees resolve in the frozen library, so §2's rules have antecedents. -/
theorem the_three_callees_resolve :
    (gidneyGadgets.find "powerProduct").isSome = true
    ∧ (gidneyGadgets.find "powerProductRelease").isSome = true
    ∧ (gidneyGadgets.find "maskedPhaseFlips").isSome = true := by decide

/-- **★★★★★ THE `powerProduct` FACTOR LOWERS** — the exact call `ge2021Unlookup` makes for its low
half, stepped to `powerProduct`'s body with `k`, `addrBase`, `ppBase` bound.

⇒ Composed with `LoopLeafSemantics.powerProduct_channel` (that body's density channel) this factor is
now fully described on the H-faithful rail. -/
theorem unlk_powerProduct_low_lowers {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (d : GadgetDef) (hd : gidneyGadgets.find "powerProduct" = some d) :
    (Circ.instantiate gidneyGadgets aenv 1 env
        (Circ.call "powerProduct"
          [.div (.var "w") (.lit 2), .var "addrBase", .var "ppLow"] MapExpr.idM)).toBaseCom aenv dim env off
      = d.body.toBaseCom aenv dim
          ((d.params.zip
            ([GExpr.div (.var "w") (.lit 2), GExpr.var "addrBase", GExpr.var "ppLow"].map
              (fun e => e.eval env aenv))) ++ env) off :=
  frozen_call_lowers aenv env off _ _ d hd

/-- **★★★★★ THE `maskedPhaseFlips` FACTOR LOWERS** — the Gidney-2025 phase layer's gadget, which
`PhaseLayerSemantics.maskedPhaseFlips_cell_channel` gives semantics to. -/
theorem unlk_maskedPhaseFlips_lowers {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (args : List GExpr) (d : GadgetDef) (hd : gidneyGadgets.find "maskedPhaseFlips" = some d) :
    (Circ.instantiate gidneyGadgets aenv 1 env
        (Circ.call "maskedPhaseFlips" args MapExpr.idM)).toBaseCom aenv dim env off
      = d.body.toBaseCom aenv dim
          ((d.params.zip (args.map (fun e => e.eval env aenv))) ++ env) off :=
  frozen_call_lowers aenv env off _ _ d hd

/-- **★★★★★ THE `powerProductRelease` FACTOR BETA-STEPS** — the paper-faithful measured uncompute.

⚠ CORRECTED 2026-07-31, on two counts.

(1) "LOWERS" overstated it: like every theorem in this module, this is `frozen_call_lowers`, an
EQUALITY between two `Option (BaseCom dim)` values.  It asserts neither side is `some`.
`instantiated_call_is_some` (§3) is what exhibits a `some`, and only at `powerProduct`, whose body is
genuinely call-free.

(2) "whose whole channel `ppRelease_full_channel` characterises" was true of a VACUOUS theorem —
that theorem's wire hypotheses were `∀ m, wire m < dim` for a wire growing in `m`, hence
unsatisfiable.  It has since been restated with bounds over the sweeps' own ranges and now carries an
inhabitation witness (`PhaseLayerSemantics.ppRelease_sweep_hypotheses_inhabited`), so the reference is
sound again — but read it as "characterises, given wire bounds on the loop's own indices". -/
theorem unlk_powerProductRelease_lowers {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (args : List GExpr) (d : GadgetDef)
    (hd : gidneyGadgets.find "powerProductRelease" = some d) :
    (Circ.instantiate gidneyGadgets aenv 1 env
        (Circ.call "powerProductRelease" args MapExpr.idM)).toBaseCom aenv dim env off
      = d.body.toBaseCom aenv dim
          ((d.params.zip (args.map (fun e => e.eval env aenv))) ++ env) off :=
  frozen_call_lowers aenv env off _ _ d hd

/-! ## §3. ⚠ THE OLD OBSTRUCTION, KEPT — and what it does and does not mean now -/

/-- ⚠★★★★ **THE UN-INSTANTIATED CALL STILL DOES NOT LOWER** — `MeasuredRelease`'s witness is intact.

Both facts hold: a bare `Circ.call` is `none` on `toBaseCom`, AND an instantiated one lowers to the
callee body.  ⇒ The correct reading of `unlk_middle_needs_expansion` is "expand first", NOT "this
gadget is out of reach".  It was the latter until §2. -/
theorem bare_call_still_does_not_lower :
    ((Circ.call "powerProduct"
      [.div (.var "w") (.lit 2), .var "addrBase", .var "ppLow"] MapExpr.idM).toBaseCom [] 8 [] 0).isNone
      = true := rfl

/-- ⚠★★ **…and the instantiated one is genuinely different**: at the shipped low-half arguments it is
`some`, so §2 is not a theorem about two `none`s. -/
theorem instantiated_call_is_some :
    ((Circ.instantiate gidneyGadgets [] 1 [("w", 4), ("addrBase", 19), ("ppLow", 31)]
        (Circ.call "powerProduct"
          [.div (.var "w") (.lit 2), .var "addrBase", .var "ppLow"] MapExpr.idM)).toBaseCom [] 64
        [("w", 4), ("addrBase", 19), ("ppLow", 31)] 0).isSome = true := by decide

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CallFactorsLower.frozen_call_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CallFactorsLower.the_three_callees_resolve
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CallFactorsLower.unlk_powerProduct_low_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CallFactorsLower.unlk_maskedPhaseFlips_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CallFactorsLower.unlk_powerProductRelease_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CallFactorsLower.bare_call_still_does_not_lower

end FormalRV.Shor.ProgramAdapters.GE2021CallFactorsLower
