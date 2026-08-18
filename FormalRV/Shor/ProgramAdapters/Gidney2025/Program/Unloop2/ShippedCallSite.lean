/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.Unloop2ShippedCallSite — **THE SAME MODULUS SWAP FOR
  `gUnloop2`, AND THE ASCENDING LEVEL EXPRESSION IT SUPPLIES.**

  Split out of `ModulusArgSwap.lean`.

  `gUnloop2` shares `gLoop2`'s two gadget bodies, so the congruence work in
  `Loop2/BodyCongruence.lean` is reused verbatim — only the level expression differs.

  ★★ THE ASCENT IS REAL, AND IT IS WHY §8 IS NOT A COPY: `gLoop2` supplies the DESCENDING
  `D - 1 - t` while `gUnloop2` supplies the ASCENDING `cl + t`.
-/
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Loop2.BodyCongruence
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Loop2.StepAtBinder
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Unloop2.CircuitBridge
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.Unloop2ShippedCallSite

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.ProgramAdapters.DenoteCongruence
open FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2BodyCongruence
open FormalRV.Shor.Program.Gidney2025Direct (envD)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2CircuitBridge
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline (denote_gLoop2_fold)
open FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2StepAtBinder (lvlE lvlEnv)

/-! ## §7. ★★★★★★ THE SAME SWAP FOR `gUnloop2` — the bodies are shared

`gUnloop2StepInlined` (`Unloop2CircuitBridge.lean:62`) is built from the SAME two bodies as the
forward step, with the stages swapped and `u2ThresholdG` in place of `g2ThresholdG`.  So §2's body
congruences apply unchanged and §7 is §4 with two names substituted.

★ That is the payoff of having proved the congruence at the BODY rather than at `gLoop2StepInlined`:
the uncompute cost nothing. -/

open FormalRV.Shor.ProgramAdapters.Gidney2025.Unloop2CircuitBridge
  (gUnloop2StepInlined u2ThresholdG denote_gUnloop2_fold_at_program_args)

/-- The level expression the shipped `gUnloop2` loop supplies: `cl + t`, ASCENDING.
    ⚠ Not `D − 1 − t` — `Unloop2CircuitBridge.unloop2_differs_from_loop2` pins the difference. -/
def u2lvlE : GExpr := GExpr.add (GExpr.var "cl") (GExpr.var "t")

/-- **★★★★★★ THE INVERSE STEP DEPENDS ON ITS MODULUS ARGUMENT ONLY THROUGH ITS VALUE.** -/
theorem gUnloop2StepInlined_denote_congr (env : VarEnv) (aenv : ArrEnv)
    (nE clE modE modE' dlogE : GExpr)
    (h : ∀ k, modE.eval (("b", k) :: env) aenv = modE'.eval (("b", k) :: env) aenv)
    (s : (Nat → Bool) × (Nat → Bool)) :
    Circ.denote env aenv (gUnloop2StepInlined nE clE modE dlogE) s
      = Circ.denote env aenv (gUnloop2StepInlined nE clE modE' dlogE) s := by
  have hth : ∀ k, (u2ThresholdG nE clE modE).eval (("b", k) :: env) aenv
      = (u2ThresholdG nE clE modE').eval (("b", k) :: env) aenv := by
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
  have hprep : ∀ x, Circ.denote env aenv
      (prepMaskedPBodyG nE (u2ThresholdG nE clE modE) (g2FlagG nE)) x
      = Circ.denote env aenv (prepMaskedPBodyG nE (u2ThresholdG nE clE modE') (g2FlagG nE)) x :=
    fun x => prepMaskedPBodyG_denote_congr env aenv nE _ _ (g2FlagG nE) hth x
  have hload : ∀ x, Circ.denote env aenv
      (loadConstBodyG (g2WidthHiG nE) (g2ModulusG nE clE modE)) x
      = Circ.denote env aenv (loadConstBodyG (g2WidthHiG nE) (g2ModulusG nE clE modE')) x :=
    fun x => loadConstBodyG_denote_congr env aenv (g2WidthHiG nE) _ _ hmo x
  refine denote_seq_congr env aenv _ _ _ _ ?_ ?_ s
  · exact fun x => denote_embed_congr env aenv dlogE _ _
      (fun y => denote_seq_congr env aenv _ _ _ _ hprep
        (fun z => denote_seq_congr env aenv _ _ _ _ (fun _ => rfl) hprep z) y) x
  · exact fun x => denote_embed_congr env aenv dlogE _ _
      (fun y => denote_seq_congr env aenv _ _ _ _ hload
        (fun z => denote_seq_congr env aenv _ _ _ _ (fun _ => rfl) hload z) y) x

/-- **★★★★★★ AND THE SHIPPED `gUnloop2` CALL DENOTES AS A `var "modulus"` CALL.**

    Same statement as §5, at the uncompute — so everything proved for `gUnloop2` at an `ArrEnv`-free
    modulus will transport to `Gidney2025Direct.lean:1329` the moment it exists.

    ⇒ The `ArrEnv` obstruction is now removed for BOTH loops. -/
theorem gUnloop2_shipped_call_denote_eq (env : VarEnv) (aenv : ArrEnv) (i : GExpr) (mval : Nat)
    (hi : ∀ t k, (GExpr.idx "Pm1" i).eval (("b", k) :: ("t", 0 + t) :: env) aenv = mval)
    (hmod : ∀ t k, (GExpr.var "modulus").eval (("b", k) :: ("t", 0 + t) :: env) aenv = mval)
    (s : (Nat → Bool) × (Nat → Bool)) :
    Circ.denote env aenv
        (Circ.expand envD 7 (Circ.call "gUnloop2"
          [GExpr.var "D", GExpr.var "cl", GExpr.idx "Pm1" i,
           GExpr.var "dlogBase", GExpr.var "cb"] MapExpr.idM)) s
      = (List.range ((GExpr.sub (GExpr.var "D") (GExpr.var "cl")).eval env aenv
            - (GExpr.lit 0).eval env aenv)).foldl
          (fun x k => Circ.denote (("t", (GExpr.lit 0).eval env aenv + k) :: env) aenv
            (gUnloop2StepInlined u2lvlE (GExpr.var "cl") (GExpr.var "modulus")
              (GExpr.var "dlogBase")) x) s := by
  rw [denote_gUnloop2_fold_at_program_args env aenv i s]
  refine foldl_congr_step _ _ _ (fun k _ a => ?_) s
  exact gUnloop2StepInlined_denote_congr (("t", (GExpr.lit 0).eval env aenv + k) :: env) aenv
    u2lvlE (GExpr.var "cl") (GExpr.idx "Pm1" i) (GExpr.var "modulus") (GExpr.var "dlogBase")
    (fun j => (hi k j).trans (hmod k j).symm) a

/-! ## §8. ⚠ WHAT REMAINS FOR `gUnloop2`, EXACTLY

With §7 the uncompute is at the same footing the forward loop was at before its step chain:

  * anchoring — `Unloop2CircuitBridge.denote_gUnloop2_fold_at_program_args`, `rfl` on `envD`;
  * the VALUE rail — closed by inversion (`Unloop2Inverse.unloop2Step_inverse`, `pyUnloop2_pyLoop2`);
  * the modulus argument — §7, so the shipped call site is reachable.

⚠ What is genuinely NOT transferable is the state-shape step: the analogue of
`Loop2CircuitBridge.step_post_agrees`, built on `Loop2.gUnloop2Step_stages_implement_spec` (already
parametric in all five `GExpr`s).  Its arithmetic differs — `unloop2_differs_from_loop2` proves the
levels ASCEND (`cl + t`, not `D − 1 − t`) and the first stage's threshold is one wire narrower — so
the index bookkeeping has to be redone, not copied.

⇒ That is the last circuit-side item, and it is now the ONLY one. -/

/-- ★★ **THE ASCENT IS REAL, AND IT IS WHY §8 IS NOT A COPY.**  At `D = 20`, `cl = 16`, step `t = 0`
    runs at level 16 in the uncompute and 19 in the forward loop. -/
theorem u2lvlE_ascends :
    u2lvlE.eval [("cl", 16), ("t", 0)] [] = 16
  ∧ FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2StepAtBinder.lvlE.eval
      [("D", 20), ("t", 0)] [] = 19 :=
  ⟨rfl, rfl⟩

/-! ## §9. ★★★★★ THE ASCENDING LEVEL, EVALUATED AT THE LOOP'S OWN BINDER

The remaining item for `gUnloop2` is its state-shape step.  Whatever form that takes, it will be
instantiated at the loop's binder exactly as `Loop2StepAtBinder` §1–§3 instantiates the forward one —
so §9 proves that half now, at the ASCENDING level expression.

★ Mirrors `Loop2StepAtBinder.lvlE_eval` arm for arm; only the arithmetic differs. -/

/-- ★ `u2lvlE` mentions only `cl` and `t`, so it survives the `b` and `k` binders the body
    introduces.  ⚠ Checked, not assumed — `Circ.expand` is not capture-safe. -/
theorem u2lvlE_avoids_b :
    FormalRV.Shor.ProgramAdapters.CircMzFragment.AvoidsVar u2lvlE "b" := by
  simp [FormalRV.Shor.ProgramAdapters.CircMzFragment.AvoidsVar, u2lvlE, GExpr.freeVars]

theorem u2lvlE_avoids_k :
    FormalRV.Shor.ProgramAdapters.CircMzFragment.AvoidsVar u2lvlE "k" := by
  simp [FormalRV.Shor.ProgramAdapters.CircMzFragment.AvoidsVar, u2lvlE, GExpr.freeVars]

/-- ★★ **THE ASCENDING LEVEL, EVALUATED.**  With `cl` bound outside and `t` bound by the loop,
    `u2lvlE` is `cl + t` — the level the paper's inverse long division is at.

    ⚠ Contrast `Loop2StepAtBinder.lvlE_eval`, which gives `D − 1 − t`.  The two loops walk the
    levels in opposite directions, which is why the step arithmetic cannot be shared. -/
theorem u2lvlE_eval (env : VarEnv) (aenv : ArrEnv) (cl t : Nat)
    (hcl : (GExpr.var "cl").eval env aenv = cl) :
    u2lvlE.eval (FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2StepAtBinder.lvlEnv t env) aenv
      = cl + t := by
  have hclv : (GExpr.var "cl").eval
      (FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2StepAtBinder.lvlEnv t env) aenv = cl := by
    show (GExpr.var "cl").eval (("t", 0 + t) :: env) aenv = cl
    rw [FormalRV.Shor.ProgramAdapters.CircMzFragment.eval_cons_of_avoids (GExpr.var "cl")
      (by simp [FormalRV.Shor.ProgramAdapters.CircMzFragment.AvoidsVar, GExpr.freeVars])
      env aenv (0 + t)]
    exact hcl
  have htv : (GExpr.var "t").eval
      (FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2StepAtBinder.lvlEnv t env) aenv = t := by
    show (((("t", 0 + t) :: env).find? (fun p => p.1 == "t")).map (·.2)).getD 0 = t
    simp
  show (GExpr.var "cl").eval
        (FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2StepAtBinder.lvlEnv t env) aenv
      + (GExpr.var "t").eval
        (FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2StepAtBinder.lvlEnv t env) aenv = cl + t
  rw [hclv, htv]

/-- ★★ …and it survives the body's binders with the same value. -/
theorem u2lvlE_eval_under_b (env : VarEnv) (cl t k : Nat)
    (hcl : (GExpr.var "cl").eval env = cl) :
    u2lvlE.eval (("b", k) ::
        FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2StepAtBinder.lvlEnv t env) = cl + t := by
  rw [FormalRV.Shor.ProgramAdapters.CircMzFragment.eval_cons_of_avoids u2lvlE u2lvlE_avoids_b
    (FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2StepAtBinder.lvlEnv t env) [] k]
  exact u2lvlE_eval env [] cl t hcl

/-- ★★ **THE FOUR `Bool` SIDE CONDITIONS FOR THE INVERSE STEP**, at the shipped level expression.
    ⚠ As in `Loop2StepAtBinder` §2 these are NOT uniform in the level expression — `applyNatDefined`
    and `mzFragment` compare `GExpr` terms, so they reduce only at a CONCRETE one. -/
theorem prepMaskedPBody_applyNatDefined_at_u2lvlE :
    (prepMaskedPBodyG u2lvlE (u2ThresholdG u2lvlE (GExpr.var "cl") (GExpr.var "modulus"))
      (g2FlagG u2lvlE)).applyNatDefined = true := rfl

theorem ancBody_mzFragment_at_u2lvlE :
    FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.ancBodyX u2lvlE) = true := rfl

theorem loadConstBody_applyNatDefined_at_u2lvlE :
    (loadConstBodyG (g2WidthHiG u2lvlE)
      (g2ModulusG u2lvlE (GExpr.var "cl") (GExpr.var "modulus"))).applyNatDefined = true := rfl

theorem admBody_mzFragment_at_u2lvlE :
    FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment
      (FormalRV.Shor.ProgramAdapters.Gidney2025Forall.admBodyX (g2WidthHiG u2lvlE)) = true := rfl

/-! ## Verifier gate -/

#verify_clean gUnloop2StepInlined_denote_congr
#verify_clean gUnloop2_shipped_call_denote_eq
#verify_clean u2lvlE_ascends
#verify_clean u2lvlE_avoids_b
#verify_clean u2lvlE_avoids_k
#verify_clean u2lvlE_eval
#verify_clean u2lvlE_eval_under_b
#verify_clean prepMaskedPBody_applyNatDefined_at_u2lvlE
#verify_clean ancBody_mzFragment_at_u2lvlE
#verify_clean loadConstBody_applyNatDefined_at_u2lvlE
#verify_clean admBody_mzFragment_at_u2lvlE

end FormalRV.Shor.ProgramAdapters.Gidney2025.Unloop2ShippedCallSite
