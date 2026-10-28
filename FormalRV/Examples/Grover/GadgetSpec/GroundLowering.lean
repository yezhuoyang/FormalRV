import FormalRV.Examples.Grover.GadgetSpec.SpecFields

/-!
# Grover spec: groundness and lowering

This part proves, at abstract `n`, `k`, `s`, `anc` and `rec`, that every Grover gadget elaborates to a
ground term (`andChain_elab_isGround` through `groverProg_elab_isGround`), and then that every
component lowers to a `BaseCom` that does something: `revOK` and `andChain_uncompute_lowers` cover
the reversed AND chain, `mcz_lowers`, `groverOracle_lowers` and `groverDiffusion_lowers` the gadgets,
and `grover_W_holds` discharges `grover_W`.
-/

open FormalRV.QParamSpec
open FormalRV.QParamSpec.BasisCostAlgebra
open FormalRV.QParamSpec.BasisZeroAt

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Grover.Spec

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.QParam (elabAt)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Shor.Program.Layering (toffoliDepth maxLayerWidth)
open FormalRV.QParamSpec (GadgetSpec comOps loopsRun)

/-! ## §10. The proof lane — groundness, at abstract `n`, `k`, `s`, `anc`, `rec`

**This is the Layer-1 half of `grover_W`**, and it is the structurally hard half: `Circ.toBaseCom`
returns `none` on any surviving `.call`, `.ite`, `forRange*` or `.inv`, so without this there is no
`BaseCom` for `S` or `A` to be about.  Nothing below evaluates `n`, `k` or `s`.

Three things make Grover harder than §1 DJ, and each is handled explicitly:

  * **A COMPILE-TIME BRANCH ON A PARAMETER, not on a loop binder.**  `mcz`'s
    `ite (nonzero (n−2))` cannot resolve at abstract `n`, so `mcz_elab_isGround` CASE-SPLITS on it
    and proves BOTH arms ground — the `n = 2` arm (bare `CZ 0 1`, no chain, no ancilla, no `.inv`)
    and the `n > 2` arm.
  * **AN `.inv`.**  `elab_inv` is elaborate-THEN-reverse, so the elaborate carries a
    `Circ.reverse`, not an `.inv`; `isGround_reverse` is what keeps it ground.
  * **NESTED LOOPS.**  The `k`-loop's body contains the oracle call and the whole diffusion, each
    of which contains further loops.  `isGround_unrollAsc` applies at BOTH levels, at abstract trip
    counts.

**FUEL.**  `groverFuel = 32` and the requirement is `f + 17`; §7's `grover_fuel_threshold` pins
`13` as the least fuel for `comReady`, which is a WEAKER test (it accepts surviving `ite`/`forRange`
and only forbids `call`/`inv`/`prim`).  Groundness needs the loops unrolled too, hence the larger
figure.  Both are constants: a loop unrolls every trip at the SAME fuel.
-/

/-! ### The gadget definitions, DOC-INSENSITIVELY -/

theorem andChain_defines :
    ∃ d : GadgetDef, groverGenv.find "andChain" = some d
      ∧ d.params = ["n", "anc"]
      ∧ d.body = (Circ.CCX (.lit 0) (.lit 1) (.var "anc")
          ⨾ Circ.forRange "j" (.lit 1) ((GExpr.var "n").sub (.lit 2))
              (Circ.CCX ((GExpr.var "j").add (.lit 1))
                (((GExpr.var "anc").add (GExpr.var "j")).sub (.lit 1))
                ((GExpr.var "anc").add (GExpr.var "j")))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem mcz_defines :
    ∃ d : GadgetDef, groverGenv.find "mcz" = some d
      ∧ d.params = ["n", "anc"]
      ∧ d.body = Circ.ite (GPred.nonzero ((GExpr.var "n").sub (.lit 2)))
          (Circ.call "andChain" [.var "n", .var "anc"] MapExpr.idM
            ⨾ Circ.ctrl (((GExpr.var "anc").add (GExpr.var "n")).sub (.lit 3))
                (Circ.Z ((GExpr.var "n").sub (.lit 1)))
            ⨾ Circ.callRev "andChain" [.var "n", .var "anc"] MapExpr.idM)
          (Circ.CZ (.lit 0) (.lit 1)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem groverOracle_defines :
    ∃ d : GadgetDef, groverGenv.find "groverOracle" = some d
      ∧ d.params = ["n", "s", "anc"]
      ∧ d.body = (Circ.forRange "i" (.lit 0) (.var "n")
            (Circ.ite (GPred.testBit (.var "s") (.var "i")) Circ.skip (Circ.X (.var "i")))
          ⨾ Circ.call "mcz" [.var "n", .var "anc"] MapExpr.idM
          ⨾ Circ.forRange "i" (.lit 0) (.var "n")
              (Circ.ite (GPred.testBit (.var "s") (.var "i")) Circ.skip (Circ.X (.var "i")))) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §1. The AND chain elaborates ground, ∀ width -/

theorem andChain_elab_isGround (aenv : ArrEnv) (env : VarEnv) (f : Nat) (nE ancE : GExpr) :
    FormalRV.QParam.isGround
      (elabAt groverGenv aenv (f + 4) env
        (Circ.call "andChain" [nE, ancE] MapExpr.idM)) = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := andChain_defines
  show FormalRV.QParam.isGround
    (elabAt groverGenv aenv (f + 1 + 1 + 1 + 1) env
      (Circ.call "andChain" [nE, ancE] MapExpr.idM)) = true
  rw [FormalRV.QParam.elab_call_idM groverGenv aenv (f + 1 + 1 + 1) env hfind [nE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show FormalRV.QParam.isGround
    (elabAt groverGenv aenv (f + 1 + 1 + 1) env
      (Circ.CCX (.lit 0) (.lit 1) (.lit (ancE.eval env aenv))
        ⨾ Circ.forRange "j" (.lit 1) ((GExpr.lit (nE.eval env aenv)).sub (.lit 2))
            (Circ.CCX ((GExpr.var "j").add (.lit 1))
              (((GExpr.lit (ancE.eval env aenv)).add (GExpr.var "j")).sub (.lit 1))
              ((GExpr.lit (ancE.eval env aenv)).add (GExpr.var "j"))))) = true
  rw [FormalRV.QParam.elab_seq]
  simp only [FormalRV.QParam.isGround, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [FormalRV.QParam.elab_CCX]; rfl
  · rw [FormalRV.QParam.elab_forRange]
    refine FormalRV.QParam.isGround_unrollAsc (fun j => ?_) _
    rw [FormalRV.QParam.elab_CCX]; rfl

/-! ### §2. `mcz` elaborates ground — BOTH branches of its compile-time `ite` -/

theorem mcz_elab_isGround (aenv : ArrEnv) (env : VarEnv) (f : Nat) (nE ancE : GExpr) :
    FormalRV.QParam.isGround
      (elabAt groverGenv aenv (f + 9) env
        (Circ.call "mcz" [nE, ancE] MapExpr.idM)) = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := mcz_defines
  show FormalRV.QParam.isGround
    (elabAt groverGenv aenv (f + 8 + 1) env (Circ.call "mcz" [nE, ancE] MapExpr.idM)) = true
  rw [FormalRV.QParam.elab_call_idM groverGenv aenv (f + 8) env hfind [nE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show FormalRV.QParam.isGround
    (elabAt groverGenv aenv (f + 7 + 1) env
      (Circ.ite (GPred.nonzero ((GExpr.lit (nE.eval env aenv)).sub (.lit 2)))
        (Circ.call "andChain" [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM
          ⨾ Circ.ctrl (((GExpr.lit (ancE.eval env aenv)).add
                (GExpr.lit (nE.eval env aenv))).sub (.lit 3))
              (Circ.Z ((GExpr.lit (nE.eval env aenv)).sub (.lit 1)))
          ⨾ Circ.callRev "andChain"
              [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM)
        (Circ.CZ (.lit 0) (.lit 1)))) = true
  rw [FormalRV.QParam.elab_ite]
  -- THE COMPILE-TIME BRANCH.  At `n = 2` the chain, the ancillas and the `.inv` all vanish.
  by_cases hb : (GPred.nonzero ((GExpr.lit (nE.eval env aenv)).sub (.lit 2))).eval env aenv = true
  · rw [if_pos hb]
    show FormalRV.QParam.isGround
      (elabAt groverGenv aenv (f + 5 + 1 + 1) env
        (Circ.call "andChain" [_, _] MapExpr.idM ⨾ _ ⨾ Circ.callRev "andChain" [_, _] MapExpr.idM)) = true
    rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
    simp only [FormalRV.QParam.isGround, Bool.and_eq_true]
    refine ⟨andChain_elab_isGround aenv env (f + 1) _ _, ?_, ?_⟩
    · -- the controlled phase: `Circ.Z t = Rz t 0`, a leaf
      rw [FormalRV.QParam.elab_ctrl]
      show (FormalRV.QParam.isLitE _ && FormalRV.QParam.isGround
        (elabAt groverGenv aenv (f + 5) env (Circ.Rz _ (.lit 0)))) = true
      rw [FormalRV.QParam.elab_Rz]
      rfl
    · -- the uncompute: elaborate THEN reverse, and `reverse` keeps a ground term ground
      rw [FormalRV.QParam.elab_callRev groverGenv aenv _ env rfl]
      exact FormalRV.QParam.isGround_reverse _ (andChain_elab_isGround aenv env (f + 1) _ _)
  · rw [if_neg hb]
    show FormalRV.QParam.isGround
      (elabAt groverGenv aenv (f + 6 + 1) env (Circ.ctrl (.lit 0) (Circ.Rz (.lit 1) (.lit 0))))
        = true
    rw [FormalRV.QParam.elab_ctrl]
    show (FormalRV.QParam.isLitE _ && FormalRV.QParam.isGround
      (elabAt groverGenv aenv (f + 6) env (Circ.Rz (.lit 1) (.lit 0)))) = true
    rw [FormalRV.QParam.elab_Rz]
    rfl

/-! ### §3. The bands, and the X-mask -/

/-- An `H` (or `X`) layer over `[0,n)`. -/
theorem leafBand_elab_isGround (aenv : ArrEnv) (env : VarEnv) (g : Nat) (nE : GExpr)
    (cell : GExpr → Circ)
    (hc : ∀ (e : GExpr) (env' : VarEnv) (g' : Nat),
      FormalRV.QParam.isGround (elabAt groverGenv aenv (g' + 1) env' (cell e)) = true) :
    FormalRV.QParam.isGround
      (elabAt groverGenv aenv (g + 2) env
        (Circ.forRange "i" (.lit 0) nE (cell (.var "i")))) = true := by
  rw [FormalRV.QParam.elab_forRange]
  exact FormalRV.QParam.isGround_unrollAsc (fun k => hc _ _ g) _

theorem hBand_isGround (aenv : ArrEnv) (env : VarEnv) (g : Nat) (nE : GExpr) :
    FormalRV.QParam.isGround
      (elabAt groverGenv aenv (g + 2) env
        (Circ.forRange "i" (.lit 0) nE (Circ.H (.var "i")))) = true :=
  leafBand_elab_isGround aenv env g nE Circ.H (fun e env' g' => by
    rw [FormalRV.QParam.elab_H]; rfl)

theorem xBand_isGround (aenv : ArrEnv) (env : VarEnv) (g : Nat) (nE : GExpr) :
    FormalRV.QParam.isGround
      (elabAt groverGenv aenv (g + 2) env
        (Circ.forRange "i" (.lit 0) nE (Circ.X (.var "i")))) = true :=
  leafBand_elab_isGround aenv env g nE Circ.X (fun e env' g' => by
    rw [FormalRV.QParam.elab_X]; rfl)

/-- The X-MASK: `ite (testBit s i) skip (X i)` — the compile-time branch on the loop BINDER,
    the same shape as DJ's oracle and `unaryQROMSeg`'s leaf. -/
theorem xMask_isGround (aenv : ArrEnv) (env : VarEnv) (g : Nat) (nE sE : GExpr) :
    FormalRV.QParam.isGround
      (elabAt groverGenv aenv (g + 3) env
        (Circ.forRange "i" (.lit 0) nE
          (Circ.ite (GPred.testBit sE (.var "i")) Circ.skip (Circ.X (.var "i"))))) = true := by
  rw [FormalRV.QParam.elab_forRange]
  refine FormalRV.QParam.isGround_unrollAsc (fun k => ?_) _
  rw [FormalRV.QParam.elab_ite]
  cases (GPred.testBit sE (GExpr.var "i")).eval
      (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv
  · simp only [Bool.false_eq_true, if_false, FormalRV.QParam.elab_X]
    rfl
  · simp only [if_true, FormalRV.QParam.elab_skip]
    rfl

/-! ### §4. The oracle and the diffusion -/

theorem groverOracle_elab_isGround (aenv : ArrEnv) (env : VarEnv) (f : Nat)
    (nE sE ancE : GExpr) :
    FormalRV.QParam.isGround
      (elabAt groverGenv aenv (f + 12) env
        (Circ.call "groverOracle" [nE, sE, ancE] MapExpr.idM)) = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := groverOracle_defines
  show FormalRV.QParam.isGround
    (elabAt groverGenv aenv (f + 11 + 1) env
      (Circ.call "groverOracle" [nE, sE, ancE] MapExpr.idM)) = true
  rw [FormalRV.QParam.elab_call_idM groverGenv aenv (f + 11) env hfind [nE, sE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show FormalRV.QParam.isGround
    (elabAt groverGenv aenv (f + 9 + 1 + 1) env
      (Circ.forRange "i" (.lit 0) (.lit (nE.eval env aenv))
          (Circ.ite (GPred.testBit (.lit (sE.eval env aenv)) (.var "i")) Circ.skip
            (Circ.X (.var "i")))
        ⨾ Circ.call "mcz" [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM
        ⨾ Circ.forRange "i" (.lit 0) (.lit (nE.eval env aenv))
            (Circ.ite (GPred.testBit (.lit (sE.eval env aenv)) (.var "i")) Circ.skip
              (Circ.X (.var "i"))))) = true
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
  simp only [FormalRV.QParam.isGround, Bool.and_eq_true]
  exact ⟨xMask_isGround aenv env (f + 6) _ _, mcz_elab_isGround aenv env f _ _,
         xMask_isGround aenv env (f + 6) _ _⟩

theorem groverDiffusion_elab_isGround (aenv : ArrEnv) (env : VarEnv) (f : Nat) :
    FormalRV.QParam.isGround
      (elabAt groverGenv aenv (f + 13) env FormalRV.QParamSpec.Programs.groverDiffusion) = true := by
  show FormalRV.QParam.isGround
    (elabAt groverGenv aenv (f + 9 + 1 + 1 + 1 + 1) env
      (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
        ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.X (.var "i"))
        ⨾ Circ.call "mcz" [.var "n", .var "anc"] MapExpr.idM
        ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.X (.var "i"))
        ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i")))) = true
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq,
    FormalRV.QParam.elab_seq]
  simp only [FormalRV.QParam.isGround, Bool.and_eq_true]
  exact ⟨hBand_isGround aenv env (f + 10) _, xBand_isGround aenv env (f + 10) _,
         mcz_elab_isGround aenv env f _ _,
         xBand_isGround aenv env (f + 10) _, hBand_isGround aenv env (f + 10) _⟩

/-! ### §5. The whole program elaborates ground — ∀ `n`, ∀ `k`, ∀ `s`, ∀ `anc`, ∀ `rec` -/

/-- The readout band, ∀ trip count, ∀ fuel ≥ 5.
    **THE CELL IS `Circ.mzInto`, NOT `Circ.mzRecord`** — and its slot is `(rec+n)+i`:
    `measure i ((rec+n)+i) ⨾ cif ((rec+n)+i) (X i)`.
    The elaboration chain is one step shorter than it was: `mzInto` has no `CX` copy inside the
    `cif` body, so the old `elab_seq ; elab_CX` pair is gone. -/
theorem recordBand_isGround (aenv : ArrEnv) (env : VarEnv) (g : Nat) (nE recE : GExpr) :
    FormalRV.QParam.isGround
      (elabAt groverGenv aenv (g + 5) env
        (Circ.forRange "i" (.lit 0) nE (Circ.mzInto (.var "i") (recE.add (.var "i"))))) = true := by
  rw [FormalRV.QParam.elab_forRange]
  refine FormalRV.QParam.isGround_unrollAsc (fun k => ?_) _
  rw [Circ.mzInto, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_measure, FormalRV.QParam.elab_cif,
    FormalRV.QParam.elab_X]
  rfl

theorem groverProg_elab_isGround (env : VarEnv) (f : Nat) :
    FormalRV.QParam.isGround (elabAt groverGenv [] (f + 17) env groverProg) = true := by
  show FormalRV.QParam.isGround
    (elabAt groverGenv [] (f + 15 + 1 + 1) env
      (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
        ⨾ Circ.forRange "t" (.lit 0) (.var "k")
            (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
              ⨾ FormalRV.QParamSpec.Programs.groverDiffusion)
        ⨾ Circ.forRange "i" (.lit 0) (.var "n")
            (Circ.mzInto (.var "i") (((GExpr.var "rec").add (.var "n")).add (.var "i"))))) = true
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
  simp only [FormalRV.QParam.isGround, Bool.and_eq_true]
  refine ⟨hBand_isGround [] env (f + 13) _, ?_, recordBand_isGround [] env (f + 10) _ _⟩
  -- the `k`-LOOP, at an ABSTRACT iteration count
  rw [FormalRV.QParam.elab_forRange]
  refine FormalRV.QParam.isGround_unrollAsc (fun t => ?_) _
  rw [FormalRV.QParam.elab_seq]
  simp only [FormalRV.QParam.isGround, Bool.and_eq_true]
  exact ⟨groverOracle_elab_isGround [] _ (f + 2) _ _ _,
         groverDiffusion_elab_isGround [] _ (f + 1)⟩

/-! ### §6. A finding Grover produces about the norm's own guard -/

/-- **`ctrlFree` ADMITS THE CONTROLLED PHASE — the repair this section used to record as a
    defect, now LANDED.**

    `Circ.toBaseCom` has a DEDICATED arm for `.ctrl q (.Rz t k)` (`GateLangLower.lean:105`, the
    ABC-decomposed `CRz`) which emits a single `Com.embedU` and never consults `Com.control?`, so
    it can never refuse — ∀ `q`, ∀ `t`, ∀ `k`, ∀ `dim`, ∀ `env`, ∀ `off`.

    This is exactly `mcz`'s shape (`Circ.Z q = Rz q 0`, so `ctrl c (Z t)` is a controlled phase),
    so it was the GUARD, not the program, that kept §2 Grover out of the norm's totality theorem.

    HISTORY, recorded so the repair is not re-litigated: this theorem previously ASSERTED
    `ctrlFree (Circ.ctrl q (Circ.Rz t k)) = false` and billed it as a compiled finding AGAINST
    `Norm.lean`.  The finding was correct; applying it (`Norm.lean`'s first `ctrlFree` arm) makes
    the old statement false, so the statement has been replaced by the fact it was arguing for. -/
theorem ctrlFree_admits_the_shape_the_lowering_always_accepts
    {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat) (q t k : GExpr) :
    FormalRV.QParamSpec.ctrlFree (Circ.ctrl q (Circ.Rz t k)) = true
      ∧ ((Circ.ctrl q (Circ.Rz t k)).toBaseCom aenv dim env off).isSome = true :=
  ⟨rfl, rfl⟩

/-- **THE ANTI-VACUITY CONTROL FOR THAT WIDENING.**  `ctrlFree` still REFUSES general quantum
    control, and it must: the lowering genuinely returns `none` on `ctrl q (X q)`
    (`Norm.lean`'s `comReady_does_not_imply_lowering`), so a `ctrlFree` that accepted every
    `.ctrl` would make `toBaseCom_isSome_of_comReady_ctrlFree` FALSE rather than merely
    inapplicable.  Widening the PHASE arm did not widen the guard into vacuity. -/
theorem ctrlFree_still_refuses_general_control (q t : GExpr) :
    FormalRV.QParamSpec.ctrlFree (Circ.ctrl q (Circ.X t)) = false := rfl

/-- …and the shape is REACHED by Grover: `mcz`'s phase kick is a controlled `Rz`. -/
theorem grover_mcz_uses_a_controlled_phase (ancE nE : GExpr) :
    Circ.ctrl ancE (Circ.Z nE) = Circ.ctrl ancE (Circ.Rz nE (.lit 0)) := rfl

#verify_clean FormalRV.Examples.Grover.Spec.andChain_defines
#verify_clean FormalRV.Examples.Grover.Spec.mcz_defines
#verify_clean FormalRV.Examples.Grover.Spec.groverOracle_defines
#verify_clean FormalRV.Examples.Grover.Spec.andChain_elab_isGround
#verify_clean FormalRV.Examples.Grover.Spec.mcz_elab_isGround
#verify_clean FormalRV.Examples.Grover.Spec.leafBand_elab_isGround
#verify_clean FormalRV.Examples.Grover.Spec.hBand_isGround
#verify_clean FormalRV.Examples.Grover.Spec.xBand_isGround
#verify_clean FormalRV.Examples.Grover.Spec.xMask_isGround
#verify_clean FormalRV.Examples.Grover.Spec.groverOracle_elab_isGround
#verify_clean FormalRV.Examples.Grover.Spec.groverDiffusion_elab_isGround
#verify_clean FormalRV.Examples.Grover.Spec.recordBand_isGround
#verify_clean FormalRV.Examples.Grover.Spec.groverProg_elab_isGround
#verify_clean FormalRV.Examples.Grover.Spec.ctrlFree_admits_the_shape_the_lowering_always_accepts
#verify_clean FormalRV.Examples.Grover.Spec.ctrlFree_still_refuses_general_control
#verify_clean FormalRV.Examples.Grover.Spec.grover_mcz_uses_a_controlled_phase


/-! ## §11. `grover_W` — DISCHARGED.  The program LOWERS, and no loop is empty

**The first of Grover's six obligations.**  ∀ `dim`, ∀ `env`, at every `W`-admitted point.

Two rules `Norm.lean` does not have had to be added, and both are consequences of §10's finding:

  * `lower_ctrl_Rz` — a controlled PHASE always lowers, by `rfl`.  This is exactly what `ctrlFree`
    withholds, so it is the repair stated as a usable rule rather than as a complaint.
  * `revOK` / `revOK_reverse` / `lower_revOK` — the uncompute.  `elab_inv` leaves a `Circ.reverse`,
    and lowering has to survive it.  A GENERAL "reverse preserves lowerability" is NOT available:
    `reverse` descends into `.ctrl` and nothing says `Com.control?` still succeeds on the reversed
    body.  What IS available is the fragment `reverse` acts on by leaf-identity and `seq`-swap —
    and the AND chain's elaborate is in it, which is all Grover needs.

`0 < comOps` is where `W`'s `2 ≤ n` earns its keep on this line.  Unlike §1 DJ — whose `X (var n)`
is a single unconditional leaf — EVERY band of Grover is indexed by `n` or `k`, so there is no
gate that survives at `n = 0`.  The first `H` band has `n ≥ 2` cells, each one `embedU`.

The second conjunct (`loopsLive`) is VACUOUS as `GadgetSpec` states it — §7's
`grover_loopsLive_is_vacuous` compiles that, and `grover_zero_trip_guard_is_alive_at_source` shows
the guard bites one step earlier, on the SOURCE.  Discharging it here is bookkeeping, not a guard.
-/

/-! ### §1. The two rules `Norm.lean` does not have -/

/-- The fragment `Circ.reverse` acts on by LEAF-IDENTITY and `seq`-swap.  Everything in it lowers
    unconditionally, which is what makes the uncompute's lowering free.

    A GENERAL "reverse preserves lowerability" is NOT available: `reverse` descends into `.ctrl`
    and nothing says `Com.control?` still succeeds on the reversed body. -/
def revOK : Circ → Bool
  | .skip | .X _ | .CX _ _ | .CCX _ _ _ | .H _ | .Rz _ _ | .measure _ _ => true
  | .seq a b => revOK a && revOK b
  | _ => false

theorem revOK_reverse : ∀ c : Circ, revOK c = true → revOK c.reverse = true := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ => intro h; exact h
  | seq a b iha ihb =>
      intro h
      simp only [revOK, Bool.and_eq_true] at h
      show revOK (Circ.seq b.reverse a.reverse) = true
      simp only [revOK, Bool.and_eq_true]
      exact ⟨ihb h.2, iha h.1⟩
  | prim _ _ | call _ _ _ | cif _ _ _ | ctrl _ _ _ | embed _ _ _ | ite _ _ _ _ _
  | forRange _ _ _ _ _ | forRangeH _ _ _ _ _ | forRangeDown _ _ _ _ | cifPar _ _ _ _ _ _ =>
      intro h; simp [revOK] at h

theorem lower_revOK {dim : Nat} (aenv : ArrEnv) : ∀ (c : Circ) (env : VarEnv) (off : Nat),
    revOK c = true → (c.toBaseCom aenv dim env off).isSome = true := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ => intro _ _ _; rfl
  | seq a b iha ihb =>
      intro env off h
      simp only [revOK, Bool.and_eq_true] at h
      exact FormalRV.QParamSpec.lower_seq aenv (iha env off h.1) (ihb env off h.2)
  | prim _ _ | call _ _ _ | cif _ _ _ | ctrl _ _ _ | embed _ _ _ | ite _ _ _ _ _
  | forRange _ _ _ _ _ | forRangeH _ _ _ _ _ | forRangeDown _ _ _ _ | cifPar _ _ _ _ _ _ =>
      intro _ _ h; simp [revOK] at h

/-- The `revOK` structural column as an instance of the ONE traversal (carrier `Unit`: a
    property, no value) — see `FormalRV/QParamSpec/Core/Ledger.lean`. -/
def revOKLedger : FormalRV.QParamSpec.Core.Ledger Unit :=
  FormalRV.QParamSpec.Core.Ledger.ofProp (fun c => revOK c = true) rfl
    (fun ha hb => by simp only [revOK, Bool.and_eq_true]; exact ⟨ha, hb⟩)

theorem revOK_unrollAsc {g : Nat → Circ} (hg : ∀ k, revOK (g k) = true) :
    ∀ n, revOK (FormalRV.QParam.unrollAsc g n) = true :=
  fun n => revOKLedger.unrollAsc (fun _ => ()) (fun _ => ()) rfl (fun _ => rfl) n
    (fun k _ => hg k)

/-! ### §2. The AND chain's elaborate is in that fragment, so its UNCOMPUTE lowers -/

theorem andChain_elab_revOK (aenv : ArrEnv) (env : VarEnv) (f : Nat) (nE ancE : GExpr) :
    revOK (elabAt groverGenv aenv (f + 4) env
      (Circ.call "andChain" [nE, ancE] MapExpr.idM)) = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := andChain_defines
  show revOK (elabAt groverGenv aenv (f + 1 + 1 + 1 + 1) env
    (Circ.call "andChain" [nE, ancE] MapExpr.idM)) = true
  rw [FormalRV.QParam.elab_call_idM groverGenv aenv (f + 1 + 1 + 1) env hfind [nE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show revOK (elabAt groverGenv aenv (f + 1 + 1 + 1) env
    (Circ.CCX (.lit 0) (.lit 1) (.lit (ancE.eval env aenv))
      ⨾ Circ.forRange "j" (.lit 1) ((GExpr.lit (nE.eval env aenv)).sub (.lit 2))
          (Circ.CCX ((GExpr.var "j").add (.lit 1))
            (((GExpr.lit (ancE.eval env aenv)).add (GExpr.var "j")).sub (.lit 1))
            ((GExpr.lit (ancE.eval env aenv)).add (GExpr.var "j"))))) = true
  rw [FormalRV.QParam.elab_seq]
  simp only [revOK, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [FormalRV.QParam.elab_CCX]; rfl
  · rw [FormalRV.QParam.elab_forRange]
    exact revOK_unrollAsc (fun j => by rw [FormalRV.QParam.elab_CCX]; rfl) _

theorem andChain_uncompute_lowers {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (off f : Nat)
    (nE ancE : GExpr) :
    (((elabAt groverGenv aenv (f + 4) env
        (Circ.call "andChain" [nE, ancE] MapExpr.idM)).reverse).toBaseCom aenv dim envL off).isSome
      = true :=
  lower_revOK aenv _ envL off (revOK_reverse _ (andChain_elab_revOK aenv env f nE ancE))

/-! ### §3. The equational band lowering, and `0 < comOps` -/

theorem comOps_foldl_pos {dim : Nat} (cell : Nat → BaseCom dim) (hc : ∀ k, 0 < comOps (cell k)) :
    ∀ n, 0 < n →
      0 < comOps ((List.range n).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip) := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (Nat.lt_irrefl 0)
  | succ k _ =>
      intro _
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      show 0 < comOps (Com.useq _ (cell k))
      simp only [comOps]
      have := hc k
      omega

/-! ### §4. Every component lowers -/

theorem hBand_lowers {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (g off : Nat) (nE : GExpr) :
    ((elabAt groverGenv aenv (g + 2) env
        (Circ.forRange "i" (.lit 0) nE (Circ.H (.var "i")))).toBaseCom aenv dim envL off).isSome
      = true := by
  rw [FormalRV.QParam.elab_forRange]
  exact FormalRV.QParamSpec.lower_unrollAsc aenv
    (fun k => by rw [FormalRV.QParam.elab_H]; exact FormalRV.QParamSpec.lower_H aenv _ envL off) _

theorem xBand_lowers {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (g off : Nat) (nE : GExpr) :
    ((elabAt groverGenv aenv (g + 2) env
        (Circ.forRange "i" (.lit 0) nE (Circ.X (.var "i")))).toBaseCom aenv dim envL off).isSome
      = true := by
  rw [FormalRV.QParam.elab_forRange]
  exact FormalRV.QParamSpec.lower_unrollAsc aenv
    (fun k => by rw [FormalRV.QParam.elab_X]; exact FormalRV.QParamSpec.lower_X aenv _ envL off) _

theorem xMask_lowers {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (g off : Nat)
    (nE sE : GExpr) :
    ((elabAt groverGenv aenv (g + 3) env
        (Circ.forRange "i" (.lit 0) nE
          (Circ.ite (GPred.testBit sE (.var "i")) Circ.skip
            (Circ.X (.var "i"))))).toBaseCom aenv dim envL off).isSome = true := by
  rw [FormalRV.QParam.elab_forRange]
  refine FormalRV.QParamSpec.lower_unrollAsc aenv (fun k => ?_) _
  rw [FormalRV.QParam.elab_ite]
  cases (GPred.testBit sE (GExpr.var "i")).eval
      (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv
  · simp only [Bool.false_eq_true, if_false, FormalRV.QParam.elab_X]
    exact FormalRV.QParamSpec.lower_X aenv _ envL off
  · simp only [if_true, FormalRV.QParam.elab_skip]
    exact FormalRV.QParamSpec.lower_skip aenv envL off

theorem andChain_lowers {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (f off : Nat)
    (nE ancE : GExpr) :
    ((elabAt groverGenv aenv (f + 4) env
        (Circ.call "andChain" [nE, ancE] MapExpr.idM)).toBaseCom aenv dim envL off).isSome
      = true :=
  lower_revOK aenv _ envL off (andChain_elab_revOK aenv env f nE ancE)

theorem mcz_lowers {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (f off : Nat)
    (nE ancE : GExpr) :
    ((elabAt groverGenv aenv (f + 9) env
        (Circ.call "mcz" [nE, ancE] MapExpr.idM)).toBaseCom aenv dim envL off).isSome = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := mcz_defines
  show ((elabAt groverGenv aenv (f + 8 + 1) env
    (Circ.call "mcz" [nE, ancE] MapExpr.idM)).toBaseCom aenv dim envL off).isSome = true
  rw [FormalRV.QParam.elab_call_idM groverGenv aenv (f + 8) env hfind [nE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show ((elabAt groverGenv aenv (f + 7 + 1) env
    (Circ.ite (GPred.nonzero ((GExpr.lit (nE.eval env aenv)).sub (.lit 2)))
      (Circ.call "andChain" [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM
        ⨾ Circ.ctrl (((GExpr.lit (ancE.eval env aenv)).add
              (GExpr.lit (nE.eval env aenv))).sub (.lit 3))
            (Circ.Z ((GExpr.lit (nE.eval env aenv)).sub (.lit 1)))
        ⨾ Circ.callRev "andChain"
            [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM)
      (Circ.CZ (.lit 0) (.lit 1)))).toBaseCom aenv dim envL off).isSome = true
  rw [FormalRV.QParam.elab_ite]
  by_cases hb : (GPred.nonzero ((GExpr.lit (nE.eval env aenv)).sub (.lit 2))).eval env aenv = true
  · rw [if_pos hb]
    show ((elabAt groverGenv aenv (f + 5 + 1 + 1) env
      (Circ.call "andChain" [_, _] MapExpr.idM ⨾ _ ⨾ Circ.callRev "andChain" [_, _] MapExpr.idM)).toBaseCom aenv dim envL off).isSome = true
    rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
    refine FormalRV.QParamSpec.lower_seq aenv (andChain_lowers aenv env envL (f + 1) off _ _)
      (FormalRV.QParamSpec.lower_seq aenv ?_ ?_)
    · rw [FormalRV.QParam.elab_ctrl]
      show ((Circ.ctrl _ (elabAt groverGenv aenv (f + 5) env (Circ.Rz _ (.lit 0)))).toBaseCom
        aenv dim envL off).isSome = true
      rw [FormalRV.QParam.elab_Rz]
      exact lower_ctrl_Rz aenv _ _ _ envL off
    · rw [FormalRV.QParam.elab_callRev groverGenv aenv _ env rfl]
      exact andChain_uncompute_lowers aenv env envL off (f + 1) _ _
  · rw [if_neg hb]
    show ((elabAt groverGenv aenv (f + 6 + 1) env
      (Circ.ctrl (.lit 0) (Circ.Rz (.lit 1) (.lit 0)))).toBaseCom aenv dim envL off).isSome = true
    rw [FormalRV.QParam.elab_ctrl]
    show ((Circ.ctrl _ (elabAt groverGenv aenv (f + 6) env (Circ.Rz (.lit 1) (.lit 0)))).toBaseCom
      aenv dim envL off).isSome = true
    rw [FormalRV.QParam.elab_Rz]
    exact lower_ctrl_Rz aenv _ _ _ envL off

theorem groverOracle_lowers {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (f off : Nat)
    (nE sE ancE : GExpr) :
    ((elabAt groverGenv aenv (f + 12) env
        (Circ.call "groverOracle" [nE, sE, ancE] MapExpr.idM)).toBaseCom aenv dim envL off).isSome
      = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := groverOracle_defines
  show ((elabAt groverGenv aenv (f + 11 + 1) env
    (Circ.call "groverOracle" [nE, sE, ancE] MapExpr.idM)).toBaseCom aenv dim envL off).isSome
      = true
  rw [FormalRV.QParam.elab_call_idM groverGenv aenv (f + 11) env hfind [nE, sE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show ((elabAt groverGenv aenv (f + 9 + 1 + 1) env
    (Circ.forRange "i" (.lit 0) (.lit (nE.eval env aenv))
        (Circ.ite (GPred.testBit (.lit (sE.eval env aenv)) (.var "i")) Circ.skip
          (Circ.X (.var "i")))
      ⨾ Circ.call "mcz" [.lit (nE.eval env aenv), .lit (ancE.eval env aenv)] MapExpr.idM
      ⨾ Circ.forRange "i" (.lit 0) (.lit (nE.eval env aenv))
          (Circ.ite (GPred.testBit (.lit (sE.eval env aenv)) (.var "i")) Circ.skip
            (Circ.X (.var "i"))))).toBaseCom aenv dim envL off).isSome = true
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
  exact FormalRV.QParamSpec.lower_seq aenv (xMask_lowers aenv env envL (f + 6) off _ _)
    (FormalRV.QParamSpec.lower_seq aenv (mcz_lowers aenv env envL f off _ _)
      (xMask_lowers aenv env envL (f + 6) off _ _))

theorem groverDiffusion_lowers {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (f off : Nat) :
    ((elabAt groverGenv aenv (f + 13) env
        FormalRV.QParamSpec.Programs.groverDiffusion).toBaseCom aenv dim envL off).isSome = true := by
  show ((elabAt groverGenv aenv (f + 9 + 1 + 1 + 1 + 1) env
    (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
      ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.X (.var "i"))
      ⨾ Circ.call "mcz" [.var "n", .var "anc"] MapExpr.idM
      ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.X (.var "i"))
      ⨾ Circ.forRange "i" (.lit 0) (.var "n")
          (Circ.H (.var "i")))).toBaseCom aenv dim envL off).isSome = true
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq,
    FormalRV.QParam.elab_seq]
  exact FormalRV.QParamSpec.lower_seq aenv (hBand_lowers aenv env envL (f + 10) off _)
    (FormalRV.QParamSpec.lower_seq aenv (xBand_lowers aenv env envL (f + 10) off _)
      (FormalRV.QParamSpec.lower_seq aenv (mcz_lowers aenv env envL f off _ _)
        (FormalRV.QParamSpec.lower_seq aenv (xBand_lowers aenv env envL (f + 10) off _)
          (hBand_lowers aenv env envL (f + 10) off _))))

/-- The cell is `Circ.mzInto`: no `CX` leg any more, because the measurement writes the record
    slot itself, so the `cif` body is a single `X` rather than a `seq`. -/
theorem recordBand_lowers {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (g off : Nat)
    (nE recE : GExpr) :
    ((elabAt groverGenv aenv (g + 5) env
        (Circ.forRange "i" (.lit 0) nE
          (Circ.mzInto (.var "i") (recE.add (.var "i"))))).toBaseCom aenv dim envL off).isSome
      = true := by
  rw [FormalRV.QParam.elab_forRange]
  refine FormalRV.QParamSpec.lower_unrollAsc aenv (fun k => ?_) _
  rw [Circ.mzInto, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_measure, FormalRV.QParam.elab_cif,
    FormalRV.QParam.elab_X]
  exact FormalRV.QParamSpec.lower_seq aenv (FormalRV.QParamSpec.lower_measure aenv _ _ envL off)
    (FormalRV.QParamSpec.lower_cif aenv (FormalRV.QParamSpec.lower_X aenv _ envL off))

/-! ### §5. `grover_W` — the program LOWERS, does something, and no loop is empty -/

/-- The `H` band's lowering, NAMED — needed because `0 < comOps` is a fact about the term, not
    about its existence. -/
theorem hBand_lowers_eq {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (g off : Nat) (nE : GExpr) :
    (elabAt groverGenv aenv (g + 2) env
        (Circ.forRange "i" (.lit 0) nE (Circ.H (.var "i")))).toBaseCom aenv dim env off
      = some ((List.range (nE.eval env aenv - (GExpr.lit 0).eval env aenv)).foldl
          (fun acc k => Com.useq acc
            (Com.embedU (BaseUCom.H (off + ((GExpr.lit 0).eval env aenv + k))))) Com.cskip) := by
  rw [FormalRV.QParam.elab_forRange]
  exact lower_unrollAsc_eq (fun k => by rw [FormalRV.QParam.elab_H]; rfl) _

/-- **DISCHARGED — `grover_W`.**  ∀ `dim`, ∀ `env`, at every `W`-admitted point: the
    elaboration of `FormalRV.QParamSpec.Programs.grover` LOWERS into the canonical IR, the lowering does at
    least one operation, and `loopsRun` accepts it.

    `0 < comOps` is where `W`'s `2 ≤ n` earns its keep on this line: EVERY band of Grover is
    indexed by `n` or `k`, so unlike §1 DJ there is no unconditional leaf to appeal to.  The first
    `H` band has `n ≥ 2` cells, each a single `embedU`.

    The second conjunct is VACUOUS as `GadgetSpec` states it (§7's
    `grover_loopsLive_is_vacuous`); the guard that bites is on the SOURCE
    (`grover_zero_trip_guard_is_alive_at_source`).  Discharging it here is bookkeeping. -/
theorem grover_W_holds : grover_W := by
  intro dim env hw
  obtain ⟨n, k, s, anc, rec, henv, hW⟩ := hw
  subst henv
  have hn : 0 < n := by have := hW.hn; omega
  refine ⟨?_, ?_⟩
  · -- ── LOWERS ──
    show ∃ C : BaseCom dim,
      (elabAt groverGenv [] 32 (groverEnv n k s anc rec) groverProg).toBaseCom [] dim
        (groverEnv n k s anc rec) 0 = some C ∧ 0 < comOps C
    show ∃ C : BaseCom dim,
      (elabAt groverGenv [] (15 + 1 + 1) (groverEnv n k s anc rec)
        (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
          ⨾ Circ.forRange "t" (.lit 0) (.var "k")
              (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
                ⨾ FormalRV.QParamSpec.Programs.groverDiffusion)
          ⨾ Circ.forRange "i" (.lit 0) (.var "n")
              (Circ.mzInto (.var "i")
                (((GExpr.var "rec").add (.var "n")).add (.var "i"))))).toBaseCom [] dim
        (groverEnv n k s anc rec) 0 = some C ∧ 0 < comOps C
    rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
    obtain ⟨C2, h2⟩ := Option.isSome_iff_exists.mp
      (show ((elabAt groverGenv [] 15 (groverEnv n k s anc rec)
          (Circ.forRange "t" (.lit 0) (.var "k")
            (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
              ⨾ FormalRV.QParamSpec.Programs.groverDiffusion))).toBaseCom [] dim
          (groverEnv n k s anc rec) 0).isSome = true by
        rw [FormalRV.QParam.elab_forRange]
        refine FormalRV.QParamSpec.lower_unrollAsc [] (fun t => ?_) _
        rw [FormalRV.QParam.elab_seq]
        exact FormalRV.QParamSpec.lower_seq [] (groverOracle_lowers [] _ _ 1 0 _ _ _)
          (groverDiffusion_lowers [] _ _ 0 0))
    obtain ⟨C3, h3⟩ := Option.isSome_iff_exists.mp
      (recordBand_lowers (dim := dim) [] (groverEnv n k s anc rec) (groverEnv n k s anc rec) 10 0
        (.var "n") ((GExpr.var "rec").add (.var "n")))
    refine ⟨_, FormalRV.QParamSpec.lower_seq_eq []
      (hBand_lowers_eq (dim := dim) [] (groverEnv n k s anc rec) 14 0 (.var "n"))
      (FormalRV.QParamSpec.lower_seq_eq [] h2 h3), ?_⟩
    simp only [comOps]
    -- `exact` (defeq), not `omega`: the fold appears with `Com.useq acc _` in one place and the
    -- dot-notation `acc.useq _` in the other, and `omega` treats those as DIFFERENT atoms.
    exact Nat.lt_of_lt_of_le
      (comOps_foldl_pos
        (fun k_1 => (Com.embedU (BaseUCom.H
          (0 + ((GExpr.lit 0).eval (groverEnv n k s anc rec) [] + k_1))) : BaseCom dim))
        (fun _ => by simp [comOps]) n hn)
      (Nat.le_add_right _ _)
  · -- ── loopsLive: a GROUND circuit has no loop to run ──
    exact FormalRV.QParamSpec.loopsRun_of_isGround _ (groverProg_elab_isGround _ 15) []
      (groverEnv n k s anc rec)

#verify_clean FormalRV.Examples.Grover.Spec.revOK_reverse
#verify_clean FormalRV.Examples.Grover.Spec.lower_revOK
#verify_clean FormalRV.Examples.Grover.Spec.revOK_unrollAsc
#verify_clean FormalRV.Examples.Grover.Spec.andChain_elab_revOK
#verify_clean FormalRV.Examples.Grover.Spec.andChain_uncompute_lowers
#verify_clean FormalRV.QParamSpec.lower_unrollAsc_eq
#verify_clean FormalRV.Examples.Grover.Spec.comOps_foldl_pos
#verify_clean FormalRV.Examples.Grover.Spec.hBand_lowers
#verify_clean FormalRV.Examples.Grover.Spec.xBand_lowers
#verify_clean FormalRV.Examples.Grover.Spec.xMask_lowers
#verify_clean FormalRV.Examples.Grover.Spec.andChain_lowers
#verify_clean FormalRV.Examples.Grover.Spec.mcz_lowers
#verify_clean FormalRV.Examples.Grover.Spec.groverOracle_lowers
#verify_clean FormalRV.Examples.Grover.Spec.groverDiffusion_lowers
#verify_clean FormalRV.Examples.Grover.Spec.recordBand_lowers
#verify_clean FormalRV.Examples.Grover.Spec.hBand_lowers_eq
#verify_clean FormalRV.Examples.Grover.Spec.grover_W_holds

end FormalRV.Examples.Grover.Spec
