/-
  Exercise.Spec.MeasAdderResource — THE RESOURCE COLUMN OF `Exercise/Spec/MeasAdder.lean`.

  Targets FOUR of the ten hypotheses of `measAdderSpec`: `hR`, `hRsame`, `hRspace`, `hRdepth`.

  ⚠ THE `R` PATH IS INDEPENDENT.  No PROOF below mentions `BaseCom`, `c_eval`, `pureOf`, `proj` or
  a matrix — the two-path discipline of `Exercise/Spec/Norm.lean`'s header, made structural.  The
  only objects the proofs touch are `Circ`, `Cost`, `CostExpr`, `Circ.costN?`, `Circ.costSym`,
  `Circ.pevalAt`, `Circ.wires`, `Layering.opSupports` and `ExH.circDepth`/`opWires`.
  (`measAdderSpec_resourceSlotsFilled` names `BaseCom` only because `measAdderSpec`'s OTHER
  hypotheses do — it supplies none of them.)
-/
import Exercise.Spec.MeasAdder
import Exercise.Spec.DJ
import Exercise.Spec.Grover

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace Exercise.Spec.MeasAdder

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Lang (elabAt)
open FormalRV.Lang.ExH (circDepth opWires)
open FormalRV.Shor.Program.Layering (opSupports)
open Exercise.Programs (measAdder)

/-! ## §R0. THE ELEVEN GADGETS, DOC-INSENSITIVELY

⚠ Identical text to `.refactor/MeasAdderStructure.lean` §S1 — the two lanes ran concurrently and
each must compile standalone.  On merge these eleven are ONE copy, not two.  `GadgetDef` carries a
`doc : String`, so the `∃ d, find = some d ∧ d.params = … ∧ d.body = …` shape (`DJ.lean:930`) is
mandatory; a `find = some ⟨…⟩` equation would break on a docstring edit. -/

theorem gidneyFirst_defines :
    ∃ d : GadgetDef, genv.find "gidneyFirst" = some d
      ∧ d.params = ([] : List String)
      ∧ d.body = ((Circ.CCX (.lit 0) (.lit 1) (.lit 2) ⨾ Circ.CX (.lit 2) (.lit 3))
                    ⨾ Circ.CX (.lit 2) (.lit 4)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gidneyInterior_defines :
    ∃ d : GadgetDef, genv.find "gidneyInterior" = some d
      ∧ d.params = ["i"]
      ∧ d.body =
          (((Circ.CCX (GExpr.mul (.lit 3) (.var "i"))
                      (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))
                      (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))
               ⨾ Circ.CX (GExpr.add (GExpr.mul (.lit 3) (GExpr.sub (.var "i") (.lit 1))) (.lit 2))
                         (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2)))
              ⨾ Circ.CX (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))
                        (GExpr.mul (.lit 3) (GExpr.add (.var "i") (.lit 1))))
             ⨾ Circ.CX (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))
                       (GExpr.add (GExpr.mul (.lit 3) (GExpr.add (.var "i") (.lit 1)))
                                  (.lit 1))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gidneyLast_defines :
    ∃ d : GadgetDef, genv.find "gidneyLast" = some d
      ∧ d.params = ["i"]
      ∧ d.body =
          (Circ.CCX (GExpr.mul (.lit 3) (.var "i"))
                    (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))
                    (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))
             ⨾ Circ.ite (GPred.nonzero (.var "i"))
                 (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (GExpr.sub (.var "i") (.lit 1))) (.lit 2))
                          (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2)))
                 Circ.skip) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gidneyForwardProp_defines :
    ∃ d : GadgetDef, genv.find "gidneyForwardProp" = some d
      ∧ d.params = ["m"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0) (.var "m")
            (Circ.ite (GPred.nonzero (.var "i"))
              (Circ.call "gidneyInterior" [.var "i"] MapExpr.idM)
              (Circ.call "gidneyFirst" [] MapExpr.idM)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gidneyForward_defines :
    ∃ d : GadgetDef, genv.find "gidneyForward" = some d
      ∧ d.params = ["n"]
      ∧ d.body =
          (Circ.call "gidneyForwardProp" [GExpr.sub (.var "n") (.lit 1)] MapExpr.idM
             ⨾ Circ.call "gidneyLast" [GExpr.sub (.var "n") (.lit 1)] MapExpr.idM) :=
  ⟨_, rfl, rfl, rfl⟩

theorem finalCxCascade_defines :
    ∃ d : GadgetDef, genv.find "finalCxCascade" = some d
      ∧ d.params = ["n"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0) (.var "n")
            (Circ.CX (GExpr.mul (.lit 3) (.var "i"))
                     (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gidneyMeasLastRev_defines :
    ∃ d : GadgetDef, genv.find "gidneyMeasLastRev" = some d
      ∧ d.params = ["i", "cb"]
      ∧ d.body =
          (Circ.ite (GPred.nonzero (.var "i"))
              (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (GExpr.sub (.var "i") (.lit 1))) (.lit 2))
                       (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2)))
              Circ.skip
            ⨾ (Circ.H (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))
               ⨾ (Circ.measure (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))
                               (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))
                  ⨾ Circ.cif (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))
                      ((Circ.X (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))
                          ⨾ (Circ.ctrl (GExpr.mul (.lit 3) (.var "i"))
                               (Circ.Rz (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))
                                        (.lit 0))
                             ⨾ Circ.X (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))))
                       ⨾ Circ.X (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2)))))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gidneyMeasInteriorRev_defines :
    ∃ d : GadgetDef, genv.find "gidneyMeasInteriorRev" = some d
      ∧ d.params = ["i", "cb"]
      ∧ d.body =
          (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))
                   (GExpr.add (GExpr.mul (.lit 3) (GExpr.add (.var "i") (.lit 1))) (.lit 1))
            ⨾ (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))
                       (GExpr.mul (.lit 3) (GExpr.add (.var "i") (.lit 1)))
               ⨾ (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (GExpr.sub (.var "i") (.lit 1))) (.lit 2))
                          (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))
                  ⨾ (Circ.H (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))
                     ⨾ (Circ.measure (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))
                                     (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))
                        ⨾ Circ.cif (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))
                            ((Circ.X (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))
                                ⨾ (Circ.ctrl (GExpr.mul (.lit 3) (.var "i"))
                                     (Circ.Rz (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))
                                              (.lit 0))
                                   ⨾ Circ.X (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))))
                             ⨾ Circ.X (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2)))))))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gidneyMeasFirstRev_defines :
    ∃ d : GadgetDef, genv.find "gidneyMeasFirstRev" = some d
      ∧ d.params = ["cb"]
      ∧ d.body =
          (Circ.CX (.lit 2) (.lit 4)
            ⨾ (Circ.CX (.lit 2) (.lit 3)
               ⨾ (Circ.H (.lit 2)
                  ⨾ (Circ.measure (.lit 2) (.lit 2)
                     ⨾ Circ.cif (.lit 2)
                         ((Circ.X (.lit 1)
                             ⨾ (Circ.ctrl (.lit 0) (Circ.Rz (.lit 1) (.lit 0))
                                ⨾ Circ.X (.lit 1)))
                          ⨾ Circ.X (.lit 2)))))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gidneyMeasReverse_defines :
    ∃ d : GadgetDef, genv.find "gidneyMeasReverse" = some d
      ∧ d.params = ["n", "cb"]
      ∧ d.body =
          (Circ.call "gidneyMeasLastRev" [GExpr.sub (.var "n") (.lit 1), .var "cb"] MapExpr.idM
            ⨾ (Circ.forRange "k" (.lit 0) (GExpr.sub (.var "n") (.lit 2))
                 (Circ.call "gidneyMeasInteriorRev"
                   [GExpr.sub (GExpr.sub (.var "n") (.lit 2)) (.var "k"), .var "cb"] MapExpr.idM)
               ⨾ Circ.call "gidneyMeasFirstRev" [.var "cb"] MapExpr.idM)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gidneyAddMeasured_defines :
    ∃ d : GadgetDef, genv.find "gidneyAddMeasured" = some d
      ∧ d.params = ["n", "cb"]
      ∧ d.body =
          (Circ.call "gidneyForward" [.var "n"] MapExpr.idM
            ⨾ (Circ.call "finalCxCascade" [.var "n"] MapExpr.idM
               ⨾ Circ.call "gidneyMeasReverse" [.var "n", .var "cb"] MapExpr.idM)) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ## §R1. THE FOUR REUSABLE COST RULES

Three of them are IMPORTED, not re-derived (`Grover.cost_seq`, `Grover.cost_unrollAsc_const`,
`Grover.cost_add_eq`, `DJ.foldl_const_cliff`).  Only the head/rest loop rule is new: `measAdder`'s
forward propagation is the one loop in the exercise suite whose FIRST cell differs from the rest
(`gidneyFirst` at `i = 0`, `gidneyInterior` after), so `cost_unrollAsc_const` cannot see it. -/

/-- ★ **THE COST OF AN UNROLLED LOOP WHOSE FIRST CELL DIFFERS FROM THE REST.**  `elabAt` produces
    `unrollAsc`, whose cell `0` is the innermost, so the head is the `i = 0` cell.  ∀ trip count. -/
theorem cost_unrollAsc_head_rest (env : VarEnv) (aenv : ArrEnv) (nc : Nat) (c0 c : Cost)
    {g : Nat → Circ}
    (h0 : (g 0).costN? nc env aenv = some c0)
    (hs : ∀ k, (g (k+1)).costN? nc env aenv = some c) :
    ∀ m, (FormalRV.Lang.unrollAsc g (m+1)).costN? nc env aenv
      = some { t := c0.t + m * c.t, toff := c0.toff + m * c.toff, cliff := c0.cliff + m * c.cliff,
               rot := c0.rot + m * c.rot, meas := c0.meas + m * c.meas } := by
  intro m
  induction m with
  | zero =>
      rw [FormalRV.Lang.unrollAsc_succ]
      show (match (FormalRV.Lang.unrollAsc g 0).costN? nc env aenv, (g 0).costN? nc env aenv with
            | some x, some y => some (x + y) | _, _ => none) = _
      rw [h0]
      show (match some ({} : Cost), some c0 with
            | some x, some y => some (x + y) | _, _ => none) = _
      cases c0
      simp [Exercise.Spec.Grover.cost_add_eq]
  | succ k ih =>
      rw [FormalRV.Lang.unrollAsc_succ]
      show (match (FormalRV.Lang.unrollAsc g (k+1)).costN? nc env aenv,
              (g (k+1)).costN? nc env aenv with
            | some x, some y => some (x + y) | _, _ => none) = _
      rw [ih, hs k]
      cases c0; cases c
      simp [Exercise.Spec.Grover.cost_add_eq, Nat.succ_mul]
      omega

/-- A compile-time branch whose predicate is TRUE costs its `then` arm. -/
private theorem cost_elab_ite_pos {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (p : GPred)
    (a b : Circ) (hp : p.eval eenv aenv = true) {x : Cost}
    (ha : (elabAt genv aenv f eenv a).costN? 0 lenv aenv = some x) :
    (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)).costN? 0 lenv aenv = some x := by
  rw [FormalRV.Lang.elab_ite_true genv aenv f eenv hp]; exact ha

/-- …and a FALSE predicate costs its `else` arm. -/
private theorem cost_elab_ite_neg {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (p : GPred)
    (a b : Circ) (hp : p.eval eenv aenv = false) {x : Cost}
    (hb : (elabAt genv aenv f eenv b).costN? 0 lenv aenv = some x) :
    (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)).costN? 0 lenv aenv = some x := by
  rw [FormalRV.Lang.elab_ite_false genv aenv f eenv hp]; exact hb

/-! ## §R2. THE PER-GADGET COST LEDGER ON THE ELABORATE

One lemma per gadget, at the SAME fuel budgets as `.refactor/MeasAdderStructure.lean` §S2/§S4 —
they are forced by the definitions, not chosen.

⚠ **TWO ENVIRONMENTS.**  `eenv` is the ELABORATION environment (a `forRange` extends it with its
binder); `lenv` is the environment the cost walk reads.  They are independent here because the
elaborate is GROUND — `Grover.costN_env_irrel` is the theorem that says so — but the lemmas are
stated at both so that a loop's cell, elaborated at `("i", …) :: eenv` and costed at `lenv`,
type-checks without a side condition. -/

theorem gidneyFirst_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    (elabAt genv aenv (f + 4) eenv (Circ.call "gidneyFirst" args m)).costN? 0 lenv aenv
      = some { t := 7, toff := 1, cliff := 2 } := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyFirst_defines
  show (elabAt genv aenv (f + 3 + 1) eenv (Circ.call "gidneyFirst" args m)).costN? 0 lenv aenv = _
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 3) eenv hfind args hm, hbody,
    show f + 3 = f+1+1+1 from rfl]
  simp only [Circ.substE, FormalRV.Lang.elab_seq, FormalRV.Lang.elab_CCX, FormalRV.Lang.elab_CX]
  rfl

theorem gidneyInterior_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    (elabAt genv aenv (f + 5) eenv (Circ.call "gidneyInterior" args m)).costN? 0 lenv aenv
      = some { t := 7, toff := 1, cliff := 3 } := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyInterior_defines
  show (elabAt genv aenv (f + 4 + 1) eenv (Circ.call "gidneyInterior" args m)).costN? 0 lenv aenv = _
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 4) eenv hfind args hm, hbody,
    show f + 4 = f+1+1+1+1 from rfl]
  simp only [Circ.substE, FormalRV.Lang.elab_seq, FormalRV.Lang.elab_CCX, FormalRV.Lang.elab_CX]
  rfl

/-- ⚠ `gidneyLast`'s incoming-carry `CX` sits behind the `i ≠ 0` TRUNCATION GUARD, so its cost is
    `cliff 1` only where the guard fires.  The hypothesis is the guard, stated rather than assumed:
    at `i = 0` the cost is `cliff 0` and the `n = 1` degeneracy `measAdder_W` excludes is visible
    here on the `R` side too. -/
theorem gidneyLast_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (iE : GExpr)
    (m : MapExpr) (hm : m.isId = true) (hi : iE.eval eenv aenv ≠ 0) :
    (elabAt genv aenv (f + 4) eenv (Circ.call "gidneyLast" [iE] m)).costN? 0 lenv aenv
      = some { t := 7, toff := 1, cliff := 1 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyLast_defines
  show (elabAt genv aenv (f + 3 + 1) eenv (Circ.call "gidneyLast" [iE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 3) eenv hfind [iE] hm, hparams, hbody,
    show f + 3 = f+1+1+1 from rfl]
  refine Eq.trans (Exercise.Spec.Grover.cost_seq (x := { t := 7, toff := 1 }) rfl
    (cost_elab_ite_pos eenv lenv (f+1) _ _ _ ?_ (x := { cliff := 1 }) rfl)) ?_
  · show (iE.eval eenv aenv != 0) = true
    simp [hi]
  · rfl

theorem finalCxCascade_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (nE : GExpr)
    (m : MapExpr) (hm : m.isId = true) (nv : Nat) (hnE : nE.eval eenv aenv = nv) :
    (elabAt genv aenv (f + 3) eenv (Circ.call "finalCxCascade" [nE] m)).costN? 0 lenv aenv
      = some { cliff := nv } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := finalCxCascade_defines
  show (elabAt genv aenv (f + 2 + 1) eenv (Circ.call "finalCxCascade" [nE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 2) eenv hfind [nE] hm, hparams, hbody,
    show f + 2 = f+1+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.Lang.elab_forRange]
  show (FormalRV.Lang.unrollAsc
      (fun k => elabAt genv aenv (f+1) (("i", (0:Nat) + k) :: eenv)
        (Circ.CX (GExpr.mul (.lit 3) (.var "i"))
                 (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))))
      (nE.eval eenv aenv - 0)).costN? 0 lenv aenv = _
  rw [Nat.sub_zero, hnE]
  refine Eq.trans (Exercise.Spec.Grover.cost_unrollAsc_const lenv aenv 0 { cliff := 1 }
    (fun k => rfl) _) ?_
  simp

/-- **★ THE X-BASIS MEASURED AND-UNCOMPUTE RELEASE COSTS `cliff 7`, `meas 1`** — ∀ `r`, `t`, `c`.

    `H` 1 + `measure` 1 + the `cif` body (`X` 1, `CZ` 3, `X` 1, `X` 1).  ⚠ The `3` is
    `crzCost 0 = { cliff := 3 }` (`GateLang.lean:1449`, `CZ = H·CX·H`) — the cell that the
    computational-basis `Circ.mz` this program used to carry costs `1`, and the `+6` per release is
    the whole of the `8n−6 → 14n−6` correction `MeasAdder.lean` §4 records. -/
theorem release_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (r t c : GExpr) :
    (elabAt genv aenv (f + 8) eenv
        (Circ.H c ⨾ (Circ.measure c c ⨾ Circ.cif c
          ((Circ.X t ⨾ (Circ.ctrl r (Circ.Rz t (.lit 0)) ⨾ Circ.X t))
            ⨾ Circ.X c)))).costN? 0 lenv aenv
      = some { cliff := 7, meas := 1 } := by
  rw [show f + 8 = f+1+1+1+1+1+1+1+1 from rfl]
  simp only [FormalRV.Lang.elab_seq, FormalRV.Lang.elab_H, FormalRV.Lang.elab_measure,
    FormalRV.Lang.elab_cif, FormalRV.Lang.elab_X, FormalRV.Lang.elab_ctrl, FormalRV.Lang.elab_Rz]
  rfl

theorem gidneyMeasLastRev_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (hi : iE.eval eenv aenv ≠ 0) :
    (elabAt genv aenv (f + 10) eenv (Circ.call "gidneyMeasLastRev" [iE, cbE] m)).costN? 0 lenv aenv
      = some { cliff := 8, meas := 1 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasLastRev_defines
  show (elabAt genv aenv (f + 9 + 1) eenv
    (Circ.call "gidneyMeasLastRev" [iE, cbE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 9) eenv hfind [iE, cbE] hm, hparams, hbody,
    show f + 9 = f+8+1 from rfl]
  refine Eq.trans (Exercise.Spec.Grover.cost_seq
    (cost_elab_ite_pos eenv lenv (f+7) _ _ _ ?_ (x := { cliff := 1 }) rfl)
    (release_elab_cost eenv lenv f _ _ _)) ?_
  · show (iE.eval eenv aenv != 0) = true
    simp [hi]
  · rfl

theorem gidneyMeasInteriorRev_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (m : MapExpr) (hm : m.isId = true) :
    (elabAt genv aenv (f + 12) eenv
      (Circ.call "gidneyMeasInteriorRev" args m)).costN? 0 lenv aenv
      = some { cliff := 10, meas := 1 } := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyMeasInteriorRev_defines
  show (elabAt genv aenv (f + 11 + 1) eenv
    (Circ.call "gidneyMeasInteriorRev" args m)).costN? 0 lenv aenv = _
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 11) eenv hfind args hm, hbody,
    show f + 11 = f+8+1+1+1 from rfl]
  refine Eq.trans (Exercise.Spec.Grover.cost_seq (x := { cliff := 1 }) rfl
    (Exercise.Spec.Grover.cost_seq (x := { cliff := 1 }) rfl
      (Exercise.Spec.Grover.cost_seq (x := { cliff := 1 }) rfl
        (release_elab_cost eenv lenv f _ _ _)))) ?_
  rfl

theorem gidneyMeasFirstRev_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (m : MapExpr) (hm : m.isId = true) :
    (elabAt genv aenv (f + 11) eenv (Circ.call "gidneyMeasFirstRev" args m)).costN? 0 lenv aenv
      = some { cliff := 9, meas := 1 } := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyMeasFirstRev_defines
  show (elabAt genv aenv (f + 10 + 1) eenv
    (Circ.call "gidneyMeasFirstRev" args m)).costN? 0 lenv aenv = _
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 10) eenv hfind args hm, hbody,
    show f + 10 = f+8+1+1 from rfl]
  refine Eq.trans (Exercise.Spec.Grover.cost_seq (x := { cliff := 1 }) rfl
    (Exercise.Spec.Grover.cost_seq (x := { cliff := 1 }) rfl
      (release_elab_cost eenv lenv f _ _ _))) ?_
  rfl

/-- **★★ THE FORWARD PROPAGATION LOOP**, at an ABSTRACT trip count `j + 1`.  This is the one loop
    in the suite whose head cell differs from its tail: `gidneyFirst` (`cliff 2`, no incoming carry)
    at `i = 0`, `gidneyInterior` (`cliff 3`) afterwards.  `1 ≤ m` is not tidiness — at zero trips the
    `ite` on the binder never fires and there is no `gidneyFirst` to charge. -/
theorem gidneyForwardProp_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (mE : GExpr)
    (m : MapExpr) (hm : m.isId = true) (j : Nat) (hmE : mE.eval eenv aenv = j + 1) :
    (elabAt genv aenv (f + 8) eenv (Circ.call "gidneyForwardProp" [mE] m)).costN? 0 lenv aenv
      = some { t := 7 * (j+1), toff := j+1, cliff := 3 * j + 2 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyForwardProp_defines
  show (elabAt genv aenv (f + 7 + 1) eenv
    (Circ.call "gidneyForwardProp" [mE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 7) eenv hfind [mE] hm, hparams, hbody,
    show f + 7 = f+6+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.Lang.elab_forRange]
  show (FormalRV.Lang.unrollAsc
      (fun k => elabAt genv aenv (f+6) (("i", (0:Nat) + k) :: eenv)
        (Circ.ite (GPred.nonzero (.var "i"))
          (Circ.call "gidneyInterior" [.var "i"] MapExpr.idM)
          (Circ.call "gidneyFirst" [] MapExpr.idM)))
      (mE.eval eenv aenv - 0)).costN? 0 lenv aenv = _
  rw [hmE, Nat.sub_zero]
  refine Eq.trans (cost_unrollAsc_head_rest lenv aenv 0
    { t := 7, toff := 1, cliff := 2 } { t := 7, toff := 1, cliff := 3 } ?_ ?_ j) ?_
  · exact cost_elab_ite_neg _ lenv (f+5) _ _ _ rfl
      (gidneyFirst_elab_cost (("i", (0:Nat) + 0) :: eenv) lenv (f+1) _ _ rfl)
  · intro k
    exact cost_elab_ite_pos _ lenv (f+5) _ _ _ rfl
      (gidneyInterior_elab_cost (("i", (0:Nat) + (k+1)) :: eenv) lenv f _ _ rfl)
  · simp only [Option.some_inj, Cost.mk.injEq]
    try (and_intros <;> first | omega | trivial)

theorem gidneyForward_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (nE : GExpr)
    (m : MapExpr) (hm : m.isId = true) (j : Nat) (hnE : nE.eval eenv aenv = j + 2) :
    (elabAt genv aenv (f + 10) eenv (Circ.call "gidneyForward" [nE] m)).costN? 0 lenv aenv
      = some { t := 7 * (j+2), toff := j+2, cliff := 3 * j + 3 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyForward_defines
  show (elabAt genv aenv (f + 9 + 1) eenv (Circ.call "gidneyForward" [nE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 9) eenv hfind [nE] hm, hparams, hbody,
    show f + 9 = f+8+1 from rfl]
  refine Eq.trans (Exercise.Spec.Grover.cost_seq
    (gidneyForwardProp_elab_cost eenv lenv f _ _ rfl j ?_)
    (gidneyLast_elab_cost eenv lenv (f+4) _ _ rfl ?_)) ?_
  · show nE.eval eenv aenv - 1 = j + 1
    rw [hnE]
    omega
  · show nE.eval eenv aenv - 1 ≠ 0
    rw [hnE]; omega
  · simp only [Option.some_inj, Exercise.Spec.Grover.cost_add_eq, Cost.mk.injEq]
    try (and_intros <;> first | omega | trivial)

theorem gidneyMeasReverse_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (j : Nat) (hnE : nE.eval eenv aenv = j + 2) :
    (elabAt genv aenv (f + 16) eenv (Circ.call "gidneyMeasReverse" [nE, cbE] m)).costN? 0 lenv aenv
      = some { cliff := 10 * j + 17, meas := j + 2 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasReverse_defines
  show (elabAt genv aenv (f + 15 + 1) eenv
    (Circ.call "gidneyMeasReverse" [nE, cbE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 15) eenv hfind [nE, cbE] hm, hparams, hbody,
    show f + 15 = f+14+1 from rfl]
  have hloop :
      (elabAt genv aenv (f + 13) eenv
        (Circ.forRange "k" (.lit 0) (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2))
          (Circ.call "gidneyMeasInteriorRev"
            [GExpr.sub (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2)) (.var "k"),
             .lit (cbE.eval eenv aenv)] MapExpr.idM))).costN? 0 lenv aenv
        = some { cliff := 10 * j, meas := j } := by
    rw [show f + 13 = f+12+1 from rfl, FormalRV.Lang.elab_forRange]
    show (FormalRV.Lang.unrollAsc
        (fun k => elabAt genv aenv (f+12) (("k", (0:Nat) + k) :: eenv) _)
        (nE.eval eenv aenv - 2 - 0)).costN? 0 lenv aenv = _
    rw [hnE]
    show (FormalRV.Lang.unrollAsc _ j).costN? 0 lenv aenv = _
    refine Eq.trans (Exercise.Spec.Grover.cost_unrollAsc_const lenv aenv 0
      { cliff := 10, meas := 1 } (fun k => ?_) j) ?_
    · exact gidneyMeasInteriorRev_elab_cost _ lenv f _ _ rfl
    · simp only [Option.some_inj, Cost.mk.injEq]
      try (and_intros <;> first | omega | trivial)
  refine Eq.trans (Exercise.Spec.Grover.cost_seq
    (gidneyMeasLastRev_elab_cost eenv lenv (f+4) _ _ _ rfl ?_)
    (Exercise.Spec.Grover.cost_seq hloop
      (gidneyMeasFirstRev_elab_cost eenv lenv (f+2) _ _ rfl))) ?_
  · show nE.eval eenv aenv - 1 ≠ 0
    rw [hnE]; omega
  · simp only [Option.some_inj, Exercise.Spec.Grover.cost_add_eq, Cost.mk.injEq]
    try (and_intros <;> first | omega | trivial)

/-- **★★★★★ THE MEASURED ADDER'S COST, ON THE ELABORATE, AT ABSTRACT `n ≥ 2`.**
    `{ t := 7n, toff := n, cliff := 14n−6, rot := 0, meas := n }` — the vector `MeasAdder.lean` §4
    states, now a THEOREM at every width rather than a `#guard` at seven of them. -/
theorem measAdderProg_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (j : Nat)
    (hn : (GExpr.var "n").eval eenv aenv = j + 2) :
    (elabAt genv aenv (f + 19) eenv measAdder).costN? 0 lenv aenv
      = some { t := 7 * (j+2), toff := j+2, cliff := 14 * (j+2) - 6, rot := 0, meas := j+2 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyAddMeasured_defines
  show (elabAt genv aenv (f + 18 + 1) eenv
    (Circ.call "gidneyAddMeasured" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)).costN? 0
      lenv aenv = _
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 18) eenv hfind
        [GExpr.var "n", GExpr.var "cb"] rfl, hparams, hbody,
    show f + 18 = f+17+1 from rfl]
  refine Eq.trans (Exercise.Spec.Grover.cost_seq
    (gidneyForward_elab_cost eenv lenv (f+7) _ _ rfl j hn)
    (Exercise.Spec.Grover.cost_seq
      (finalCxCascade_elab_cost eenv lenv (f+13) _ _ rfl (j+2) ?_)
      (gidneyMeasReverse_elab_cost eenv lenv f _ _ _ rfl j hn))) ?_
  · exact hn
  simp only [Option.some_inj, Exercise.Spec.Grover.cost_add_eq, Cost.mk.injEq]
  try (and_intros <;> first | omega | trivial)

/-- The elaborate's cost at the SHIPPED fuel and in `measAdder_W`'s own vocabulary. -/
theorem measAdder_elab_costN (env : VarEnv) (hn : 2 ≤ nOf env) :
    Circ.costN? 0 env [] (elabProg env)
      = some { t := 7 * nOf env, toff := nOf env, cliff := 14 * nOf env - 6, rot := 0,
               meas := nOf env } := by
  obtain ⟨j, hj⟩ : ∃ j, nOf env = j + 2 := ⟨nOf env - 2, by omega⟩
  rw [hj]
  exact measAdderProg_elab_cost env env 5 j hj

/-- Peel the FIRST cell off an ascending `Cost` fold.  This is the `CostExpr.eval` mirror of
    `cost_unrollAsc_head_rest`: `CostExpr.sum` folds over `List.range`, so the forward loop's
    head cell has to come off before `DJ.foldl_const_cliff` can see a constant body. -/
private theorem foldl_cost_peel (F : Nat → Cost) (m : Nat) (a : Cost) :
    (List.range (m+1)).foldl (fun acc k => acc + F k) a
      = (List.range m).foldl (fun acc k => acc + F (k+1)) (a + F 0) := by
  rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]

/-! ## §R3. THE SYMBOLIC COST — THE `R`-PATH OBJECT, LOOPS KEPT SYMBOLIC

⚠ **THE COST EXPRESSION IS WRITTEN OUT AND PINNED BY `rfl`.**  It is not a second cost model: it is
the OUTPUT of the shipped walk `Circ.costSym` on the shipped object `Circ.pevalAt genv [] [] 8
measAdder`, and `measAdder_costSym_eq` is the `rfl` that says so.  Delete `Circ.costSym` and the
term below means nothing.  ★ It is also the auditable record of what the `R`-side object IS: three
`iteE`s (two on `n−1 ≠ 0`, one on the loop binder), two `sum`s over `n−1` and `n−2`, one over `n`,
and three `crzAt 0` — one per release. -/

theorem measAdder_costSym_eq :
    Circ.costSym (Circ.pevalAt genv [] [] rFuel measAdder) = some
      (.add
        (.add
          (.sum "i" (.lit 0) (.sub (.var "n") (.lit 1))
            (.iteE (.nonzero (.var "i"))
              (.add (.add (.add (.lit { t := 7, toff := 1 }) (.lit { cliff := 1 }))
                          (.lit { cliff := 1 }))
                    (.lit { cliff := 1 }))
              (.add (.add (.lit { t := 7, toff := 1 }) (.lit { cliff := 1 }))
                    (.lit { cliff := 1 }))))
          (.add (.lit { t := 7, toff := 1 })
                (.iteE (.nonzero (.sub (.var "n") (.lit 1)))
                       (.lit { cliff := 1 }) (.lit ({} : Cost)))))
        (.add
          (.sum "i" (.lit 0) (.var "n") (.lit { cliff := 1 }))
          (.add
            (.add
              (.iteE (.nonzero (.sub (.var "n") (.lit 1)))
                     (.lit { cliff := 1 }) (.lit ({} : Cost)))
              (.add (.lit { cliff := 1 })
                    (.add (.lit { meas := 1 })
                          (.add (.add (.lit { cliff := 1 })
                                      (.add (.crzAt (.lit 0)) (.lit { cliff := 1 })))
                                (.lit { cliff := 1 })))))
            (.add
              (.sum "k" (.lit 0) (.sub (.var "n") (.lit 2))
                (.add (.lit { cliff := 1 })
                  (.add (.lit { cliff := 1 })
                    (.add (.lit { cliff := 1 })
                      (.add (.lit { cliff := 1 })
                        (.add (.lit { meas := 1 })
                          (.add (.add (.lit { cliff := 1 })
                                      (.add (.crzAt (.lit 0)) (.lit { cliff := 1 })))
                                (.lit { cliff := 1 }))))))))
              (.add (.lit { cliff := 1 })
                (.add (.lit { cliff := 1 })
                  (.add (.lit { cliff := 1 })
                    (.add (.lit { meas := 1 })
                      (.add (.add (.lit { cliff := 1 })
                                  (.add (.crzAt (.lit 0)) (.lit { cliff := 1 })))
                            (.lit { cliff := 1 })))))))))) := rfl

/-- **★★★★★ THE LOOPS-SYMBOLIC OBJECT COSTS THE SAME VECTOR, AT ABSTRACT `n ≥ 2`.**
    Nothing is elaborated: the two `sum`s are evaluated at an abstract trip count. -/
theorem measAdder_peval_costN (env : VarEnv) (hn : 2 ≤ nOf env) :
    Circ.costN? 0 env [] (Circ.pevalAt genv [] [] rFuel measAdder)
      = some { t := 7 * nOf env, toff := nOf env, cliff := 14 * nOf env - 6, rot := 0,
               meas := nOf env } := by
  obtain ⟨j, hj⟩ : ∃ j, nOf env = j + 2 := ⟨nOf env - 2, by omega⟩
  rw [FormalRV.Shor.Program.GateLang.costSymN_sound [] (Circ.pevalAt genv [] [] rFuel measAdder)
    0 _ env measAdder_costSym_eq]
  have eN : GExpr.eval env [] (GExpr.var "n") = nOf env := rfl
  have eN1 : GExpr.eval env [] (GExpr.sub (GExpr.var "n") (GExpr.lit 1)) = nOf env - 1 := rfl
  have eN2 : GExpr.eval env [] (GExpr.sub (GExpr.var "n") (GExpr.lit 2)) = nOf env - 2 := rfl
  have e0 : GExpr.eval env [] (GExpr.lit 0) = 0 := rfl
  have pN1 : GPred.eval env [] (GPred.nonzero (GExpr.sub (GExpr.var "n") (GExpr.lit 1)))
      = true := by
    show (nOf env - 1 != 0) = true
    rw [hj]; rfl
  -- ⚠ THE GUARDS ARE ELIMINATED AS `if`s, NOT AS `Bool`s.  Rewriting only the CONDITION lets `simp`
  -- normalise `true = true` to `True` before the branch is taken, and the fold body then stays a
  -- `Cost` EXPRESSION rather than a constant — at which point `DJ.foldl_const_cliff` no longer
  -- matches.  Same ordering trap `DJ.lean:1240` records for `cost_add_eq`.
  have hIfN : ∀ a b : Cost,
      (if GPred.eval env [] (GPred.nonzero (GExpr.sub (GExpr.var "n") (GExpr.lit 1))) = true
       then a else b) = a := by
    intro a b; simp [pN1]
  have hIf0 : ∀ a b : Cost,
      (if GPred.eval (("i", (0:Nat) + 0) :: env) [] (GPred.nonzero (GExpr.var "i")) = true
       then a else b) = b := fun _ _ => rfl
  have hIfs : ∀ (k : Nat) (a b : Cost),
      (if GPred.eval (("i", (0:Nat) + (k+1)) :: env) [] (GPred.nonzero (GExpr.var "i")) = true
       then a else b) = a := fun _ _ _ => rfl
  have hcrz : crzCost 0 = ({ cliff := 3 } : Cost) := rfl
  simp only [CostExpr.eval, eN1, eN2, eN, e0, hIfN, hj, Nat.sub_zero]
  simp only [show j + 2 - 1 = j + 1 from rfl, show j + 2 - 2 = j from rfl]
  simp only [foldl_cost_peel, hIf0, hIfs, GExpr.eval, hcrz]
  simp only [Exercise.Spec.DJ.foldl_const_cliff, List.length_range]
  simp [Exercise.Spec.Grover.cost_add_eq, Cost.mk.injEq]
  try omega

/-! ## §R4. `hR` AND `hRsame` -/

/-- **★★★★★ DISCHARGED — `measAdderSpec`'s `hR`.**  The symbolic cost of the loops-symbolic object
    EXISTS and is `{ t := 7n, toff := n, cliff := 14n−6, rot := 0, meas := n }` at every `n ≥ 2` and
    EVERY `cb`.  ⚠ Nothing in this proof mentions `BaseCom`, `c_eval`, `pureOf` or a matrix. -/
theorem measAdder_R_holds :
    ∃ ce : CostExpr,
      Circ.costSym (Circ.pevalAt genv [] [] rFuel measAdder) = some ce ∧ measAdder_R_count ce := by
  refine ⟨_, measAdder_costSym_eq, ?_⟩
  intro n cb hn
  have hsound := FormalRV.Shor.Program.GateLang.costSymN_sound []
    (Circ.pevalAt genv [] [] rFuel measAdder) 0 _ [("n", n), ("cb", cb)] measAdder_costSym_eq
  have hdirect := measAdder_peval_costN [("n", n), ("cb", cb)] (by exact hn)
  exact Option.some.inj (hsound.symm.trans hdirect)

/-- **★★★★★ DISCHARGED — `measAdderSpec`'s `hRsame`.**  The object the COUNT is proved on
    (`Circ.pevalAt`, loops symbolic) and the object the DEPTH and SPACE lines are stated on
    (`elabProg`, loops unrolled) have the same `Circ.costN?` at every `W`-admitted point.

    ⚠ Without this the `R` block is two claims about two circuits nothing relates — the
    content-free shape `MeasAdder.lean:501` names.  Both sides are proved SEPARATELY against the
    same closed form, so this is a weld and not a restatement. -/
theorem measAdder_R_same_object_holds : measAdder_R_same_object := by
  intro _ env hw
  exact (measAdder_elab_costN env hw.1).trans (measAdder_peval_costN env hw.1).symm

/-! ## §R5. NEGATIVE CONTROLS, TYPE-LEVEL PINS, AND THE RECORD

⚠ ATTRIBUTABLE: `measAdder_W`'s `2 ≤ n` is load-bearing ON THE RESOURCE SIDE TOO, and here is the
point at which the closed form FAILS.  At `n = 1` the single carry is released TWICE — `gidneyMeasLastRev 0`
and `gidneyMeasFirstRev` are the same cell — so `meas = 2` against `toff = 1`, and the invariant
"one release per Toffoli" that every `n ≥ 2` satisfies is broken.  A closed `Circ` computation, `rfl`. -/

theorem measAdder_cost_at_width_one :
    Circ.costN? 0 envOne [] (elabProg envOne)
      = some ({ t := 7, toff := 1, cliff := 17, rot := 0, meas := 2 } : Cost) := rfl

/-- ⚠ …and therefore the `R_count` vector is FALSE at `n = 1`: the hypothesis `2 ≤ n` of
    `measAdder_R_count` is not decoration.  `meas` and `toff` disagree, which is exactly the
    degeneracy `measAdder_n_one_is_degenerate` exhibits on the term. -/
theorem measAdder_R_count_is_false_at_width_one :
    Circ.costN? 0 envOne [] (elabProg envOne)
      ≠ some { t := 7 * nOf envOne, toff := nOf envOne, cliff := 14 * nOf envOne - 6, rot := 0,
               meas := nOf envOne } := by
  intro h
  rw [measAdder_cost_at_width_one, show nOf envOne = 1 from rfl] at h
  simp [Cost.mk.injEq] at h

/-- ★ TYPE-LEVEL PIN: this is EXACTLY `measAdderSpec`'s `hR` hypothesis, not a lookalike. -/
theorem hR_discharged :
    ∃ ce : CostExpr,
      Circ.costSym (Circ.pevalAt genv [] [] rFuel measAdder) = some ce ∧ measAdder_R_count ce :=
  measAdder_R_holds

/-- ★ TYPE-LEVEL PIN: this is EXACTLY `measAdderSpec`'s `hRsame` hypothesis. -/
theorem hRsame_discharged : measAdder_R_same_object := measAdder_R_same_object_holds

#print axioms cost_unrollAsc_head_rest
#print axioms measAdderProg_elab_cost
#print axioms measAdder_elab_costN
#print axioms measAdder_costSym_eq
#print axioms measAdder_peval_costN
#print axioms measAdder_R_holds
#print axioms measAdder_R_same_object_holds
#print axioms hR_discharged
#print axioms hRsame_discharged
#print axioms measAdder_cost_at_width_one
#print axioms measAdder_R_count_is_false_at_width_one

#verify_clean Exercise.Spec.MeasAdder.cost_unrollAsc_head_rest
#verify_clean Exercise.Spec.MeasAdder.gidneyFirst_elab_cost
#verify_clean Exercise.Spec.MeasAdder.gidneyInterior_elab_cost
#verify_clean Exercise.Spec.MeasAdder.gidneyLast_elab_cost
#verify_clean Exercise.Spec.MeasAdder.finalCxCascade_elab_cost
#verify_clean Exercise.Spec.MeasAdder.release_elab_cost
#verify_clean Exercise.Spec.MeasAdder.gidneyMeasLastRev_elab_cost
#verify_clean Exercise.Spec.MeasAdder.gidneyMeasInteriorRev_elab_cost
#verify_clean Exercise.Spec.MeasAdder.gidneyMeasFirstRev_elab_cost
#verify_clean Exercise.Spec.MeasAdder.gidneyForwardProp_elab_cost
#verify_clean Exercise.Spec.MeasAdder.gidneyForward_elab_cost
#verify_clean Exercise.Spec.MeasAdder.gidneyMeasReverse_elab_cost
#verify_clean Exercise.Spec.MeasAdder.measAdderProg_elab_cost
#verify_clean Exercise.Spec.MeasAdder.measAdder_elab_costN
#verify_clean Exercise.Spec.MeasAdder.measAdder_costSym_eq
#verify_clean Exercise.Spec.MeasAdder.measAdder_peval_costN
#verify_clean Exercise.Spec.MeasAdder.measAdder_R_holds
#verify_clean Exercise.Spec.MeasAdder.measAdder_R_same_object_holds
#verify_clean Exercise.Spec.MeasAdder.hR_discharged
#verify_clean Exercise.Spec.MeasAdder.hRsame_discharged
#verify_clean Exercise.Spec.MeasAdder.measAdder_R_count_is_false_at_width_one

/-- **★★★★★★ THE RECORD ACCEPTS BOTH, IN ITS OWN SLOTS.**  `measAdderSpec`'s TEN hypotheses with
    `hR` (5th) and `hRsame` (8th) SUPPLIED and the other eight still open — the record's own
    application, positionally, so no lookalike type can pass. -/
noncomputable def measAdderSpec_resourceSlotsFilled
    (h1 : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      ∃ C : BaseCom dim, lowerProg dim env = some C ∧ 0 < comOps C)
    (h2 : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      loopsRun [] env (elabProg env) = true)
    (h3 : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      ∀ C : BaseCom dim, lowerProg dim env = some C → measAdder_S dim env C)
    (h4 : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env → measAdder_A dim env)
    (h6 : measAdder_R_depth) (h6b : measAdder_R_space)
    (h7 : measAdder_N_moves) (h8 : ¬ measAdder_N_false_at) :
    GadgetSpec :=
  measAdderSpec h1 h2 h3 h4 measAdder_R_holds h6 h6b measAdder_R_same_object_holds h7 h8

#print axioms measAdderSpec_resourceSlotsFilled
#verify_clean Exercise.Spec.MeasAdder.measAdderSpec_resourceSlotsFilled

/-! ## §R6. TOWARD `hRspace` — THE TWO LOOP-MEMBERSHIP RUNGS

⚠ `measAdder_R_space` is NOT discharged here; see the report.  What IS landed is the pair of rungs
it needs on BOTH sides: membership travels into and out of an `unrollAsc` through `Circ.wires`, at
an ABSTRACT cell family and trip count.  The lower bound ("every wire < 3n IS touched") needs the
first; the upper bound ("every wire touched is < 3n") needs the second. -/

/-- Membership travels into an `unrollAsc` from any cell. -/
theorem mem_wires_unrollAsc (env : VarEnv) (aenv : ArrEnv) (g : Nat → Circ) (w : Nat) :
    ∀ (m k : Nat), k < m → w ∈ (g k).wires env aenv →
      w ∈ (FormalRV.Lang.unrollAsc g m).wires env aenv := by
  intro m
  induction m with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
      intro k hk hw
      rw [FormalRV.Lang.unrollAsc_succ]
      show w ∈ (FormalRV.Lang.unrollAsc g m).wires env aenv ++ (g m).wires env aenv
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
      · exact List.mem_append_left _ (ih k h hw)
      · exact List.mem_append_right _ hw

/-- …and out of it. -/
theorem mem_wires_unrollAsc_inv (env : VarEnv) (aenv : ArrEnv) (g : Nat → Circ) (w : Nat) :
    ∀ (m : Nat), w ∈ (FormalRV.Lang.unrollAsc g m).wires env aenv →
      ∃ k, k < m ∧ w ∈ (g k).wires env aenv := by
  intro m
  induction m with
  | zero => intro hw; exact absurd hw (by simp [FormalRV.Lang.unrollAsc, Circ.wires])
  | succ m ih =>
      intro hw
      rw [FormalRV.Lang.unrollAsc_succ] at hw
      replace hw : w ∈ (FormalRV.Lang.unrollAsc g m).wires env aenv ++ (g m).wires env aenv := hw
      rcases List.mem_append.mp hw with h | h
      · obtain ⟨k, hk, hkw⟩ := ih h
        exact ⟨k, Nat.lt_succ_of_lt hk, hkw⟩
      · exact ⟨m, Nat.lt_succ_self m, h⟩

/-! ## §R7. `hRdepth` CONJUNCT 1 — THE NON-VACUITY GUARD, DISCHARGED

⚠ **THIS CONJUNCT IS THE ONE THAT CARRIES THE LOAD.**  `ExH.circDepth` is built on
`Layering.supportsOf = (opSupports …).getD []`, so on a circuit the walk REFUSES it returns depth
`0` and `opWires` returns `[]` — and the other two conjuncts of `measAdder_R_depth` would then be
two claims about a circuit nobody analysed.  `Grover.lean:3528`
(`grover_R_depth_clause_is_not_decoration`) compiles that observation; this is the same conjunct,
discharged for `measAdder` at ABSTRACT `dim`, `env`, offset and dependency set. -/

private theorem opSupports_seq_isSome (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (ctrls deps : List Nat) (a b : Circ)
    (ha : (opSupports env aenv off ctrls deps a).isSome = true)
    (hb : (opSupports env aenv off ctrls deps b).isSome = true) :
    (opSupports env aenv off ctrls deps (a ⨾ b)).isSome = true := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hb
  show (match opSupports env aenv off ctrls deps a, opSupports env aenv off ctrls deps b with
        | some x, some y => some (x ++ y) | _, _ => none).isSome = true
  rw [hx, hy]; rfl

private theorem opSupports_ite_isSome {env : VarEnv} {aenv : ArrEnv} {off : Nat}
    {ctrls deps : List Nat} {p : Prop} [Decidable p] {a b : Circ}
    (ha : (opSupports env aenv off ctrls deps a).isSome = true)
    (hb : (opSupports env aenv off ctrls deps b).isSome = true) :
    (opSupports env aenv off ctrls deps (if p then a else b)).isSome = true := by
  by_cases h : p
  · rw [if_pos h]; exact ha
  · rw [if_neg h]; exact hb

private theorem opSupports_unrollAsc_isSome (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (ctrls deps : List Nat) (g : Nat → Circ)
    (hg : ∀ k, (opSupports env aenv off ctrls deps (g k)).isSome = true) :
    ∀ m, (opSupports env aenv off ctrls deps (FormalRV.Lang.unrollAsc g m)).isSome = true := by
  intro m
  induction m with
  | zero => rfl
  | succ k ih =>
      rw [FormalRV.Lang.unrollAsc_succ]
      exact opSupports_seq_isSome env aenv off ctrls deps _ _ ih (hg k)

theorem gidneyFirst_elab_sups {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) (off : Nat) (deps : List Nat) :
    (opSupports lenv aenv off [] deps
      (elabAt genv aenv (f + 4) eenv (Circ.call "gidneyFirst" args m))).isSome = true := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyFirst_defines
  show (opSupports lenv aenv off [] deps
    (elabAt genv aenv (f + 3 + 1) eenv (Circ.call "gidneyFirst" args m))).isSome = true
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 3) eenv hfind args hm, hbody,
    show f + 3 = f+1+1+1 from rfl]
  simp only [Circ.substE, FormalRV.Lang.elab_seq, FormalRV.Lang.elab_CCX, FormalRV.Lang.elab_CX]
  rfl

theorem gidneyInterior_elab_sups {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) (off : Nat) (deps : List Nat) :
    (opSupports lenv aenv off [] deps
      (elabAt genv aenv (f + 5) eenv (Circ.call "gidneyInterior" args m))).isSome = true := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyInterior_defines
  show (opSupports lenv aenv off [] deps
    (elabAt genv aenv (f + 4 + 1) eenv (Circ.call "gidneyInterior" args m))).isSome = true
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 4) eenv hfind args hm, hbody,
    show f + 4 = f+1+1+1+1 from rfl]
  simp only [Circ.substE, FormalRV.Lang.elab_seq, FormalRV.Lang.elab_CCX, FormalRV.Lang.elab_CX]
  rfl

theorem gidneyLast_elab_sups {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) (off : Nat) (deps : List Nat) :
    (opSupports lenv aenv off [] deps
      (elabAt genv aenv (f + 4) eenv (Circ.call "gidneyLast" args m))).isSome = true := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyLast_defines
  show (opSupports lenv aenv off [] deps
    (elabAt genv aenv (f + 3 + 1) eenv (Circ.call "gidneyLast" args m))).isSome = true
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 3) eenv hfind args hm, hbody,
    show f + 3 = f+1+1+1 from rfl]
  simp only [Circ.substE, FormalRV.Lang.elab_seq, FormalRV.Lang.elab_CCX, FormalRV.Lang.elab_ite,
    FormalRV.Lang.elab_CX, FormalRV.Lang.elab_skip]
  exact opSupports_seq_isSome lenv aenv off [] deps _ _ rfl (opSupports_ite_isSome rfl rfl)

theorem finalCxCascade_elab_sups {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (nE : GExpr)
    (m : MapExpr) (hm : m.isId = true) (off : Nat) (deps : List Nat) :
    (opSupports lenv aenv off [] deps
      (elabAt genv aenv (f + 3) eenv (Circ.call "finalCxCascade" [nE] m))).isSome = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := finalCxCascade_defines
  show (opSupports lenv aenv off [] deps
    (elabAt genv aenv (f + 2 + 1) eenv (Circ.call "finalCxCascade" [nE] m))).isSome = true
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 2) eenv hfind [nE] hm, hparams, hbody,
    show f + 2 = f+1+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.Lang.elab_forRange]
  refine opSupports_unrollAsc_isSome lenv aenv off [] deps _ (fun k => ?_) _
  simp only [FormalRV.Lang.elab_CX]
  rfl

/-- **★ THE RELEASE PASSES THE SUPPORTS WALK.**  ⚠ The `CZ` fixup is a `ctrl` over an `Rz`, and
    `Layering.opSupports` accepts `Rz` at up to ONE accumulated control (`Layering.lean:101`) — the
    same node `Norm.lean`'s `ctrlFree` refuses.  The `H` and the `measure` sit at ZERO controls,
    which is what their arms require; nothing in `measAdder` puts either under a quantum control. -/
theorem release_elab_sups {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (r t c : GExpr)
    (off : Nat) (deps : List Nat) :
    (opSupports lenv aenv off [] deps
      (elabAt genv aenv (f + 8) eenv
        (Circ.H c ⨾ (Circ.measure c c ⨾ Circ.cif c
          ((Circ.X t ⨾ (Circ.ctrl r (Circ.Rz t (.lit 0)) ⨾ Circ.X t))
            ⨾ Circ.X c))))).isSome = true := by
  rw [show f + 8 = f+1+1+1+1+1+1+1+1 from rfl]
  simp only [FormalRV.Lang.elab_seq, FormalRV.Lang.elab_H, FormalRV.Lang.elab_measure,
    FormalRV.Lang.elab_cif, FormalRV.Lang.elab_X, FormalRV.Lang.elab_ctrl, FormalRV.Lang.elab_Rz]
  rfl

theorem gidneyMeasLastRev_elab_sups {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (m : MapExpr) (hm : m.isId = true) (off : Nat) (deps : List Nat) :
    (opSupports lenv aenv off [] deps
      (elabAt genv aenv (f + 10) eenv (Circ.call "gidneyMeasLastRev" args m))).isSome = true := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyMeasLastRev_defines
  show (opSupports lenv aenv off [] deps
    (elabAt genv aenv (f + 9 + 1) eenv (Circ.call "gidneyMeasLastRev" args m))).isSome = true
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 9) eenv hfind args hm, hbody,
    show f + 9 = f+8+1 from rfl]
  refine opSupports_seq_isSome lenv aenv off [] deps _ _ ?_
    (release_elab_sups eenv lenv f _ _ _ _ _)
  simp only [Circ.substE]
  exact opSupports_ite_isSome rfl rfl

theorem gidneyMeasInteriorRev_elab_sups {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (m : MapExpr) (hm : m.isId = true) (off : Nat) (deps : List Nat) :
    (opSupports lenv aenv off [] deps
      (elabAt genv aenv (f + 12) eenv
        (Circ.call "gidneyMeasInteriorRev" args m))).isSome = true := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyMeasInteriorRev_defines
  show (opSupports lenv aenv off [] deps
    (elabAt genv aenv (f + 11 + 1) eenv (Circ.call "gidneyMeasInteriorRev" args m))).isSome = true
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 11) eenv hfind args hm, hbody,
    show f + 11 = f+8+1+1+1 from rfl]
  exact opSupports_seq_isSome lenv aenv off [] deps _ _ rfl
    (opSupports_seq_isSome lenv aenv off [] deps _ _ rfl
      (opSupports_seq_isSome lenv aenv off [] deps _ _ rfl
        (release_elab_sups eenv lenv f _ _ _ _ _)))

theorem gidneyMeasFirstRev_elab_sups {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (m : MapExpr) (hm : m.isId = true) (off : Nat) (deps : List Nat) :
    (opSupports lenv aenv off [] deps
      (elabAt genv aenv (f + 11) eenv (Circ.call "gidneyMeasFirstRev" args m))).isSome = true := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyMeasFirstRev_defines
  show (opSupports lenv aenv off [] deps
    (elabAt genv aenv (f + 10 + 1) eenv (Circ.call "gidneyMeasFirstRev" args m))).isSome = true
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 10) eenv hfind args hm, hbody,
    show f + 10 = f+8+1+1 from rfl]
  exact opSupports_seq_isSome lenv aenv off [] deps _ _ rfl
    (opSupports_seq_isSome lenv aenv off [] deps _ _ rfl
      (release_elab_sups eenv lenv f _ _ _ _ _))

theorem gidneyForwardProp_elab_sups {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (mE : GExpr)
    (m : MapExpr) (hm : m.isId = true) (off : Nat) (deps : List Nat) :
    (opSupports lenv aenv off [] deps
      (elabAt genv aenv (f + 8) eenv (Circ.call "gidneyForwardProp" [mE] m))).isSome = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyForwardProp_defines
  show (opSupports lenv aenv off [] deps
    (elabAt genv aenv (f + 7 + 1) eenv (Circ.call "gidneyForwardProp" [mE] m))).isSome = true
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 7) eenv hfind [mE] hm, hparams, hbody,
    show f + 7 = f+6+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.Lang.elab_forRange]
  refine opSupports_unrollAsc_isSome lenv aenv off [] deps _ (fun k => ?_) _
  rw [show f + 6 = f+5+1 from rfl]
  simp only [FormalRV.Lang.elab_ite]
  exact opSupports_ite_isSome
    (gidneyInterior_elab_sups _ lenv f _ _ rfl off deps)
    (gidneyFirst_elab_sups _ lenv (f+1) _ _ rfl off deps)

theorem gidneyForward_elab_sups {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (nE : GExpr)
    (m : MapExpr) (hm : m.isId = true) (off : Nat) (deps : List Nat) :
    (opSupports lenv aenv off [] deps
      (elabAt genv aenv (f + 10) eenv (Circ.call "gidneyForward" [nE] m))).isSome = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyForward_defines
  show (opSupports lenv aenv off [] deps
    (elabAt genv aenv (f + 9 + 1) eenv (Circ.call "gidneyForward" [nE] m))).isSome = true
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 9) eenv hfind [nE] hm, hparams, hbody,
    show f + 9 = f+8+1 from rfl]
  exact opSupports_seq_isSome lenv aenv off [] deps _ _
    (gidneyForwardProp_elab_sups eenv lenv f _ _ rfl off deps)
    (gidneyLast_elab_sups eenv lenv (f+4) _ _ rfl off deps)

theorem gidneyMeasReverse_elab_sups {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (off : Nat) (deps : List Nat) :
    (opSupports lenv aenv off [] deps
      (elabAt genv aenv (f + 16) eenv
        (Circ.call "gidneyMeasReverse" [nE, cbE] m))).isSome = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasReverse_defines
  show (opSupports lenv aenv off [] deps
    (elabAt genv aenv (f + 15 + 1) eenv (Circ.call "gidneyMeasReverse" [nE, cbE] m))).isSome = true
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 15) eenv hfind [nE, cbE] hm, hparams, hbody,
    show f + 15 = f+14+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.Lang.elab_seq,
    FormalRV.Lang.elab_forRange]
  refine opSupports_seq_isSome lenv aenv off [] deps _ _
    (gidneyMeasLastRev_elab_sups eenv lenv (f+4) _ _ rfl off deps)
    (opSupports_seq_isSome lenv aenv off [] deps _ _ ?_
      (gidneyMeasFirstRev_elab_sups eenv lenv (f+2) _ _ rfl off deps))
  refine opSupports_unrollAsc_isSome lenv aenv off [] deps _ (fun k => ?_) _
  exact gidneyMeasInteriorRev_elab_sups _ lenv f _ _ rfl off deps

theorem measAdderProg_elab_sups {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (off : Nat)
    (deps : List Nat) :
    (opSupports lenv aenv off [] deps
      (elabAt genv aenv (f + 19) eenv measAdder)).isSome = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyAddMeasured_defines
  show (opSupports lenv aenv off [] deps
    (elabAt genv aenv (f + 18 + 1) eenv
      (Circ.call "gidneyAddMeasured" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM))).isSome = true
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 18) eenv hfind
        [GExpr.var "n", GExpr.var "cb"] rfl, hparams, hbody,
    show f + 18 = f+17+1 from rfl]
  exact opSupports_seq_isSome lenv aenv off [] deps _ _
    (gidneyForward_elab_sups eenv lenv (f+7) _ _ rfl off deps)
    (opSupports_seq_isSome lenv aenv off [] deps _ _
      (finalCxCascade_elab_sups eenv lenv (f+13) _ _ rfl off deps)
      (gidneyMeasReverse_elab_sups eenv lenv f _ _ _ rfl off deps))

/-- **★★★★★ CONJUNCT 1 OF `measAdder_R_depth`, DISCHARGED** — the supports walk ACCEPTS the
    elaborated measured adder, at every `W`-admitted point.  ⚠ `_hw` is unused: the walk's domain is
    a property of the CONSTRUCTORS, not of `n`.  That is a claim, not an oversight. -/
theorem measAdder_R_depth_supports (dim : Nat) (env : VarEnv) (_hw : measAdder_W dim env) :
    (opSupports env [] 0 [] [] (elabProg env)).isSome = true :=
  measAdderProg_elab_sups env env 5 0 []

/-- ⚠ ATTRIBUTABLE NEGATIVE CONTROL: the guard is NOT free.  The UN-elaborated program is a
    `Circ.call`, and `Layering.opSupports` has no `call` arm — it REFUSES, at every environment.
    So conjunct 1 is exactly the statement that elaboration happened. -/
theorem measAdder_R_depth_supports_is_not_free (env : VarEnv) :
    (opSupports env [] 0 [] [] measAdder).isSome = false := rfl

/-- **★ WHAT REMAINS OF `hRdepth`, EXACTLY.**  With conjunct 1 discharged, `measAdder_R_depth`
    reduces to the two NUMERIC equations and nothing else.  Same shape as `DJ.lean:2801`'s
    `dj_R_depth_of_depth_eq`.  ⚠ Neither equation is proved here — see the report. -/
theorem measAdder_R_depth_of_depth_and_ops
    (hd : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      circDepth env [] (elabProg env) = 12 * nOf env - 5)
    (ho : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      (opWires env [] (elabProg env)).length = 14 * nOf env - 6) :
    measAdder_R_depth :=
  fun dim env hw => ⟨measAdder_R_depth_supports dim env hw, hd dim env hw, ho dim env hw⟩

#print axioms measAdderProg_elab_sups
#print axioms measAdder_R_depth_supports
#print axioms measAdder_R_depth_supports_is_not_free
#print axioms measAdder_R_depth_of_depth_and_ops

#verify_clean Exercise.Spec.MeasAdder.release_elab_sups
#verify_clean Exercise.Spec.MeasAdder.gidneyForwardProp_elab_sups
#verify_clean Exercise.Spec.MeasAdder.gidneyMeasReverse_elab_sups
#verify_clean Exercise.Spec.MeasAdder.measAdderProg_elab_sups
#verify_clean Exercise.Spec.MeasAdder.measAdder_R_depth_supports
#verify_clean Exercise.Spec.MeasAdder.measAdder_R_depth_supports_is_not_free
#verify_clean Exercise.Spec.MeasAdder.measAdder_R_depth_of_depth_and_ops

end Exercise.Spec.MeasAdder
