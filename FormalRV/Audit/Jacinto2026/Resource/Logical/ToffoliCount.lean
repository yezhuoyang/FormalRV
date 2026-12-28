import FormalRV.Audit.Jacinto2026.Semantic.Bindings.Source
import FormalRV.Examples.MeasAdder.Resource

/-!
# The Toffoli count of the authored Jacinto, Gouzien and Sangouard 2026 program

`Jacinto2026.prog`'s driver `jcRecycled` prepares the two coset registers, then for each exponent
window runs the windowed multiplication (two product-additions of lookup, measured Gidney adder and
measured unlookup steps) and reads the window out semiclassically. This module prices the parsed
program `jcProgram` at every parameter point, gadget by gadget, and evaluates its Toffoli field at
the monolithic point.

The measured adder's members are called through the placement `jcTri`. They are priced under any
map `gen (add a b)` (`*_placed`): such a placement succeeds on every member body, composes to a map
of the same form at each nested call, and leaves loop bounds, branch predicates and rotation
indices as they were, so the members cost what `FormalRV/Examples/MeasAdder/Resource.lean` proves
at the identity. The other gadgets are priced on their parsed bodies: each `show` states the
body's constructors, loop bounds and branch predicates (wires left open), which the parser's
output must match, and `ToffIs` (the elaborated term prices, with Toffoli field `t`) carries the
count. `costN?` charges a `when` body unconditionally, so the coset initialiser's comparison is
counted in all `c_pad` rounds.

What is proved: the elaborated program prices with Toffoli field `jcT` (`jacinto_toffoli`); a step
has 3,158 Toffolis in a full window and 2,168 in the last (`steps_at_point`), a coset initialiser
116,173 (`coset_at_point`); at the monolithic point the program has **1,591,270,802**
(`jacinto_toffoli_monolithic`). That is a count of the source's Toffoli gates as written, not of
the magic states a schedule consumes (the VM's verdict counts 1,604,348,336 `|CCZ>` requests), nor
a physical estimate. No `sorry`, no `axiom`, no `native_decide`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Jacinto2026.ResourceCount

open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt unrollAsc unrollDown)
open FormalRV.QParamSpec.BasisCostAlgebra
  (cost_seq cost_add_eq cost_unrollAsc_const cost_unrollAsc_sum)
open FormalRV.Audit.Jacinto2026.Semantic

variable {aenv : ArrEnv}

/-! ## The measured adder's members under a placement

`jcAdder` calls `gidneyForward`, `finalCxCascade` and `gidneyMeasReverse` through the map
`jcTri`, whose body is an `add`.  A placement through a `gen (add a b)` map succeeds on every member
body (`Circ.place` refuses only a `prim` or a `table` map), composes to a map of the same form at
every nested call, and leaves every loop bound, branch predicate and rotation index as it was, so
each member costs what `FormalRV/Examples/MeasAdder/Resource.lean` proves at the identity map. -/

/-- A placement map of `jcTri`'s form. -/
abbrev addMap (a b : GExpr) : MapExpr := MapExpr.gen (.add a b)

theorem gidneyFirst_placed (f : Nat) (env lenv : VarEnv) (a b : GExpr) (args : List GExpr) :
    (elabAt jcGadgets aenv (f + 4) env (Circ.call "gidneyFirst" args (addMap a b))).costN? 0
    lenv aenv = some { t := 7, toff := 1, cliff := 2 } := by
  obtain ⟨d, hfind, hbody⟩ : ∃ d : GadgetDef, GadgetEnv.find jcGadgets "gidneyFirst" = some d ∧
      d.body = Circ.seq (Circ.CCX (.lit 0) (.lit 1) (.lit 2))
        (Circ.seq (Circ.CX (.lit 2) (.lit 3)) (Circ.CX (.lit 2) (.lit 4))) := ⟨_, rfl, rfl⟩
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, hb⟩ : ∃ w1 w2 w3 w4 w5 w6 w7 : GExpr,
      Circ.place (MapExpr.freeze env aenv (addMap a b))
        (Circ.substE (d.params.zip (args.map (fun e => GExpr.lit (GExpr.eval env aenv e)))) d.body)
      = some (Circ.seq (Circ.CCX w1 w2 w3) (Circ.seq (Circ.CX w4 w5) (Circ.CX w6 w7))) := by
    rw [hbody]; exact ⟨_, _, _, _, _, _, _, rfl⟩
  rw [show f + 4 = (f + 3) + 1 from rfl,
    FormalRV.QParam.elab_call_placed jcGadgets aenv (f + 3) env hfind args rfl hb]
  rfl

/-- `3·i`, `3·i + 1`, `3·i + 2` and their neighbours: the member bodies' wire expressions. -/
private abbrev t3 (e : GExpr) : GExpr := GExpr.mul (.lit 3) e

theorem gidneyInterior_placed (f : Nat) (env lenv : VarEnv) (a b : GExpr) (args : List GExpr) :
    (elabAt jcGadgets aenv (f + 5) env (Circ.call "gidneyInterior" args (addMap a b))).costN? 0
    lenv aenv = some { t := 7, toff := 1, cliff := 3 } := by
  obtain ⟨d, hfind, hbody⟩ : ∃ d : GadgetDef, GadgetEnv.find jcGadgets "gidneyInterior" = some d ∧
      d.body = Circ.seq
        (Circ.CCX (t3 (.var "i")) (.add (t3 (.var "i")) (.lit 1)) (.add (t3 (.var "i")) (.lit 2)))
        (Circ.seq (Circ.CX (.add (t3 (.sub (.var "i") (.lit 1))) (.lit 2))
          (.add (t3 (.var "i")) (.lit 2)))
          (Circ.seq (Circ.CX (.add (t3 (.var "i")) (.lit 2)) (t3 (.add (.var "i") (.lit 1))))
            (Circ.CX (.add (t3 (.var "i")) (.lit 2))
            (.add (t3 (.add (.var "i") (.lit 1))) (.lit 1))))) :=
    ⟨_, rfl, rfl⟩
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, hb⟩ : ∃ w1 w2 w3 w4 w5 w6 w7 w8 w9 : GExpr,
      Circ.place (MapExpr.freeze env aenv (addMap a b))
        (Circ.substE (d.params.zip (args.map (fun e => GExpr.lit (GExpr.eval env aenv e)))) d.body)
      = some (Circ.seq (Circ.CCX w1 w2 w3)
          (Circ.seq (Circ.CX w4 w5) (Circ.seq (Circ.CX w6 w7) (Circ.CX w8 w9)))) := by
    rw [hbody]; exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  rw [show f + 5 = (f + 4) + 1 from rfl,
    FormalRV.QParam.elab_call_placed jcGadgets aenv (f + 4) env hfind args rfl hb]
  rfl

theorem gidneyLast_placed (f : Nat) (env lenv : VarEnv) (a b iE : GExpr)
    (hi : iE.eval env aenv ≠ 0) :
    (elabAt jcGadgets aenv (f + 4) env (Circ.call "gidneyLast" [iE] (addMap a b))).costN? 0
    lenv aenv = some { t := 7, toff := 1, cliff := 1 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ : ∃ d : GadgetDef, GadgetEnv.find jcGadgets "gidneyLast" =
    some d ∧ d.params = ["i"] ∧
      d.body = Circ.seq
        (Circ.CCX (t3 (.var "i")) (.add (t3 (.var "i")) (.lit 1)) (.add (t3 (.var "i")) (.lit 2)))
        (Circ.ite (GPred.nonzero (.var "i"))
          (Circ.CX (.add (t3 (.sub (.var "i") (.lit 1))) (.lit 2)) (.add (t3 (.var "i")) (.lit 2)))
          Circ.skip) := ⟨_, rfl, rfl, rfl⟩
  obtain ⟨w1, w2, w3, w4, w5, hb⟩ : ∃ w1 w2 w3 w4 w5 : GExpr,
      Circ.place (MapExpr.freeze env aenv (addMap a b))
        (Circ.substE (d.params.zip ([iE].map (fun e => GExpr.lit (GExpr.eval env aenv e)))) d.body)
      = some (Circ.seq (Circ.CCX w1 w2 w3)
          (Circ.ite (GPred.nonzero (.lit (iE.eval env aenv))) (Circ.CX w4 w5) Circ.skip)) := by
    rw [hparams, hbody]; exact ⟨_, _, _, _, _, rfl⟩
  rw [show f + 4 = (f + 3) + 1 from rfl,
    FormalRV.QParam.elab_call_placed jcGadgets aenv (f + 3) env hfind [iE] rfl hb,
    show f + 3 = (f + 2) + 1 from rfl, FormalRV.QParam.elab_seq,
    show f + 2 = (f + 1) + 1 from rfl, FormalRV.QParam.elab_ite,
    ite_eq_left (show (GPred.nonzero (GExpr.lit (iE.eval env aenv))).eval env aenv = true by
      simp only [GPred.eval, bne_iff_ne, ne_eq]; exact hi)]
  rfl

theorem finalCxCascade_placed (f : Nat) (env lenv : VarEnv) (a b nE : GExpr) :
    (elabAt jcGadgets aenv (f + 3) env (Circ.call "finalCxCascade" [nE] (addMap a b))).costN? 0
    lenv aenv = some { cliff := nE.eval env aenv } := by
  obtain ⟨d, hfind, hparams, hbody⟩ : ∃ d : GadgetDef, GadgetEnv.find jcGadgets "finalCxCascade" =
    some d ∧ d.params = ["n"] ∧ d.body = Circ.forRange "i" (.lit 0) (.var "n")
        (Circ.CX (t3 (.var "i")) (.add (t3 (.var "i")) (.lit 1))) := ⟨_, rfl, rfl, rfl⟩
  obtain ⟨w1, w2, hb⟩ : ∃ w1 w2 : GExpr,
      Circ.place (MapExpr.freeze env aenv (addMap a b))
        (Circ.substE (d.params.zip ([nE].map (fun e => GExpr.lit (GExpr.eval env aenv e)))) d.body)
      = some (Circ.forRange "i" (.lit 0) (.lit (nE.eval env aenv)) (Circ.CX w1 w2)) := by
    rw [hparams, hbody]; exact ⟨_, _, rfl⟩
  rw [show f + 3 = (f + 2) + 1 from rfl,
    FormalRV.QParam.elab_call_placed jcGadgets aenv (f + 2) env hfind _ rfl hb,
    show f + 2 = (f + 1) + 1 from rfl, FormalRV.QParam.elab_forRange]
  show (unrollAsc _ (nE.eval env aenv)).costN? 0 lenv aenv = _
  refine Eq.trans (cost_unrollAsc_const lenv aenv 0 { cliff := 1 } (fun k => rfl) _) ?_
  simp

/-- The X-basis release cell of the reverse sweep, at any wires and record slot. -/
private theorem release_cost (f : Nat) (env lenv : VarEnv) (w1 w2 c w3 w4 w5 w6 w7 : GExpr) :
    (elabAt jcGadgets aenv (f + 8) env
      (Circ.seq (Circ.H w1) (Circ.seq (Circ.measure w2 c) (Circ.cif c
        (Circ.seq (Circ.X w3) (Circ.seq (Circ.ctrl w4 (Circ.Rz w5 (.lit 0)))
          (Circ.seq (Circ.X w6) (Circ.X w7)))))))).costN? 0 lenv aenv
      = some { cliff := 7, meas := 1 } := rfl

theorem gidneyMeasLastRev_placed (f : Nat) (env lenv : VarEnv) (a b iE cbE : GExpr)
    (hi : iE.eval env aenv ≠ 0) :
    (elabAt jcGadgets aenv (f + 10) env
      (Circ.call "gidneyMeasLastRev" [iE, cbE] (addMap a b))).costN? 0 lenv aenv
      = some { cliff := 8, meas := 1 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ : ∃ d : GadgetDef,
      GadgetEnv.find jcGadgets "gidneyMeasLastRev" = some d ∧ d.params = ["i", "cb"] ∧
      d.body = Circ.seq
        (Circ.ite (GPred.nonzero (.var "i"))
          (Circ.CX (.add (t3 (.sub (.var "i") (.lit 1))) (.lit 2)) (.add (t3 (.var "i")) (.lit 2)))
          Circ.skip)
        (Circ.seq (Circ.H (.add (t3 (.var "i")) (.lit 2)))
          (Circ.seq (Circ.measure (.add (t3 (.var "i")) (.lit 2)) (.var "cb"))
            (Circ.cif (.var "cb")
              (Circ.seq (Circ.X (.add (t3 (.var "i")) (.lit 1)))
                (Circ.seq (Circ.ctrl (t3 (.var "i"))
                (Circ.Rz (.add (t3 (.var "i")) (.lit 1)) (.lit 0)))
                  (Circ.seq (Circ.X (.add (t3 (.var "i")) (.lit 1)))
                    (Circ.X (.add (t3 (.var "i")) (.lit 2))))))))) := ⟨_, rfl, rfl, rfl⟩
  obtain ⟨w1, w2, w3, w4, c, w5, w6, w7, w8, w9, hb⟩ : ∃ w1 w2 w3 w4 c w5 w6 w7 w8 w9 : GExpr,
      Circ.place (MapExpr.freeze env aenv (addMap a b))
        (Circ.substE (d.params.zip ([iE, cbE].map (fun e => GExpr.lit (GExpr.eval env aenv e))))
        d.body)
      = some (Circ.seq (Circ.ite (GPred.nonzero (.lit (iE.eval env aenv))) (Circ.CX w1 w2)
        Circ.skip) (Circ.seq (Circ.H w3) (Circ.seq (Circ.measure w4 c) (Circ.cif c
            (Circ.seq (Circ.X w5) (Circ.seq (Circ.ctrl w6 (Circ.Rz w7 (.lit 0)))
              (Circ.seq (Circ.X w8) (Circ.X w9)))))))) := by
    rw [hparams, hbody]; exact ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
  rw [show f + 10 = (f + 9) + 1 from rfl,
    FormalRV.QParam.elab_call_placed jcGadgets aenv (f + 9) env hfind _ rfl hb,
    show f + 9 = (f + 8) + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (cost_seq (x := { cliff := 1 }) ?_ (release_cost f env lenv _ _ _ _ _ _ _ _)) rfl
  rw [show f + 8 = (f + 7) + 1 from rfl, FormalRV.QParam.elab_ite,
    ite_eq_left (show (GPred.nonzero (GExpr.lit (iE.eval env aenv))).eval env aenv = true by
      simp only [GPred.eval, bne_iff_ne, ne_eq]; exact hi)]
  rfl

theorem gidneyMeasInteriorRev_placed (f : Nat) (env lenv : VarEnv) (a b : GExpr)
    (args : List GExpr) : (elabAt jcGadgets aenv (f + 12) env
      (Circ.call "gidneyMeasInteriorRev" args (addMap a b))).costN? 0 lenv aenv
      = some { cliff := 10, meas := 1 } := by
  obtain ⟨d, hfind, hbody⟩ : ∃ d : GadgetDef,
      GadgetEnv.find jcGadgets "gidneyMeasInteriorRev" = some d ∧
      d.body = Circ.seq (Circ.CX (.add (t3 (.var "i")) (.lit 2))
        (.add (t3 (.add (.var "i") (.lit 1))) (.lit 1)))
        (Circ.seq (Circ.CX (.add (t3 (.var "i")) (.lit 2)) (t3 (.add (.var "i") (.lit 1))))
          (Circ.seq (Circ.CX (.add (t3 (.sub (.var "i") (.lit 1))) (.lit 2))
          (.add (t3 (.var "i")) (.lit 2))) (Circ.seq (Circ.H (.add (t3 (.var "i")) (.lit 2)))
              (Circ.seq (Circ.measure (.add (t3 (.var "i")) (.lit 2)) (.var "cb"))
                (Circ.cif (.var "cb")
                  (Circ.seq (Circ.X (.add (t3 (.var "i")) (.lit 1)))
                    (Circ.seq (Circ.ctrl (t3 (.var "i"))
                    (Circ.Rz (.add (t3 (.var "i")) (.lit 1)) (.lit 0)))
                      (Circ.seq (Circ.X (.add (t3 (.var "i")) (.lit 1)))
                        (Circ.X (.add (t3 (.var "i")) (.lit 2))))))))))) := ⟨_, rfl, rfl⟩
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, c, w9, w10, w11, w12, w13, hb⟩ :
      ∃ w1 w2 w3 w4 w5 w6 w7 w8 c w9 w10 w11 w12 w13 : GExpr,
      Circ.place (MapExpr.freeze env aenv (addMap a b))
        (Circ.substE (d.params.zip (args.map (fun e => GExpr.lit (GExpr.eval env aenv e)))) d.body)
      = some (Circ.seq (Circ.CX w1 w2) (Circ.seq (Circ.CX w3 w4) (Circ.seq (Circ.CX w5 w6)
          (Circ.seq (Circ.H w7) (Circ.seq (Circ.measure w8 c) (Circ.cif c
            (Circ.seq (Circ.X w9) (Circ.seq (Circ.ctrl w10 (Circ.Rz w11 (.lit 0)))
              (Circ.seq (Circ.X w12) (Circ.X w13)))))))))) := by
    rw [hbody]; exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  rw [show f + 12 = (f + 11) + 1 from rfl,
    FormalRV.QParam.elab_call_placed jcGadgets aenv (f + 11) env hfind _ rfl hb]
  rfl

theorem gidneyMeasFirstRev_placed (f : Nat) (env lenv : VarEnv) (a b : GExpr) (args : List GExpr) :
    (elabAt jcGadgets aenv (f + 11) env
      (Circ.call "gidneyMeasFirstRev" args (addMap a b))).costN? 0 lenv aenv
      = some { cliff := 9, meas := 1 } := by
  obtain ⟨d, hfind, hbody⟩ : ∃ d : GadgetDef,
      GadgetEnv.find jcGadgets "gidneyMeasFirstRev" = some d ∧
      d.body = Circ.seq (Circ.CX (.lit 2) (.lit 4)) (Circ.seq (Circ.CX (.lit 2) (.lit 3))
        (Circ.seq (Circ.H (.lit 2)) (Circ.seq (Circ.measure (.lit 2) (.var "cb"))
          (Circ.cif (.var "cb") (Circ.seq (Circ.X (.lit 1))
            (Circ.seq (Circ.ctrl (.lit 0) (Circ.Rz (.lit 1) (.lit 0)))
              (Circ.seq (Circ.X (.lit 1)) (Circ.X (.lit 2))))))))) := ⟨_, rfl, rfl⟩
  obtain ⟨w1, w2, w3, w4, w5, w6, c, w7, w8, w9, w10, w11, hb⟩ :
      ∃ w1 w2 w3 w4 w5 w6 c w7 w8 w9 w10 w11 : GExpr,
      Circ.place (MapExpr.freeze env aenv (addMap a b))
        (Circ.substE (d.params.zip (args.map (fun e => GExpr.lit (GExpr.eval env aenv e)))) d.body)
      = some (Circ.seq (Circ.CX w1 w2) (Circ.seq (Circ.CX w3 w4)
          (Circ.seq (Circ.H w5) (Circ.seq (Circ.measure w6 c) (Circ.cif c
            (Circ.seq (Circ.X w7) (Circ.seq (Circ.ctrl w8 (Circ.Rz w9 (.lit 0)))
              (Circ.seq (Circ.X w10) (Circ.X w11))))))))) := by
    rw [hbody]; exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  rw [show f + 11 = (f + 10) + 1 from rfl,
    FormalRV.QParam.elab_call_placed jcGadgets aenv (f + 10) env hfind _ rfl hb]
  rfl

/-- The forward propagation loop, placed: `gidneyFirst` at `i = 0`, `gidneyInterior` after, each
through the composed map. -/
theorem gidneyForwardProp_placed (f : Nat) (env lenv : VarEnv) (a b mE : GExpr) (j : Nat)
    (hmE : mE.eval env aenv = j + 1) :
    (elabAt jcGadgets aenv (f + 8) env
      (Circ.call "gidneyForwardProp" [mE] (addMap a b))).costN? 0 lenv aenv
      = some { t := 7 * (j + 1), toff := j + 1, cliff := 3 * j + 2 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ : ∃ d : GadgetDef,
      GadgetEnv.find jcGadgets "gidneyForwardProp" = some d ∧ d.params = ["m"] ∧
      d.body = Circ.forRange "i" (.lit 0) (.var "m")
        (Circ.ite (GPred.nonzero (.var "i"))
          (Circ.call "gidneyInterior" [.var "i"] (MapExpr.gen (.var "#i")))
          (Circ.call "gidneyFirst" [] (MapExpr.gen (.var "#i")))) := ⟨_, rfl, rfl, rfl⟩
  obtain ⟨a1, b1, a2, b2, hb⟩ : ∃ a1 b1 a2 b2 : GExpr,
      Circ.place (MapExpr.freeze env aenv (addMap a b))
        (Circ.substE (d.params.zip ([mE].map (fun e => GExpr.lit (GExpr.eval env aenv e)))) d.body)
      = some (Circ.forRange "i" (.lit 0) (.lit (mE.eval env aenv))
          (Circ.ite (GPred.nonzero (.var "i"))
            (Circ.call "gidneyInterior" [.var "i"] (addMap a1 b1))
            (Circ.call "gidneyFirst" [] (addMap a2 b2)))) := by
    rw [hparams, hbody]; exact ⟨_, _, _, _, rfl⟩
  rw [show f + 8 = (f + 7) + 1 from rfl,
    FormalRV.QParam.elab_call_placed jcGadgets aenv (f + 7) env hfind _ rfl hb,
    show f + 7 = (f + 6) + 1 from rfl, FormalRV.QParam.elab_forRange]
  show (unrollAsc _ (mE.eval env aenv)).costN? 0 lenv aenv = _
  rw [hmE]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_head_rest lenv aenv 0
    { t := 7, toff := 1, cliff := 2 } { t := 7, toff := 1, cliff := 3 } ?_ ?_ j) ?_
  · rw [show f + 6 = (f + 5) + 1 from rfl, FormalRV.QParam.elab_ite,
      ite_eq_right (show ¬ (GPred.nonzero (.var "i")).eval
      (("i", (GExpr.lit 0).eval env aenv + 0) :: env) aenv
        = true by simp [GPred.eval, GExpr.eval_var, List.find?]; rfl)]
    exact gidneyFirst_placed (f + 1) _ lenv a2 b2 []
  · intro k
    rw [show f + 6 = (f + 5) + 1 from rfl, FormalRV.QParam.elab_ite,
      ite_eq_left (show (GPred.nonzero (.var "i")).eval
      (("i", (GExpr.lit 0).eval env aenv + (k + 1)) :: env) aenv
        = true by simp [GPred.eval, GExpr.eval_var, List.find?])]
    exact gidneyInterior_placed f _ lenv a1 b1 _
  · simp only [Option.some_inj, Cost.mk.injEq]
    and_intros <;> omega

theorem gidneyForward_placed (f : Nat) (env lenv : VarEnv) (a b nE : GExpr) (j : Nat)
    (hnE : nE.eval env aenv = j + 2) :
    (elabAt jcGadgets aenv (f + 10) env
      (Circ.call "gidneyForward" [nE] (addMap a b))).costN? 0 lenv aenv
      = some { t := 7 * (j + 2), toff := j + 2, cliff := 3 * j + 3 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ : ∃ d : GadgetDef,
      GadgetEnv.find jcGadgets "gidneyForward" = some d ∧ d.params = ["n"] ∧
      d.body = Circ.seq
        (Circ.call "gidneyForwardProp" [.sub (.var "n") (.lit 1)] (MapExpr.gen (.var "#i")))
        (Circ.call "gidneyLast" [.sub (.var "n") (.lit 1)] (MapExpr.gen (.var "#i"))) :=
    ⟨_, rfl, rfl, rfl⟩
  obtain ⟨a1, b1, a2, b2, hb⟩ : ∃ a1 b1 a2 b2 : GExpr,
      Circ.place (MapExpr.freeze env aenv (addMap a b))
        (Circ.substE (d.params.zip ([nE].map (fun e => GExpr.lit (GExpr.eval env aenv e)))) d.body)
      = some (Circ.seq
          (Circ.call "gidneyForwardProp" [.sub (.lit (nE.eval env aenv)) (.lit 1)] (addMap a1 b1))
          (Circ.call "gidneyLast" [.sub (.lit (nE.eval env aenv)) (.lit 1)] (addMap a2 b2))) := by
    rw [hparams, hbody]; exact ⟨_, _, _, _, rfl⟩
  rw [show f + 10 = (f + 9) + 1 from rfl,
    FormalRV.QParam.elab_call_placed jcGadgets aenv (f + 9) env hfind _ rfl hb,
    show f + 9 = (f + 8) + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (cost_seq (gidneyForwardProp_placed f env lenv a1 b1 _ j ?_)
    (gidneyLast_placed (f + 4) env lenv a2 b2 _ ?_)) ?_
  · show nE.eval env aenv - 1 = j + 1
    omega
  · show nE.eval env aenv - 1 ≠ 0
    omega
  · simp only [Option.some_inj, cost_add_eq, Cost.mk.injEq]
    and_intros <;> first | omega | trivial

theorem gidneyMeasReverse_placed (f : Nat) (env lenv : VarEnv) (a b nE cbE : GExpr) (j : Nat)
    (hnE : nE.eval env aenv = j + 2) :
    (elabAt jcGadgets aenv (f + 16) env
      (Circ.call "gidneyMeasReverse" [nE, cbE] (addMap a b))).costN? 0 lenv aenv
      = some { cliff := 10 * j + 17, meas := j + 2 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ : ∃ d : GadgetDef,
      GadgetEnv.find jcGadgets "gidneyMeasReverse" = some d ∧ d.params = ["n", "cb"] ∧
      d.body = Circ.seq
        (Circ.call "gidneyMeasLastRev" [.sub (.var "n") (.lit 1), .var "cb"]
        (MapExpr.gen (.var "#i"))) (Circ.seq
          (Circ.forRange "k" (.lit 0) (.sub (.var "n") (.lit 2))
            (Circ.call "gidneyMeasInteriorRev"
              [.sub (.sub (.var "n") (.lit 2)) (.var "k"),
              .add (.add (.var "cb") (.lit 1)) (.var "k")] (MapExpr.gen (.var "#i"))))
          (Circ.call "gidneyMeasFirstRev" [.sub (.add (.var "cb") (.var "n")) (.lit 1)]
            (MapExpr.gen (.var "#i")))) := ⟨_, rfl, rfl, rfl⟩
  obtain ⟨a1, b1, a2, b2, a3, b3, args2, args3, hb⟩ :
    ∃ (a1 b1 a2 b2 a3 b3 : GExpr) (args2 args3 : List GExpr),
      Circ.place (MapExpr.freeze env aenv (addMap a b))
        (Circ.substE (d.params.zip ([nE, cbE].map (fun e => GExpr.lit (GExpr.eval env aenv e))))
        d.body)
      = some (Circ.seq
          (Circ.call "gidneyMeasLastRev"
          [.sub (.lit (nE.eval env aenv)) (.lit 1), .lit (cbE.eval env aenv)]
            (addMap a1 b1))
          (Circ.seq
            (Circ.forRange "k" (.lit 0) (.sub (.lit (nE.eval env aenv)) (.lit 2))
              (Circ.call "gidneyMeasInteriorRev" args2 (addMap a2 b2)))
            (Circ.call "gidneyMeasFirstRev" args3 (addMap a3 b3)))) := by
    rw [hparams, hbody]; exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  rw [show f + 16 = (f + 15) + 1 from rfl,
    FormalRV.QParam.elab_call_placed jcGadgets aenv (f + 15) env hfind _ rfl hb,
    show f + 15 = (f + 14) + 1 from rfl, FormalRV.QParam.elab_seq,
    show f + 14 = (f + 13) + 1 from rfl, FormalRV.QParam.elab_seq]
  have hloop : (elabAt jcGadgets aenv (f + 13) env
      (Circ.forRange "k" (.lit 0) (.sub (.lit (nE.eval env aenv)) (.lit 2))
        (Circ.call "gidneyMeasInteriorRev" args2 (addMap a2 b2)))).costN? 0 lenv aenv
      = some { cliff := 10 * j, meas := j } := by
    rw [show f + 13 = (f + 12) + 1 from rfl, FormalRV.QParam.elab_forRange]
    show (unrollAsc _ (nE.eval env aenv - 2)).costN? 0 lenv aenv = _
    rw [hnE, show j + 2 - 2 = j by omega]
    refine Eq.trans (cost_unrollAsc_const lenv aenv 0 { cliff := 10, meas := 1 }
      (fun k => gidneyMeasInteriorRev_placed f _ lenv a2 b2 args2) j) ?_
    simp only [Option.some_inj, Cost.mk.injEq]
    and_intros <;> omega
  refine Eq.trans (cost_seq (gidneyMeasLastRev_placed (f + 4) env lenv a1 b1 _ _ ?_)
    (cost_seq hloop (gidneyMeasFirstRev_placed (f + 2) env lenv a3 b3 args3))) ?_
  · show nE.eval env aenv - 1 ≠ 0
    omega
  · simp only [Option.some_inj, cost_add_eq, Cost.mk.injEq]
    and_intros <;> first | omega | trivial


/-- The elaborated term prices, and its Toffoli field is `t`. -/
def ToffIs (c : Circ) (lenv : VarEnv) (aenv : ArrEnv) (t : Nat) : Prop :=
  ∃ x : Cost, c.costN? 0 lenv aenv = some x ∧ x.toff = t

theorem ToffIs.of {c : Circ} {lenv : VarEnv} {x : Cost} (h : c.costN? 0 lenv aenv = some x) :
    ToffIs c lenv aenv x.toff := ⟨x, h, rfl⟩

theorem ToffIs.seq {a b : Circ} {lenv : VarEnv} {p q : Nat} (ha : ToffIs a lenv aenv p)
    (hb : ToffIs b lenv aenv q) : ToffIs (a ⨾ b) lenv aenv (p + q) := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  exact ⟨x + y, cost_seq hx hy, rfl⟩

theorem ToffIs.unroll {g : Nat → Circ} {lenv : VarEnv} {t : Nat → Nat}
    (h : ∀ k, ToffIs (g k) lenv aenv (t k)) (m : Nat) :
    ToffIs (unrollAsc g m) lenv aenv (∑ k ∈ Finset.range m, t k) := by
  choose x hx ht using h
  refine ⟨_, cost_unrollAsc_sum lenv aenv 0 x hx m, ?_⟩
  simp only [ht]

/-- A gadget's parsed definition, read from the table. -/
def jcDef (n : String) : GadgetDef := (GadgetEnv.find jcGadgets n).getD ⟨n, [], .skip, ""⟩


theorem ToffIs.unroll' {g : Nat → Circ} {lenv : VarEnv} (t : Nat → Nat) {m n : Nat}
    (h : ∀ k, ToffIs (g k) lenv aenv (t k)) (hs : ∑ k ∈ Finset.range m, t k = n) :
    ToffIs (unrollAsc g m) lenv aenv n := hs ▸ ToffIs.unroll h m

theorem ToffIs.unroll_const {g : Nat → Circ} {lenv : VarEnv} {c : Nat} (m : Nat)
    (h : ∀ k, ToffIs (g k) lenv aenv c) : ToffIs (unrollAsc g m) lenv aenv (m * c) :=
  ToffIs.unroll' (fun _ => c) h (by simp)

theorem ToffIs.unrollDown {g : Nat → Circ} {lenv : VarEnv} (t : Nat → Nat) {m n : Nat}
    (h : ∀ k, ToffIs (g k) lenv aenv (t k)) (hs : ∑ k ∈ Finset.range m, t k = n) :
    ToffIs (QParam.unrollDown g m) lenv aenv n := by
  choose x hx ht using h
  refine ⟨_, FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollDown_sum lenv aenv 0 x hx m, ?_⟩
  simp only [ht, hs]

theorem ToffIs.ite {c : Bool} {a b : Circ} {lenv : VarEnv} {t : Nat} (ha : ToffIs a lenv aenv t)
    (hb : ToffIs b lenv aenv t) : ToffIs (if c then a else b) lenv aenv t := by
  cases c <;> assumption

theorem ToffIs.cif {c : GExpr} {b : Circ} {lenv : VarEnv} {t : Nat} (h : ToffIs b lenv aenv t) :
    ToffIs (Circ.cif c b) lenv aenv t := by
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨x, by simp [Circ.costN?, hx], rfl⟩

theorem ToffIs.congr {c : Circ} {lenv : VarEnv} {t t' : Nat} (h : ToffIs c lenv aenv t)
    (e : t = t') : ToffIs c lenv aenv t' := e ▸ h

theorem ToffIs.seq' {a b : Circ} {lenv : VarEnv} {p q t : Nat} (ha : ToffIs a lenv aenv p)
    (hb : ToffIs b lenv aenv q) (e : p + q = t) : ToffIs (a ⨾ b) lenv aenv t :=
  (ToffIs.seq ha hb).congr e

/-- Walks a call-free elaborated term: sequences split, compile-time branches take either arm,
leaves are evaluated; the Toffoli totals are left as arithmetic goals. -/
macro "toff_walk" : tactic => `(tactic| (
  repeat' (first
    | exact ⟨_, rfl, rfl⟩
    | apply ToffIs.seq'
    | apply ToffIs.ite)))

/-- A fuel of at least `K`, written `f + K`. -/
theorem fuel_split {F K : Nat} (h : K ≤ F) : ∃ f, F = f + K := ⟨F - K, by omega⟩

theorem jcMeasureX_toff (f : Nat) (env lenv : VarEnv) (WE tBE cbE : GExpr) :
    ToffIs (elabAt jcGadgets aenv (f + 6) env
      (Circ.call "jcMeasureX" [WE, tBE, cbE] (MapExpr.gen (.var "#i")))) lenv aenv 0 := by
  have hfind : GadgetEnv.find jcGadgets "jcMeasureX" = some (jcDef "jcMeasureX") := rfl
  rw [show f + 6 = (f + 5) + 1 from rfl, FormalRV.QParam.elab_call_idM jcGadgets aenv (f + 5) env
    hfind _ rfl]
  show ToffIs (elabAt jcGadgets aenv ((f + 4) + 1) env
    (Circ.forRange "i" (.lit 0) (.lit (WE.eval env aenv)) _)) lenv aenv 0
  rw [FormalRV.QParam.elab_forRange]
  have h := ToffIs.unroll (aenv := aenv) (lenv := lenv) (t := fun _ => 0) (g := fun k =>
    elabAt jcGadgets aenv (f + 4) (("i", (GExpr.lit 0).eval env aenv + k) :: env)
      (Circ.seq (Circ.H (.add (.lit (tBE.eval env aenv)) (.var "i")))
        (Circ.seq (Circ.measure (.add (.lit (tBE.eval env aenv)) (.var "i"))
        (.add (.lit (cbE.eval env aenv)) (.var "i")))
          (Circ.cif (.add (.lit (cbE.eval env aenv)) (.var "i"))
          (Circ.X (.add (.lit (tBE.eval env aenv)) (.var "i")))))))
    (fun k => ⟨_, rfl, rfl⟩)
      ((GExpr.lit (WE.eval env aenv)).eval env aenv - (GExpr.lit 0).eval env aenv)
  exact h.congr (by simp)


theorem jcUnaryInit_toff (F : Nat) (hF : 7 ≤ F) (env lenv : VarEnv) (lbE aBE uBE : GExpr) :
    ToffIs (elabAt jcGadgets aenv F env
      (Circ.call "jcUnaryInit" [lbE, aBE, uBE] (MapExpr.gen (.var "#i")))) lenv aenv
      (∑ j ∈ Finset.range (lbE.eval env aenv), 2 ^ j) := by
  obtain ⟨f, rfl⟩ := fuel_split hF
  have hfind : GadgetEnv.find jcGadgets "jcUnaryInit" = some (jcDef "jcUnaryInit") := rfl
  rw [show f + 7 = (f + 6) + 1 from rfl, FormalRV.QParam.elab_call_idM jcGadgets aenv (f + 6) env
    hfind _ rfl]
  show ToffIs (elabAt jcGadgets aenv ((f + 5) + 1) env (Circ.seq (Circ.X _)
    (Circ.forRange "j" (.lit 0) (.lit (lbE.eval env aenv))
      (Circ.forRange "p" (.lit 0) (GExpr.pow (.lit 2) (.var "j"))
      (Circ.seq (Circ.CCX _ _ _) (Circ.CX _ _)))))) lenv aenv _
  rw [FormalRV.QParam.elab_seq, show f + 5 = (f + 4) + 1 from rfl, FormalRV.QParam.elab_forRange]
  refine (ToffIs.seq ⟨_, rfl, rfl⟩ (ToffIs.unroll' (fun j => 2 ^ j) (fun j => ?_) rfl)).congr
    (by simp [nexpr_eval])
  rw [show f + 4 = (f + 3) + 1 from rfl, FormalRV.QParam.elab_forRange]
  refine ToffIs.unroll' (fun _ => 1) (fun p => ⟨_, rfl, rfl⟩) ?_
  simp [nexpr_eval, List.find?]

theorem jcUnaryDeinit_toff (F : Nat) (hF : 12 ≤ F) (env lenv : VarEnv) (lbE aBE uBE cbE : GExpr) :
    ToffIs (elabAt jcGadgets aenv F env
      (Circ.call "jcUnaryDeinit" [lbE, aBE, uBE, cbE] (MapExpr.gen (.var "#i")))) lenv aenv 0 := by
  obtain ⟨f, rfl⟩ := fuel_split hF
  have hfind : GadgetEnv.find jcGadgets "jcUnaryDeinit" = some (jcDef "jcUnaryDeinit") := rfl
  rw [show f + 12 = (f + 11) + 1 from rfl, FormalRV.QParam.elab_call_idM jcGadgets aenv (f + 11) env
    hfind _ rfl]
  show ToffIs (elabAt jcGadgets aenv ((f + 10) + 1) env (Circ.seq
    (Circ.forRange "jj" (.lit 0) _
    (Circ.forRange "p" (.lit 0) _ (Circ.seq (Circ.CX _ _) (Circ.seq (Circ.H _)
      (Circ.seq (Circ.measure _ _)
      (Circ.cif _ (Circ.seq (Circ.ctrl _ (Circ.Rz _ (.lit 0))) (Circ.X _))))))))
    (Circ.X _))) lenv aenv 0
  rw [FormalRV.QParam.elab_seq, show f + 10 = (f + 9) + 1 from rfl, FormalRV.QParam.elab_forRange]
  refine (ToffIs.seq (ToffIs.unroll' (fun _ => 0) (fun jj => ?_) (by simp)) ⟨_, rfl, rfl⟩).congr rfl
  rw [show f + 9 = (f + 8) + 1 from rfl, FormalRV.QParam.elab_forRange]
  exact ToffIs.unroll' (fun _ => 0) (fun p => ⟨_, rfl, rfl⟩) (by simp)


theorem jcCarryTail_toff (F : Nat) (hF : 12 ≤ F) (env lenv : VarEnv) (nnE nLE yBE cBE cbE : GExpr) :
    ToffIs (elabAt jcGadgets aenv F env
      (Circ.call "jcCarryTail" [nnE, nLE, yBE, cBE, cbE] (MapExpr.gen (.var "#i")))) lenv aenv
      (nLE.eval env aenv - 1 - nnE.eval env aenv) := by
  obtain ⟨f, rfl⟩ := fuel_split hF
  have hfind : GadgetEnv.find jcGadgets "jcCarryTail" = some (jcDef "jcCarryTail") := rfl
  rw [show f + 12 = (f + 11) + 1 from rfl, FormalRV.QParam.elab_call_idM jcGadgets aenv (f + 11) env
    hfind _ rfl]
  show ToffIs (elabAt jcGadgets aenv ((f + 10) + 1) env (Circ.seq
    (Circ.forRange "i" (.lit (nnE.eval env aenv)) (.sub (.lit (nLE.eval env aenv)) (.lit 1))
      (Circ.seq (Circ.CX _ _) (Circ.seq (Circ.CCX _ _ _) (Circ.CX _ _))))
    (Circ.seq (Circ.CX _ _) (Circ.forRange "k" (.lit 0) _
      (Circ.seq (Circ.CX _ _) (Circ.seq (Circ.H _)
      (Circ.seq (Circ.measure _ _)
      (Circ.cif _ (Circ.seq (Circ.ctrl _ (Circ.Rz _ (.lit 0))) (Circ.X _)))))))))) lenv aenv _
  rw [FormalRV.QParam.elab_seq, show f + 10 = (f + 9) + 1 from rfl, FormalRV.QParam.elab_forRange,
    FormalRV.QParam.elab_seq, show f + 9 = (f + 8) + 1 from rfl, FormalRV.QParam.elab_forRange]
  refine (ToffIs.seq (ToffIs.unroll_const _ (c := 1) (fun k => ⟨_, rfl, rfl⟩))
    (ToffIs.seq ⟨_, rfl, rfl⟩ (ToffIs.unroll_const _ (c := 0) (fun k => ⟨_, rfl, rfl⟩)))).congr ?_
  simp [nexpr_eval]

theorem jcScUncompute_toff (F : Nat) (hF : 14 ≤ F) (env lenv : VarEnv) (args : List GExpr) :
    ToffIs (elabAt jcGadgets aenv F env
      (Circ.call "jcScUncompute" args (MapExpr.gen (.var "#i")))) lenv aenv 0 := by
  obtain ⟨f, rfl⟩ := fuel_split hF
  have hfind : GadgetEnv.find jcGadgets "jcScUncompute" = some (jcDef "jcScUncompute") := rfl
  rw [show f + 14 = (f + 13) + 1 from rfl, FormalRV.QParam.elab_call_idM jcGadgets aenv (f + 13) env
    hfind _ rfl]
  show ToffIs (elabAt jcGadgets aenv ((f + 12) + 1) env (Circ.forRange "k" (.lit 0) _
    (Circ.seq (Circ.CX _ _) (Circ.seq (Circ.ite _ (Circ.CX _ _) Circ.skip) (Circ.seq (Circ.H _)
      (Circ.seq (Circ.measure _ _)
      (Circ.seq (Circ.cif _ (Circ.seq (Circ.ctrl _ (Circ.Rz _ (.lit 0))) (Circ.X _)))
        (Circ.ite _ (Circ.seq (Circ.CX _ _) (Circ.CX _ _)) Circ.skip)))))))) lenv aenv 0
  rw [FormalRV.QParam.elab_forRange]
  refine (ToffIs.unroll_const _ (c := 0) (fun k => ?_)).congr (by simp)
  simp only [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_ite]
  toff_walk
  all_goals rfl


theorem jcScCtrlAddConst_toff (F : Nat) (hF : 22 ≤ F) (env lenv : VarEnv)
    (nLE oddE rE ctlE zBE cBE cbE : GExpr) :
    ToffIs (elabAt jcGadgets aenv F env
      (Circ.call "jcScCtrlAddConst" [nLE, oddE, rE, ctlE, zBE, cBE, cbE] (MapExpr.gen (.var "#i"))))
      lenv aenv ((if oddE.eval env aenv = 0 then 0 else 1) + (nLE.eval env aenv - 1 - 1)) := by
  obtain ⟨f, rfl⟩ := fuel_split hF
  have hfind : GadgetEnv.find jcGadgets "jcScCtrlAddConst" = some (jcDef "jcScCtrlAddConst") := rfl
  rw [show f + 22 = (f + 21) + 1 from rfl,
    FormalRV.QParam.elab_call_idM jcGadgets aenv (f + 21) env hfind _ rfl]
  show ToffIs (elabAt jcGadgets aenv ((f + 20) + 1) env (Circ.seq
    (Circ.ite (GPred.nonzero (.lit (oddE.eval env aenv))) (Circ.CCX _ _ _) Circ.skip)
    (Circ.seq (Circ.forRange "i" (.lit 1) (.sub (.lit (nLE.eval env aenv)) (.lit 1))
        (Circ.seq (Circ.CX _ _) (Circ.seq (Circ.ite _ (Circ.CX _ _) Circ.skip)
          (Circ.seq (Circ.CCX _ _ _)
          (Circ.seq (Circ.ite _ (Circ.CX _ _) Circ.skip) (Circ.CX _ _))))))
      (Circ.seq (Circ.CX _ _) (Circ.seq (Circ.ite _ (Circ.CX _ _) Circ.skip)
        (Circ.seq (Circ.call "jcScUncompute" _ (MapExpr.gen (.var "#i")))
          (Circ.ite _ (Circ.seq (Circ.H _) (Circ.seq (Circ.measure _ _)
            (Circ.seq (Circ.cif _ (Circ.seq (Circ.ctrl _ (Circ.Rz _ (.lit 0))) (Circ.X _)))
            (Circ.CX _ _)))) Circ.skip))))))) lenv aenv _
  rw [FormalRV.QParam.elab_seq, show f + 20 = (f + 19) + 1 from rfl, FormalRV.QParam.elab_ite,
    FormalRV.QParam.elab_seq, show f + 19 = (f + 18) + 1 from rfl, FormalRV.QParam.elab_forRange,
    FormalRV.QParam.elab_seq, show f + 18 = (f + 17) + 1 from rfl, FormalRV.QParam.elab_seq,
    show f + 17 = (f + 16) + 1 from rfl, FormalRV.QParam.elab_seq]
  refine ToffIs.seq' (p := if oddE.eval env aenv = 0 then 0 else 1)
    (q := nLE.eval env aenv - 1 - 1) ?_ ?_ rfl
  · by_cases h : oddE.eval env aenv = 0
    · simp only [GPred.eval, nexpr_eval, h, bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true]
      exact ⟨_, rfl, rfl⟩
    · simp only [GPred.eval, nexpr_eval, bne_iff_ne, ne_eq, h, not_false_eq_true, ite_true, ite_false]
      exact ⟨_, rfl, rfl⟩
  refine ToffIs.seq' (p := nLE.eval env aenv - 1 - 1) (q := 0) ?_ ?_ rfl
  · refine (ToffIs.unroll_const _ (c := 1) (fun k => ?_)).congr (by simp [nexpr_eval])
    simp only [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_ite]
    toff_walk
    all_goals rfl
  refine ToffIs.seq' (p := 0) (q := 0) ⟨_, rfl, rfl⟩ ?_ rfl
  refine ToffIs.seq' (p := 0) (q := 0) ?_ ?_ rfl
  · rw [FormalRV.QParam.elab_ite]
    toff_walk
  refine ToffIs.seq' (p := 0) (q := 0) (jcScUncompute_toff (f + 16) (by omega) _ lenv _) ?_ rfl
  rw [show f + 16 = (f + 15) + 1 from rfl, FormalRV.QParam.elab_ite]
  simp only [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_cif]
  toff_walk


theorem jcScComparePhase_toff (F : Nat) (hF : 16 ≤ F) (env lenv : VarEnv)
    (nLE rE xBE cBE cbE : GExpr) : ToffIs (elabAt jcGadgets aenv F env
      (Circ.call "jcScComparePhase" [nLE, rE, xBE, cBE, cbE] (MapExpr.gen (.var "#i"))))
      lenv aenv (nLE.eval env aenv - 1) := by
  obtain ⟨f, rfl⟩ := fuel_split hF
  have hfind : GadgetEnv.find jcGadgets "jcScComparePhase" = some (jcDef "jcScComparePhase") := rfl
  rw [show f + 16 = (f + 15) + 1 from rfl,
    FormalRV.QParam.elab_call_idM jcGadgets aenv (f + 15) env hfind _ rfl]
  show ToffIs (elabAt jcGadgets aenv ((f + 14) + 1) env (Circ.seq
    (Circ.ite _ (Circ.CX _ _) Circ.skip)
    (Circ.seq (Circ.forRange "i" (.lit 1) (.lit (nLE.eval env aenv))
        (Circ.seq (Circ.CX _ _) (Circ.seq (Circ.ite _ (Circ.X _) Circ.skip)
          (Circ.seq (Circ.CCX _ _ _) (Circ.seq (Circ.ite _ (Circ.X _) Circ.skip) (Circ.CX _ _))))))
      (Circ.seq (Circ.Rz _ (.lit 0))
        (Circ.seq (Circ.forRange "k" (.lit 0) _
        (Circ.seq (Circ.CX _ _) (Circ.seq (Circ.ite _ (Circ.X _) Circ.skip)
            (Circ.seq (Circ.H _) (Circ.seq (Circ.measure _ _) (Circ.seq
              (Circ.cif _ (Circ.seq (Circ.ctrl _ (Circ.Rz _ (.lit 0))) (Circ.X _)))
              (Circ.seq (Circ.ite _ (Circ.X _) Circ.skip) (Circ.CX _ _))))))))
          (Circ.ite _ (Circ.CX _ _) Circ.skip)))))) lenv aenv _
  simp only [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_forRange, FormalRV.QParam.elab_ite,
    FormalRV.QParam.elab_cif]
  refine ToffIs.seq' (p := 0) (q := nLE.eval env aenv - 1) (by toff_walk) ?_ (by simp)
  refine ToffIs.seq' (p := nLE.eval env aenv - 1) (q := 0) ?_ ?_ rfl
  · refine (ToffIs.unroll_const _ (c := 1) (fun k => ?_)).congr (by simp [nexpr_eval])
    toff_walk
    all_goals rfl
  refine ToffIs.seq' (p := 0) (q := 0) ⟨_, rfl, rfl⟩ ?_ rfl
  refine ToffIs.seq' (p := 0) (q := 0) ?_ (by toff_walk) rfl
  refine (ToffIs.unroll_const _ (c := 0) (fun k => ?_)).congr (by simp)
  toff_walk
  all_goals rfl

theorem jcCosetInit_toff (F : Nat) (hF : 30 ≤ F) (env lenv : VarEnv)
    (nLE ncE nnE zBE ctlE cBE cbE : GExpr) :
    ToffIs (elabAt jcGadgets aenv F env
      (Circ.call "jcCosetInit" [nLE, ncE, nnE, zBE, ctlE, cBE, cbE] (MapExpr.gen (.var "#i"))))
      lenv aenv (∑ k ∈ Finset.range (ncE.eval env aenv),
        ((if 2 ^ k * nnE.eval env aenv % 2 = 0 then 0 else 1) + (nLE.eval env aenv - 1 - 1)
          + (nLE.eval env aenv - 1))) := by
  obtain ⟨f, rfl⟩ := fuel_split hF
  have hfind : GadgetEnv.find jcGadgets "jcCosetInit" = some (jcDef "jcCosetInit") := rfl
  rw [show f + 30 = (f + 29) + 1 from rfl,
    FormalRV.QParam.elab_call_idM jcGadgets aenv (f + 29) env hfind _ rfl]
  show ToffIs (elabAt jcGadgets aenv ((f + 28) + 1) env
    (Circ.forRange "k" (.lit 0) (.lit (ncE.eval env aenv))
      (Circ.seq (Circ.H _)
        (Circ.seq
          (Circ.call "jcScCtrlAddConst" [.lit (nLE.eval env aenv),
            .mod (.mul (.pow (.lit 2) (.var "k")) (.lit (nnE.eval env aenv))) (.lit 2), .var "k",
            .lit (ctlE.eval env aenv), .lit (zBE.eval env aenv), .lit (cBE.eval env aenv), _]
            (MapExpr.gen (.var "#i")))
          (Circ.seq (Circ.H _)
            (Circ.seq (Circ.measure _ _)
              (Circ.cif _
                (Circ.seq (Circ.X _)
                  (Circ.call "jcScComparePhase" [.lit (nLE.eval env aenv), .var "k",
                    .lit (zBE.eval env aenv), .lit (cBE.eval env aenv), _]
                    (MapExpr.gen (.var "#i")))))))))))
    lenv aenv _
  rw [FormalRV.QParam.elab_forRange]
  refine ToffIs.unroll' (fun k => (if 2 ^ k * nnE.eval env aenv % 2 = 0 then 0 else 1)
    + (nLE.eval env aenv - 1 - 1) + (nLE.eval env aenv - 1)) (fun k => ?_) rfl
  simp only [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_cif]
  refine ToffIs.seq' (p := 0) ⟨_, rfl, rfl⟩
    (ToffIs.seq' (jcScCtrlAddConst_toff (f + 26) (by omega) _ lenv
    _ _ _ _ _ _ _) (ToffIs.seq' (p := 0) ⟨_, rfl, rfl⟩ (ToffIs.seq' (p := 0) ⟨_, rfl, rfl⟩
      (ToffIs.cif (ToffIs.seq' (p := 0) ⟨_, rfl, rfl⟩
        (jcScComparePhase_toff (f + 23) (by omega) _ lenv _ _ _ _ _) rfl)) rfl) rfl) rfl) ?_
  simp [nexpr_eval, List.find?]


/-- `jcQROM`'s recursion: a depth-`d` unary iteration has `2^d − 1` internal nodes, one Toffoli
each; its leaves are Clifford. -/
theorem jcQROM_toff : ∀ (d F : Nat), 6 * d + 14 ≤ F → ∀ (env lenv : VarEnv)
    (dE WE eBE weE sBE ancBE tBE ctlE baseE tOffE cbE : GExpr), dE.eval env aenv = d →
    ToffIs (elabAt jcGadgets aenv F env (Circ.call "jcQROM"
      [dE, WE, eBE, weE, sBE, ancBE, tBE, ctlE, baseE, tOffE, cbE] (MapExpr.gen (.var "#i"))))
      lenv aenv (2 ^ d - 1) := by
  have hfind : GadgetEnv.find jcGadgets "jcQROM" = some (jcDef "jcQROM") := rfl
  intro d
  induction d with
  | zero =>
    intro F hF env lenv dE WE eBE weE sBE ancBE tBE ctlE baseE tOffE cbE hd
    obtain ⟨f, rfl⟩ := fuel_split hF
    rw [show f + (6 * 0 + 14) = (f + 13) + 1 by omega,
      FormalRV.QParam.elab_call_idM jcGadgets aenv (f + 13) env hfind _ rfl]
    show ToffIs (elabAt jcGadgets aenv ((f + 12) + 1) env
      (Circ.ite (GPred.nonzero (.lit (dE.eval env aenv))) _
        (Circ.forRange "j" (.lit 0) (.lit (WE.eval env aenv))
        (Circ.ite _ (Circ.CX _ _) Circ.skip))))
      lenv aenv _
    rw [FormalRV.QParam.elab_ite, ite_eq_right (by simp [GPred.eval, nexpr_eval, hd]),
      show f + 12 = (f + 11) + 1 from rfl, FormalRV.QParam.elab_forRange]
    refine (ToffIs.unroll_const _ (c := 0) (fun k => ?_)).congr (by simp)
    simp only [FormalRV.QParam.elab_ite]
    toff_walk
  | succ d ih =>
    intro F hF env lenv dE WE eBE weE sBE ancBE tBE ctlE baseE tOffE cbE hd
    obtain ⟨f, rfl⟩ := fuel_split hF
    rw [show f + (6 * (d + 1) + 14) = (f + 6 * d + 19) + 1 by omega,
      FormalRV.QParam.elab_call_idM jcGadgets aenv (f + 6 * d + 19) env hfind _ rfl]
    show ToffIs (elabAt jcGadgets aenv ((f + 6 * d + 18) + 1) env
      (Circ.ite (GPred.nonzero (.lit (dE.eval env aenv)))
        (Circ.seq (Circ.CCX _ _ _)
          (Circ.seq (Circ.call "jcQROM" [.sub (.lit (dE.eval env aenv)) (.lit 1), _, _, _, _, _, _,
          _, _, _, _] (MapExpr.gen (.var "#i")))
            (Circ.seq (Circ.CX _ _)
              (Circ.seq (Circ.call "jcQROM" [.sub (.lit (dE.eval env aenv)) (.lit 1), _, _, _, _, _,
              _, _, _, _, _] (MapExpr.gen (.var "#i")))
                (Circ.seq (Circ.CX _ _) (Circ.seq (Circ.H _) (Circ.seq (Circ.measure _ _)
                  (Circ.cif _ (Circ.seq (Circ.H _)
                  (Circ.seq (Circ.CX _ _) (Circ.seq (Circ.H _) (Circ.X _))))))))))))
        _))
      lenv aenv _
    rw [FormalRV.QParam.elab_ite, ite_eq_left (by simp [GPred.eval, nexpr_eval, hd])]
    simp only [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_cif]
    have hd' : (GExpr.sub (.lit (dE.eval env aenv)) (.lit 1)).eval env aenv = d := by
      simp [nexpr_eval, hd]
    have h2 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    refine ToffIs.seq' (p := 1) (q := 2 ^ (d + 1) - 2) ⟨_, rfl, rfl⟩ ?_ (by rw [pow_succ]; omega)
    refine ToffIs.seq' (ih _ (by omega) env lenv _ _ _ _ _ _ _ _ _ _ _ hd') ?_ (q := 2 ^ d - 1)
      (by rw [pow_succ]; omega)
    refine ToffIs.seq' (p := 0) ⟨_, rfl, rfl⟩ ?_ (q := 2 ^ d - 1) (by omega)
    refine ToffIs.seq' (ih _ (by omega) env lenv _ _ _ _ _ _ _ _ _ _ _ hd') ?_ (q := 0) (by omega)
    toff_walk


theorem jcLookup_toff (wq F : Nat) (hF : 6 * wq + 20 ≤ F) (env lenv : VarEnv)
    (wqE hqE WE eBE weE sBE ancBE tBE tOffE cbE : GExpr) (hw : wqE.eval env aenv = wq) :
    ToffIs (elabAt jcGadgets aenv F env (Circ.call "jcLookup"
      [wqE, hqE, WE, eBE, weE, sBE, ancBE, tBE, tOffE, cbE] (MapExpr.gen (.var "#i"))))
      lenv aenv (2 * (2 ^ (wq - 1) - 1)) := by
  obtain ⟨f, rfl⟩ := fuel_split hF
  have hfind : GadgetEnv.find jcGadgets "jcLookup" = some (jcDef "jcLookup") := rfl
  rw [show f + (6 * wq + 20) = (f + 6 * wq + 19) + 1 by omega,
    FormalRV.QParam.elab_call_idM jcGadgets aenv (f + 6 * wq + 19) env hfind _ rfl]
  show ToffIs (elabAt jcGadgets aenv ((f + 6 * wq + 18) + 1) env
    (Circ.seq (Circ.call "jcQROM" [.sub (.lit (wqE.eval env aenv)) (.lit 1), _, _, _, _, _, _, _,
    _, _, _] (MapExpr.gen (.var "#i")))
      (Circ.seq (Circ.X _)
        (Circ.seq (Circ.call "jcQROM" [.sub (.lit (wqE.eval env aenv)) (.lit 1), _, _, _, _, _, _,
        _, _, _, _] (MapExpr.gen (.var "#i")))
          (Circ.X _)))))
    lenv aenv _
  have hd : (GExpr.sub (.lit (wqE.eval env aenv)) (.lit 1)).eval env aenv = wq - 1 := by
    simp [nexpr_eval, hw]
  simp only [FormalRV.QParam.elab_seq]
  refine ToffIs.seq' (jcQROM_toff (wq - 1) _ (by omega) env lenv _ _ _ _ _ _ _ _ _ _ _ hd)
    (ToffIs.seq' (p := 0) ⟨_, rfl, rfl⟩
      (ToffIs.seq' (jcQROM_toff (wq - 1) _ (by omega) env lenv _ _ _ _ _ _ _ _ _ _ _ hd)
        (q := 0) ⟨_, rfl, rfl⟩ rfl) rfl) (by omega)

/-- `jcAdder`: the measured Gidney adder's forward sweep (`nn` Toffolis), the carry tail
(`nL − 1 − nn`) and the measured reverse (none), its members placed through `jcTri`. -/
theorem jcAdder_toff (nn F : Nat) (hF : 22 ≤ F) (hnn : 2 ≤ nn) (env lenv : VarEnv)
    (nnE nLE tBE yBE cBE cbE : GExpr) (hn : nnE.eval env aenv = nn) :
    ToffIs (elabAt jcGadgets aenv F env (Circ.call "jcAdder"
      [nnE, nLE, tBE, yBE, cBE, cbE] (MapExpr.gen (.var "#i"))))
      lenv aenv (nn + (nLE.eval env aenv - 1 - nn)) := by
  obtain ⟨f, rfl⟩ := fuel_split hF
  have hfind : GadgetEnv.find jcGadgets "jcAdder" = some (jcDef "jcAdder") := rfl
  rw [show f + 22 = (f + 21) + 1 from rfl,
    FormalRV.QParam.elab_call_idM jcGadgets aenv (f + 21) env hfind _ rfl]
  show ToffIs (elabAt jcGadgets aenv ((f + 20) + 1) env
    (Circ.seq (Circ.call "gidneyForward" [.lit (nnE.eval env aenv)] (MapExpr.gen (.add _ _)))
      (Circ.seq (Circ.call "jcCarryTail" [.lit (nnE.eval env aenv), .lit (nLE.eval env aenv),
      _, _, _] (MapExpr.gen (.var "#i")))
        (Circ.seq (Circ.call "finalCxCascade" [.lit (nnE.eval env aenv)] (MapExpr.gen (.add _ _)))
          (Circ.call "gidneyMeasReverse" [.lit (nnE.eval env aenv), _] (MapExpr.gen (.add _ _)))))))
    lenv aenv _
  obtain ⟨j, hj⟩ : ∃ j, nn = j + 2 := ⟨nn - 2, by omega⟩
  have hn' : (GExpr.lit (nnE.eval env aenv)).eval env aenv = j + 2 := by simp [nexpr_eval, hn, hj]
  simp only [FormalRV.QParam.elab_seq]
  refine ToffIs.seq' (ToffIs.of (gidneyForward_placed (f + 10) env lenv _ _ _ j hn'))
    (ToffIs.seq' (jcCarryTail_toff (f + 19) (by omega) env lenv _ _ _ _ _)
      (ToffIs.seq' (ToffIs.of (finalCxCascade_placed (f + 16) env lenv _ _ _))
        (ToffIs.of (gidneyMeasReverse_placed (f + 3) env lenv _ _ _ _ j hn')) rfl) rfl) ?_
  simp [nexpr_eval, hn, hj]


/-- The Toffolis of round `t` of the measured unlookup's phase lookup: the unary register's
release-and-advance `CCX`es, one per `k < hq − 1` with `2^(k+1) ∣ t + 1`, except at the last
round. -/
def unlookCell (hq t : Nat) : Nat :=
  if (t + 1) % 2 ^ hq = 0 then 0
  else ∑ k ∈ Finset.range (hq - 1), if (t + 1) % 2 ^ (k + 1) = 0 then 1 else 0

theorem jcUnlookup_toff (F : Nat) (hF : 24 ≤ F) (env lenv : VarEnv) (hqE sBE tOffE cbE : GExpr) :
    ToffIs (elabAt jcGadgets aenv F env (Circ.call "jcUnlookup"
      [hqE, sBE, tOffE, cbE] (MapExpr.gen (.var "#i")))) lenv aenv
      ((∑ j ∈ Finset.range ((GExpr.var "wExp").eval env aenv), 2 ^ j) + (hqE.eval env aenv - 1)
        + ∑ t ∈ Finset.range (2 ^ hqE.eval env aenv), unlookCell (hqE.eval env aenv) t) := by
  obtain ⟨f, rfl⟩ := fuel_split hF
  have hfind : GadgetEnv.find jcGadgets "jcUnlookup" = some (jcDef "jcUnlookup") := rfl
  rw [show f + 24 = (f + 23) + 1 from rfl,
    FormalRV.QParam.elab_call_idM jcGadgets aenv (f + 23) env hfind _ rfl]
  show ToffIs (elabAt jcGadgets aenv ((f + 22) + 1) env
    (Circ.seq (Circ.call "jcMeasureX" [_, _, _] (MapExpr.gen (.var "#i")))
      (Circ.seq (Circ.call "jcUnaryInit" [.var "wExp", _, _] (MapExpr.gen (.var "#i")))
        (Circ.seq (Circ.forRangeDown "k" (.sub (.lit (hqE.eval env aenv)) (.lit 1))
        (Circ.CCX _ _ _))
          (Circ.seq (Circ.forRange "t" (.lit 0) (.pow (.lit 2) (.lit (hqE.eval env aenv))) _)
            (Circ.call "jcUnaryDeinit" [_, _, _, _] (MapExpr.gen (.var "#i"))))))))
    lenv aenv _
  set hq := hqE.eval env aenv with hhq
  simp only [FormalRV.QParam.elab_seq]
  refine ToffIs.seq' (p := 0) (jcMeasureX_toff (f + 16) env lenv _ _ _) ?_ (Nat.zero_add _)
  refine ToffIs.seq' (jcUnaryInit_toff (f + 21) (by omega) env lenv _ _ _)
    (q := (hq - 1) + ∑ t ∈ Finset.range (2 ^ hq), unlookCell hq t) ?_ (by omega)
  rw [show f + 20 = (f + 19) + 1 from rfl, FormalRV.QParam.elab_forRangeDown]
  refine ToffIs.seq' (p := hq - 1) (q := ∑ t ∈ Finset.range (2 ^ hq), unlookCell hq t)
    (ToffIs.unrollDown (fun _ => 1) (fun k => ⟨_, rfl, rfl⟩) (by simp [nexpr_eval, hhq])) ?_ rfl
  refine ToffIs.seq' (q := 0) ?_ (jcUnaryDeinit_toff (f + 19) (by omega) env lenv _ _ _ _)
    (Nat.add_zero _)
  rw [show f + 19 = (f + 18) + 1 from rfl, FormalRV.QParam.elab_forRange]
  refine ToffIs.unroll' (unlookCell hq) (fun t => ?_) (by simp [nexpr_eval, hhq])
  show ToffIs (elabAt jcGadgets aenv ((f + 17) + 1) _
    (Circ.seq (Circ.forRange "j" (.lit 0) _
    (Circ.cifPar "i" _ _ _ (Circ.ctrl _ (Circ.Rz _ (.lit 0)))))
      (Circ.seq (Circ.forRange "k" (.lit 0) _
      (Circ.ite _ (Circ.seq (Circ.CX _ _) (Circ.seq (Circ.H _)
          (Circ.seq (Circ.measure _ _) (Circ.cif _ (Circ.seq (Circ.H _) (Circ.seq (Circ.CX _ _)
            (Circ.seq (Circ.H _) (Circ.X _)))))))) Circ.skip))
        (Circ.seq (Circ.ite _ (Circ.X _) Circ.skip)
          (Circ.seq (Circ.forRange "k" (.lit 0) _
          (Circ.ite _ (Circ.ite _ (Circ.CX _ _) Circ.skip) Circ.skip))
            (Circ.ite (GPred.nonzero (.mod (.add (.var "t") (.lit 1)) (.pow (.lit 2) (.lit hq))))
              (Circ.forRangeDown "k" (.sub (.lit hq) (.lit 1))
                (Circ.ite (GPred.isZero (.mod (.add (.var "t") (.lit 1))
                (.pow (.lit 2) (.add (.var "k") (.lit 1))))) (Circ.CCX _ _ _) Circ.skip))
              Circ.skip))))))
    lenv aenv _
  simp only [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_forRange,
    FormalRV.QParam.elab_forRangeDown,
    FormalRV.QParam.elab_ite, FormalRV.QParam.elab_cifPar, FormalRV.QParam.elab_cif]
  refine ToffIs.seq' (p := 0) (q := unlookCell hq t) ?_ ?_ (Nat.zero_add _)
  · refine (ToffIs.unroll_const _ (c := 0) (fun j => ?_)).congr (by simp)
    apply ToffIs.ite
    · exact ⟨_, rfl, rfl⟩
    · exact (ToffIs.unroll_const _ (c := 0) (fun i => by
        apply ToffIs.ite <;> exact ⟨_, rfl, rfl⟩)).congr (by simp)
  refine ToffIs.seq' (p := 0) (q := unlookCell hq t) ?_ ?_ (Nat.zero_add _)
  · refine (ToffIs.unroll_const _ (c := 0) (fun k => ?_)).congr (by simp)
    toff_walk
  refine ToffIs.seq' (p := 0) (q := unlookCell hq t) (by toff_walk) ?_ (Nat.zero_add _)
  refine ToffIs.seq' (p := 0) (q := unlookCell hq t) ?_ ?_ (Nat.zero_add _)
  · exact (ToffIs.unroll_const _ (c := 0) (fun k => ToffIs.ite (t := 0)
      (ToffIs.ite (t := 0) ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩) ⟨_, rfl, rfl⟩)).congr (by simp)
  by_cases h0 : (t + 1) % 2 ^ hq = 0
  · rw [ite_eq_right (by simp [GPred.eval, nexpr_eval, h0])]
    exact ⟨_, rfl, by simp [unlookCell, h0]⟩
  · rw [ite_eq_left (by simp [GPred.eval, nexpr_eval, h0])]
    refine ToffIs.unrollDown (fun k => if (t + 1) % 2 ^ (k + 1) = 0 then 1 else 0) (fun k => ?_)
      (by simp [unlookCell, h0, nexpr_eval])
    by_cases h1 : (t + 1) % 2 ^ (k + 1) = 0
    · rw [ite_eq_left (by simp [GPred.eval, nexpr_eval, h1])]
      exact ToffIs.congr ⟨_, rfl, rfl⟩ (by simp only [h1, ite_true]; rfl)
    · rw [ite_eq_right (by simp [GPred.eval, nexpr_eval, h1])]
      exact ToffIs.congr ⟨_, rfl, rfl⟩ (by simp [h1])


/-! ## The program's parameters, under loop binders -/

/-- The program-level names the counts read; no loop of the source binds one of them. -/
def globalNames : List String :=
  ["bits", "jL", "wExp", "wMul", "numFullMul", "numFullExp", "nA", "ehL", "cm", "N"]

/-- The environment reads the parameter values `v` at every program-level name. -/
def Globals (env : VarEnv) (aenv : ArrEnv) (v : String → Nat) : Prop :=
  ∀ s ∈ globalNames, (GExpr.var s).eval env aenv = v s

theorem Globals.cons {env : VarEnv} {v : String → Nat} (h : Globals env aenv v) (b : String)
    (x : Nat) (hb : b ∉ globalNames := by decide) : Globals ((b, x) :: env) aenv v := by
  intro s hs
  have hne : (b == s) = false := by
    rw [beq_eq_false_iff_ne]; rintro rfl; exact hb hs
  rw [← h s hs]
  simp [GExpr.eval_var, List.find?, hne]

/-! ## The step, the multiplication and the driver -/

/-- The measured unlookup's Toffolis: its unary register, the phase lookup's unary iteration. -/
def unlookT (hq wE : Nat) : Nat :=
  (∑ j ∈ Finset.range wE, 2 ^ j) + (hq - 1) + ∑ t ∈ Finset.range (2 ^ hq), unlookCell hq t

/-- One lookup–add–unlookup step at window width `wq`, multiplicand window `hq`. -/
def stepT (v : String → Nat) (wq hq : Nat) : Nat :=
  2 * (2 ^ (wq - 1) - 1) + (v "bits" + (v "jL" - 1 - v "bits")) + unlookT hq (v "wExp")

theorem jcHadamards_toff (F : Nat) (hF : 3 ≤ F) (env lenv : VarEnv) (bE nE : GExpr) :
    ToffIs (elabAt jcGadgets aenv F env (Circ.call "hadamards" [bE, nE] (MapExpr.gen (.var "#i"))))
      lenv aenv 0 := by
  obtain ⟨f, rfl⟩ := fuel_split hF
  have hfind : GadgetEnv.find jcGadgets "hadamards" = some (jcDef "hadamards") := rfl
  rw [show f + 3 = (f + 2) + 1 from rfl, FormalRV.QParam.elab_call_idM jcGadgets aenv (f + 2) env
    hfind _ rfl]
  show ToffIs (elabAt jcGadgets aenv ((f + 1) + 1) env (Circ.forRange "i" (.lit 0) _ (Circ.H _)))
    lenv aenv 0
  rw [FormalRV.QParam.elab_forRange]
  exact (ToffIs.unroll_const _ (c := 0) (fun i => ⟨_, rfl, rfl⟩)).congr (by simp)

theorem jcLookupAdd_toff (v : String → Nat) (wq hq F : Nat) (hF : 6 * wq + 28 ≤ F)
    (env lenv : VarEnv)
    (hv : Globals env aenv v) (hbits : 2 ≤ v "bits") (wqE hqE sBE yBE tOffE cbE : GExpr)
    (hw : wqE.eval env aenv = wq) (hh : hqE.eval env aenv = hq) :
    ToffIs (elabAt jcGadgets aenv F env (Circ.call "jcLookupAdd"
      [wqE, hqE, sBE, yBE, tOffE, cbE] (MapExpr.gen (.var "#i")))) lenv aenv (stepT v wq hq) := by
  obtain ⟨f, rfl⟩ := fuel_split hF
  have hfind : GadgetEnv.find jcGadgets "jcLookupAdd" = some (jcDef "jcLookupAdd") := rfl
  rw [show f + (6 * wq + 28) = (f + 6 * wq + 27) + 1 by omega,
    FormalRV.QParam.elab_call_idM jcGadgets aenv (f + 6 * wq + 27) env hfind _ rfl]
  show ToffIs (elabAt jcGadgets aenv ((f + 6 * wq + 26) + 1) env
    (Circ.seq (Circ.call "jcLookup" [.lit (wqE.eval env aenv), _, _, _, _, _, _, _, _, _]
    (MapExpr.gen (.var "#i")))
      (Circ.seq (Circ.call "jcAdder" [.var "bits", .var "jL", _, _, _, _] (MapExpr.gen (.var "#i")))
        (Circ.call "jcUnlookup" [.lit (hqE.eval env aenv), _, _, _] (MapExpr.gen (.var "#i"))))))
    lenv aenv _
  simp only [FormalRV.QParam.elab_seq]
  have hb := hv "bits" (by decide)
  have hj := hv "jL" (by decide)
  have he := hv "wExp" (by decide)
  refine ToffIs.seq' (jcLookup_toff wq _ (by omega) env lenv _ _ _ _ _ _ _ _ _ _
    (by simp [nexpr_eval, hw]))
    (ToffIs.seq' (jcAdder_toff (v "bits") _ (by omega) hbits env lenv _ _ _ _ _ _ hb)
      (jcUnlookup_toff _ (by omega) env lenv _ _ _ _) rfl) ?_
  simp only [stepT, unlookT, hj, he, hh, nexpr_eval]
  omega

theorem jcMultiplyAddFull_toff (v : String → Nat) (F : Nat)
    (hF : 6 * (v "wExp" + v "wMul") + 30 ≤ F)
    (env lenv : VarEnv) (hv : Globals env aenv v) (hbits : 2 ≤ v "bits") (mE passE cbE : GExpr) :
    ToffIs (elabAt jcGadgets aenv F env (Circ.call "jcMultiplyAddFull"
      [mE, passE, cbE] (MapExpr.gen (.var "#i")))) lenv aenv
      (v "numFullMul" * stepT v (v "wExp" + v "wMul") (v "wMul")) := by
  obtain ⟨f, rfl⟩ := fuel_split hF
  have hfind : GadgetEnv.find jcGadgets "jcMultiplyAddFull" = some (jcDef "jcMultiplyAddFull") :=
    rfl
  rw [show f + (6 * (v "wExp" + v "wMul") + 30) = (f + 6 * (v "wExp" + v "wMul") + 29) + 1 by omega,
    FormalRV.QParam.elab_call_idM jcGadgets aenv _ env hfind _ rfl]
  show ToffIs (elabAt jcGadgets aenv ((f + 6 * (v "wExp" + v "wMul") + 28) + 1) env
    (Circ.forRange "k" (.lit 0) (.var "numFullMul")
      (Circ.call "jcLookupAdd" [.add (.var "wExp") (.var "wMul"), .var "wMul", _, _, _, _]
        (MapExpr.gen (.var "#i")))))
    lenv aenv _
  rw [FormalRV.QParam.elab_forRange]
  refine (ToffIs.unroll_const _
    (fun k => jcLookupAdd_toff v (v "wExp" + v "wMul") (v "wMul") _ (by omega) _ lenv
    (hv.cons "k" _) hbits _ _ _ _ _ _ ?_ ?_)).congr ?_
  · rw [show ∀ e : VarEnv, (GExpr.add (.var "wExp") (.var "wMul")).eval e aenv
        = (GExpr.var "wExp").eval e aenv + (GExpr.var "wMul").eval e aenv from fun _ => rfl,
      (hv.cons "k" _) "wExp" (by decide), (hv.cons "k" _) "wMul" (by decide)]
  · exact (hv.cons "k" _) "wMul" (by decide)
  · simp [nexpr_eval, hv "numFullMul" (by decide)]


/-- The last multiplicand window's lookup width and window size. -/
def wqLast (v : String → Nat) : Nat := v "wExp" + v "jL" - v "numFullMul" * v "wMul"
def hqLast (v : String → Nat) : Nat := v "jL" - v "numFullMul" * v "wMul"

/-- One product-addition: the full windows, then the last. -/
def multAddT (v : String → Nat) : Nat :=
  v "numFullMul" * stepT v (v "wExp" + v "wMul") (v "wMul") + stepT v (wqLast v) (hqLast v)

/-- The fuel a product-addition needs. -/
def multAddK (v : String → Nat) : Nat := 6 * (v "wExp" + v "wMul") + 6 * wqLast v + 32

theorem multAddK_ge (v : String → Nat) : 32 ≤ multAddK v := by unfold multAddK; omega

theorem jcMultiplyAdd_toff (v : String → Nat) (F : Nat) (hF : multAddK v ≤ F)
    (env lenv : VarEnv) (hv : Globals env aenv v) (hbits : 2 ≤ v "bits") (mE passE cbE : GExpr) :
    ToffIs (elabAt jcGadgets aenv F env (Circ.call "jcMultiplyAdd"
      [mE, passE, cbE] (MapExpr.gen (.var "#i")))) lenv aenv (multAddT v) := by
  obtain ⟨f, rfl⟩ := fuel_split hF
  have hfind : GadgetEnv.find jcGadgets "jcMultiplyAdd" = some (jcDef "jcMultiplyAdd") := rfl
  have hK := multAddK_ge v
  rw [show f + multAddK v = (f + multAddK v - 1) + 1 by omega,
    FormalRV.QParam.elab_call_idM jcGadgets aenv _ env hfind _ rfl,
    show f + multAddK v - 1 = (f + multAddK v - 2) + 1 by omega]
  show ToffIs (elabAt jcGadgets aenv ((f + multAddK v - 2) + 1) env
    (Circ.seq (Circ.call "jcMultiplyAddFull" [_, _, _] (MapExpr.gen (.var "#i")))
      (Circ.call "jcLookupAdd"
      [.sub (.add (.var "wExp") (.var "jL")) (.mul (.var "numFullMul") (.var "wMul")),
        .sub (.var "jL") (.mul (.var "numFullMul") (.var "wMul")), _, _, _, _]
        (MapExpr.gen (.var "#i")))))
    lenv aenv _
  rw [FormalRV.QParam.elab_seq]
  have e1 := hv "wExp" (by decide)
  have e2 := hv "jL" (by decide)
  have e3 := hv "numFullMul" (by decide)
  have e4 := hv "wMul" (by decide)
  refine ToffIs.seq' (jcMultiplyAddFull_toff v (f + multAddK v - 2) (by unfold multAddK; omega) env
    lenv hv hbits _ _ _)
    (jcLookupAdd_toff v (wqLast v) (hqLast v) (f + multAddK v - 2) (by unfold multAddK; omega) env
    lenv hv hbits _ _ _ _ _ _
      (by simp only [nexpr_eval, e1, e2, e3, e4, wqLast])
      (by simp only [nexpr_eval, e2, e3, e4, hqLast]))
    rfl

theorem jcMultiplication_toff (v : String → Nat) (F : Nat) (hF : multAddK v + 3 ≤ F)
    (env lenv : VarEnv) (hv : Globals env aenv v) (hbits : 2 ≤ v "bits") (mE cntE cbE : GExpr) :
    ToffIs (elabAt jcGadgets aenv F env (Circ.call "jcMultiplication"
      [mE, cntE, cbE] (MapExpr.gen (.var "#i")))) lenv aenv (2 * multAddT v) := by
  obtain ⟨f, rfl⟩ := fuel_split hF
  have hfind : GadgetEnv.find jcGadgets "jcMultiplication" = some (jcDef "jcMultiplication") := rfl
  rw [show f + (multAddK v + 3) = (f + multAddK v + 2) + 1 by omega,
    FormalRV.QParam.elab_call_idM jcGadgets aenv _ env hfind _ rfl]
  show ToffIs (elabAt jcGadgets aenv ((f + multAddK v + 1) + 1) env
    (Circ.seq (Circ.call "hadamards" [_, _] (MapExpr.gen (.var "#i")))
      (Circ.seq (Circ.call "jcMultiplyAdd" [_, _, _] (MapExpr.gen (.var "#i")))
        (Circ.call "jcMultiplyAdd" [_, _, _] (MapExpr.gen (.var "#i"))))))
    lenv aenv _
  simp only [FormalRV.QParam.elab_seq]
  have hK := multAddK_ge v
  exact ToffIs.seq' (p := 0) (q := 2 * multAddT v)
    (jcHadamards_toff (f + multAddK v + 1) (by omega) env lenv _ _)
    (ToffIs.seq' (p := multAddT v) (q := multAddT v)
      (jcMultiplyAdd_toff v (f + multAddK v) (by omega) env lenv hv hbits _ _ _)
      (jcMultiplyAdd_toff v (f + multAddK v) (by omega) env lenv hv hbits _ _ _) (by omega))
        (by omega)

/-- The coset initialiser's Toffolis: `cm` rounds of the controlled constant addition and the
comparison (both charged, as `costN?` charges a `when` body). -/
def cosetT (v : String → Nat) : Nat :=
  ∑ k ∈ Finset.range (v "cm"),
    ((if 2 ^ k * v "N" % 2 = 0 then 0 else 1) + (v "jL" - 1 - 1) + (v "jL" - 1))

/-- The whole program: two coset initialisers, `numFullExp + 1` windowed multiplications. -/
def jcT (v : String → Nat) : Nat := 2 * cosetT v + (v "numFullExp" + 1) * (2 * multAddT v)

/-- A readout cell (the semiclassical rotations, `H`, the measurement, the reset) is
Clifford+`Rz`. -/
private theorem readout_cell_toff (f : Nat) (env lenv : VarEnv) (lo hi : GExpr)
    (c c' w w' w'' rq rd : GExpr) : ToffIs (elabAt jcGadgets aenv (f + 6) env
      (Circ.seq (Circ.forRange "d" lo hi (Circ.cif rq (Circ.Rz rd (.var "d"))))
        (Circ.seq (Circ.H w) (Circ.seq (Circ.measure w' c) (Circ.cif c' (Circ.X w'')))))) lenv
        aenv 0 := by
  rw [show f + 6 = (f + 5) + 1 from rfl, FormalRV.QParam.elab_seq,
    show f + 5 = (f + 4) + 1 from rfl, FormalRV.QParam.elab_forRange]
  refine ToffIs.seq' (p := 0) (q := 0) ((ToffIs.unroll_const _ (c := 0) (fun d =>
    ToffIs.cif (ToffIs.congr ⟨_, rfl, rfl⟩
      (FormalRV.Examples.Grover.Spec.rzCost_toff_zero _)))).congr (by simp)) ⟨_, rfl, rfl⟩ rfl

theorem jcRecycled_toff (v : String → Nat) (F : Nat) (hF : multAddK v + 40 ≤ F)
    (env lenv : VarEnv) (hv : Globals env aenv v) (hbits : 2 ≤ v "bits") (cbE : GExpr) :
    ToffIs (elabAt jcGadgets aenv F env (Circ.call "jcRecycled" [cbE] (MapExpr.gen (.var "#i"))))
      lenv aenv (jcT v) := by
  obtain ⟨f, rfl⟩ := fuel_split hF
  have hfind : GadgetEnv.find jcGadgets "jcRecycled" = some (jcDef "jcRecycled") := rfl
  rw [show f + (multAddK v + 40) = (f + multAddK v + 39) + 1 by omega,
    FormalRV.QParam.elab_call_idM jcGadgets aenv _ env hfind _ rfl]
  show ToffIs (elabAt jcGadgets aenv ((f + multAddK v + 38) + 1) env
    (Circ.seq (Circ.X _)
      (Circ.seq (Circ.call "jcCosetInit" [.var "jL", .var "cm", .var "N", _, _, _, _]
      (MapExpr.gen (.var "#i")))
        (Circ.seq (Circ.call "jcCosetInit" [.var "jL", .var "cm", .var "N", _, _, _, _]
        (MapExpr.gen (.var "#i"))) (Circ.seq (Circ.forRange "m" (.lit 0) (.var "numFullExp")
              (Circ.seq (Circ.call "jcMultiplication" [_, _, _] (MapExpr.gen (.var "#i")))
                (Circ.forRange "i" (.lit 0) _
                (Circ.seq (Circ.forRange "d" _ _ (Circ.cif _ (Circ.Rz _ (.var "d"))))
                  (Circ.seq (Circ.H _) (Circ.seq (Circ.measure _ _) (Circ.cif _ (Circ.X _))))))))
            (Circ.seq (Circ.call "jcMultiplication" [_, _, _] (MapExpr.gen (.var "#i")))
              (Circ.forRange "i" (.lit 0) _
              (Circ.seq (Circ.forRange "d" _ _ (Circ.cif _ (Circ.Rz _ (.var "d"))))
                (Circ.seq (Circ.H _) (Circ.seq (Circ.measure _ _) (Circ.cif _ (Circ.X _))))))))))))
    lenv aenv _
  have hK := multAddK_ge v
  -- explicit proofs for the two definitional rules: the kernel does not unfold the body again
  simp -implicitDefEqProofs only [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_forRange]
  have hc := jcCosetInit_toff (aenv := aenv) (f + multAddK v + 37) (by omega) env lenv
    (.var "jL") (.var "cm") (.var "N")
  rw [hv "jL" (by decide), hv "cm" (by decide), hv "N" (by decide)] at hc
  have hc2 := jcCosetInit_toff (aenv := aenv) (f + multAddK v + 36) (by omega) env lenv
    (.var "jL") (.var "cm") (.var "N")
  rw [hv "jL" (by decide), hv "cm" (by decide), hv "N" (by decide)] at hc2
  refine ToffIs.seq' (p := 0) (q := jcT v) ⟨_, rfl, rfl⟩ ?_ (Nat.zero_add _)
  refine ToffIs.seq' (p := cosetT v) (q := cosetT v + (v "numFullExp" + 1) * (2 * multAddT v))
    (hc _ _ _ _) ?_ (by simp only [jcT]; ring)
  refine ToffIs.seq' (p := cosetT v) (q := (v "numFullExp" + 1) * (2 * multAddT v))
    (hc2 _ _ _ _) ?_ rfl
  refine ToffIs.seq' (p := v "numFullExp" * (2 * multAddT v)) (q := 2 * multAddT v) ?_ ?_ (by ring)
  · refine (ToffIs.unroll_const _ (c := 2 * multAddT v) (fun m => ?_)).congr
        (by simp [nexpr_eval, hv "numFullExp" (by decide)])
    exact ToffIs.seq' (q := 0)
      (jcMultiplication_toff v (f + multAddK v + 33) (by omega) _ lenv (hv.cons "m" _) hbits _ _ _)
      ((ToffIs.unroll_const _ (c := 0)
      (fun i => readout_cell_toff (f + multAddK v + 26) _ lenv _ _ _ _ _ _ _ _ _)).congr
        (by simp)) (by simp)
  · exact ToffIs.seq' (q := 0)
      (jcMultiplication_toff v (f + multAddK v + 34) (by omega) env lenv hv hbits _ _ _)
      ((ToffIs.unroll_const _ (c := 0)
      (fun i => readout_cell_toff (f + multAddK v + 27) _ lenv _ _ _ _ _ _ _ _ _)).congr
        (by simp)) (by simp)


/-! ## The parsed program, and its count at the monolithic point -/

/-- The parsed program is the call `jcRecycled(tBase + bits)` (its record base is its own width). -/
theorem jcProgram_is_the_call :
    jcProgram = Circ.call "jcRecycled" [.add (.var "tBase") (.var "bits")]
    (MapExpr.gen (.var "#i")) := rfl

/-- **The parsed program prices, and its Toffoli field is `jcT`**, at every point whose
environment reads `v` and whose register has at least two bits. -/
theorem jacinto_toffoli (v : String → Nat) (F : Nat) (hF : multAddK v + 40 ≤ F) (env lenv : VarEnv)
    (hv : Globals env aenv v) (hbits : 2 ≤ v "bits") :
    ToffIs (elabAt jcGadgets aenv F env jcProgram) lenv aenv (jcT v) := by
  rw [jcProgram_is_the_call]
  exact jcRecycled_toff v F hF env lenv hv hbits _

/-- The monolithic point (`monolithic.inputs`): `n = 2048`, `c_pad = 28` (`jL = 2076`),
`w_e = w_m = 5`, 605 full exponent windows and 415 full multiplicand windows; `N` odd. -/
def MonolithicPoint (v : String → Nat) : Prop :=
  v "bits" = 2048 ∧ v "jL" = 2076 ∧ v "wExp" = 5 ∧ v "wMul" = 5 ∧ v "numFullMul" = 415
    ∧ v "numFullExp" = 605 ∧ v "cm" = 28 ∧ v "N" % 2 = 1

/-- Per step: 3,158 Toffolis in a full window (lookup 1,022, adder 2,075, unlookup 61), 2,168 in
the last (lookup 62, adder 2,075, unlookup 31). -/
theorem steps_at_point (v : String → Nat) (hv : MonolithicPoint v) :
    stepT v (v "wExp" + v "wMul") (v "wMul") = 3158 ∧ stepT v (wqLast v) (hqLast v) = 2168 := by
  obtain ⟨h1, h2, h3, h4, h5, -, -, -⟩ := hv
  simp only [stepT, wqLast, hqLast, h1, h2, h3, h4, h5]
  constructor <;> decide

/-- The two coset initialisers: `28 · (2,074 + 2,075) + 1` Toffolis each. -/
theorem coset_at_point (v : String → Nat) (hv : MonolithicPoint v) : cosetT v = 116173 := by
  obtain ⟨-, h2, -, -, -, -, h7, h8⟩ := hv
  have hodd : ∀ k, (if 2 ^ (k + 1) * v "N" % 2 = 0 then 0 else 1) = 0 := fun k => by
    rw [ite_eq_left]; rw [pow_succ, Nat.mul_assoc, Nat.mul_comm 2, ← Nat.mul_assoc,
      Nat.mul_mod_left]
  simp only [cosetT, h2, h7]
  rw [Finset.sum_range_succ']
  simp only [hodd, pow_zero, Nat.one_mul, h8]
  decide

/-- **At the monolithic point the parsed source has 1,591,270,802 Toffolis**: 606 windowed
multiplications of `2 · (415 · 3,158 + 2,168)` and two coset initialisers of 116,173.  The paper's
own formulas give about `1.590 × 10⁹` (App. J states "on the order of 10¹⁰", finding J5). -/
theorem jacinto_toffoli_at_point (v : String → Nat) (hv : MonolithicPoint v) :
    jcT v = 1591270802 := by
  obtain ⟨hs, hl⟩ := steps_at_point v hv
  have hc := coset_at_point v hv
  obtain ⟨-, -, -, -, h5, h6, -, -⟩ := hv
  simp only [jcT, multAddT, hs, hl, hc, h5, h6]

/-- The elaborated parsed program at the monolithic point prices with that Toffoli field. -/
theorem jacinto_toffoli_monolithic (v : String → Nat) (hv : MonolithicPoint v) (F : Nat)
    (hF : 200 ≤ F) (env lenv : VarEnv) (hg : Globals env aenv v) :
    ∃ c : Cost, (elabAt jcGadgets aenv F env jcProgram).costN? 0 lenv aenv = some c
      ∧ c.toff = 1591270802 := by
  have hK : multAddK v + 40 ≤ F := by
    obtain ⟨h1, h2, h3, h4, h5, -, -, -⟩ := hv
    simp only [multAddK, wqLast, h2, h3, h4, h5]; omega
  obtain ⟨c, hc, ht⟩ := jacinto_toffoli v F hK env lenv hg (by rw [hv.1]; decide)
  exact ⟨c, hc, ht.trans (jacinto_toffoli_at_point v hv)⟩

#verify_clean gidneyFirst_placed
#verify_clean gidneyInterior_placed
#verify_clean gidneyLast_placed
#verify_clean finalCxCascade_placed
#verify_clean gidneyMeasLastRev_placed
#verify_clean gidneyMeasInteriorRev_placed
#verify_clean gidneyMeasFirstRev_placed
#verify_clean gidneyForwardProp_placed
#verify_clean gidneyForward_placed
#verify_clean gidneyMeasReverse_placed
#verify_clean jcMeasureX_toff
#verify_clean jcUnaryInit_toff
#verify_clean jcUnaryDeinit_toff
#verify_clean jcCarryTail_toff
#verify_clean jcScUncompute_toff
#verify_clean jcScCtrlAddConst_toff
#verify_clean jcScComparePhase_toff
#verify_clean jcCosetInit_toff
#verify_clean jcQROM_toff
#verify_clean jcLookup_toff
#verify_clean jcAdder_toff
#verify_clean jcUnlookup_toff
#verify_clean jcHadamards_toff
#verify_clean jcLookupAdd_toff
#verify_clean jcMultiplyAddFull_toff
#verify_clean jcMultiplyAdd_toff
#verify_clean jcMultiplication_toff
#verify_clean jcRecycled_toff
#verify_clean jcProgram_is_the_call
#verify_clean jacinto_toffoli
#verify_clean steps_at_point
#verify_clean coset_at_point
#verify_clean jacinto_toffoli_at_point
#verify_clean jacinto_toffoli_monolithic

end FormalRV.Audit.Jacinto2026.ResourceCount
