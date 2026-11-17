import FormalRV.Descent.Passes.Ground.GroundChannel
import FormalRV.QParamSpec.Hoare.KrausForm
import FormalRV.QParamSpecPPM.PrimitiveRuns.CheckedRunFreshness

/-!
# The regrouping keeps the Kraus operators

A call lowers to its callee's body, and the body to the lowering of its regrouped IR up to
sequence association and `skip` units (`dict_regroup`).  `SrcEquiv.sound` says the two have the
same channel.  They have more: the same Kraus operators, in the same order (`KEq`), because
`krausList` of a sequence is the list of products, and products associate with unit `1`.

* `kEq_congr`: `KEq` is a relation the regrouping preserves (`GroundSource.SeqCongr`).
* `SrcEquiv.kraus`: sources equal up to association and `skip` units execute to commands with
  the same Kraus operators.
* `GAt.call_kraus`: the Kraus operators of the command a call lowers to are those of the command
  its callee's regrouped IR lowers to, at the bound parameter point.

So a property of a command's Kraus operators, such as sending a basis word to a multiple of a
basis word, is proved of a lowered call on the callee's IR.  The IR's leaves lower to known
commands: a checked run to its lowering (`GAt.toBaseCom_of_check`), a measurement to the
measurement of its wire with a flip of its record (`GAt.measure_inv`).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.Hoare (krausList)

variable {gs : GadgetEnv} {ae : ArrEnv} {dim : Nat}

/-- Two commands have the same Kraus operators, in the same order. -/
def KEq (A B : BaseCom dim) : Prop := krausList A = krausList B

theorem krausList_useq (A B : BaseCom dim) :
    krausList (Com.useq A B) =
      (krausList B).flatMap (fun K₂ ↦ (krausList A).map (fun K₁ ↦ K₂ * K₁)) := rfl

theorem krausList_assoc (A B C : BaseCom dim) :
    krausList (Com.useq (Com.useq A B) C) = krausList (Com.useq A (Com.useq B C)) := by
  simp only [krausList_useq, List.map_flatMap, List.flatMap_assoc, List.flatMap_map,
    List.map_map, Function.comp_def, Matrix.mul_assoc]

theorem krausList_skipL (A : BaseCom dim) : krausList (Com.useq Com.cskip A) = krausList A := by
  simp [krausList]

theorem krausList_skipR (A : BaseCom dim) : krausList (Com.useq A Com.cskip) = krausList A := by
  simp [krausList]

/-- Two sequences regrouped around their middle. -/
theorem krausList_regroup4 (A B C D : BaseCom dim) :
    krausList (Com.useq (Com.useq A B) (Com.useq C D)) =
      krausList (Com.useq A (Com.useq (Com.useq B C) D)) := by
  rw [krausList_assoc, krausList_useq A, krausList_useq A, krausList_assoc B C D]

/-- **Equality of Kraus operators is a relation the regrouping preserves.** -/
theorem kEq_congr : SeqCongr (KEq (dim := dim)) where
  refl _ := rfl
  symm h := Eq.symm h
  trans h h' := Eq.trans h h'
  seq ha hb := by
    unfold KEq at *
    rw [krausList_useq, krausList_useq, ha, hb]
  assoc := krausList_assoc
  skipL := krausList_skipL
  skipR := krausList_skipR
  meas n {A A'} h := by
    unfold KEq at *
    simp only [krausList, h]

/-- **Sources equal up to association and `skip` units execute to commands with the same Kraus
operators**, in both directions, at every parameter point and offset. -/
theorem SrcEquiv.kraus {c c' : Circ} (h : SrcEquiv c c') :
    (∀ env off (C : BaseCom dim), GAt gs ae dim env off c C →
      ∃ C', GAt gs ae dim env off c' C' ∧ krausList C = krausList C') ∧
    (∀ env off (C' : BaseCom dim), GAt gs ae dim env off c' C' →
      ∃ C, GAt gs ae dim env off c C ∧ krausList C' = krausList C) :=
  h.sound_of kEq_congr

/-- **The Kraus operators of a lowered call are those of its callee's regrouped IR**, lowered at
the bound parameter point. -/
theorem GAt.call_kraus (hgs : GadgetsOK gs) {g : String} {d : GadgetDef}
    (hd : gs.find g = some d) (hr : isRev g = false) {R : RotIR} (hR : dict d.body = some R)
    (hshift : rawShiftFree d.body = true) {as : List GExpr} {env : VarEnv} {off : Nat}
    {C : BaseCom dim} (h : GAt gs ae dim env off (.call g as MapExpr.idM) C) :
    ∃ C' : BaseCom dim,
      GAt gs ae dim (d.params.zip (as.map (fun e ↦ e.eval env ae)) ++ env) off (srcL R) C' ∧
        krausList C = krausList C' :=
  (SrcEquiv.kraus (dict_regroup (Dict_of_dict hR) hshift)).2 _ off C
    ((GAt.call_iff gs ae dim hgs hd hr env off C).mp h)

/-- A checked run executes to its lowering. -/
theorem GAt.toBaseCom_of_check {env : VarEnv} {off : Nat} {c : Circ} {C : BaseCom dim}
    (hc : FormalRV.QParamSpecPPM.RunCertificateProducer.check dim env ae off c = true)
    (h : GAt gs ae dim env off c C) : c.toBaseCom ae dim env off = some C := by
  have hadmit := FormalRV.QParamSpecPPM.RunCertificateProducer.checked dim env ae off c hc
  obtain ⟨f, hf⟩ := h
  exact (hadmit.source_uniform gs (max f (FormalRV.QParam.depth c)) (le_max_right _ _)
    env).symm.trans (hf _ (le_max_left _ _) env)

/-- A measurement executes to the measurement of its wire with a flip of its record. -/
theorem GAt.measure_inv {env : VarEnv} {off : Nat} {q k : GExpr} {C : BaseCom dim}
    (h : GAt gs ae dim env off (.measure q k) C) :
    C = Com.meas (off + q.eval env ae) (Com.embedU (BaseUCom.X (k.eval env ae))) Com.cskip := by
  obtain ⟨f, hf⟩ := h
  have e := (hf (f + 1) (by omega) env).symm.trans
    (FormalRV.QParamSpecPPM.MeasurementCapsule.source_pin gs (f + 1) ae dim env off q k)
  exact Option.some.inj e

#verify_clean krausList_assoc
#verify_clean kEq_congr
#verify_clean SrcEquiv.kraus
#verify_clean GAt.call_kraus
#verify_clean GAt.toBaseCom_of_check
#verify_clean GAt.measure_inv

end FormalRV.Descent.Passes
