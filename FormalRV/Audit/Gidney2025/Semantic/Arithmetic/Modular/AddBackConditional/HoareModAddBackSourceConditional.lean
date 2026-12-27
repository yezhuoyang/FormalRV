import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBackConditional.HoareModAddBackDelta
import FormalRV.QParamSpec.Hoare.SourceRows

/-!
# The canonical parsed add-back conditional row

This module proves the canonical parsed add-back conditional row at its actual placed command. It reads the
parsed fields (`source_fields`, `binders_shape`, `layout_of_requires`), obtains the row at a placement from
the conditional-adder callee (`at_from_child`, `at_row`), and proves `placed`, `prepared` and `parsed`, with
the admission `minimal_admission`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareModAddBackSource

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gGadgets)
open HoareModAddBackEnvelope (family target)
open HoareModAddBackCondition (condition)
open HoareModAddBackPlacement (Layout command)
open HoareModAddBackDelta (reading values reading_values)

theorem source_fields : row.assumes = some { ket := family false } ∧
    row.ensures = some { ket := target } ∧ row.given = some condition ∧
    row.outcomes = Outcomes.none := ⟨rfl, rfl, rfl, rfl⟩

theorem binders_shape : row.binders =
    [("base", some (.var "dim")), ("m", some (.lit 2)), ("α", none)] := rfl

theorem layout_of_requires (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (h : SProp'.holds gDefs F c row.requires) :
    Layout (v "dim") (v "base") (v "bits") (v "cb") (v "rOff") := by
  have val (n : String) := valN_var gDefs F c n (v n) (hv n)
  exact ⟨le_of_holds _ _ _ _ _ 1 _ (evalF_lit_any _ _ _ _) (val "bits") h.1,
    le_of_holds _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (val "base")
        (HoareModAddBackCondition.width_value F c v hv)) (val "cb") h.2.1,
    le_of_holds _ _ _ _ _ _ _ (val "bits") (val "rOff") h.2.2.1,
    le_of_holds _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _
        (evalF_add_nat _ _ _ _ _ _ _ (val "cb") (val "rOff")) (evalF_lit_any _ _ _ _))
      (val "dim") h.2.2.2⟩

theorem at_from_child (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hr : c.recBase = 3 * (v "bits" + 2)) (hm : v "m" < 2)
    (hreq : SProp'.holds gDefs (F + 1) c row.requires)
    (rows : HoareModAddBackConditional.CalleeRows F c v) :
    SourceRowAt row gDefs (F + 1) c (v "dim")
      (command (v "dim") (v "base") (v "bits") (v "p") (v "cb") (v "rOff")) := by
  rw [sourceRowAt_some _ _ _ _ _ _ condition source_fields.2.2.1,
    source_fields.1, source_fields.2.1]
  refine ⟨⟨_, rfl, rfl⟩, ?_⟩
  exact HoareModAddBackConditional.from_child F c v hv
    (layout_of_requires (F + 1) c v hv hreq) hr rows ⟨v "m", hm⟩ rfl

theorem at_row (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hr : c.recBase = 3 * (v "bits" + 2)) (hm : v "m" < 2)
    (hreq : SProp'.holds gDefs (F + 1) c row.requires) :
    SourceRowAt row gDefs (F + 1) c (v "dim")
      (command (v "dim") (v "base") (v "bits") (v "p") (v "cb") (v "rOff")) :=
  at_from_child F c v hv hr hm hreq (HoareModAddBackConditional.child_rows F c v)

theorem placed (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hr : c.recBase = 3 * (v "bits" + 2)) :
    underBinders gDefs (F + 1) row.binders.tail c (fun cc ↦
      SProp'.holds gDefs (F + 1) cc row.requires → SourceRowAt row gDefs (F + 1) cc
        (v "dim") (command (v "dim") (v "base") (v "bits") (v "p")
          (v "cb") (v "rOff"))) := by
  rw [binders_shape]
  intro m hm a hreq
  have hm' : m < 2 := by
    change m < toN (SExpr.evalF gDefs (F + 1) c (.lit 2)) at hm
    rwa [valN_toN (evalF_lit_any gDefs (F + 1) c 2)] at hm
  exact at_row F (reading c a m) (values v m) (reading_values c v a m hv) hr hm' hreq

theorem prepared (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hr : c.recBase = 3 * (v "bits" + 2)) (hm : v "m" < 2)
    (hreq : SProp'.holds gDefs (F + 1) c row.requires) :
    SourcePreparedAt row gDefs (F + 1) c (v "dim")
      (command (v "dim") (v "base") (v "bits") (v "p") (v "cb") (v "rOff")) := by
  apply sourceRowAt_prepared _ (at_row F c v hv hr hm hreq)
  intro pre hp
  rw [source_fields.1] at hp ⊢
  cases Option.some.inj hp
  exact ⟨rfl, by simp [cregHolds]⟩

theorem parsed (F G : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hr : c.recBase = 3 * (v "bits" + 2)) (env : VarEnv) (aenv : ArrEnv) :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets row.unit = some d ∧
      d.name = "gidneyModAddBackRec" ∧ ∃ C : BaseCom (v "dim"),
      (elabAt gGadgets aenv (G + 26) env
        (call (v "bits") (v "p") (v "cb") (v "rOff"))).toBaseCom
          aenv (v "dim") env (v "base") = some C ∧
      underBinders gDefs (F + 1) row.binders.tail c (fun cc ↦
        SProp'.holds gDefs (F + 1) cc row.requires →
          SourceRowAt row gDefs (F + 1) cc (v "dim") C) ∧
      row.outcomes = Outcomes.none :=
  ⟨_, rfl, rfl, _, HoareModAddBackPlacement.lower G _ _ _ _ _ _ env aenv,
    placed F c v hv hr, source_fields.2.2.2⟩

theorem minimal_admission (F : Nat) (c : Ctx) :
    SProp'.holds gDefs F { c with vars :=
      [("base", 0), ("bits", 1), ("p", 5), ("cb", 9), ("rOff", 1), ("dim", 11)] ++ c.vars }
      row.requires := by
  unfold row
  simp only [SProp'.holds, CmpOp.rel, evalF_var_any, evalF_lit_any, evalF_add_any,
    evalF_mul_any, Ctx.lookupVar, List.cons_append, List.nil_append, List.find?_cons,
    String.reduceBEq, Option.map_some, Option.getD_some, ite_false, ite_true]
  norm_num [toI, toN]

#verify_clean source_fields
#verify_clean binders_shape
#verify_clean at_from_child
#verify_clean at_row
#verify_clean placed
#verify_clean prepared
#verify_clean parsed
#verify_clean minimal_admission

end FormalRV.Audit.Gidney2025.HoareModAddBackSource
