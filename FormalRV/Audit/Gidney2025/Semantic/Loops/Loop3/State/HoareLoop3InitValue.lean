import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3InitCalls

/-!
# Initial modular power from the first gLoop3 lookup

The first executed lookup initializes the intended modular power, by its parsed source table clause and the
existing coherent lookup implementation. The prime and generator are the context's tables (`T.At c`). `actual`
and `intended` are the looked-up and intended values, `tableLaw` is the table clause, and `source_table_law`
and `table_agreement` read it from the source and show the two values agree.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3InitValue

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CallFrame
open ResourceProof (gDefs gGadgets)
open HoareDlogTables (Tables)
open HoareLoop3RecordGuard (loopRow)
open HoareLoop3StepUse (parentEnv)
open HoareLoop3TableAgreement (fuel)
open HoareLoop3InitCalls (lookupValues lookupStatement)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open AnfFold

def actual : SExpr := .app "lookupVal" [.mul (.lit 2) (.var "w3"),
  .add (.var "ell") (.lit 1), .var "tOff", .var "addr"]
def intended : SExpr := .app "lookup3cVal" [.var "i", .var "addr"]
def tableLaw : SProp' := .allLt "addr" (.pow (.lit 2) (.mul (.lit 2) (.var "w3")))
  (.cmp .eq actual intended)

theorem source_table_law (R : Nat) (c : Ctx)
    (hr : SProp'.holds gDefs R c loopRow.requires) :
    SProp'.holds gDefs R c tableLaw := by
  unfold loopRow at hr
  repeat' first | exact hr.1 | obtain ⟨_, hr⟩ := hr

theorem table_agreement (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (fuel F v) c loopRow.requires)
    (tanf : Nat → Nat) (ht : ∀ n, c.lookupArr "Tanf" n = (tanf n : ℂ))
    (T : Tables) (hT : T.At c)
    (addr : Nat) (ha : addr < 2 ^ (2 * v "w3")) :
    anfFoldN tanf (2 * v "w3") (v "ell" + 1) (v "tOff") addr (2 ^ (2 * v "w3")) =
      T.gr (v "i") ^ addr % T.pr (v "i") := by
  have hf0 : fuel F v = (fuel F v - 2) + 2 := by unfold fuel; omega
  have hmf := HoareLoop3TableAgreement.modulus_facts (fuel F v - 2) c v hv T hT
    (by rwa [← hf0])
  have h2 := HoareLoop3TableAgreement.modulus_two_le (fuel F v) c v hv hr
  have hp1 : 1 < T.pr (v "i") := by rw [← hmf.1]; omega
  let cc := c.withVar "addr" (addr : ℂ)
  have vv (f : Nat) (s : String) (hne : s ≠ "addr") :
      SExpr.evalF gDefs f cc (.var s) = (v s : ℂ) := by
    simpa [cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar, Ne.symm hne] using! hv s
  have va (f : Nat) : SExpr.evalF gDefs f cc (.var "addr") = (addr : ℂ) := by
    simp [cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
  have vn (f : Nat) := evalF_mul_nat gDefs f cc _ _ 2 (v "w3")
    (evalF_lit_any _ _ _ _) (vv f "w3" (by decide))
  have vw (f : Nat) := evalF_add_nat gDefs f cc _ _ (v "ell") 1
    (vv f "ell" (by decide)) (evalF_lit_any _ _ _ _)
  have hs := source_table_law (fuel F v) c hr
  have he := hs addr (by
    rw [valN_toN (valN_pow gDefs (fuel F v) c _ _ 2 (2 * v "w3")
      (evalF_lit_any _ _ _ _) (evalF_mul_nat _ _ _ _ _ 2 (v "w3")
        (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "w3"))))]
    exact ha)
  have hl := lookupVal_value_at tanf (2 * v "w3") (v "ell" + 1) (v "tOff") addr
    (F + 2) cc ht _ _ _ _ vn vw (fun f ↦ vv f "tOff" (by decide)) va
  have hf : F + 2 + anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3")) + 2 =
      fuel F v := by unfold fuel; omega
  rw [hf] at hl
  have hi := HoareLoop3Values.lookup3c_app_value
    (F + anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3"))) cc
    (.var "i") (.var "addr") (v "i") addr (vv _ "i" (by decide)) (va _) T hT hp1
  change toI (SExpr.evalF gDefs (fuel F v) cc actual) =
    toI (SExpr.evalF gDefs (fuel F v) cc intended) at he
  change SExpr.evalF gDefs (fuel F v) cc actual = _ at hl
  change SExpr.evalF gDefs (fuel F v) cc intended = _ at hi
  rw [hl, hi, toI_natCast, toI_natCast] at he
  exact_mod_cast he


#verify_clean source_table_law
#verify_clean table_agreement

end FormalRV.Audit.Gidney2025.HoareLoop3InitValue
