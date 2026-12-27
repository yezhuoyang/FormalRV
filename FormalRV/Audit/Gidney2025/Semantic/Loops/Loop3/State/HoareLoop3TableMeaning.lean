import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3ParentSyntax
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3StepValue
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3ModularValue
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3Values

/-!
# Arithmetic contribution from the third-loop source table law

The source table law determines the arithmetic contribution. The prime and generator are the context's tables
(`T.At c`): `contribution` takes the tables `T`, and `modulus_facts` reads `modulus = pAt(i)` as
`modulus = T.pr i`. `table_agreement` extracts the table premise from the parsed outer row, including every
executed index and address, and `intended_result` shows that the proved step adds exactly the logical modular
contribution selected by the outer-loop call.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3TableAgreement

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs pAt_app_value)
open HoareDlogTables (Tables)
open HoareLoop3RecordGuard (loopRow)
open HoareLoop3Layout (tableOffset values)
open AnfFold
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)

def fuel (F : Nat) (v : String → Nat) :=
  F + anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3")) + 4

def contribution (T : Tables) (w i j k addr : Nat) :=
  ((addr % 2 ^ w * 2 ^ (k * w)) % T.pr i *
    (T.gr i ^ ((addr / 2 ^ w) * 2 ^ (j * w)) % T.pr i)) % T.pr i

def offset : SExpr := .add
  (.add (.var "tOff") (.pow (.lit 2) (.mul (.lit 2) (.var "w3"))))
  (.mul (.add (.mul (.add (.var "u") (.lit 2)) (.var "W3b")) (.var "k"))
    (.pow (.lit 2) (.mul (.lit 2) (.var "w3"))))
def actual : SExpr := .app "lookupVal" [.mul (.lit 2) (.var "w3"),
  .add (.var "ell") (.lit 1), offset, .var "addr"]
def logical : SExpr := .app "lookup3aVal" [.var "w3", .var "i",
  .add (.var "u") (.lit 2), .var "k", .var "addr"]
def capacity : SExpr := .pow (.lit 2) (.add (.var "ell") (.lit 1))
def encoded : SExpr := .mod (.sub capacity
  (.mod (.sub (.var "modulus") logical) (.var "modulus"))) capacity
def tableLaw : SProp' := .allLt "u" (.sub (.var "W3a") (.lit 2))
  (.allLt "k" (.var "W3b") (.allLt "addr" (.pow (.lit 2) (.mul (.lit 2) (.var "w3")))
    (.cmp .eq actual encoded)))

theorem source_table_law (R : Nat) (c : Ctx)
    (hr : SProp'.holds gDefs R c loopRow.requires) :
    SProp'.holds gDefs R c tableLaw := by
  unfold loopRow at hr
  repeat' first | exact hr | exact hr.1 | obtain ⟨_, hr⟩ := hr

theorem modulus_facts (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (T : Tables) (hT : T.At c)
    (hr : SProp'.holds gDefs (F + 2) c loopRow.requires) :
    v "modulus" = T.pr (v "i") ∧ v "modulus" ≤ 2 ^ v "ell" := by
  have he : SProp'.holds gDefs (F + 2) c
      (.cmp .eq (.var "modulus") (.app "pAt" [.var "i"])) := by
    unfold loopRow at hr
    repeat' first | exact hr.1 | obtain ⟨_, hr⟩ := hr
  have hb : SProp'.holds gDefs (F + 2) c
      (.cmp .le (.app "pAt" [.var "i"]) (.pow (.lit 2) (.var "ell"))) := by
    unfold loopRow at hr
    repeat' first | exact hr.1 | obtain ⟨_, hr⟩ := hr
  have vp := pAt_app_value F c (.var "i") (v "i") (valN_var _ _ _ _ _ (hv "i")) T.pr hT.1
  have vw := valN_pow gDefs (F + 2) c (.lit 2) (.var "ell") 2 (v "ell")
    (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "ell"))
  have hm : v "modulus" = T.pr (v "i") := by
    simpa only [SProp'.holds, CmpOp.rel, vp, evalF_var_any, hv, toI_natCast,
      Nat.cast_inj] using! he
  exact ⟨hm, hm.symm ▸ le_of_holds _ _ _ _ _ _ _ vp vw hb⟩

/-- The row's `2 ≤ modulus`: the prime is at least two. -/
theorem modulus_two_le (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs F c loopRow.requires) :
    2 ≤ v "modulus" := by
  have he : SProp'.holds gDefs F c (.cmp .le (.lit 2) (.var "modulus")) := by
    unfold loopRow at hr
    repeat' first | exact hr.1 | obtain ⟨_, hr⟩ := hr
  exact le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "modulus")) he

/-- The table premise is extracted from the parsed outer row, including every
executed index and address; it is not another caller hypothesis. -/
theorem table_agreement (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (fuel F v) c loopRow.requires)
    (tanf : Nat → Nat) (ht : ∀ n, c.lookupArr "Tanf" n = (tanf n : ℂ))
    (T : Tables) (hT : T.At c)
    (u k addr : Nat) (hu : u < v "W3a" - 2) (hk : k < v "W3b")
    (ha : addr < 2 ^ (2 * v "w3")) :
    anfFoldN tanf (2 * v "w3") (v "ell" + 1) (tableOffset v (u + 2) k) addr
      (2 ^ (2 * v "w3")) =
      (2 ^ (v "ell" + 1) - ((v "modulus" -
        contribution T (v "w3") (v "i") (u + 2) k addr) % v "modulus")) %
          2 ^ (v "ell" + 1) := by
  have hf : fuel F v = (fuel F v - 2) + 2 := by unfold fuel; omega
  have hmf := modulus_facts (fuel F v - 2) c v hv T hT (by rwa [← hf])
  have hwa := (HoareLoop3Layout.layout_of_requires (fuel F v) c v hv hr).outer_count
  have h2 := modulus_two_le (fuel F v) c v hv hr
  have hp1 : 1 < T.pr (v "i") := by rw [← hmf.1]; omega
  have hp0 : 0 < v "modulus" := by omega
  have hq : contribution T (v "w3") (v "i") (u + 2) k addr < v "modulus" := by
    rw [hmf.1]; exact Nat.mod_lt _ (by omega)
  let cc := ((c.withVar "u" (u : ℂ)).withVar "k" (k : ℂ)).withVar "addr" (addr : ℂ)
  have vv (f : Nat) (s : String) (hu : s ≠ "u") (hk : s ≠ "k") (ha : s ≠ "addr") :
      SExpr.evalF gDefs f cc (.var s) = (v s : ℂ) := by
    simpa [cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar, Ne.symm hu, Ne.symm hk,
      Ne.symm ha] using! hv s
  have vu (f : Nat) : SExpr.evalF gDefs f cc (.var "u") = (u : ℂ) := by
    simp [cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
  have vk (f : Nat) : SExpr.evalF gDefs f cc (.var "k") = (k : ℂ) := by
    simp [cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
  have va (f : Nat) : SExpr.evalF gDefs f cc (.var "addr") = (addr : ℂ) := by
    simp [cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
  have vwidth (f : Nat) := evalF_add_nat gDefs f cc _ _ (v "ell") 1
    (vv _ _ (by decide) (by decide) (by decide)) (evalF_lit_any _ _ _ _)
  have vaddress (f : Nat) := evalF_mul_nat gDefs f cc _ _ 2 (v "w3")
    (evalF_lit_any _ _ _ _) (vv _ _ (by decide) (by decide) (by decide))
  have vpower (f : Nat) := valN_pow gDefs f cc _ _ 2 (2 * v "w3")
    (evalF_lit_any _ _ _ _) (vaddress f)
  have vj (f : Nat) := evalF_add_nat gDefs f cc _ _ u 2 (vu f) (evalF_lit_any _ _ _ _)
  have vo (f : Nat) : SExpr.evalF gDefs f cc offset = (tableOffset v (u + 2) k : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (vv f _ (by decide) (by decide) (by decide)) (vpower f))
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (evalF_mul_nat _ _ _ _ _ _ _ (vj f) (vv f _ (by decide) (by decide) (by decide)))
        (vk f)) (vpower f))
  have hs := source_table_law (fuel F v) c hr
  have he := hs u (by
    rw [valN_toN (valN_sub _ _ _ _ _ (v "W3a") 2
      (valN_var _ _ _ _ _ (hv "W3a")) (evalF_lit_any _ _ _ _) hwa)]
    exact hu) k (by
    rw [valN_toN (valN_var gDefs (fuel F v) (c.withVar "u" (u : ℂ))
      "W3b" (v "W3b") (by simpa [Ctx.withVar, Ctx.lookupVar] using! hv "W3b"))]
    exact hk) addr (by
    rw [valN_toN (valN_pow gDefs (fuel F v)
      ((c.withVar "u" (u : ℂ)).withVar "k" (k : ℂ))
      (.lit 2) (.mul (.lit 2) (.var "w3")) 2 (2 * v "w3")
      (evalF_lit_any _ _ _ _) (evalF_mul_nat _ _ _ _ _ 2 (v "w3")
        (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (by
          simpa [Ctx.withVar, Ctx.lookupVar] using! hv "w3"))))]
    exact ha)
  have hl := lookupVal_value_at tanf (2 * v "w3") (v "ell" + 1)
    (tableOffset v (u + 2) k) addr (F + 2) cc ht _ _ _ _ vaddress vwidth vo va
  have hlf : F + 2 + anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3")) + 2 =
      fuel F v := by unfold fuel; omega
  rw [hlf] at hl
  have hi := HoareLoop3Values.lookup3a_app_value
    (F + anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3"))) cc
    (.var "w3") (.var "i") (.add (.var "u") (.lit 2)) (.var "k") (.var "addr")
    (v "w3") (v "i") (u + 2) k addr
    (vv _ _ (by decide) (by decide) (by decide))
    (vv _ _ (by decide) (by decide) (by decide)) (vj _) (vk _) (va _) T hT hp1
  change SExpr.evalF gDefs (fuel F v) cc logical =
    (contribution T (v "w3") (v "i") (u + 2) k addr : ℂ) at hi
  have vc := valN_pow gDefs (fuel F v) cc (.lit 2) (.add (.var "ell") (.lit 1))
    2 (v "ell" + 1) (evalF_lit_any _ _ _ _) (vwidth _)
  have vt := valN_mod gDefs (fuel F v) cc _ _ _ (v "modulus")
    (valN_sub _ _ _ _ _ _ _
      (vv _ "modulus" (by decide) (by decide) (by decide)) hi (Nat.le_of_lt hq))
    (vv _ _ (by decide) (by decide) (by decide)) hp0
  have htcap : (v "modulus" - contribution T (v "w3") (v "i") (u + 2) k addr) %
      v "modulus" ≤ 2 ^ (v "ell" + 1) := by
    have := Nat.mod_lt (v "modulus" - contribution T (v "w3") (v "i") (u + 2) k addr) hp0
    have := hmf.2
    rw [pow_succ]; omega
  have ve := valN_mod gDefs (fuel F v) cc _ _ _ (2 ^ (v "ell" + 1))
    (valN_sub _ _ _ _ _ _ _ vc vt htcap) vc (Nat.two_pow_pos _)
  change toI (SExpr.evalF gDefs (fuel F v) cc actual) =
    toI (SExpr.evalF gDefs (fuel F v) cc encoded) at he
  change SExpr.evalF gDefs (fuel F v) cc actual = _ at hl
  change SExpr.evalF gDefs (fuel F v) cc encoded = _ at ve
  rw [hl, ve, toI_natCast, toI_natCast] at he
  exact_mod_cast he

/-- The result function of the proved step adds exactly the logical modular
contribution selected by this actual outer-loop call. -/
theorem intended_result (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (fuel F v) c loopRow.requires)
    (aenv : ArrEnv) (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (T : Tables) (hT : T.At c)
    (u k addr b : Nat) (hu : u < v "W3a" - 2) (hk : k < v "W3b")
    (ha : addr < 2 ^ (2 * v "w3")) (hb : b < v "modulus") :
    HoareLoop3Middle.result (values v (u + 2) k) aenv addr b =
      (b + contribution T (v "w3") (v "i") (u + 2) k addr) % v "modulus" := by
  have hf : fuel F v = (fuel F v - 2) + 2 := by unfold fuel; omega
  have hm := modulus_facts (fuel F v - 2) c v hv T hT (by rwa [← hf])
  have h2 := modulus_two_le (fuel F v) c v hv hr
  have hq : contribution T (v "w3") (v "i") (u + 2) k addr < v "modulus" := by
    rw [hm.1]; exact Nat.mod_lt _ (by omega)
  change HoareModAddBackChain.result (v "ell") (v "modulus")
    ((xorNN (v "ell" + 1) 0 (anfFoldN (arrAt aenv "Tanf") (2 * v "w3")
      (v "ell" + 1) (tableOffset v (u + 2) k) addr (2 ^ (2 * v "w3"))) + b) %
        2 ^ (v "ell" + 1)) = _
  rw [HoareConstAddChain.xor_zero_mod,
    Nat.mod_eq_of_lt (WitnessTables.anfFoldN_lt _ _ _ _ _ _),
    table_agreement F c v hv hr (arrAt aenv "Tanf") ht T hT u k addr hu hk ha]
  exact HoareLoop3ModularValue.positive_contribution _ _ _ _ hm.2 hq hb

#verify_clean source_table_law
#verify_clean modulus_facts
#verify_clean modulus_two_le
#verify_clean table_agreement
#verify_clean intended_result

end FormalRV.Audit.Gidney2025.HoareLoop3TableAgreement
