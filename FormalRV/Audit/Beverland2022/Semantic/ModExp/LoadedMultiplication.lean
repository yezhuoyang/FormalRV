import FormalRV.Audit.Beverland2022.Semantic.Bindings.ArithmeticTransport
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.MulRwCall
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwReq
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.RwVector
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.Maj
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.Contracts.HoareArithmeticRequires
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MulRwCall
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Runway.RwVector
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Top.TopRwReq

/-!
# Coherent loaded multiplication in the Beverland source

The parsed two-pass call has the existing arithmetic action after tracing out its fresh
measurement records. The premises below are layout inequalities, table bounds, and the
unlookup table identity. The call's correctness is proved, not an input premise.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Beverland2022.Semantic

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang FormalRV.QParam
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.GenvCongr FormalRV.Audit.GidneyEkera2021.FullState
  FormalRV.Audit.SharedGadgets.FullState FormalRV.Audit.Shared.WordContract
  FormalRV.Audit.SharedGadgets.WordContract FormalRV.Audit.GidneyEkera2021.Runway
  FormalRV.Audit.Shared.Runway FormalRV.Audit.SharedGadgets.Runway

qparmspec_def bvLoadedMultiplication from "FormalRV/Audit/Beverland2022/Beverland2022.prog"
  for "gMultiplicationRwLoaded"

theorem beverland_multiplication_contract : bvLoadedMultiplication = rwMul := rfl

/-- Exact parsed-call lowering and the proved shared contract. -/
theorem beverland_multiplication_parsedCall
    (F G dim wE wM W bits g L pb wb ob az eb ew m nWin nW tSize ctrl cb : Nat)
    (T tb : Nat → Nat) (c : Ctx)
    (hc : Binds c (rmBinds dim wE wM W bits g L pb wb ob az eb ew m nWin nW tSize ctrl cb))
    (aenv : ArrEnv) (hT : ∀ n, arrAt aenv "T" n = T n)
    (htb : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (eenv venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt bvGadgets aenv (G + 6 * (wE + wM) + 40) eenv
        (Circ.call "gMultiplicationRwLoaded"
          [GExpr.lit wE, GExpr.lit wM, GExpr.lit W, GExpr.lit bits, GExpr.lit g,
            GExpr.lit L, GExpr.lit pb, GExpr.lit wb, GExpr.lit ob, GExpr.lit az,
            GExpr.lit eb, GExpr.lit ew, GExpr.lit m, GExpr.lit nWin, GExpr.lit nW,
            GExpr.lit tSize, GExpr.lit ctrl, GExpr.lit cb] MapExpr.idM)).toBaseCom
          aenv dim venv 0 = some C
      ∧ Block bvLoadedMultiplication bvDefs
          (F + 3 * ((bits + g - 1) / g - 1) + 14) c dim C := by
  obtain ⟨C, hl, hr⟩ := rm_parsedCall F G dim wE wM W bits g L pb wb ob az eb ew m
    nWin nW tSize ctrl cb T tb c hc aenv hT htb harrT harr eenv venv
  refine ⟨C, ?_, ?_⟩
  · rw [beverland_arithmetic_elab aenv _ eenv _ (by
      simp [callNames, resolved, isRev, revMark, importedArithmeticNames])]
    exact hl
  · simpa only [beverland_multiplication_contract,
      beverland_arithmetic_definitions] using! hr

/-- Concrete geometry and table conditions imply the parsed call's coherent marginal action. -/
theorem beverland_multiplication_action
    (F G dim wE wM W bits g L pb wb ob az eb ew m nWin nW tSize ctrl cb : Nat)
    (T tb : Nat → Nat) (c : Ctx)
    (hc : Binds c (rmBinds dim wE wM W bits g L pb wb ob az eb ew m nWin nW tSize ctrl cb))
    (aenv : ArrEnv) (hT : ∀ n, arrAt aenv "T" n = T n)
    (htb : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (layout : RMGeom dim W bits g L pb wb ob az eb ew nW wE wM ctrl cb)
    (hTW : ∀ p, p < 2 → ∀ k, k < nW → ∀ a, a < 2 ^ (wE + wM) →
      T (((2 * m + p) * nW + k) * tSize + a) < 2 ^ W)
    (hTab : ∀ p, p < 2 → ∀ k, k < nW →
      UNLTable W ((wE + wM) / 2) (wE + wM - (wE + wM) / 2)
        (((2 * m + p) * nW + k) * tSize) T tb)
    (eenv venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt bvGadgets aenv (G + 6 * (wE + wM) + 40) eenv
        (Circ.call "gMultiplicationRwLoaded"
          [GExpr.lit wE, GExpr.lit wM, GExpr.lit W, GExpr.lit bits, GExpr.lit g,
            GExpr.lit L, GExpr.lit pb, GExpr.lit wb, GExpr.lit ob, GExpr.lit az,
            GExpr.lit eb, GExpr.lit ew, GExpr.lit m, GExpr.lit nWin, GExpr.lit nW,
            GExpr.lit tSize, GExpr.lit ctrl, GExpr.lit cb] MapExpr.idM)).toBaseCom
          aenv dim venv 0 = some C
      ∧ MargAction C
          (mrPreN ((bits + g - 1) / g) L pb wb ob az (lwS wE wM) ctrl cb
            (2 * nW * laM (wE + wM) W))
          (restWires dim (gapWires dim cb (cb + 2 * nW * laM (wE + wM) W)))
          (fun z ↦ setRegN (rmQN T ((bits + g - 1) / g) g L pb wb ob az (lwS wE wM)
            ctrl (eb + ew * wE) m nW tSize wE wM z) cb
              (cb + 2 * nW * laM (wE + wM) W - cb) 0) := by
  obtain ⟨C, hl, hr⟩ := beverland_multiplication_parsedCall F G dim wE wM W bits g L
    pb wb ob az eb ew m nWin nW tSize ctrl cb T tb c hc aenv hT htb harrT harr eenv venv
  refine ⟨C, hl, ?_⟩
  apply rm_rowAction F dim wE wM W bits g L pb wb ob az eb ew m nWin nW tSize ctrl cb
    T c hc harrT layout
  · intro amplitude
    simpa only [Nat.add_assoc] using!
      rm_req (F + 3 * ((bits + g - 1) / g - 1) + 6) (ampCtx c amplitude)
        (hc.amp amplitude) harrT harr layout hTW hTab
  · simpa only [beverland_multiplication_contract,
      beverland_arithmetic_definitions] using! hr

#verify_clean beverland_multiplication_parsedCall
#verify_clean beverland_multiplication_action

/-! ## The authored table requirement and the modular arithmetic it selects -/

open scoped BigOperators
open FormalRV.Audit.SharedGadgets.HoareTableRequires
open FormalRV.Audit.SharedGadgets.HoareStraddledExponent

qparmspec_def bvTopArithmetic from "FormalRV/Audit/Beverland2022/Beverland2022.prog"
  for "beverlandRecycled"

/-- The table call in the authored one-piece source uses its inline layout expressions. -/
def bvTableArgs : List SExpr :=
  [.var "bits", .var "N", .var "g", .var "gInv", .var "wExp", .var "wMul", .var "bits",
    .add (.var "bits") (.var "cm"), .var "nA", .add (.var "nA") (.var "ehL"),
    .var "m", .var "pass", .var "k", .var "a"]

/-- The actual authored table obligation, with the shared packed-entry expression. -/
def bvTableClause : SProp' :=
  .allLt "m" (.var "numMults") (.allLt "pass" (.lit 2)
    (.allLt "k" (.var "numWinMul") (.allLt "a" (.var "tSize")
      (.cmp .eq (.idx "T" entryExpr) (.app "geTableValue" bvTableArgs)))))

/-- The full parsed precondition contains this table law; it is not an external oracle. -/
theorem beverland_table_clause (fuel : Nat) (c : Ctx)
    (hreq : SProp'.holds bvDefs fuel c bvTopArithmetic.requires) :
    SProp'.holds bvDefs fuel c bvTableClause := by
  unfold bvTopArithmetic at hreq
  simp only [bvTableClause, SProp'.holds] at hreq ⊢
  tauto

/-- The source's inline layout expressions agree with the shared table decoder's names. -/
theorem beverland_table_shared_clause (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hG : v "gSep" = v "bits") (hL : v "pieceLen" = v "bits" + v "cm")
    (hreq : SProp'.holds bvDefs (F + 6) c bvTopArithmetic.requires) :
    SProp'.holds newDefs (F + 6) c modularTableClauseNE := by
  have ht := beverland_table_clause (F + 6) c hreq
  rw [beverland_arithmetic_definitions] at ht
  change SProp'.holds newDefs (F + 6) c bvTableClause at ht
  simp only [bvTableClause, modularTableClauseNE, SProp'.holds] at ht ⊢
  intro m hm pass hp k hk a ha
  specialize ht m hm pass hp k hk a ha
  let cc := (((c.withVar "m" (m : ℂ)).withVar "pass" (pass : ℂ)).withVar "k"
    (k : ℂ)).withVar "a" (a : ℂ)
  change toI (SExpr.evalF newDefs (F + 6) cc (.idx "T" entryExpr)) =
    toI (SExpr.evalF newDefs (F + 6) cc (.app "geTableValue" tableArgsNE))
  change toI (SExpr.evalF newDefs (F + 6) cc (.idx "T" entryExpr)) =
    toI (SExpr.evalF newDefs (F + 6) cc (.app "geTableValue" bvTableArgs)) at ht
  have heq : tableArgsNE.map (SExpr.evalF newDefs (F + 5) cc) =
      bvTableArgs.map (SExpr.evalF newDefs (F + 5) cc) := by
    simp [tableArgsNE, bvTableArgs, evalF_var_any, evalF_add_any, cc,
      lookupVar_withVar_ne, lookupVar_withVar_shadows, hv, hG, hL, Nat.cast_add]
  rw [evalF_app_any newDefs (F + 5) cc _ _ _ _ new_table_lookup] at ht ⊢
  rw [heq]
  exact ht

/-- The parsed source excludes a negative offset exponent; no external range oracle is used. -/
theorem beverland_offset_bound (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (hN : 0 < v "N")
    (hnE : v "nA" + v "ehL" ≤ 2 * v "nA")
    (hreq : SProp'.holds bvDefs (F + 6) c bvTopArithmetic.requires) :
    2 ^ (2 * v "nA" - (v "nA" + v "ehL")) ≤ (v "N" - 1) / 2 := by
  have hc : SProp'.holds bvDefs (F + 6) c
      (.cmp .le (.pow (.lit 2) (.sub (.var "nA") (.var "ehL")))
        (.fdiv (.sub (.var "N") (.lit 1)) (.lit 2))) := by
    unfold bvTopArithmetic at hreq
    simp only [SProp'.holds] at hreq ⊢
    tauto
  have x (s : String) := valN_var bvDefs (F + 6) c s (v s) (hv s)
  have hbound := le_of_holds _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (valN_sub _ _ _ _ _ _ _ (x "nA") (x "ehL") (by omega)))
    (valN_fdiv _ _ _ _ _ _ 2
      (valN_sub _ _ _ _ _ _ _ (x "N") (evalF_lit_any _ _ _ _) (by omega))
      (evalF_lit_any _ _ _ _) (by decide)) hc
  simpa only [show 2 * v "nA" - (v "nA" + v "ehL") = v "nA" - v "ehL" by omega]
    using hbound

/-- The source's table is the intended straddled modular table, including the parsed
range guard that makes the offset expression a natural exponent. -/
theorem beverland_table_entry (F : Nat) (c : Ctx) (v : String → Nat) (T : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hT : ∀ i, c.lookupArr "T" i = (T i : ℂ))
    (hN : 0 < v "N") (hb : 0 < v "bits")
    (hG : v "gSep" = v "bits") (hL : v "pieceLen" = v "bits" + v "cm")
    (hnE : v "nA" + v "ehL" ≤ 2 * v "nA")
    (hreq : SProp'.holds bvDefs (F + 6) c bvTopArithmetic.requires)
    (m pass k a : Nat) (hm : m < v "numMults") (hp : pass < 2)
    (hk : k < v "numWinMul") (ha : a < v "tSize") :
    T (((2 * m + pass) * v "numWinMul" + k) * v "tSize" + a) =
      tableRwN 1 (v "N") (v "g") (v "gInv") (v "wExp") (v "wMul")
        (v "bits") (v "bits" + v "cm") (v "nA") (v "nA" + v "ehL") m pass k a := by
  have hc := beverland_table_shared_clause F c v hv hG hL hreq
  have hoff := beverland_offset_bound F c v hv hN hnE hreq
  have he := table_of_clause F c v hv T hT hN hb (hG.symm ▸ hb) hnE hoff hc
    m pass k a hm hp hk ha
  have hP : (v "bits" + v "bits" - 1) / v "bits" = 1 := by
    apply Nat.div_eq_of_lt_le <;> omega
  simpa only [hG, hL, hP] using he

#verify_clean beverland_table_clause
#verify_clean beverland_table_shared_clause
#verify_clean beverland_offset_bound
#verify_clean beverland_table_entry

/-- The parsed modular table law also discharges the lookup word-size premise. -/
theorem beverland_table_word_bound
    (F : Nat) (c : Ctx) (v : String → Nat) (T : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hT : ∀ i, c.lookupArr "T" i = (T i : ℂ))
    (hN : 0 < v "N") (hb : 0 < v "bits") (hNW : v "N" < 2 ^ v "W")
    (hG : v "gSep" = v "bits") (hL : v "pieceLen" = v "bits" + v "cm")
    (hnE : v "nA" + v "ehL" ≤ 2 * v "nA")
    (hreq : SProp'.holds bvDefs (F + 6) c bvTopArithmetic.requires)
    (m pass k a : Nat) (hm : m < v "numMults") (hp : pass < 2)
    (hk : k < v "numWinMul") (ha : a < v "tSize") :
    T (((2 * m + pass) * v "numWinMul" + k) * v "tSize" + a) < 2 ^ v "W" := by
  rw [beverland_table_entry F c v T hv hT hN hb hG hL hnE hreq m pass k a hm hp hk ha]
  exact (Nat.mod_lt _ hN).trans hNW

/-- The actual top-level phase-table clause supplies the unlookup identity consumed
by the parsed multiplication's coherent action. -/
theorem beverland_unlookup_table
    (F : Nat) (c : Ctx) (v : String → Nat) (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hT : ∀ i, c.lookupArr "T" i = (T i : ℂ))
    (hB : ∀ i, c.lookupArr "Tbar" i = (tb i : ℂ))
    (hreq : SProp'.holds bvDefs (F + 6) c bvTopArithmetic.requires)
    (m pass k : Nat) (hm : m < v "numMults") (hp : pass < 2) (hk : k < v "numWinMul") :
    UNLTable (v "W") ((v "wExp" + v "wMul") / 2)
      (v "wExp" + v "wMul" - (v "wExp" + v "wMul") / 2)
      (((2 * m + pass) * v "numWinMul" + k) * v "tSize") T tb := by
  have hphase : SProp'.holds bvDefs (F + 6) c phField := by
    unfold bvTopArithmetic at hreq
    simp only [phField, phWidth, phHalf, phOffset, phOff, SProp'.holds] at hreq ⊢
    tauto
  rw [beverland_arithmetic_definitions] at hphase
  change SProp'.holds FormalRV.Audit.GidneyEkera2021.ResourceProof.geDefs
    (F + 1 + 5) c phField at hphase
  have h := phase_of_clause (F + 1) (v "wExp") (v "wMul") (v "W")
    (v "numMults") (v "numWinMul") (v "tSize") c T tb
    (hv _) (hv _) (hv _) (hv _) (hv _) (hv _) hT hB hphase
  intro i hi lo hlo
  have hentry := h _
    (FormalRV.Audit.SharedGadgets.HoareArithmeticRequires.block_index_lt
      _ _ m pass k hm hp hk) i hi lo hlo
  unfold FormalRV.Audit.SharedGadgets.SemanticProof.tripOff
  exact hentry

#verify_clean beverland_table_word_bound
#verify_clean beverland_unlookup_table

/-- The two-pass word map used by the parsed channel advances the intended modular
residue on every pair of coset indices with sufficient room for this multiplication.
The table law is obtained from the parsed source precondition, not assumed as an action. -/
theorem beverland_multiplication_coset_step
    (F : Nat) (c : Ctx) (v : String → Nat) (T : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hT : ∀ i, c.lookupArr "T" i = (T i : ℂ))
    (hN : 0 < v "N") (hb : 0 < v "bits")
    (hcm : 0 < v "cm") (hcmB : v "cm" < v "bits")
    (hG : v "gSep" = v "bits") (hL : v "pieceLen" = v "bits" + v "cm")
    (hnE : v "nA" + v "ehL" ≤ 2 * v "nA")
    (hcap : v "N" ≤ 2 ^ v "bits")
    (hInv : v "g" * v "gInv" % v "N" = 1 % v "N")
    (hcover : v "bits" + v "cm" ≤ v "numWinMul" * v "wMul")
    (hts : 2 ^ (v "wExp" + v "wMul") ≤ v "tSize")
    (hreq : SProp'.holds bvDefs (F + 6) c bvTopArithmetic.requires)
    (m e a₁ a₂ : Nat) (hm : m < v "numMults")
    (he : e < 2 ^ (v "nA" + v "ehL"))
    (ha₁ : a₁ < 2 ^ v "cm") (ha₂ : a₂ < 2 ^ v "cm")
    (hg₁ : GoodIx 1 (v "cm") (v "numWinMul") a₁)
    (hg₂ : GoodIx 1 (v "cm") (v "numWinMul") a₂) :
    stepT T 1 (v "bits") (v "bits" + v "cm") (v "wExp") (v "wMul")
      (v "numWinMul") (v "tSize") m
      (idealT (v "bits") (v "cm") 1 (v "N")
        (rresN (v "N") (v "g") (v "gInv") (v "wExp") (v "nA")
          (v "nA" + v "ehL")) m ((a₁, a₂), e)) ∈
      (ixSet (v "cm") (v "nA" + v "ehL")).image
        (idealT (v "bits") (v "cm") 1 (v "N")
          (rresN (v "N") (v "g") (v "gInv") (v "wExp") (v "nA")
            (v "nA" + v "ehL")) (m + 1)) := by
  have htable : ∀ k < v "numMults", ∀ pass < 2, ∀ j < v "numWinMul",
      ∀ a < 2 ^ (v "wExp" + v "wMul"),
      T (((2 * k + pass) * v "numWinMul" + j) * v "tSize" + a) =
        tableRwN 1 (v "N") (v "g") (v "gInv") (v "wExp") (v "wMul")
          (v "bits") (v "bits" + v "cm") (v "nA") (v "nA" + v "ehL") k pass j a := by
    intro k hk pass hp j hj a ha
    exact beverland_table_entry F c v T hv hT hN hb hG hL hnE hreq
      k pass j a hk hp hj (ha.trans_le hts)
  have hcover' : vwWidthN 1 (v "bits") (v "bits" + v "cm") ≤
      v "numWinMul" * v "wMul" := by
    simpa only [vwWidthN, Nat.sub_self, Nat.zero_mul, Nat.zero_add] using hcover
  obtain ⟨h0, h0lt, h1, h1lt⟩ := table_facts (by decide : 0 < 1) hb
    (by omega : v "bits" < v "bits" + v "cm")
    (by omega : v "bits" + v "cm" < 2 * v "bits") hcover' hN hInv htable hm e
  simpa only [one_mul] using
    ideal_step_good T
      (rresN (v "N") (v "g") (v "gInv") (v "wExp") (v "nA") (v "nA" + v "ehL"))
      (fun k x ↦ factorSN (v "N") (v "g") (v "gInv") (v "wExp") (v "nA")
        (v "nA" + v "ehL") k (eWin (v "wExp") x k))
      (fun k x ↦ factorSN (v "N") (v "gInv") (v "g") (v "wExp") (v "nA")
        (v "nA" + v "ehL") k (eWin (v "wExp") x k))
      (k := m) (e := e) (n := v "nA" + v "ehL") rfl (by decide) hb hN
      (by simpa only [one_mul] using hcap) (Or.inl rfl)
      (fun _ _ ↦ Nat.mod_lt _ hN) (rres_succ _ _ _ _ _ _ _ _)
      (factorS_inverse _ _ _ _ _ _ _ _ hInv) h0 h0lt h1 h1lt
      (by simpa only [one_mul] using ha₁) (by simpa only [one_mul] using ha₂) he hg₁ hg₂

/-- The running residue selected by those source table factors ends at the intended
two-register modular label, including windows crossing the register boundary. -/
theorem beverland_table_residue_label (N g gInv w nA ehL count a b : Nat)
    (hcover : nA + ehL ≤ count * w) (ha : a < 2 ^ nA) (hb : b < 2 ^ ehL) :
    rresN N g gInv w nA (nA + ehL) count
      (FormalRV.QParamSpec.revN nA a +
        2 ^ nA * FormalRV.QParamSpec.revN ehL b) =
      (g ^ a * gInv ^ (offsetExpN N nA (nA + ehL) * b)) % N := by
  simpa only [rresN, eWin, FormalRV.Shor.WindowedArith.window, ← pow_mul,
    Nat.shiftRight_eq_div_pow, Nat.mul_comm w] using
    straddled_register_product N g gInv w nA ehL count a b hcover ha hb

#verify_clean beverland_multiplication_coset_step
#verify_clean beverland_table_residue_label

end FormalRV.Audit.Beverland2022.Semantic
