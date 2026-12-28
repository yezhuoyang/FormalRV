import FormalRV.Audit.Jacinto2026.Semantic.Bindings.Source
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwReqExact
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Top.TopRwReqExact

/-!
# Jacinto's top `requires`, the clauses the source proof reads

The parameter point (`w_e = w_m = 5`, the Ekerå–Håstad lengths), the padded register `jL =
bits + cm` with `0 < cm < bits`, the window and record counts, the register layout, the
arithmetic and inverse clauses, the runway guard at one piece, the Ekerå–Håstad parameters, the
period guard, the factorisation and the table, read off the parsed `requires` of `jacinto2026`
clause by clause with GE2021's define values and clause decoders.  The table clause is GE2021's at
the widths `bits` and `jL` (`HoareTableRequires.modularTableClauseAt`): one runway piece of
`jL` wires.  The coset tables `KC`/`KCbar` are for the coset initialiser's contract and are not
read here.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Jacinto2026.Driver

open FormalRV.Audit.GidneyEkera2021 FormalRV.Audit.SharedGadgets
open FormalRV.QParamSpec FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.GidneyEkera2021.ResourceProof (geDefs)
open FormalRV.Audit.SharedGadgets.WordContract (ceilDiv_value)
open FormalRV.Audit.GidneyEkera2021.FullState (new_ceilDiv_lookup)
open FormalRV.QParamSpec.DefCongr
open FormalRV.Audit.Jacinto2026.Semantic (jcDefs jcTop)

theorem jacinto_resource_definitions : jcDefs = geDefs := rfl

/-- **The clauses of Jacinto's top `requires` the source proof reads.** -/
structure JcReq (v : String → Nat) (T : Nat → Nat) : Prop where
  bits : v "bits" = 2048
  wExp : v "wExp" = 5
  wMul : v "wMul" = 5
  cm0 : 0 < v "cm"
  cmb : v "cm" < v "bits"
  jL : v "jL" = v "bits" + v "cm"
  ts : v "tSize" = 2 ^ (v "wExp" + v "wMul")
  ehM : v "ehM" = 1023
  ehL : v "ehL" = 1003
  nA : v "nA" = v "ehL" + v "ehM"
  nM : v "numMults" = (v "nA" + v "ehL" + v "wExp" - 1) / v "wExp"
  nWc : v "numWinMul" = (v "jL" + v "wMul" - 1) / v "wMul"
  nFE : v "numFullExp" + 1 = v "numMults"
  budget : 4 ^ (v "ehB" + 1) * (2 * v "numMults" * (v "numWinMul" + 2)) ≤ 2 ^ v "cm"
  initRec : v "initRec" = v "cm" * (2 * v "jL")
  wr : v "windowRecords" = 2 * v "numWinMul" * v "stepRec"
  rb : v "readBase" = 2 * v "initRec" + v "numMults" * v "windowRecords"
  recS : v "recSlots" = v "readBase" + v "nA" + v "ehL"
  xa : v "expWire" + v "wExp" ≤ v "aBase"
  ab : v "aBase" + v "jL" ≤ v "bBase"
  bc : v "bBase" + v "jL" ≤ v "cBase"
  tc : v "tBase" = v "cBase" + v "jL" - 1
  fit : v "tBase" + v "bits" + v "recSlots" ≤ v "dim"
  odd : v "N" % 2 = 1
  Nbits : v "N" < 2 ^ v "bits"
  g1 : 1 < v "g"
  gN : v "g" < v "N"
  ginv : v "g" * v "gInv" % v "N" = 1 % v "N"
  ehL1 : 1 ≤ v "ehL"
  ehM2 : 2 ≤ v "ehM"
  ehD : v "ehD" < 2 ^ v "ehM"
  nA5 : 5 ≤ v "nA"
  ehA : 0 < v "ehA"
  ehR0 : 0 < v "ehR0"
  ehR0M : v "ehR0" ≤ 2 ^ v "ehM"
  guard : ∀ t, t < 2 ^ v "nA" + v "ehD" * (2 ^ v "ehL" - 1) → t = 0 ∨ v "g" ^ t % v "N" ≠ 1
  factors : ∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ v "N" = p * q ∧
    2 * (v "ehD" + 2 ^ v "ehM" + 1) = p + q
  table : ∀ m, m < v "numMults" → ∀ pass, pass < 2 → ∀ k, k < v "numWinMul" →
    ∀ a, a < v "tSize" → T (((2 * m + pass) * v "numWinMul" + k) * v "tSize" + a) =
      Runway.tableRwN ((v "bits" + v "bits" - 1) / v "bits") (v "N") (v "g") (v "gInv")
        (v "wExp") (v "wMul") (v "bits") (v "jL") (v "nA") (v "nA" + v "ehL") m pass k a
  nFM : v "numFullMul" + 1 = v "numWinMul"
  stepRec : v "stepRec" = (2 ^ (v "wExp" + v "wMul") - 2) + (v "jL" - 1) + v "bits" +
    (2 ^ v "wExp" - 1) + (2 ^ v "wMul" - 2)

/-- the record stride's expression, valued at widths `wExp = wMul = 5` -/
theorem stepRec_valN (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (hwE : v "wExp" = 5) (hwM : v "wMul" = 5)
    (hjL : 1 ≤ v "jL") :
    SExpr.evalF geDefs (F + 6) c
      (.add (.add (.add (.add (.sub (.pow (.lit 2) (.add (.var "wExp") (.var "wMul"))) (.lit 2))
        (.sub (.var "jL") (.lit 1))) (.var "bits")) (.sub (.pow (.lit 2) (.var "wExp")) (.lit 1)))
        (.sub (.pow (.lit 2) (.var "wMul")) (.lit 2))) =
      (((2 ^ (v "wExp" + v "wMul") - 2) + (v "jL" - 1) + v "bits" + (2 ^ v "wExp" - 1) +
        (2 ^ v "wMul" - 2) : Nat) : ℂ) := by
  have x (fu : Nat) (s : String) := valN_var geDefs fu c s (v s) (hv s)
  exact evalF_add_nat _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (valN_sub _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
        (evalF_add_nat _ _ _ _ _ _ _ (x _ "wExp") (x _ "wMul"))) (evalF_lit_any _ _ _ _)
        (by rw [hwE, hwM]; norm_num))
      (valN_sub _ _ _ _ _ _ _ (x _ "jL") (evalF_lit_any _ _ _ _) hjL))
      (x _ "bits"))
      (valN_sub _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (x _ "wExp"))
        (evalF_lit_any _ _ _ _) (Nat.one_le_two_pow)))
      (valN_sub _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (x _ "wMul"))
        (evalF_lit_any _ _ _ _) (by rw [hwM]; norm_num))

/-- **Every clause of Jacinto's top `requires` the source proof reads.** -/
theorem jc_req_of_requires (F : Nat) (c : Ctx) (v : String → Nat) (T : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hreq : SProp'.holds jcDefs (F + 6) c jcTop.requires) : JcReq v T := by
  have h := hreq
  rw [jacinto_resource_definitions] at h
  unfold jcTop at h
  simp only [SProp'.holds] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, h9, h10, h11, h12, -, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, l1, l2, l3, l4, l5, r1, r2, r3, r4, -, -, r7, r8, r9, r10, r11, r12, r13, r14, r15,
    f1, f2, f3, f4, f5, f6, f7, -, -, t1⟩ := h
  have x (fu : Nat) (s : String) := valN_var geDefs fu c s (v s) (hv s)
  have bits := eq_of_holds _ _ _ _ _ _ _ (x _ "bits") (evalF_lit_any _ _ _ _) h1
  have wE := eq_of_holds _ _ _ _ _ _ _ (x _ "wExp") (evalF_lit_any _ _ _ _) h2
  have wM := eq_of_holds _ _ _ _ _ _ _ (x _ "wMul") (evalF_lit_any _ _ _ _) h3
  have cm0 := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "cm") h4
  have cmb := lt_of_holds _ _ _ _ _ _ _ (x _ "cm") (x _ "bits") h5
  have jL := eq_of_holds _ _ _ _ _ _ _ (x _ "jL")
    (evalF_add_nat _ _ _ _ _ _ _ (x _ "bits") (x _ "cm")) h6
  have ts := eq_of_holds _ _ _ _ _ _ _ (x _ "tSize")
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
    (evalF_add_nat _ _ _ _ _ _ _ (x _ "wExp") (x _ "wMul"))) h8
  have ehM := eq_of_holds _ _ _ _ _ _ _ (x _ "ehM") (evalF_lit_any _ _ _ _) h9
  have ehL := eq_of_holds _ _ _ _ _ _ _ (x _ "ehL") (evalF_lit_any _ _ _ _) h10
  have nA := eq_of_holds _ _ _ _ _ _ _ (x _ "nA")
    (evalF_add_nat _ _ _ _ _ _ _ (x _ "ehL") (x _ "ehM")) h11
  have hwE : 0 < v "wExp" := by omega
  have hwM : 0 < v "wMul" := by omega
  have nM := eq_of_holds _ _ _ _ _ _ _ (x _ "numMults")
    (ceilDiv_value geDefs new_ceilDiv_lookup (F + 5) c _ _ (v "nA" + v "ehL") (v "wExp")
      (evalF_add_nat _ _ _ _ _ _ _ (x _ "nA") (x _ "ehL")) (x _ "wExp") hwE) h12
  have nWc := eq_of_holds _ _ _ _ _ _ _ (x _ "numWinMul")
    (ceilDiv_value geDefs new_ceilDiv_lookup (F + 5) c _ _ (v "jL") (v "wMul") (x _ "jL")
      (x _ "wMul") hwM) h14
  have nFE := eq_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (x _ "numFullExp") (evalF_lit_any _ _ _ _)) (x _ "numMults") h15
  have nFM := eq_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (x _ "numFullMul") (evalF_lit_any _ _ _ _)) (x _ "numWinMul") h16
  have stepRec := eq_of_holds _ _ _ _ _ _ _ (x _ "stepRec")
    (stepRec_valN F c v hv wE wM (by omega)) h18
  have budget := le_of_holds _ _ _ _ _ _ _
    (evalF_mul_nat _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 4 _ (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ _ _ (x _ "ehB") (evalF_lit_any _ _ _ _)))
      (evalF_mul_nat _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "numMults"))
      (evalF_add_nat _ _ _ _ _ _ _ (x _ "numWinMul") (evalF_lit_any _ _ _ _))))
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (x _ "cm")) h17
  have initRec := eq_of_holds _ _ _ _ _ _ _ (x _ "initRec")
    (evalF_mul_nat _ _ _ _ _ _ _ (x _ "cm")
    (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (x _ "jL"))) h19
  have wr := eq_of_holds _ _ _ _ _ _ _ (x _ "windowRecords")
    (evalF_mul_nat _ _ _ _ _ _ _
    (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (x _ "numWinMul"))
      (x _ "stepRec")) h20
  have rb := eq_of_holds _ _ _ _ _ _ _ (x _ "readBase")
    (evalF_add_nat _ _ _ _ _ _ _
    (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (x _ "initRec"))
      (evalF_mul_nat _ _ _ _ _ _ _ (x _ "numMults") (x _ "windowRecords"))) h21
  have recS := eq_of_holds _ _ _ _ _ _ _ (x _ "recSlots")
    (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "readBase") (x _ "nA"))
    (x _ "ehL")) h22
  have xa := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "expWire") (x _ "wExp"))
    (x _ "aBase") l1
  have ab := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "aBase") (x _ "jL"))
    (x _ "bBase") l2
  have bc := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "bBase") (x _ "jL"))
    (x _ "cBase") l3
  have tc := eq_of_holds _ _ _ _ _ _ _ (x _ "tBase")
    (valN_sub _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "cBase") (x _ "jL"))
    (evalF_lit_any _ _ _ _) (by omega)) l4
  have fit := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (x _ "tBase") (x _ "bits")) (x _ "recSlots")) (x _ "dim") l5
  have odd := eq_of_holds _ _ _ _ _ _ _
    (valN_mod _ _ _ _ _ _ _ (x _ "N") (evalF_lit_any _ _ _ 2) (by decide))
    (evalF_lit_any _ _ _ _) r1
  have Nbits := lt_of_holds _ _ _ _ _ _ _ (x _ "N")
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (x _ "bits")) r2
  have g1 := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "g") r3
  have gN := lt_of_holds _ _ _ _ _ _ _ (x _ "g") (x _ "N") r4
  have ginv' := eq_of_holds _ _ _ _ _ _ _
    (valN_mod _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (x _ "g") (x _ "gInv")) (x _ "N")
      (by omega)) (evalF_lit_any _ _ _ _) r7
  have ginv : v "g" * v "gInv" % v "N" = 1 % v "N" := by
    rw [ginv', Nat.mod_eq_of_lt (by omega)]
  have ehL1 := le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "ehL") r8
  have ehM2 := le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "ehM") r9
  have ehD := lt_of_holds _ _ _ _ _ _ _ (x _ "ehD")
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (x _ "ehM")) r10
  have nA5 := le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "nA") r11
  have ehA := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "ehA") r12
  have ehR0 := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "ehR0") r13
  have ehR0M := le_of_holds _ _ _ _ _ _ _ (x _ "ehR0")
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (x _ "ehM")) r14
  have guard := HoareSuccessRequires.period_guard_of_clause geDefs (F + 6) c (v "nA") (v "ehD")
    (v "ehL") (v "g") (v "N") (hv _) (hv _) (hv _) (hv _) (hv _) (by omega) r15
  have hfields : SProp'.holds FullState.newDefs (F + 4 + 2) c Runway.factorFieldsO :=
    ⟨f1, f2, f3, f4, f5, f6, f7, trivial⟩
  have factors := Runway.factorization_of_fieldsO (F + 4) (v "ehD") (v "ehM") (v "N") c
    (hv _) (hv _) (hv _) hfields
  obtain ⟨-, -, -, -, hoffN⟩ := FormalRV.Shor.EkeraHastad.OffsetReduction.offset_of_factor_sum
      _ _ (v "ehD") (v "ehM") (v "N") factors.1
    factors.2.1 factors.2.2.2.1 odd factors.2.2.2.2
  have table := Runway.table_of_clause_at F c v hv T hT "bits" "jL" (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
    (by rw [show 2 * v "nA" - (v "nA" + v "ehL") = v "ehM" by omega]; exact hoffN) t1
  exact ⟨bits, wE, wM, cm0, cmb, jL, ts, ehM, ehL, nA, nM, nWc, nFE, budget, initRec, wr, rb, recS,
    xa, ab, bc, tc, fit, odd, Nbits, g1, gN, ginv, ehL1, ehM2, ehD, nA5, ehA, ehR0, ehR0M, guard,
    ⟨_, _, factors⟩, fun m hm pass hp k hk a ha ↦ table m pass k a hm hp hk ha, nFM, stepRec⟩

#verify_clean jc_req_of_requires

/-! ## The converse: the parsed `requires` from its clauses -/

/-- The coset table clause, `∀ r < cm . KC[r] = (2^r·N) mod 2^jL`. -/
def kcClause : SProp' :=
  .allLt "r" (.var "cm") (.cmp .eq (.idx "KC" (.var "r"))
    (.mod (.mul (.pow (.lit 2) (.var "r")) (.var "N")) (.pow (.lit 2) (.var "jL"))))

/-- The complement table clause, `∀ r < cm . KCbar[r] = 2^jL − KC[r]`. -/
def kcbarClause : SProp' :=
  .allLt "r" (.var "cm") (.cmp .eq (.idx "KCbar" (.var "r"))
    (.sub (.pow (.lit 2) (.var "jL")) (.idx "KC" (.var "r"))))

/-- The clauses the source proof does not read: the widths and counts it does not use, the
inverse's bounds and the coset tables. -/
structure JcReqRest (v : String → Nat) (KC KCbar : Nat → Nat) : Prop where
  W : v "W" = v "bits"
  numWin : v "numWin" = v "numMults"
  gi0 : 0 < v "gInv"
  giN : v "gInv" < v "N"
  kc : ∀ r, r < v "cm" → KC r = 2 ^ r * v "N" % 2 ^ v "jL"
  kcbar : ∀ r, r < v "cm" → KCbar r = 2 ^ v "jL" - KC r

section Converse

variable (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ name, c.lookupVar name = (v name : ℂ))

include hv in
/-- A variable other than `r`, read under the binder `r`. -/
theorem var_under_r (r : Nat) (s : String) (hs : ("r" == s) = false) (fu : Nat) :
    SExpr.evalF geDefs fu (c.withVar "r" (r : ℂ)) (.var s) = (v s : ℂ) := by
  rw [evalF_var_any, lookupVar_withVar_ne _ _ _ _ hs, hv]

include hv in
theorem kc_clause_of (KC : Nat → Nat) (hKC : ∀ r, c.lookupArr "KC" r = (KC r : ℂ))
    (h : ∀ r, r < v "cm" → KC r = 2 ^ r * v "N" % 2 ^ v "jL") :
    SProp'.holds geDefs (F + 6) c kcClause := by
  simp only [kcClause, SProp'.holds]
  rw [evalF_var_any, hv, toN_natCast]
  intro r hr
  have hrr : SExpr.evalF geDefs (F + 6) (c.withVar "r" (r : ℂ)) (.var "r") = (r : ℂ) := by
    rw [evalF_var_any, lookupVar_withVar_shadows]
  have hl : SExpr.evalF geDefs (F + 6) (c.withVar "r" (r : ℂ)) (.idx "KC" (.var "r")) =
      (KC r : ℂ) := by
    rw [evalF_idx_any, valN_toN hrr]
    exact hKC r
  refine holds_eq _ _ _ _ _ _ _ hl
    (valN_mod _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) hrr) (var_under_r c v hv r "N" rfl _))
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (var_under_r c v hv r "jL" rfl _))
      (Nat.two_pow_pos _)) (h r hr)

include hv in
theorem kcbar_clause_of (KC KCbar : Nat → Nat) (hKC : ∀ r, c.lookupArr "KC" r = (KC r : ℂ))
    (hKCb : ∀ r, c.lookupArr "KCbar" r = (KCbar r : ℂ))
    (h : ∀ r, r < v "cm" → KC r = 2 ^ r * v "N" % 2 ^ v "jL")
    (hb : ∀ r, r < v "cm" → KCbar r = 2 ^ v "jL" - KC r) :
    SProp'.holds geDefs (F + 6) c kcbarClause := by
  simp only [kcbarClause, SProp'.holds]
  rw [evalF_var_any, hv, toN_natCast]
  intro r hr
  have hrr : SExpr.evalF geDefs (F + 6) (c.withVar "r" (r : ℂ)) (.var "r") = (r : ℂ) := by
    rw [evalF_var_any, lookupVar_withVar_shadows]
  have hl : SExpr.evalF geDefs (F + 6) (c.withVar "r" (r : ℂ)) (.idx "KCbar" (.var "r")) =
      (KCbar r : ℂ) := by
    rw [evalF_idx_any, valN_toN hrr]
    exact hKCb r
  have hk : SExpr.evalF geDefs (F + 6) (c.withVar "r" (r : ℂ)) (.idx "KC" (.var "r")) =
      (KC r : ℂ) := by
    rw [evalF_idx_any, valN_toN hrr]
    exact hKC r
  have hlt : KC r ≤ 2 ^ v "jL" := by rw [h r hr]; exact le_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))
  exact holds_eq _ _ _ _ _ _ _ hl
    (valN_sub _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (var_under_r c v hv r "jL" rfl _)) hk hlt) (hb r hr)

end Converse

/-- **The coset table clauses of the parsed `requires`, read**: below `cm`,
`KC[r] = 2^r·N mod 2^jL` and `KCbar[r] = 2^jL − KC[r]`. -/
theorem jc_tables_of_requires (F : Nat) (c : Ctx) (v : String → Nat) (KC KCbar : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hKC : ∀ r, c.lookupArr "KC" r = (KC r : ℂ))
    (hKCb : ∀ r, c.lookupArr "KCbar" r = (KCbar r : ℂ))
    (hreq : SProp'.holds jcDefs (F + 6) c jcTop.requires) :
    (∀ r, r < v "cm" → KC r = 2 ^ r * v "N" % 2 ^ v "jL") ∧
      ∀ r, r < v "cm" → KCbar r = 2 ^ v "jL" - KC r := by
  have h := hreq
  rw [jacinto_resource_definitions] at h
  unfold jcTop at h
  simp only [SProp'.holds] at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, k1, k2, -⟩ := h
  rw [evalF_var_any, hv, toN_natCast] at k1 k2
  have hrr : ∀ r : Nat,
      SExpr.evalF geDefs (F + 6) (c.withVar "r" (r : ℂ)) (.var "r") = (r : ℂ) := fun r ↦ by
    rw [evalF_var_any, lookupVar_withVar_shadows]
  have hk : ∀ r : Nat, SExpr.evalF geDefs (F + 6) (c.withVar "r" (r : ℂ)) (.idx "KC" (.var "r")) =
      (KC r : ℂ) := fun r ↦ by
    rw [evalF_idx_any, valN_toN (hrr r)]
    exact hKC r
  have hkb : ∀ r : Nat,
      SExpr.evalF geDefs (F + 6) (c.withVar "r" (r : ℂ)) (.idx "KCbar" (.var "r")) =
        (KCbar r : ℂ) := fun r ↦ by
    rw [evalF_idx_any, valN_toN (hrr r)]
    exact hKCb r
  have e1 : ∀ r, r < v "cm" → KC r = 2 ^ r * v "N" % 2 ^ v "jL" := fun r hr ↦
    eq_of_holds _ _ _ _ _ _ _ (hk r)
      (valN_mod _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _
        (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (hrr r)) (var_under_r c v hv r "N" rfl _))
        (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (var_under_r c v hv r "jL" rfl _))
        (Nat.two_pow_pos _)) (k1 r hr)
  refine ⟨e1, fun r hr ↦ ?_⟩
  have hlt : KC r ≤ 2 ^ v "jL" := by
    rw [e1 r hr]; exact le_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))
  exact eq_of_holds _ _ _ _ _ _ _ (hkb r)
    (valN_sub _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (var_under_r c v hv r "jL" rfl _)) (hk r) hlt) (k2 r hr)

/-- **The decoded clauses are the parsed `requires`**: the converse of `jc_req_of_requires`,
with the clauses it does not read (`JcReqRest`). -/
theorem jc_requires_of_req (F : Nat) (c : Ctx) (v : String → Nat) (T KC KCbar : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hKC : ∀ r, c.lookupArr "KC" r = (KC r : ℂ))
    (hKCb : ∀ r, c.lookupArr "KCbar" r = (KCbar r : ℂ))
    (R : JcReq v T) (R' : JcReqRest v KC KCbar) :
    SProp'.holds jcDefs (F + 6) c jcTop.requires := by
  have x (fu : Nat) (s : String) := valN_var geDefs fu c s (v s) (hv s)
  have hwE : 0 < v "wExp" := by rw [R.wExp]; norm_num
  have hwM : 0 < v "wMul" := by rw [R.wMul]; norm_num
  have hN1 : 1 < v "N" := by have := R.g1; have := R.gN; omega
  obtain ⟨fp, fq, fpp, fqq, -, fN, fs⟩ := R.factors
  obtain ⟨-, -, -, -, hoffN⟩ := FormalRV.Shor.EkeraHastad.OffsetReduction.offset_of_factor_sum
      fp fq (v "ehD") (v "ehM") (v "N") fpp fqq fN
    R.odd fs
  have hnA := R.nA
  have hL := R.ehL
  have hM := R.ehM
  have table := Runway.clause_of_table_at F c v hv T hT "bits" "jL" (by decide) (by decide)
    (by omega) (by rw [R.bits]; norm_num) (by rw [R.bits]; norm_num) (by omega)
    (by rw [show 2 * v "nA" - (v "nA" + v "ehL") = v "ehM" by omega]; exact hoffN) R.table
  have guard := Runway.clause_of_period_guard geDefs (F + 6) c (v "nA") (v "ehD") (v "ehL")
    (v "g") (v "N") (hv _) (hv _) (hv _) (hv _) (hv _) (by omega) R.guard
  have hfields := Runway.fields_of_factorizationO (F + 4) (v "ehD") (v "ehM") (v "N") c (hv _)
    (hv _) (hv _) R.factors
  simp only [FormalRV.Audit.SharedGadgets.Runway.factorFieldsO, List.foldr, SProp'.holds] at hfields
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, -⟩ := hfields
  have hstep := stepRec_valN F c v hv R.wExp R.wMul (by rw [R.jL, R.bits]; omega)
  rw [jacinto_resource_definitions]
  unfold jcTop
  simp only [SProp'.holds]
  exact ⟨holds_eq _ _ _ _ _ _ _ (x _ "bits") (evalF_lit_any _ _ _ _) R.bits,
    holds_eq _ _ _ _ _ _ _ (x _ "wExp") (evalF_lit_any _ _ _ _) R.wExp,
    holds_eq _ _ _ _ _ _ _ (x _ "wMul") (evalF_lit_any _ _ _ _) R.wMul,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "cm") R.cm0,
    holds_lt _ _ _ _ _ _ _ (x _ "cm") (x _ "bits") R.cmb,
    holds_eq _ _ _ _ _ _ _ (x _ "jL") (evalF_add_nat _ _ _ _ _ _ _ (x _ "bits") (x _ "cm")) R.jL,
    holds_eq _ _ _ _ _ _ _ (x _ "W") (x _ "bits") R'.W,
    holds_eq _ _ _ _ _ _ _ (x _ "tSize") (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ _ _ (x _ "wExp") (x _ "wMul"))) R.ts,
    holds_eq _ _ _ _ _ _ _ (x _ "ehM") (evalF_lit_any _ _ _ _) R.ehM,
    holds_eq _ _ _ _ _ _ _ (x _ "ehL") (evalF_lit_any _ _ _ _) R.ehL,
    holds_eq _ _ _ _ _ _ _ (x _ "nA") (evalF_add_nat _ _ _ _ _ _ _ (x _ "ehL") (x _ "ehM")) R.nA,
    holds_eq _ _ _ _ _ _ _ (x _ "numMults")
      (ceilDiv_value geDefs new_ceilDiv_lookup (F + 5) c _ _ (v "nA" + v "ehL") (v "wExp")
        (evalF_add_nat _ _ _ _ _ _ _ (x _ "nA") (x _ "ehL")) (x _ "wExp") hwE) R.nM,
    holds_eq _ _ _ _ _ _ _ (x _ "numWin") (x _ "numMults") R'.numWin,
    holds_eq _ _ _ _ _ _ _ (x _ "numWinMul")
      (ceilDiv_value geDefs new_ceilDiv_lookup (F + 5) c _ _ (v "jL") (v "wMul") (x _ "jL")
        (x _ "wMul") hwM) R.nWc,
    holds_eq _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "numFullExp") (evalF_lit_any _ _ _ _))
      (x _ "numMults") R.nFE,
    holds_eq _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "numFullMul") (evalF_lit_any _ _ _ _))
      (x _ "numWinMul") R.nFM,
    holds_le _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 4 _ (evalF_lit_any _ _ _ _)
        (evalF_add_nat _ _ _ _ _ _ _ (x _ "ehB") (evalF_lit_any _ _ _ _)))
        (evalF_mul_nat _ _ _ _ _ _ _
        (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "numMults"))
        (evalF_add_nat _ _ _ _ _ _ _ (x _ "numWinMul") (evalF_lit_any _ _ _ _))))
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (x _ "cm")) R.budget,
    holds_eq _ _ _ _ _ _ _ (x _ "stepRec") hstep R.stepRec,
    holds_eq _ _ _ _ _ _ _ (x _ "initRec")
      (evalF_mul_nat _ _ _ _ _ _ _ (x _ "cm")
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (x _ "jL")))
      R.initRec,
    holds_eq _ _ _ _ _ _ _ (x _ "windowRecords")
      (evalF_mul_nat _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (x _ "numWinMul"))
        (x _ "stepRec")) R.wr,
    holds_eq _ _ _ _ _ _ _ (x _ "readBase")
      (evalF_add_nat _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (x _ "initRec"))
        (evalF_mul_nat _ _ _ _ _ _ _ (x _ "numMults") (x _ "windowRecords"))) R.rb,
    holds_eq _ _ _ _ _ _ _ (x _ "recSlots")
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "readBase") (x _ "nA"))
      (x _ "ehL")) R.recS,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "expWire") (x _ "wExp")) (x _ "aBase")
      R.xa,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "aBase") (x _ "jL"))
      (x _ "bBase") R.ab,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "bBase") (x _ "jL"))
      (x _ "cBase") R.bc,
    holds_eq _ _ _ _ _ _ _ (x _ "tBase")
      (valN_sub _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "cBase") (x _ "jL"))
      (evalF_lit_any _ _ _ _) (by rw [R.jL, R.bits]; omega)) R.tc,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (x _ "tBase") (x _ "bits")) (x _ "recSlots")) (x _ "dim") R.fit,
    holds_eq _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _ (x _ "N") (evalF_lit_any _ _ _ 2) (by decide))
      (evalF_lit_any _ _ _ _) R.odd,
    holds_lt _ _ _ _ _ _ _ (x _ "N") (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (x _ "bits"))
      R.Nbits,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "g") R.g1,
    holds_lt _ _ _ _ _ _ _ (x _ "g") (x _ "N") R.gN,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "gInv") R'.gi0,
    holds_lt _ _ _ _ _ _ _ (x _ "gInv") (x _ "N") R'.giN,
    holds_eq _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ (x _ "g") (x _ "gInv")) (x _ "N") (by omega))
      (evalF_lit_any _ _ _ _) (by rw [R.ginv, Nat.mod_eq_of_lt hN1]),
    holds_le _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "ehL") R.ehL1,
    holds_le _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "ehM") R.ehM2,
    holds_lt _ _ _ _ _ _ _ (x _ "ehD") (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (x _ "ehM"))
      R.ehD,
    holds_le _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "nA") R.nA5,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "ehA") R.ehA,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "ehR0") R.ehR0,
    holds_le _ _ _ _ _ _ _ (x _ "ehR0") (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (x _ "ehM"))
      R.ehR0M,
    guard, f1, f2, f3, f4, f5, f6, f7,
    kc_clause_of F c v hv KC hKC R'.kc,
    kcbar_clause_of F c v hv KC KCbar hKC hKCb R'.kc R'.kcbar, table⟩

#verify_clean kc_clause_of
#verify_clean jc_tables_of_requires
#verify_clean kcbar_clause_of
#verify_clean jc_requires_of_req

end FormalRV.Audit.Jacinto2026.Driver
