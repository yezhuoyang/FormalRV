import FormalRV.Audit.Jacinto2026.Semantic.Bindings.Source
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwReqExact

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
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

namespace FormalRV.Audit.Jacinto2026.Driver

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.GidneyEkera2021
open FormalRV.Audit.GidneyEkera2021.ResourceProof (geDefs)
open GEWordContract (ceilDiv_value)
open GEFullStatePilot (new_ceilDiv_lookup)
open FormalRV.Audit.Jacinto2026.Semantic (jcDefs jcTop)

theorem jacinto_resource_definitions : jcDefs = geDefs := rfl

/-- ★ **The clauses of Jacinto's top `requires` the source proof reads.** -/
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
      GERunway.tableRwN ((v "bits" + v "bits" - 1) / v "bits") (v "N") (v "g") (v "gInv")
        (v "wExp") (v "wMul") (v "bits") (v "jL") (v "nA") (v "nA" + v "ehL") m pass k a

/-- ★★ **Every clause of Jacinto's top `requires` the source proof reads.** -/
theorem jc_req_of_requires (F : Nat) (c : Ctx) (v : String → Nat) (T : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hreq : SProp'.holds jcDefs (F + 6) c jcTop.requires) : JcReq v T := by
  have h := hreq
  rw [jacinto_resource_definitions] at h
  unfold jcTop at h
  simp only [SProp'.holds] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, h9, h10, h11, h12, -, h14, h15, -, h17, -, h19, h20,
    h21, h22, l1, l2, l3, l4, l5, r1, r2, r3, r4, -, -, r7, r8, r9, r10, r11, r12, r13, r14, r15,
    f1, f2, f3, f4, f5, f6, f7, -, -, t1⟩ := h
  have x (fu : Nat) (s : String) := valN_var geDefs fu c s (v s) (hv s)
  have bits := eq_of_holds _ _ _ _ _ _ _ (x _ "bits") (valN_lit _ _ _ _) h1
  have wE := eq_of_holds _ _ _ _ _ _ _ (x _ "wExp") (valN_lit _ _ _ _) h2
  have wM := eq_of_holds _ _ _ _ _ _ _ (x _ "wMul") (valN_lit _ _ _ _) h3
  have cm0 := lt_of_holds _ _ _ _ _ _ _ (valN_lit _ _ _ _) (x _ "cm") h4
  have cmb := lt_of_holds _ _ _ _ _ _ _ (x _ "cm") (x _ "bits") h5
  have jL := eq_of_holds _ _ _ _ _ _ _ (x _ "jL") (valN_add _ _ _ _ _ _ _ (x _ "bits") (x _ "cm"))
    h6
  have ts := eq_of_holds _ _ _ _ _ _ _ (x _ "tSize")
    (valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _) (valN_add _ _ _ _ _ _ _ (x _ "wExp") (x _ "wMul")))
    h8
  have ehM := eq_of_holds _ _ _ _ _ _ _ (x _ "ehM") (valN_lit _ _ _ _) h9
  have ehL := eq_of_holds _ _ _ _ _ _ _ (x _ "ehL") (valN_lit _ _ _ _) h10
  have nA := eq_of_holds _ _ _ _ _ _ _ (x _ "nA") (valN_add _ _ _ _ _ _ _ (x _ "ehL") (x _ "ehM"))
    h11
  have hwE : 0 < v "wExp" := by omega
  have hwM : 0 < v "wMul" := by omega
  have nM := eq_of_holds _ _ _ _ _ _ _ (x _ "numMults")
    (ceilDiv_value geDefs new_ceilDiv_lookup (F + 5) c _ _ (v "nA" + v "ehL") (v "wExp")
      (valN_add _ _ _ _ _ _ _ (x _ "nA") (x _ "ehL")) (x _ "wExp") hwE) h12
  have nWc := eq_of_holds _ _ _ _ _ _ _ (x _ "numWinMul")
    (ceilDiv_value geDefs new_ceilDiv_lookup (F + 5) c _ _ (v "jL") (v "wMul") (x _ "jL")
      (x _ "wMul") hwM) h14
  have nFE := eq_of_holds _ _ _ _ _ _ _
    (valN_add _ _ _ _ _ _ _ (x _ "numFullExp") (valN_lit _ _ _ _)) (x _ "numMults") h15
  have budget := le_of_holds _ _ _ _ _ _ _
    (valN_mul _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 4 _ (valN_lit _ _ _ _)
      (valN_add _ _ _ _ _ _ _ (x _ "ehB") (valN_lit _ _ _ _))) (valN_mul _ _ _ _ _ _ _
      (valN_mul _ _ _ _ _ _ _ (valN_lit _ _ _ _) (x _ "numMults"))
      (valN_add _ _ _ _ _ _ _ (x _ "numWinMul") (valN_lit _ _ _ _))))
    (valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _) (x _ "cm")) h17
  have initRec := eq_of_holds _ _ _ _ _ _ _ (x _ "initRec")
    (valN_mul _ _ _ _ _ _ _ (x _ "cm") (valN_mul _ _ _ _ _ _ _ (valN_lit _ _ _ 2) (x _ "jL"))) h19
  have wr := eq_of_holds _ _ _ _ _ _ _ (x _ "windowRecords")
    (valN_mul _ _ _ _ _ _ _ (valN_mul _ _ _ _ _ _ _ (valN_lit _ _ _ 2) (x _ "numWinMul"))
      (x _ "stepRec")) h20
  have rb := eq_of_holds _ _ _ _ _ _ _ (x _ "readBase")
    (valN_add _ _ _ _ _ _ _ (valN_mul _ _ _ _ _ _ _ (valN_lit _ _ _ 2) (x _ "initRec"))
      (valN_mul _ _ _ _ _ _ _ (x _ "numMults") (x _ "windowRecords"))) h21
  have recS := eq_of_holds _ _ _ _ _ _ _ (x _ "recSlots")
    (valN_add _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (x _ "readBase") (x _ "nA")) (x _ "ehL")) h22
  have xa := le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (x _ "expWire") (x _ "wExp"))
    (x _ "aBase") l1
  have ab := le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (x _ "aBase") (x _ "jL"))
    (x _ "bBase") l2
  have bc := le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (x _ "bBase") (x _ "jL"))
    (x _ "cBase") l3
  have tc := eq_of_holds _ _ _ _ _ _ _ (x _ "tBase")
    (valN_sub _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (x _ "cBase") (x _ "jL")) (valN_lit _ _ _ _)
      (by omega)) l4
  have fit := le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _
    (valN_add _ _ _ _ _ _ _ (x _ "tBase") (x _ "bits")) (x _ "recSlots")) (x _ "dim") l5
  have odd := eq_of_holds _ _ _ _ _ _ _
    (valN_mod _ _ _ _ _ _ _ (x _ "N") (valN_lit _ _ _ 2) (by decide)) (valN_lit _ _ _ _) r1
  have Nbits := lt_of_holds _ _ _ _ _ _ _ (x _ "N")
    (valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _) (x _ "bits")) r2
  have g1 := lt_of_holds _ _ _ _ _ _ _ (valN_lit _ _ _ _) (x _ "g") r3
  have gN := lt_of_holds _ _ _ _ _ _ _ (x _ "g") (x _ "N") r4
  have ginv' := eq_of_holds _ _ _ _ _ _ _
    (valN_mod _ _ _ _ _ _ _ (valN_mul _ _ _ _ _ _ _ (x _ "g") (x _ "gInv")) (x _ "N")
      (by omega)) (valN_lit _ _ _ _) r7
  have ginv : v "g" * v "gInv" % v "N" = 1 % v "N" := by
    rw [ginv', Nat.mod_eq_of_lt (by omega)]
  have ehL1 := le_of_holds _ _ _ _ _ _ _ (valN_lit _ _ _ _) (x _ "ehL") r8
  have ehM2 := le_of_holds _ _ _ _ _ _ _ (valN_lit _ _ _ _) (x _ "ehM") r9
  have ehD := lt_of_holds _ _ _ _ _ _ _ (x _ "ehD")
    (valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _) (x _ "ehM")) r10
  have nA5 := le_of_holds _ _ _ _ _ _ _ (valN_lit _ _ _ _) (x _ "nA") r11
  have ehA := lt_of_holds _ _ _ _ _ _ _ (valN_lit _ _ _ _) (x _ "ehA") r12
  have ehR0 := lt_of_holds _ _ _ _ _ _ _ (valN_lit _ _ _ _) (x _ "ehR0") r13
  have ehR0M := le_of_holds _ _ _ _ _ _ _ (x _ "ehR0")
    (valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _) (x _ "ehM")) r14
  have guard := HoareSuccessRequires.period_guard_of_clause geDefs (F + 6) c (v "nA") (v "ehD")
    (v "ehL") (v "g") (v "N") (hv _) (hv _) (hv _) (hv _) (hv _) (by omega) r15
  have hfields : SProp'.holds GEFullStatePilot.newDefs (F + 4 + 2) c GERunway.factorFieldsO :=
    ⟨f1, f2, f3, f4, f5, f6, f7, trivial⟩
  have factors := GERunway.factorization_of_fieldsO (F + 4) (v "ehD") (v "ehM") (v "N") c
    (hv _) (hv _) (hv _) hfields
  obtain ⟨-, -, -, -, hoffN⟩ := GERunway.offset_facts _ _ (v "ehD") (v "ehM") (v "N") factors.1
    factors.2.1 factors.2.2.2.1 odd factors.2.2.2.2
  have table := GERunway.table_of_clause_at F c v hv T hT "bits" "jL" (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
    (by rw [show 2 * v "nA" - (v "nA" + v "ehL") = v "ehM" by omega]; exact hoffN) t1
  exact ⟨bits, wE, wM, cm0, cmb, jL, ts, ehM, ehL, nA, nM, nWc, nFE, budget, initRec, wr, rb, recS,
    xa, ab, bc, tc, fit, odd, Nbits, g1, gN, ginv, ehL1, ehM2, ehD, nA5, ehA, ehR0, ehR0M, guard,
    ⟨_, _, factors⟩, fun m hm pass hp k hk a ha ↦ table m pass k a hm hp hk ha⟩

#verify_clean jc_req_of_requires

end FormalRV.Audit.Jacinto2026.Driver
