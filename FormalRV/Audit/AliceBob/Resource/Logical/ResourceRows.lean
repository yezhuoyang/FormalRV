import FormalRV.Audit.AliceBob.Resource.Logical.ToffoliCount
import FormalRV.Audit.AliceBob.Semantic.Top.TopRow
import FormalRV.Audit.AliceBob.Semantic.Approx.ReqRow
import FormalRV.Audit.AliceBob.Semantic.OnePrime.ReqRow
import FormalRV.Audit.AliceBob.Semantic.Unreduce.UnreduceCoherent
import FormalRV.QParamSpec.Congr.DefEnvCongr

/-!
# The parsed `resource` rows of the Alice & Bob program

`ToffoliCount` prices the parsed calls of the program's five gadgets and the parsed program to
ledgers. This module reads the `resource` clauses of their six rows off `AliceBob.prog`
(`abReduce_resource_is_the_parse`, …, `alicebob_resource_is_the_parse`), evaluates every entry in
the program's own `define` table `abDefs`, and shows that it is the ledger's field
(`abReduce_R_count_parsed`, `abUnreduce_R_count_parsed`, `abOnePrime_R_count_parsed`,
`abPrimes_R_count_parsed`, `abApproxModexp_R_count_parsed`, `alicebob_R_count_parsed`). With the
pricing of `ToffoliCount` each row's resource column holds of the elaborated call or program
(`…_R_count_parsed_holds`), and the program's holds at the paper's point, in the context at which
`Semantic/Validation` proves the row's `requires` (`alicebob_row_at_paper_point`).

The rows of `abOnePrime`, `abPrimes`, `abApproxModexp` and `alicebob` state `toffoli`, `t` and
`rot`; those of `abReduce` and `abUnreduce` state `meas` and `clifford` as well. The `define`s of
`Gidney2025.prog` that the entries call evaluate in `abDefs` as in Gidney2025's table `gDefs`
(`g25_evalF`, by `evalF_defEnv_congr`), where Gidney2025's value lemmas evaluate them. The module
follows the statement forms of Gidney2025's `Gadgets/Adders`, `Gadgets/Approx` and
`Gadgets/Program` (`…_resource_is_the_parse`, `…_R_count_parsed`, `…_R_count_parsed_holds`).

These are statements about operation counts of the logical source as written. They are not a
count of the magic states a compiled schedule consumes, nor a physical estimate. No `sorry`, no
`axiom`, no `native_decide`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.AliceBob.ResourceCount

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisCostAlgebra (cost_add_eq)
open FormalRV.Audit.Gidney2025.ResourceProof
open FormalRV.Audit.AliceBob.Semantic
open FormalRV.Audit.AliceBob.Semantic.Reduce (reduceRow)
open FormalRV.Audit.AliceBob.Semantic.Unreduce (unreduceRow)
open FormalRV.Audit.AliceBob.Semantic.OnePrime (abrow)
open FormalRV.Audit.AliceBob.Semantic.Primes (abprow)
open FormalRV.Audit.AliceBob.Semantic.Approx (abarow)
open FormalRV.Audit.AliceBob.Semantic.Top (abProgC abtrow)

/-! ## The program's `define` table -/

qparmspec_defs abDefs from "FormalRV/Audit/AliceBob/AliceBob.prog"

/-- The table holds Gidney2025's 145 `define`s and the three of this program. -/
theorem abDefs_count : abDefs.length = 148 ∧ gDefs.length = 145 := ⟨rfl, rfl⟩

/-- The `define`s of `Gidney2025.prog` that the rows of this program's gadgets read, with the
`define`s those call. -/
def g25DefNames : List String :=
  ["toffLk", "toffVent", "toffL1", "toffL3Step", "toffL3", "toffL4Step", "toffL4", "toffU3Step",
    "toffU3", "toffTail", "toffQft", "bit", "popCountBelow", "cliffAddConstNC", "cliffCondAdd",
    "cliffL2Step", "cliffU2Step"]

theorem g25Defs_agree : DefAgreeOn abDefs gDefs g25DefNames := by
  intro nm hn
  simp only [g25DefNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> rfl

theorem g25Defs_closed : DefClosedOn abDefs g25DefNames := by
  intro nm hn d hd x hx
  simp only [g25DefNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  all_goals
    unfold abDefs at hd
    simp at hd
    subst d
    simp_all [SExpr.appsOf, g25DefNames] <;> tauto

/-- An expression that calls only those `define`s evaluates in this program's table as in
Gidney2025's. -/
theorem g25_evalF (F : Nat) (c : Ctx) (e : SExpr) (he : CallsWithin g25DefNames e) :
    SExpr.evalF abDefs F c e = SExpr.evalF gDefs F c e :=
  evalF_defEnv_congr abDefs gDefs g25DefNames g25Defs_agree g25Defs_closed F e he c

/-! ## The program's own `define`s, off the parse -/

theorem abToffReduce_lookup :
    ∃ d : Defn, abDefs.find? (fun p => p.1 == "abToffReduce") = some ("abToffReduce", d)
      ∧ d.params = ["DW", "clW"]
      ∧ d.body =
          SExpr.mul (SExpr.sub (.var "DW") (.var "clW"))
            (SExpr.sub (SExpr.mul (.lit 2) (.var "clW")) (.lit 1)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem abToffOnePrime_lookup :
    ∃ d : Defn, abDefs.find? (fun p => p.1 == "abToffOnePrime") = some ("abToffOnePrime", d)
      ∧ d.params = []
      ∧ d.body =
          SExpr.add
            (SExpr.add
              (SExpr.add
                (SExpr.add
                  (SExpr.app "toffL1" [.var "W1", .var "w1", .var "D"])
                  (SExpr.mul (.lit 2) (SExpr.app "abToffReduce" [.var "D", .var "cl"])))
                (SExpr.app "toffL3" [.var "w3", .var "W3a", .var "W3b", .var "ell"]))
              (SExpr.app "toffL4" [.var "w4", .var "W4", .var "f"]))
            (SExpr.app "toffU3" [.var "w3", .var "W3a", .var "W3b", .var "ell"]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem abToffApprox_lookup :
    ∃ d : Defn, abDefs.find? (fun p => p.1 == "abToffApprox") = some ("abToffApprox", d)
      ∧ d.params = ["nP"]
      ∧ d.body =
          SExpr.add
            (SExpr.mul (.var "nP") (SExpr.app "abToffOnePrime" []))
            (SExpr.app "toffTail" [SExpr.mul (.var "nP") (.var "primeStride")]) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ## The contexts and the bounds -/

/-- The context reads the values `v` at the program's parameters. -/
def CtxReads (c : Ctx) (v : String → Nat) : Prop :=
  ∀ s ∈ paramNames, c.lookupVar s = ((v s : ℕ) : ℂ)

/-- Binding a name that is not a parameter leaves the parameters' values. -/
theorem CtxReads.bind {c : Ctx} {v : String → Nat} (h : CtxReads c v) (b : String) (x : ℂ)
    (hb : b ∉ paramNames := by decide) : CtxReads { c with vars := (b, x) :: c.vars } v := by
  intro s hs
  have hne : (b == s) = false := by
    rw [beq_eq_false_iff_ne]; rintro rfl; exact hb hs
  rw [← h s hs]
  simp [Ctx.lookupVar, List.find?, hne]

/-- The bounds under which the rows are read. Each is a clause of the `requires` of the program
`alicebob` (`2 ≤ cl`, `cl ≤ D`, `2 ≤ W3a`, `2 ≤ w1`, `2 ≤ w4`, `1 ≤ f`, `1 ≤ mx`, `1 ≤ my`,
`2 ≤ gradBits`) or follows from one (`1 ≤ w3` from `2 ≤ w3`, `1 ≤ ell` from `2 ≤ ell`). -/
structure RowBounds (v : String → Nat) : Prop where
  w1 : 2 ≤ v "w1"
  cl : 2 ≤ v "cl"
  clD : v "cl" ≤ v "D"
  w3 : 1 ≤ v "w3"
  W3a : 2 ≤ v "W3a"
  ell : 1 ≤ v "ell"
  w4 : 2 ≤ v "w4"
  f : 1 ≤ v "f"
  mx : 1 ≤ v "mx"
  my : 1 ≤ v "my"
  gradBits : 2 ≤ v "gradBits"

theorem RowBounds.D {v : String → Nat} (h : RowBounds v) : 2 ≤ v "D" := h.cl.trans h.clD

/-! ## The values of the `define`s -/

/-- `abToffReduce(D, cl)` at arguments with `1 ≤ cl ≤ D`. -/
theorem abToffReduce_app_value (F : Nat) (c : Ctx) (DE clE : SExpr) (Dv clv : Nat)
    (hD : SExpr.evalF abDefs F c DE = ((Dv : ℕ) : ℂ))
    (hcl : SExpr.evalF abDefs F c clE = ((clv : ℕ) : ℂ))
    (hclD : clv ≤ Dv) (hcl1 : 1 ≤ clv) :
    SExpr.evalF abDefs (F + 1) c (SExpr.app "abToffReduce" [DE, clE])
      = ((abToffReduceN Dv clv : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := abToffReduce_lookup
  rw [evalF_app_any abDefs F c "abToffReduce" "abToffReduce" [DE, clE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["DW", "clW"].zip ([DE, clE].map (fun a => SExpr.evalF abDefs F c a))) ++ c.vars } with hc1
  have hD' : c1.lookupVar "DW" = ((Dv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hD]
  have hcl' : c1.lookupVar "clW" = ((clv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hcl]
  exact evalF_mul_nat abDefs F c1 _ _ _ _
    (evalF_sub_nat abDefs F c1 _ _ Dv clv hclD (by rw [evalF_var_any, hD'])
      (by rw [evalF_var_any, hcl']))
    (evalF_sub_nat abDefs F c1 _ _ (2 * clv) 1 (by omega)
      (evalF_mul_nat abDefs F c1 _ _ 2 clv (evalF_lit_any _ _ _ _) (by rw [evalF_var_any, hcl']))
      (evalF_lit_any _ _ _ _))

set_option maxHeartbeats 1000000 in
/-- `abToffOnePrime()`: Gidney2025's `toffL1`, `toffL3`, `toffL4` and `toffU3` at the program's
parameters, and twice `abToffReduce(D, cl)`. -/
theorem abToffOnePrime_app_value (F : Nat) (c : Ctx) (v : String → Nat) (hu : CtxReads c v)
    (hD1 : 1 ≤ v "D") (hclD : v "cl" ≤ v "D") (hcl1 : 1 ≤ v "cl") (hWa : 2 ≤ v "W3a")
    (hell : 1 ≤ v "ell") :
    SExpr.evalF abDefs (F + 5) c (SExpr.app "abToffOnePrime" [])
      = ((abToffOnePrimeN v : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := abToffOnePrime_lookup
  rw [show F + 5 = (F + 4) + 1 from rfl,
    evalF_app_any abDefs (F + 4) c "abToffOnePrime" "abToffOnePrime" [] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      ((([] : List String)).zip (([] : List SExpr).map
        (fun a => SExpr.evalF abDefs (F + 4) c a))) ++ c.vars } with hc1
  have hu1 : CtxReads c1 v := hu
  have evG : ∀ (G : Nat) (s : String), s ∈ paramNames →
      SExpr.evalF gDefs G c1 (.var s) = ((v s : ℕ) : ℂ) :=
    fun G s hs => by rw [evalF_var_any, hu1 s hs]
  have evA : ∀ (G : Nat) (s : String), s ∈ paramNames →
      SExpr.evalF abDefs G c1 (.var s) = ((v s : ℕ) : ℂ) :=
    fun G s hs => by rw [evalF_var_any, hu1 s hs]
  have hellG : ∀ (G : Nat), SExpr.evalF gDefs G c1 (.var "ell")
      = (((v "ell" - 1 + 1 : ℕ)) : ℂ) := fun G => by
    rw [evG G "ell" (by decide)]; congr 1; omega
  have e1 : SExpr.evalF abDefs (F + 4) c1 (SExpr.app "toffL1" [.var "W1", .var "w1", .var "D"])
      = ((toffL1N (v "W1") (v "w1") (v "D") : ℕ) : ℂ) := by
    rw [g25_evalF _ _ _ (by simp [CallsWithin, SExpr.appsOf, g25DefNames])]
    exact toffL1_app_value (F + 2) c1 _ _ _ (v "W1") (v "w1") (v "D") (evG _ _ (by decide))
      (evG _ _ (by decide)) (evG _ _ (by decide)) hD1
  have e2 : SExpr.evalF abDefs (F + 4) c1
      (SExpr.mul (.lit 2) (SExpr.app "abToffReduce" [.var "D", .var "cl"]))
      = ((2 * abToffReduceN (v "D") (v "cl") : ℕ) : ℂ) :=
    evalF_mul_nat abDefs (F + 4) c1 _ _ 2 _ (evalF_lit_any _ _ _ _)
      (abToffReduce_app_value (F + 3) c1 _ _ (v "D") (v "cl") (evA _ _ (by decide))
        (evA _ _ (by decide)) hclD hcl1)
  have e3 : SExpr.evalF abDefs (F + 4) c1
      (SExpr.app "toffL3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      = ((toffL3N (v "w3") (v "W3a") (v "W3b") (v "ell") : ℕ) : ℂ) := by
    rw [g25_evalF _ _ _ (by simp [CallsWithin, SExpr.appsOf, g25DefNames]),
      toffL3_app_value (F + 1) c1 _ _ _ _ (v "w3") (v "W3a") (v "W3b") (v "ell" - 1) 0 0
        (fun _ => 0) (evG _ _ (by decide)) (evG _ _ (by decide)) (evG _ _ (by decide))
        (hellG _) hWa, l3Total_toff, show v "ell" - 1 + 1 = v "ell" by omega]
    rfl
  have e4 : SExpr.evalF abDefs (F + 4) c1 (SExpr.app "toffL4" [.var "w4", .var "W4", .var "f"])
      = ((toffL4N (v "w4") (v "W4") (v "f") : ℕ) : ℂ) := by
    rw [g25_evalF _ _ _ (by simp [CallsWithin, SExpr.appsOf, g25DefNames])]
    exact toffL4_app_value F c1 _ _ _ (v "w4") (v "W4") (v "f") (evG _ _ (by decide))
      (evG _ _ (by decide)) (evG _ _ (by decide))
  have e5 : SExpr.evalF abDefs (F + 4) c1
      (SExpr.app "toffU3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      = ((toffU3N (v "w3") (v "W3a") (v "W3b") (v "ell") : ℕ) : ℂ) := by
    rw [g25_evalF _ _ _ (by simp [CallsWithin, SExpr.appsOf, g25DefNames]),
      toffU3_app_value F c1 _ _ _ _ (v "w3") (v "W3a") (v "W3b") (v "ell" - 1) 0 0 0
        (fun _ => 0) (fun _ => 0) (evG _ _ (by decide)) (evG _ _ (by decide))
        (evG _ _ (by decide)) (hellG _) hWa, u3Total_toff_eq,
      show v "ell" - 1 + 1 = v "ell" by omega]
    simp only [toffU3N, toffVentN_two_mul, toffLkN]
  exact evalF_add_nat abDefs (F + 4) c1 _ _ _ _
    (evalF_add_nat abDefs (F + 4) c1 _ _ _ _
      (evalF_add_nat abDefs (F + 4) c1 _ _ _ _
        (evalF_add_nat abDefs (F + 4) c1 _ _ _ _ e1 e2) e3) e4) e5

set_option maxHeartbeats 1000000 in
/-- `abToffApprox(nP)` at an argument with the value of `P`: `P` primes and Gidney2025's
`toffTail`. -/
theorem abToffApprox_app_value (F : Nat) (c : Ctx) (nPE : SExpr) (v : String → Nat)
    (hu : CtxReads c v) (hnP : SExpr.evalF abDefs (F + 5) c nPE = ((v "P" : ℕ) : ℂ))
    (hD1 : 1 ≤ v "D") (hclD : v "cl" ≤ v "D") (hcl1 : 1 ≤ v "cl") (hWa : 2 ≤ v "W3a")
    (hell : 1 ≤ v "ell") :
    SExpr.evalF abDefs (F + 6) c (SExpr.app "abToffApprox" [nPE])
      = ((abToffApproxN v : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := abToffApprox_lookup
  rw [show F + 6 = (F + 5) + 1 from rfl,
    evalF_app_any abDefs (F + 5) c "abToffApprox" "abToffApprox" [nPE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["nP"].zip ([nPE].map (fun a => SExpr.evalF abDefs (F + 5) c a))) ++ c.vars } with hc1
  have hu1 : CtxReads c1 v := hu.bind "nP" _
  have hnP1 : c1.lookupVar "nP" = ((v "P" : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hnP]
  refine evalF_add_nat abDefs (F + 5) c1 _ _ _ _
    (evalF_mul_nat abDefs (F + 5) c1 _ _ (v "P") _ (by rw [evalF_var_any, hnP1])
      (abToffOnePrime_app_value F c1 v hu1 hD1 hclD hcl1 hWa hell)) ?_
  rw [g25_evalF _ _ _ (by simp [CallsWithin, SExpr.appsOf, g25DefNames])]
  exact toffTail_app_value (F + 1) c1 _ (v "W1") (v "w1") (v "D") (hu1 "W1" (by decide))
    (hu1 "w1" (by decide)) (hu1 "D" (by decide)) hD1

/-- `max(0, a - k)` is the truncated difference of two naturals. -/
theorem evalF_max_zero_sub (de : DefEnv) (F : Nat) (c : Ctx) (a : SExpr) (av k : Nat)
    (ha : SExpr.evalF de F c a = ((av : ℕ) : ℂ)) :
    SExpr.evalF de F c (.max (.lit 0) (.sub a (.lit k))) = ((av - k : ℕ) : ℂ) := by
  rw [evalF_max_any, evalF_lit_any, evalF_sub_any, ha, evalF_lit_any]
  by_cases h : k ≤ av
  · have hre : ((0 : ℕ) : ℂ).re ≤ (((av : ℕ) : ℂ) - ((k : ℕ) : ℂ)).re := by
      simp only [Complex.sub_re, Complex.natCast_re, Nat.cast_zero, Complex.zero_re]
      have h3 : ((k : ℕ) : ℝ) ≤ ((av : ℕ) : ℝ) := by exact_mod_cast h
      linarith
    rw [ite_eq_left hre, Nat.cast_sub h]
  · have hre : ¬ ((0 : ℕ) : ℂ).re ≤ (((av : ℕ) : ℂ) - ((k : ℕ) : ℂ)).re := by
      simp only [Complex.sub_re, Complex.natCast_re, Nat.cast_zero, Complex.zero_re, not_le]
      have h3 : ((av : ℕ) : ℝ) < ((k : ℕ) : ℝ) := by exact_mod_cast (by omega : av < k)
      linarith
    rw [ite_eq_right hre, show av - k = 0 from by omega]

/-! ## The rows of the two reductions -/

/-- The context of a reduction's row reads its three formals. -/
structure ReduceCtx (c : Ctx) (Dv clv mdv : Nat) : Prop where
  D : c.lookupVar "D" = ((Dv : ℕ) : ℂ)
  cl : c.lookupVar "cl" = ((clv : ℕ) : ℂ)
  modulus : c.lookupVar "modulus" = ((mdv : ℕ) : ℂ)

/-- The `resource` clause of `abReduce`, off the parse. -/
theorem abReduce_resource_is_the_parse :
    reduceRow.resource =
      [ (ResKey.toffoli, .app "abToffReduce" [.var "D", .var "cl"])
      , (ResKey.t, .mul (.lit 7) (.app "abToffReduce" [.var "D", .var "cl"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "abToffReduce" [.var "D", .var "cl"])
      , (ResKey.clifford,
          .mul (.sub (.var "D") (.var "cl"))
            (.app "cliffL2Step" [.var "cl", .var "cl", .var "modulus"])) ] := rfl

/-- The `resource` clause of `abUnreduce`, off the parse. -/
theorem abUnreduce_resource_is_the_parse :
    unreduceRow.resource =
      [ (ResKey.toffoli, .app "abToffReduce" [.var "D", .var "cl"])
      , (ResKey.t, .mul (.lit 7) (.app "abToffReduce" [.var "D", .var "cl"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "abToffReduce" [.var "D", .var "cl"])
      , (ResKey.clifford,
          .mul (.sub (.var "D") (.var "cl"))
            (.app "cliffU2Step" [.var "cl", .var "cl", .var "modulus"])) ] := rfl

set_option maxHeartbeats 1000000 in
/-- **The row of `abReduce` holds of its ledger**: all five entries, under the row's own
`2 ≤ cl`, `cl ≤ D` and `modulus < 2^cl`. -/
theorem abReduce_R_count_parsed (c : Ctx) (Dv clv mdv : Nat) (hc : ReduceCtx c Dv clv mdv)
    (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) (hmd : mdv < 2 ^ clv) :
    specCostOK reduceRow abDefs 64 c (abReduceCost Dv clv mdv) := by
  intro key val hmem
  rw [abReduce_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have evA : ∀ (G : Nat), SExpr.evalF abDefs G c (.var "D") = ((Dv : ℕ) : ℂ)
      ∧ SExpr.evalF abDefs G c (.var "cl") = ((clv : ℕ) : ℂ) := fun G =>
    ⟨by rw [evalF_var_any, hc.D], by rw [evalF_var_any, hc.cl]⟩
  have evG : ∀ (G : Nat), SExpr.evalF gDefs G c (.var "cl") = ((clv : ℕ) : ℂ)
      ∧ SExpr.evalF gDefs G c (.var "modulus") = ((mdv : ℕ) : ℂ) := fun G =>
    ⟨by rw [evalF_var_any, hc.cl], by rw [evalF_var_any, hc.modulus]⟩
  have htoff : SExpr.evalF abDefs 64 c (.app "abToffReduce" [.var "D", .var "cl"])
      = (((abReduceCost Dv clv mdv).toff : ℕ) : ℂ) := by
    rw [abReduceCost_toff Dv clv mdv hcl2]
    exact abToffReduce_app_value 63 c _ _ Dv clv (evA 63).1 (evA 63).2 hclD (by omega)
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq htoff
  · refine toI_of_natCast_eq ?_
    rw [evalF_mul_nat abDefs 64 c _ _ 7 _ (evalF_lit_any _ _ _ _) htoff]
    exact congrArg _ (abReduceCost_t Dv clv mdv).symm
  · refine toI_of_natCast_eq ?_
    rw [evalF_lit_any]
    exact congrArg _ (abReduceCost_rot Dv clv mdv).symm
  · exact toI_of_natCast_eq htoff
  · refine toI_of_natCast_eq ?_
    have hstep : SExpr.evalF abDefs 64 c
        (.app "cliffL2Step" [.var "cl", .var "cl", .var "modulus"])
        = (((reduceStepCost clv mdv).cliff : ℕ) : ℂ) := by
      rw [g25_evalF _ _ _ (by simp [CallsWithin, SExpr.appsOf, g25DefNames]),
        cliffL2Step_app_value 60 c _ _ _ clv clv mdv (evG 63).1 (evG 63).1 (evG 63).2 hcl2
          (le_refl _) (by rw [Nat.sub_self, pow_zero, Nat.mul_one]; exact hmd)]
      congr 1
      simp only [reduceStepCost, loop2StepCost, Nat.sub_self, pow_zero, Nat.mul_one]
      omega
    exact evalF_mul_nat abDefs 64 c _ _ _ _
      (evalF_sub_nat abDefs 64 c _ _ Dv clv hclD (evA 64).1 (evA 64).2) hstep

set_option maxHeartbeats 1000000 in
/-- **The row of `abUnreduce` holds of its ledger**: all five entries, under the row's own
`2 ≤ cl`, `cl ≤ D` and `modulus < 2^cl`. -/
theorem abUnreduce_R_count_parsed (c : Ctx) (Dv clv mdv : Nat) (hc : ReduceCtx c Dv clv mdv)
    (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) (hmd : mdv < 2 ^ clv) :
    specCostOK unreduceRow abDefs 64 c (abUnreduceCost Dv clv mdv) := by
  intro key val hmem
  rw [abUnreduce_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have evA : ∀ (G : Nat), SExpr.evalF abDefs G c (.var "D") = ((Dv : ℕ) : ℂ)
      ∧ SExpr.evalF abDefs G c (.var "cl") = ((clv : ℕ) : ℂ) := fun G =>
    ⟨by rw [evalF_var_any, hc.D], by rw [evalF_var_any, hc.cl]⟩
  have evG : ∀ (G : Nat), SExpr.evalF gDefs G c (.var "cl") = ((clv : ℕ) : ℂ)
      ∧ SExpr.evalF gDefs G c (.var "modulus") = ((mdv : ℕ) : ℂ) := fun G =>
    ⟨by rw [evalF_var_any, hc.cl], by rw [evalF_var_any, hc.modulus]⟩
  have htoff : SExpr.evalF abDefs 64 c (.app "abToffReduce" [.var "D", .var "cl"])
      = (((abUnreduceCost Dv clv mdv).toff : ℕ) : ℂ) := by
    rw [abUnreduceCost_toff Dv clv mdv hcl2]
    exact abToffReduce_app_value 63 c _ _ Dv clv (evA 63).1 (evA 63).2 hclD (by omega)
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq htoff
  · refine toI_of_natCast_eq ?_
    rw [evalF_mul_nat abDefs 64 c _ _ 7 _ (evalF_lit_any _ _ _ _) htoff]
    exact congrArg _ (abUnreduceCost_t Dv clv mdv).symm
  · refine toI_of_natCast_eq ?_
    rw [evalF_lit_any]
    exact congrArg _ (abUnreduceCost_rot Dv clv mdv).symm
  · exact toI_of_natCast_eq htoff
  · refine toI_of_natCast_eq ?_
    have hstep : SExpr.evalF abDefs 64 c
        (.app "cliffU2Step" [.var "cl", .var "cl", .var "modulus"])
        = (((unreduceStepCost clv mdv).cliff : ℕ) : ℂ) := by
      rw [g25_evalF _ _ _ (by simp [CallsWithin, SExpr.appsOf, g25DefNames]),
        cliffU2Step_app_value 60 c _ _ _ clv clv mdv (evG 63).1 (evG 63).1 (evG 63).2 hcl2
          (le_refl _) (by rw [Nat.sub_self, pow_zero, Nat.mul_one]; exact hmd)]
      congr 1
      simp only [unreduceStepCost, loop2StepCost, Nat.sub_self, pow_zero, Nat.mul_one]
      omega
    exact evalF_mul_nat abDefs 64 c _ _ _ _
      (evalF_sub_nat abDefs 64 c _ _ Dv clv hclD (evA 64).1 (evA 64).2) hstep

/-- **The resource column of `abReduce` holds of the elaborated call.** -/
theorem abReduce_R_count_parsed_holds {aenv : ArrEnv} (env : VarEnv) (off : Nat)
    (DE clE mdE dbE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (c : Ctx) (Dv clv mdv : Nat)
    (hDE : DE.eval env aenv = Dv) (hclE : clE.eval env aenv = clv)
    (hmdE : mdE.eval env aenv = mdv) (hc : ReduceCtx c Dv clv mdv)
    (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) (hmd : mdv < 2 ^ clv) :
    SpecCost env aenv
      (elabAt abGadgets aenv (off + 25) env (Circ.call "abReduce" [DE, clE, mdE, dbE, cbE] m))
      reduceRow abDefs 64 c :=
  SpecCost.intro
    (abReduce_elab_cost env env off DE clE mdE dbE cbE m hm Dv clv mdv hDE hclE hmdE hcl2)
    (abReduce_R_count_parsed c Dv clv mdv hc hcl2 hclD hmd)

/-- **The resource column of `abUnreduce` holds of the elaborated call.** -/
theorem abUnreduce_R_count_parsed_holds {aenv : ArrEnv} (env : VarEnv) (off : Nat)
    (DE clE mdE dbE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (c : Ctx) (Dv clv mdv : Nat)
    (hDE : DE.eval env aenv = Dv) (hclE : clE.eval env aenv = clv)
    (hmdE : mdE.eval env aenv = mdv) (hc : ReduceCtx c Dv clv mdv)
    (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) (hmd : mdv < 2 ^ clv) :
    SpecCost env aenv
      (elabAt abGadgets aenv (off + 25) env (Circ.call "abUnreduce" [DE, clE, mdE, dbE, cbE] m))
      unreduceRow abDefs 64 c :=
  SpecCost.intro
    (abUnreduce_elab_cost env env off DE clE mdE dbE cbE m hm Dv clv mdv hDE hclE hmdE hcl2)
    (abUnreduce_R_count_parsed c Dv clv mdv hc hcl2 hclD hmd)

/-! ## The rows of one prime, of the primes and of the approximate modular exponentiation -/

/-- The `resource` clause of `abOnePrime`, off the parse. -/
theorem abOnePrime_resource_is_the_parse :
    abrow.resource =
      [ (ResKey.toffoli, .app "abToffOnePrime" [])
      , (ResKey.t, .mul (.lit 7) (.app "abToffOnePrime" []))
      , (ResKey.rot, .lit 0) ] := rfl

/-- The `resource` clause of `abPrimes`, off the parse. -/
theorem abPrimes_resource_is_the_parse :
    abprow.resource =
      [ (ResKey.toffoli, .mul (.var "P") (.app "abToffOnePrime" []))
      , (ResKey.t, .mul (.mul (.lit 7) (.var "P")) (.app "abToffOnePrime" []))
      , (ResKey.rot, .lit 0) ] := rfl

/-- The `resource` clause of `abApproxModexp`, off the parse. -/
theorem abApproxModexp_resource_is_the_parse :
    abarow.resource =
      [ (ResKey.toffoli, .app "abToffApprox" [.var "P"])
      , (ResKey.t, .mul (.lit 7) (.app "abToffApprox" [.var "P"]))
      , (ResKey.rot, .lit 0) ] := rfl

/-- **The row of `abOnePrime` holds of its ledger.** -/
theorem abOnePrime_R_count_parsed (c : Ctx) (v : String → Nat) (tanf tbar : Nat → Nat)
    (iv pm1v pmodv : Nat) (hc : CtxReads c v) (hb : RowBounds v) :
    specCostOK abrow abDefs 64 c (abOnePrimeCost v tanf tbar iv pm1v pmodv) := by
  intro key val hmem
  rw [abOnePrime_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have hD1 : 1 ≤ v "D" := by have := hb.D; omega
  have htoff : SExpr.evalF abDefs 64 c (.app "abToffOnePrime" [])
      = (((abOnePrimeCost v tanf tbar iv pm1v pmodv).toff : ℕ) : ℂ) := by
    rw [abOnePrimeCost_toff v tanf tbar iv pm1v pmodv hD1 hb.cl hb.ell hb.f]
    exact abToffOnePrime_app_value 59 c v hc hD1 hb.clD (by have := hb.cl; omega) hb.W3a hb.ell
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq htoff
  · refine toI_of_natCast_eq ?_
    rw [evalF_mul_nat abDefs 64 c _ _ 7 _ (evalF_lit_any _ _ _ _) htoff]
    exact congrArg _ (abOnePrimeCost_t v tanf tbar iv pm1v pmodv).symm
  · refine toI_of_natCast_eq ?_
    rw [evalF_lit_any]
    exact congrArg _ (abOnePrimeCost_rot v tanf tbar iv pm1v pmodv).symm

/-- **The row of `abPrimes` holds of its ledger.** -/
theorem abPrimes_R_count_parsed (c : Ctx) (v : String → Nat) (tanf tbar pm1 pmod : Nat → Nat)
    (hc : CtxReads c v) (hb : RowBounds v) :
    specCostOK abprow abDefs 64 c (abPrimesCost v tanf tbar pm1 pmod) := by
  intro key val hmem
  rw [abPrimes_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have hD1 : 1 ≤ v "D" := by have := hb.D; omega
  have hP : SExpr.evalF abDefs 64 c (.var "P") = ((v "P" : ℕ) : ℂ) := by
    rw [evalF_var_any, hc "P" (by decide)]
  have hone : SExpr.evalF abDefs 64 c (.app "abToffOnePrime" []) = ((abToffOnePrimeN v : ℕ) : ℂ) :=
    abToffOnePrime_app_value 59 c v hc hD1 hb.clD (by have := hb.cl; omega) hb.W3a hb.ell
  have htoffN : (abPrimesCost v tanf tbar pm1 pmod).toff = v "P" * abToffOnePrimeN v :=
    abPrimesCost_toff v tanf tbar pm1 pmod hD1 hb.cl hb.ell hb.f
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · refine toI_of_natCast_eq ?_
    rw [evalF_mul_nat abDefs 64 c _ _ _ _ hP hone, htoffN]
  · refine toI_of_natCast_eq ?_
    rw [evalF_mul_nat abDefs 64 c _ _ _ _
      (evalF_mul_nat abDefs 64 c _ _ 7 _ (evalF_lit_any _ _ _ _) hP) hone, abPrimesCost_t, htoffN,
      Nat.mul_assoc]
  · refine toI_of_natCast_eq ?_
    rw [evalF_lit_any]
    exact congrArg _ (abPrimesCost_rot v tanf tbar pm1 pmod).symm

/-- **The row of `abApproxModexp` holds of its ledger.** -/
theorem abApproxModexp_R_count_parsed (c : Ctx) (v : String → Nat)
    (tanf tbar pm1 pmod : Nat → Nat) (hc : CtxReads c v) (hb : RowBounds v) :
    specCostOK abarow abDefs 64 c (abApproxCost v tanf tbar pm1 pmod) := by
  intro key val hmem
  rw [abApproxModexp_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have hD1 : 1 ≤ v "D" := by have := hb.D; omega
  have htoff : SExpr.evalF abDefs 64 c (.app "abToffApprox" [.var "P"])
      = (((abApproxCost v tanf tbar pm1 pmod).toff : ℕ) : ℂ) := by
    rw [abApproxCost_toff v tanf tbar pm1 pmod hD1 hb.cl hb.ell hb.f]
    exact abToffApprox_app_value 58 c _ v hc (by rw [evalF_var_any, hc "P" (by decide)]) hD1
      hb.clD (by have := hb.cl; omega) hb.W3a hb.ell
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq htoff
  · refine toI_of_natCast_eq ?_
    rw [evalF_mul_nat abDefs 64 c _ _ 7 _ (evalF_lit_any _ _ _ _) htoff]
    exact congrArg _ (abApproxCost_t v tanf tbar pm1 pmod).symm
  · refine toI_of_natCast_eq ?_
    rw [evalF_lit_any]
    exact congrArg _ (abApproxCost_rot v tanf tbar pm1 pmod).symm

/-- **The resource column of `abOnePrime` holds of the elaborated call.** -/
theorem abOnePrime_R_count_parsed_holds {aenv : ArrEnv} (env : VarEnv) (off : Nat)
    (v : String → Nat) (tanf tbar : Nat → Nat) (iE cbE : GExpr) (mm : MapExpr)
    (hm : mm.isId = true) (c : Ctx) (iv pm1v pmodv : Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hv : Reads env aenv v) (hi : iE.eval env aenv = iv)
    (hpm1 : (GExpr.idx "Pm1" iE).eval env aenv = pm1v)
    (hpmod : (GExpr.idx "Pmod" iE).eval env aenv = pmodv)
    (hc : CtxReads c v) (hb : RowBounds v) :
    SpecCost env aenv
      (elabAt abGadgets aenv (off + 59) env (Circ.call "abOnePrime" [iE, cbE] mm))
      abrow abDefs 64 c :=
  SpecCost.intro
    (abOnePrime_elab_cost env env off v tanf tbar iE cbE mm hm iv pm1v pmodv hanf hbar hv hi hpm1
      hpmod (by have := hb.w1; omega) hb.D hb.cl hb.w3 hb.ell hb.w4 hb.f)
    (abOnePrime_R_count_parsed c v tanf tbar iv pm1v pmodv hc hb)

/-- **The resource column of `abPrimes` holds of the elaborated call.** -/
theorem abPrimes_R_count_parsed_holds {aenv : ArrEnv} (env : VarEnv) (off : Nat)
    (v : String → Nat) (tanf tbar pm1 pmod : Nat → Nat) (cbE : GExpr) (mm : MapExpr)
    (hm : mm.isId = true) (c : Ctx)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hv : Reads env aenv v)
    (hPm1 : ∀ k, k < v "P" → (GExpr.idx "Pm1" (GExpr.lit k)).eval env aenv = pm1 k)
    (hPmod : ∀ k, k < v "P" → (GExpr.idx "Pmod" (GExpr.lit k)).eval env aenv = pmod k)
    (hc : CtxReads c v) (hb : RowBounds v) :
    SpecCost env aenv (elabAt abGadgets aenv (off + 61) env (Circ.call "abPrimes" [cbE] mm))
      abprow abDefs 64 c :=
  SpecCost.intro
    (abPrimes_elab_cost env env off v tanf tbar pm1 pmod cbE mm hm hanf hbar hv hPm1 hPmod
      (by have := hb.w1; omega) hb.D hb.cl hb.w3 hb.ell hb.w4 hb.f)
    (abPrimes_R_count_parsed c v tanf tbar pm1 pmod hc hb)

/-- **The resource column of `abApproxModexp` holds of the elaborated call.** -/
theorem abApproxModexp_R_count_parsed_holds {aenv : ArrEnv} (env : VarEnv) (off : Nat)
    (v : String → Nat) (tanf tbar pm1 pmod : Nat → Nat) (cbE : GExpr) (mm : MapExpr)
    (hm : mm.isId = true) (c : Ctx)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hv : Reads env aenv v)
    (hPm1 : ∀ k, k < v "P" → (GExpr.idx "Pm1" (GExpr.lit k)).eval env aenv = pm1 k)
    (hPmod : ∀ k, k < v "P" → (GExpr.idx "Pmod" (GExpr.lit k)).eval env aenv = pmod k)
    (hc : CtxReads c v) (hb : RowBounds v) :
    SpecCost env aenv
      (elabAt abGadgets aenv (off + 64) env (Circ.call "abApproxModexp" [cbE] mm))
      abarow abDefs 64 c :=
  SpecCost.intro
    (abApproxModexp_elab_cost env env off v tanf tbar pm1 pmod cbE mm hm hanf hbar hv hPm1 hPmod
      hb.w1 hb.D hb.cl hb.w3 hb.ell hb.w4 hb.f)
    (abApproxModexp_R_count_parsed c v tanf tbar pm1 pmod hc hb)

/-! ## The row of the program -/

/-- The `resource` clause of the program `alicebob`, off the parse. -/
theorem alicebob_resource_is_the_parse :
    abtrow.resource =
      [ (ResKey.toffoli,
          .add (.add (.app "abToffApprox" [.var "P"])
                     (.app "toffQft" [.var "mx", .var "gradBits"]))
               (.app "toffQft" [.var "my", .var "gradBits"]))
      , (ResKey.t,
          .add (.mul (.lit 7)
                 (.add (.add (.app "abToffApprox" [.var "P"])
                             (.app "toffQft" [.var "mx", .var "gradBits"]))
                       (.app "toffQft" [.var "my", .var "gradBits"])))
               (.iteCmp CmpOp.le (.lit 3) (.var "gradBits") (.lit 1) (.lit 0)))
      , (ResKey.rot, .max (.lit 0) (.sub (.var "gradBits") (.lit 3))) ] := rfl

set_option maxHeartbeats 1000000 in
/-- **The row of the program holds of its ledger**: the three entries `toffoli`, `t` and `rot`
of the parsed `resource` clause, evaluated in the program's `define` table, are the fields of
`abTopCost`. -/
theorem alicebob_R_count_parsed (c : Ctx) (v : String → Nat) (tanf tbar pm1 pmod : Nat → Nat)
    (hc : CtxReads c v) (hb : RowBounds v) :
    specCostOK abtrow abDefs 64 c (abTopCost v tanf tbar pm1 pmod) := by
  intro key val hmem
  rw [alicebob_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have hD1 : 1 ≤ v "D" := by have := hb.D; omega
  have hg : c.lookupVar "gradBits" = ((v "gradBits" : ℕ) : ℂ) := hc "gradBits" (by decide)
  have evG : ∀ (G : Nat) (s : String), s ∈ paramNames →
      SExpr.evalF gDefs G c (.var s) = ((v s : ℕ) : ℂ) :=
    fun G s hs => by rw [evalF_var_any, hc s hs]
  have hA : SExpr.evalF abDefs 64 c (.app "abToffApprox" [.var "P"])
      = ((abToffApproxN v : ℕ) : ℂ) :=
    abToffApprox_app_value 58 c _ v hc (by rw [evalF_var_any, hc "P" (by decide)]) hD1
      hb.clD (by have := hb.cl; omega) hb.W3a hb.ell
  have hQx : SExpr.evalF abDefs 64 c (.app "toffQft" [.var "mx", .var "gradBits"])
      = ((toffQftN (v "mx") (v "gradBits") : ℕ) : ℂ) := by
    rw [g25_evalF _ _ _ (by simp [CallsWithin, SExpr.appsOf, g25DefNames])]
    exact toffQft_app_value 63 c _ _ (v "mx") (v "gradBits") (evG _ _ (by decide))
      (evG _ _ (by decide)) hb.mx (by have := hb.gradBits; omega)
  have hQy : SExpr.evalF abDefs 64 c (.app "toffQft" [.var "my", .var "gradBits"])
      = ((toffQftN (v "my") (v "gradBits") : ℕ) : ℂ) := by
    rw [g25_evalF _ _ _ (by simp [CallsWithin, SExpr.appsOf, g25DefNames])]
    exact toffQft_app_value 63 c _ _ (v "my") (v "gradBits") (evG _ _ (by decide))
      (evG _ _ (by decide)) hb.my (by have := hb.gradBits; omega)
  have htoff : SExpr.evalF abDefs 64 c
      (.add (.add (.app "abToffApprox" [.var "P"]) (.app "toffQft" [.var "mx", .var "gradBits"]))
            (.app "toffQft" [.var "my", .var "gradBits"]))
      = (((abTopCost v tanf tbar pm1 pmod).toff : ℕ) : ℂ) := by
    rw [abTopCost_toff v tanf tbar pm1 pmod hD1 hb.cl hb.ell hb.f hb.gradBits]
    exact evalF_add_nat abDefs 64 c _ _ _ _ (evalF_add_nat abDefs 64 c _ _ _ _ hA hQx) hQy
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq htoff
  · refine toI_of_natCast_eq ?_
    have hite : SExpr.evalF abDefs 64 c
        (.iteCmp CmpOp.le (.lit 3) (.var "gradBits") (.lit 1) (.lit 0))
        = (((if 3 ≤ v "gradBits" then 1 else 0 : ℕ)) : ℂ) := by
      rw [g25_evalF _ _ _ (by simp [CallsWithin, SExpr.appsOf, g25DefNames])]
      exact evalF_gradBits_ite c (v "gradBits") hg
    rw [evalF_add_nat abDefs 64 c _ _ _ _
      (evalF_mul_nat abDefs 64 c _ _ 7 _ (evalF_lit_any _ _ _ _) htoff) hite]
    exact congrArg _ (abTopCost_t v tanf tbar pm1 pmod).symm
  · refine toI_of_natCast_eq ?_
    rw [evalF_max_zero_sub abDefs 64 c _ (v "gradBits") 3 (by rw [evalF_var_any, hg]),
      abTopCost_rot]

/-- **The resource column of the program holds of the elaborated program**: the parsed program
`abProgC`, elaborated in the program's gadget table, prices, and its price is the parsed
`resource` clause of the row of `alicebob` on `toffoli`, `t` and `rot`, at every parameter
point within the bounds. -/
theorem alicebob_R_count_parsed_holds {aenv : ArrEnv} (env : VarEnv) (off : Nat)
    (v : String → Nat) (tanf tbar pm1 pmod : Nat → Nat) (c : Ctx)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hv : Reads env aenv v)
    (hPm1 : ∀ k, k < v "P" → (GExpr.idx "Pm1" (GExpr.lit k)).eval env aenv = pm1 k)
    (hPmod : ∀ k, k < v "P" → (GExpr.idx "Pmod" (GExpr.lit k)).eval env aenv = pmod k)
    (hc : CtxReads c v) (hb : RowBounds v) :
    SpecCost env aenv (elabAt abGadgets aenv (off + 66) env abProgC) abtrow abDefs 64 c :=
  SpecCost.intro
    (alicebob_elab_cost env env off v tanf tbar pm1 pmod hanf hbar hv hPm1 hPmod
      hb.w1 hb.D hb.cl hb.w3 hb.ell hb.w4 hb.f hb.gradBits)
    (alicebob_R_count_parsed c v tanf tbar pm1 pmod hc hb)

/-! ## The paper's point -/

/-- The paper's point is within the bounds. -/
theorem RowBounds.of_paperPoint {v : String → Nat} (hp : PaperPoint v) : RowBounds v := by
  obtain ⟨-, -, h3, h4, h5, h6, h7, -, h9, h10, -, h12, h13, h14, h15⟩ := hp
  constructor <;> omega

open FormalRV.Audit.AliceBob.Semantic.Validation in
/-- **The resource column of the program holds at the paper's point**: at the environment
`params` and the arrays `aenvS` of `Semantic/Validation`, and in the context `pctx` at which
that validation proves the row's `requires`. -/
theorem alicebob_row_at_paper_point (off : Nat) :
    SpecCost params aenvS (elabAt abGadgets aenvS (off + 66) params abProgC) abtrow abDefs 64
      pctx :=
  alicebob_R_count_parsed_holds params off uS tanfR tbarR (fun k => prR k - 1) prR pctx rfl rfl
    (fun s _ => params_values s) (fun _ _ => rfl) (fun _ _ => rfl) (fun s _ => pctx_values s)
    (RowBounds.of_paperPoint uS_paperPoint)

#verify_clean g25Defs_agree
#verify_clean g25Defs_closed
#verify_clean g25_evalF
#verify_clean abToffReduce_app_value
#verify_clean abToffOnePrime_app_value
#verify_clean abToffApprox_app_value
#verify_clean abReduce_resource_is_the_parse
#verify_clean abUnreduce_resource_is_the_parse
#verify_clean abOnePrime_resource_is_the_parse
#verify_clean abPrimes_resource_is_the_parse
#verify_clean abApproxModexp_resource_is_the_parse
#verify_clean alicebob_resource_is_the_parse
#verify_clean abReduce_R_count_parsed
#verify_clean abUnreduce_R_count_parsed
#verify_clean abOnePrime_R_count_parsed
#verify_clean abPrimes_R_count_parsed
#verify_clean abApproxModexp_R_count_parsed
#verify_clean alicebob_R_count_parsed
#verify_clean abReduce_R_count_parsed_holds
#verify_clean abUnreduce_R_count_parsed_holds
#verify_clean abOnePrime_R_count_parsed_holds
#verify_clean abPrimes_R_count_parsed_holds
#verify_clean abApproxModexp_R_count_parsed_holds
#verify_clean alicebob_R_count_parsed_holds
#verify_clean alicebob_row_at_paper_point

end FormalRV.Audit.AliceBob.ResourceCount
