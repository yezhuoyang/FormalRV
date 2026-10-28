import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Locality.HoareLoop3Layout
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoarePrimeRecordPrefix
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoarePrimeStepAdmission
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Locality.HoareUnloop3RecordSource

/-!
# Storage admission for the gOnePrime to gLoop3 call

This module proves storage admission for the actual `gOnePrime` → `gLoop3` call. The parent source guard
supplies every register and record bound; table admission and coherent state transfer remain separate
obligations. The callee's `modulus` is the context's prime `Pmod[i]`, that is `T.pr i` for the tables `T` the
context carries (`T.At c`). `layout_of_one_prime` derives all fields the loop proof needs at this caller,
`argument_values` evaluates the arguments the parent passes, `modulus_of_one_prime` reads the modulus, and
`layout_of_primes` supplies the layout at every executed prime iteration.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3CallerLayout

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gOnePrimeReq)
open HoareDlogTables (Tables)
open HoarePrimeRecordWidth (widthInt width_app_value)
open HoarePrimeStepAdmission (recordWidth scratchWidth)
open HoareUnloop3RecordSource (forwardBase loopWidth initialWidth outerWidth stepWidth)

def values (T : Tables) (v : String → Nat) : String → Nat
  | "modulus" => T.pr (v "i")
  | "tOff" => v "i" * v "primeStride" + v "offL3c"
  | "recBase" => v "recBase" + v "i" * scratchWidth v
  | "cb" => forwardBase v
  | s => v s

/-- The two repaired source clauses are shared by the program and every
arithmetic parent; they are not extra Lean hypotheses on the caller. -/
def storageClause : SProp' := .and
  (.cmp .le (.mul (.var "W3a") (.var "w3")) (.var "D"))
  (.cmp .le (.add (.var "resBase")
    (.mul (.lit 3) (.mul (.var "W3b") (.var "w3")))) (.var "helpBase"))

theorem storage_of_parents (de : DefEnv) (F : Nat) (c : Ctx) :
    (SProp'.holds de F c ResourceProof.gTopReq.requires →
      SProp'.holds de F c storageClause) ∧
    (SProp'.holds de F c ResourceProof.gApproxReq.requires →
      SProp'.holds de F c storageClause) ∧
    (SProp'.holds de F c ResourceProof.gPrimesReq.requires →
      SProp'.holds de F c storageClause) ∧
    (SProp'.holds de F c gOnePrimeReq.requires →
      SProp'.holds de F c storageClause) := by
  simp only [ResourceProof.gTopReq, ResourceProof.gApproxReq,
    ResourceProof.gPrimesReq, gOnePrimeReq, storageClause, SProp'.holds]
  tauto

/-- The first four calls fit the prime allocation, including the fourth-loop
record band. All source integer subtractions agree with the natural widths. -/
theorem fourth_prefix_le_width (v : String → Nat)
    (hD : 2 ≤ v "D") (hcl : v "cl" ≤ v "D") (ha : 2 ≤ v "W3a") :
    forwardBase v + loopWidth v + HoareUnloop3RecordSource.fourthWidth v ≤
      v "cb" + recordWidth v :=
  HoarePrimeRecordPrefix.fourth_prefix_le_width v hD hcl ha

/-- The third call's entire local interval is a prefix of the prime allocation.
Subtractions are justified before comparing the natural and source integer widths. -/
theorem forward_prefix_le_width (v : String → Nat)
    (hD : 2 ≤ v "D") (hcl : v "cl" ≤ v "D") (ha : 2 ≤ v "W3a") :
    forwardBase v + loopWidth v ≤ v "cb" + recordWidth v :=
  (Nat.le_add_right _ _).trans (fourth_prefix_le_width v hD hcl ha)

/-- All eighteen fields needed by the complete loop proof follow at this caller.
In particular, the ordinary scratch interval ends before the per-prime persistent
interval, and the copied high windows fit the declared source registers. -/
theorem layout_of_one_prime (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (T : Tables) (hT : T.At c)
    (hr : SProp'.holds gDefs (F + 2) c gOnePrimeReq.requires) :
    HoareLoop3Layout.Layout (values T v) := by
  have hp2 : 2 ≤ T.pr (v "i") := by
    have hm : SProp'.holds gDefs (F + 2) c (.cmp .le (.lit 2) (.app "pAt" [.var "i"])) := by
      unfold gOnePrimeReq at hr
      simp only [SProp'.holds] at hr ⊢
      tauto
    exact le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _)
      (ResourceProof.pAt_app_value F c (.var "i") (v "i") (valN_var _ _ _ _ _ (hv "i"))
        T.pr hT.1) hm
  have hb : SProp'.holds gDefs (F + 2) c
      (.and (.cmp .le (.lit 2) (.var "D"))
        (.and (.cmp .le (.var "cl") (.var "D")) (.cmp .le (.lit 2) (.var "W3a")))) := by
    unfold gOnePrimeReq at hr
    simp only [SProp'.holds] at hr ⊢
    tauto
  have hb' : 2 ≤ v "D" ∧ v "cl" ≤ v "D" ∧ 2 ≤ v "W3a" := by
    simpa only [SProp'.holds, CmpOp.rel, evalF_var_any, evalF_lit_any,
      hv, toI_natCast, Int.ofNat_le] using hb
  obtain ⟨hD, hcl, ha⟩ := hb'
  have hw : (recordWidth v : Int) = widthInt v :=
    Int.toNat_of_nonneg (HoarePrimeRecordWidth.widthInt_nonneg v hD hcl ha)
  have vw : SExpr.evalF gDefs (F + 2) c (.app "cWidthPrimes" [.lit 1]) =
      (recordWidth v : ℂ) := by
    rw [width_app_value (F + 1) c v (.lit 1) 1 hv (evalF_lit_any _ _ _ _), ← hw]
    simp
  have vp := valN_pow gDefs (F + 2) c (.lit 2) (.mul (.lit 2) (.var "w3"))
    2 (2 * v "w3") (evalF_lit_any _ _ _ _)
    (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "w3")))
  have hs :
      2 ≤ v "ell" ∧ 0 < v "w3" ∧ v "ell" ≤ v "W3b" * v "w3" ∧
      v "W3a" * v "w3" ≤ v "D" ∧
      v "dlogBase" + 3 * (v "D" + 2) ≤ v "accBase" ∧
      v "accBase" + 3 * (v "f" + 2) ≤ v "resBase" ∧
      v "resBase" + 3 * (v "ell" + 2) ≤ v "helpBase" ∧
      v "resBase" + 3 * (v "W3b" * v "w3") ≤ v "helpBase" ∧
      v "helpBase" + 3 * (v "ell" + 2) ≤ v "addrBase" ∧
      v "addrBase" + 2 * v "w3" ≤ v "ppBase" ∧
      v "ppBase" + 2 ^ (2 * v "w3") ≤ v "top" ∧ v "top" ≤ v "dim" ∧
      v "top" ≤ v "cb" ∧ v "cb" + recordWidth v ≤ v "recBase" ∧
      v "recBase" + (v "i" + 1) * scratchWidth v ≤ v "recTop" ∧
      v "recTop" ≤ v "dim" := by
    unfold gOnePrimeReq at hr
    simp only [SProp'.holds, CmpOp.rel, evalF_add_any, evalF_mul_any, evalF_sub_any,
      vp, vw, evalF_var_any, evalF_lit_any, hv, ← Nat.cast_mul, ← Nat.cast_add,
      ← Nat.cast_sub ha, toI_natCast] at hr
    have hi :
        (2 : Int) ≤ v "ell" ∧ (0 : Int) < v "w3" ∧
        ((v "ell" : Nat) : Int) ≤ (v "W3b" * v "w3" : Nat) ∧
        ((v "W3a" * v "w3" : Nat) : Int) ≤ v "D" ∧
        ((v "dlogBase" + 3 * (v "D" + 2) : Nat) : Int) ≤ v "accBase" ∧
        ((v "accBase" + 3 * (v "f" + 2) : Nat) : Int) ≤ v "resBase" ∧
        ((v "resBase" + 3 * (v "ell" + 2) : Nat) : Int) ≤ v "helpBase" ∧
        ((v "resBase" + 3 * (v "W3b" * v "w3") : Nat) : Int) ≤ v "helpBase" ∧
        ((v "helpBase" + 3 * (v "ell" + 2) : Nat) : Int) ≤ v "addrBase" ∧
        ((v "addrBase" + 2 * v "w3" : Nat) : Int) ≤ v "ppBase" ∧
        ((v "ppBase" + 2 ^ (2 * v "w3") : Nat) : Int) ≤ v "top" ∧
        ((v "top" : Nat) : Int) ≤ v "dim" ∧ ((v "top" : Nat) : Int) ≤ v "cb" ∧
        ((v "cb" + recordWidth v : Nat) : Int) ≤ v "recBase" ∧
        ((v "recBase" + (v "i" + 1) * scratchWidth v : Nat) : Int) ≤ v "recTop" ∧
        ((v "recTop" : Nat) : Int) ≤ v "dim" := by
      unfold scratchWidth
      tauto
    exact_mod_cast hi
  obtain ⟨he, hn, hc, hwd, hda, har, hrh, hpad, hha, hap, hpt, htd, htc,
    hbudget, hpersist, hfit⟩ := hs
  have hlocal : forwardBase v + loopWidth v ≤ v "recBase" :=
    (forward_prefix_le_width v hD hcl ha).trans hbudget
  have hbase : v "cb" ≤ forwardBase v := by unfold forwardBase; omega
  have hpersist' :
      v "recBase" + v "i" * scratchWidth v + (v "W3a" - 2) * v "W3b" ≤
        v "recTop" := by
    simp only [Nat.add_mul, Nat.one_mul] at hpersist
    unfold scratchWidth at *
    omega
  have hend : HoareLoop3Layout.localEnd (values T v) = forwardBase v + loopWidth v := by
    simp [HoareLoop3Layout.localEnd, HoareLoop3Layout.firstSize,
      HoareLoop3Layout.roundSize, HoareLoop3Layout.stepSize, HoareLoop3State.recordCount,
      values, loopWidth, initialWidth, outerWidth, stepWidth, Nat.add_assoc]
  refine ⟨ha, he, hn, hc, ?_, hp2, hwd, ?_, hrh, hpad, hha, hap,
    hpt.trans htd, hpt.trans (htc.trans hbase), ?_, hpersist', hfit, ?_⟩
  · change 0 < v "W3b"
    by_contra hz
    have hz' : v "W3b" = 0 := by omega
    simp only [hz', Nat.zero_mul] at hc
    omega
  · change v "dlogBase" + 3 * (v "D" + 2) ≤ v "resBase"
    omega
  · rw [hend]
    exact hlocal.trans (by change v "recBase" ≤ v "recTop"; omega)
  · rw [hend]
    exact hlocal.trans (Nat.le_add_right _ _)

def arguments : List GExpr := match HoareUnloop3RecordSource.forwardCall with
  | .call _ args _ => args
  | _ => []

def parameters : List String :=
  ["w3", "W3a", "W3b", "ell", "modulus", "dlogBase", "resBase", "addrBase",
    "ppBase", "helpBase", "tOff", "recBase", "cb"]

theorem source_call : HoareUnloop3RecordSource.forwardCall =
    .call "gLoop3" arguments .idM := rfl

theorem source_parameters : ∃ d : GadgetDef,
    GadgetEnv.find ResourceProof.gGadgets "gLoop3" = some d ∧ d.params = parameters :=
  ⟨_, rfl, rfl⟩

/-- The layout is for the arguments that the parsed parent actually passes,
including the shifted ordinary and per-prime persistent record bases. -/
theorem argument_values (v : String → Nat) (aenv : ArrEnv) (T : Tables)
    (hm : FormalRV.Examples.Lookup.SegCohLowering.arrAt aenv "Pmod" (v "i") =
      T.pr (v "i")) :
    arguments.map (fun e ↦ e.eval (HoareUnloop3RecordSource.parentEnv v) aenv) =
      parameters.map (values T v) := by
  change [v "w3", v "W3a", v "W3b", v "ell",
    FormalRV.Examples.Lookup.SegCohLowering.arrAt aenv "Pmod" (v "i"),
    v "dlogBase", v "resBase", v "addrBase", v "ppBase", v "helpBase",
    v "i" * v "primeStride" + v "offL3c",
    v "recBase" + v "i" * scratchWidth v, forwardBase v] = _
  rw [hm]
  rfl

/-- Source equality is interpreted through the existing integer-valued scalar
semantics, then related to the actual natural array environment. -/
theorem modulus_of_one_prime (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (T : Tables) (hT : T.At c)
    (hr : SProp'.holds gDefs (F + 2) c gOnePrimeReq.requires) :
    toN (c.lookupArr "Pmod" (v "i")) = T.pr (v "i") := by
  have hm : SProp'.holds gDefs (F + 2) c
      (.cmp .eq (.idx "Pmod" (.var "i")) (.app "pAt" [.var "i"])) := by
    unfold gOnePrimeReq at hr
    simp only [SProp'.holds] at hr ⊢
    tauto
  have hp := ResourceProof.pAt_app_value F c (.var "i") (v "i")
    (valN_var _ _ _ _ _ (hv "i")) T.pr hT.1
  simp only [SProp'.holds, CmpOp.rel, hp, evalF_idx_any, evalF_var_any,
    hv, toN_natCast, toI_natCast] at hm
  exact congrArg Int.toNat hm

theorem called_layout (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (T : Tables) (hT : T.At c)
    (hr : SProp'.holds gDefs (F + 2) c gOnePrimeReq.requires)
    (aenv : ArrEnv)
    (hm : ∀ n, toN (c.lookupArr "Pmod" n) =
      FormalRV.Examples.Lookup.SegCohLowering.arrAt aenv "Pmod" n) :
    ∃ d : GadgetDef, GadgetEnv.find ResourceProof.gGadgets "gLoop3" = some d ∧
      d.params = parameters ∧
      HoareUnloop3RecordSource.forwardCall = .call "gLoop3" arguments .idM ∧
      arguments.map (fun e ↦ e.eval (HoareUnloop3RecordSource.parentEnv v) aenv) =
        d.params.map (values T v) ∧ HoareLoop3Layout.Layout (values T v) := by
  obtain ⟨d, hd, hp⟩ := source_parameters
  refine ⟨d, hd, hp, source_call, ?_, layout_of_one_prime F c v hv T hT hr⟩
  rw [hp]
  exact argument_values v aenv T ((hm _).symm.trans (modulus_of_one_prime F c v hv T hT hr))

/-- Every executed prime iteration supplies this layout from the parent loop's
own source guard, using the existing per-iteration admission theorem. -/
theorem layout_of_primes (F : Nat) (c : Ctx) (v : String → Nat) (i : Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hi : i < v "P") (T : Tables) (hT : T.At c)
    (hr : SProp'.holds gDefs (F + 2) c ResourceProof.gPrimesReq.requires) :
    HoareLoop3Layout.Layout (values T (HoarePrimeStepAdmission.stepValues v i)) :=
  layout_of_one_prime F (HoarePrimeStepAdmission.stepCtx c v i)
    (HoarePrimeStepAdmission.stepValues v i)
    (HoarePrimeStepAdmission.step_values c v i hv) T hT
    (HoarePrimeStepAdmission.one_prime_requires_of_primes (F + 1) c v i hv hi hr)

#verify_clean layout_of_primes

#verify_clean source_call
#verify_clean source_parameters
#verify_clean argument_values
#verify_clean modulus_of_one_prime
#verify_clean called_layout

#verify_clean layout_of_one_prime

#verify_clean storage_of_parents
#verify_clean forward_prefix_le_width
#verify_clean fourth_prefix_le_width

end FormalRV.Audit.Gidney2025.HoareLoop3CallerLayout
