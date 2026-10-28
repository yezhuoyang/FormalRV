import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3StateCore

/-!
# Outer-loop guard layout of the third loop

This module decodes the outer-loop guard once and partitions its actual local and persistent records.
`stepSize`, `firstSize`, `roundSize`, `stepBase` and `slot` give the allocation, `Layout` collects the fields
and `layout_of_requires` reads every one from a clause of the outer source `requires`. `step_records` and
`step_requires` show that each executed step `(j, k)` receives its own scratch interval and persistent slot,
with its copied windows in the declared outer storage.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3Layout

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs)
open HoareLoop3RecordGuard (loopRow stepRow)

def stepSize (v : String → Nat) := HoareLoop3State.recordCount v
def firstSize (v : String → Nat) := 2 ^ (2 * v "w3") - 2 * v "w3" - 1
def roundSize (v : String → Nat) := v "W3b" * stepSize v + v "ell" + 1
def localEnd (v : String → Nat) :=
  v "cb" + firstSize v + (v "W3a" - 2) * roundSize v + v "ell" + 1
def stepBase (v : String → Nat) (j k : Nat) :=
  v "cb" + firstSize v + (j - 2) * roundSize v + k * stepSize v
def slot (v : String → Nat) (j k : Nat) := v "recBase" + (j - 2) * v "W3b" + k
def tableOffset (v : String → Nat) (j k : Nat) :=
  v "tOff" + 2 ^ (2 * v "w3") + (j * v "W3b" + k) * 2 ^ (2 * v "w3")

def values (v : String → Nat) (j k : Nat) : String → Nat
  | "j" => j
  | "k" => k
  | "cb" => stepBase v j k
  | "rslot" => slot v j k
  | "tOff" => tableOffset v j k
  | "top" => v "recBase"
  | s => v s

structure Layout (v : String → Nat) : Prop where
  outer_count : 2 ≤ v "W3a"
  width : 2 ≤ v "ell"
  window_pos : 0 < v "w3"
  covers_residue : v "ell" ≤ v "W3b" * v "w3"
  inner_pos : 0 < v "W3b"
  modulus_pos : 2 ≤ v "modulus"
  dlog_windows : v "W3a" * v "w3" ≤ v "D"
  dlog_residue : v "dlogBase" + 3 * (v "D" + 2) ≤ v "resBase"
  residue_helper : v "resBase" + 3 * (v "ell" + 2) ≤ v "helpBase"
  padded_residue : v "resBase" + 3 * (v "W3b" * v "w3") ≤ v "helpBase"
  helper_address : v "helpBase" + 3 * (v "ell" + 2) ≤ v "addrBase"
  address_product : v "addrBase" + 2 * v "w3" ≤ v "ppBase"
  product_fit : v "ppBase" + 2 ^ (2 * v "w3") ≤ v "dim"
  product_records : v "ppBase" + 2 ^ (2 * v "w3") ≤ v "cb"
  local_fit : localEnd v ≤ v "recTop"
  persistent_fit : v "recBase" + (v "W3a" - 2) * v "W3b" ≤ v "recTop"
  records_fit : v "recTop" ≤ v "dim"
  local_before_persistent : localEnd v ≤ v "recBase"

/-- Every field is a clause of the actual outer source requires. -/
theorem layout_of_requires (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs F c loopRow.requires) : Layout v := by
  have hwa : 2 ≤ v "W3a" := le_of_holds _ _ _ _ _ _ _
    (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "W3a")) hr.1
  have hp : 2 * v "w3" ≤ 2 ^ (2 * v "w3") := Nat.le_of_lt Nat.lt_two_pow_self
  have hcb : 2 * v "w3" ≤ v "cb" + 2 ^ (2 * v "w3") := by omega
  have hfirst : 1 ≤ v "cb" + 2 ^ (2 * v "w3") - 2 * v "w3" := by
    have := Nat.lt_two_pow_self (n := 2 * v "w3"); omega
  have vp := valN_pow gDefs F c (.lit 2) (.mul (.lit 2) (.var "w3")) 2 (2 * v "w3")
    (evalF_lit_any _ _ _ _) (evalF_mul_nat _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ (hv "w3")))
  unfold loopRow at hr
  simp only [SProp'.holds, CmpOp.rel, evalF_add_any, evalF_mul_any, evalF_sub_any,
    vp, evalF_var_any, evalF_lit_any, hv, ← Nat.cast_mul, ← Nat.cast_add,
    ← Nat.cast_sub hp, ← Nat.cast_sub hcb, ← Nat.cast_sub hfirst,
    ← Nat.cast_sub hwa, toI_natCast] at hr
  obtain ⟨hwa', hw, hn, hc, hk, _, _, _, hdr, hrh, hha, hap, hpf, hpr,
    hlf, hrf, hfit, hwd, hpad, hmu, hsep, _, _⟩ := hr
  have he : v "cb" + 2 ^ (2 * v "w3") - 2 * v "w3" - 1 =
      v "cb" + firstSize v := by
    have := Nat.lt_two_pow_self (n := 2 * v "w3")
    unfold firstSize; omega
  refine ⟨hwa, by exact_mod_cast hw, by exact_mod_cast hn, by exact_mod_cast hc,
    by exact_mod_cast hk, by exact_mod_cast hmu, by exact_mod_cast hwd,
    by exact_mod_cast hdr, by exact_mod_cast hrh, by exact_mod_cast hpad,
    by exact_mod_cast hha, by exact_mod_cast hap, by exact_mod_cast hpf,
    by exact_mod_cast hpr, ?_, by exact_mod_cast hrf, by exact_mod_cast hfit, ?_⟩
  · unfold localEnd roundSize stepSize HoareLoop3State.recordCount
    rw [← he]
    exact_mod_cast hlf
  · unfold localEnd roundSize stepSize HoareLoop3State.recordCount
    rw [← he]
    exact_mod_cast hsep

theorem step_records (v : String → Nat) (h : Layout v) (j k : Nat)
    (hj0 : 2 ≤ j) (hj : j < v "W3a") (hk : k < v "W3b") :
    v "cb" ≤ stepBase v j k ∧ stepBase v j k + stepSize v ≤ localEnd v ∧
      localEnd v ≤ slot v j k ∧ slot v j k < v "recTop" := by
  have hj' : j - 2 + 1 ≤ v "W3a" - 2 := by have := h.outer_count; omega
  have hjr := Nat.mul_le_mul_right (roundSize v) hj'
  have hkr := Nat.mul_le_mul_right (stepSize v) hk
  have hjs := Nat.mul_le_mul_right (v "W3b") hj'
  have hs := h.local_before_persistent
  have hf := h.persistent_fit
  simp only [Nat.add_mul, Nat.succ_mul, Nat.one_mul] at hjr hkr hjs
  unfold stepBase localEnd roundSize slot at *
  omega

/-- Each executed step receives its own scratch interval and persistent slot,
and its copied windows lie in the declared outer storage. -/
theorem step_requires (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (j k : Nat) (hj0 : 2 ≤ j) (hj : j < v "W3a") (hk : k < v "W3b")
    (hv : ∀ s, c.lookupVar s = (values v j k s : ℂ)) :
    SProp'.holds gDefs F c stepRow.requires := by
  obtain ⟨hbase, hlocal, hslot, hslotfit⟩ := step_records v h j k hj0 hj hk
  have hd := Nat.mul_le_mul_right (v "w3") hj
  have hr := Nat.mul_le_mul_right (v "w3") hk
  simp only [Nat.succ_mul] at hd hr
  have hwidth := h.width
  have hwindow := h.window_pos
  have hmod := h.modulus_pos
  have hwd := h.dlog_windows
  have hdr := h.dlog_residue
  have hrh := h.residue_helper
  have hpad := h.padded_residue
  have hha := h.helper_address
  have hap := h.address_product
  have hpf := h.product_fit
  have hpr := h.product_records
  have hlf := h.local_fit
  have hfit := h.records_fit
  have hn : 2 * v "w3" ≤ stepBase v j k + 2 ^ (2 * v "w3") := by
    have := Nat.lt_two_pow_self (n := 2 * v "w3"); omega
  have he : stepBase v j k + 2 ^ (2 * v "w3") - 2 * v "w3" + 3 * v "ell" =
      stepBase v j k + stepSize v := by
    have := Nat.lt_two_pow_self (n := 2 * v "w3")
    unfold stepSize HoareLoop3State.recordCount; omega
  have vp := valN_pow gDefs F c (.lit 2) (.mul (.lit 2) (.var "w3")) 2 (2 * v "w3")
    (evalF_lit_any _ _ _ _) (evalF_mul_nat _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ (hv "w3")))
  unfold stepRow
  simp only [SProp'.holds, CmpOp.rel, evalF_add_any, evalF_mul_any, evalF_sub_any,
    vp, evalF_var_any, evalF_lit_any, hv]
  simp only [show values v j k "ell" = v "ell" from rfl,
    show values v j k "w3" = v "w3" from rfl,
    show values v j k "modulus" = v "modulus" from rfl,
    show values v j k "j" = j from rfl, show values v j k "k" = k from rfl,
    show values v j k "W3a" = v "W3a" from rfl,
    show values v j k "W3b" = v "W3b" from rfl,
    show values v j k "cb" = stepBase v j k from rfl,
    show values v j k "rslot" = slot v j k from rfl,
    show values v j k "top" = v "recBase" from rfl,
    show values v j k "dlogBase" = v "dlogBase" from rfl,
    show values v j k "resBase" = v "resBase" from rfl,
    show values v j k "helpBase" = v "helpBase" from rfl,
    show values v j k "addrBase" = v "addrBase" from rfl,
    show values v j k "ppBase" = v "ppBase" from rfl,
    show values v j k "dim" = v "dim" from rfl,
    show values v j k "recTop" = v "recTop" from rfl,
    ← Nat.cast_mul, ← Nat.cast_add,
    ← Nat.cast_sub hn, toI_natCast, he]
  norm_cast
  exact ⟨hwidth, hwindow, hmod, hj0, hj, hk, by omega, by omega, hha, hap, hpf,
    by omega, by omega, hslotfit, hfit,
    by simp only [Nat.add_mul, Nat.one_mul]; omega,
    by simp only [Nat.add_mul, Nat.one_mul]; omega,
    by unfold slot; omega⟩

#verify_clean layout_of_requires
#verify_clean step_records
#verify_clean step_requires

end FormalRV.Audit.Gidney2025.HoareLoop3Layout
