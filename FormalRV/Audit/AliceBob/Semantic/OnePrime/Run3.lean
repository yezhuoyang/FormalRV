import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Body.OnePrimeRunA3

/-!
# The third loop of `abOnePrime` on the master label at any dlog word

`abOnePrime` calls `gLoop3` between its two swaps, while one bit of the discrete-logarithm word is
parked at the top position of its register. The label of a member `x` is still the unit's master
label `oneLab`, and the word on rail 1 of the discrete-logarithm register is a word `dw x` that is
not the word `E2` Gidney2025's second loop leaves.

`run3_word` runs the third loop on that family, for every word function `dw` of the member: the
loop branches on its given records `givenW (w3v TB v)`, the member's amplitude gains the sign
`l3κ` of the reading at `dw x % 2 ^ (W3a * w3)`, and the label holds the residue
`oldN TB w3 i (dw x) (W3a - 2)` and the reading. The loop reads the low `W3a * w3` cells of rail 1
only (`canon3_dlog`), and the master label keeps the remaining cells of the register as it found
them (`l3_move`), so the statement has no hypothesis on the size of `dw x`.

It follows Gidney2025's `OnePrimeRunA3` (`run3`, the same statement at `dw x = E2 y`). The stage
`l3_stage`, the label lemmas `l3_cadm`, `l3_zero`, `l3_move`, `canon3_dlog`, `oldN_mod` and the
spectator lemma `B2_spect` are Gidney2025's, which hold at every dlog word. The closing `example`
reads `run3` off `run3_word`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.AliceBob.Semantic.OnePrime

open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.OnePrimeFramed
open HoareDlogTables (Tables)
open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop3Coherent (BrInv givenW endN draft l3Defs rowFuel outWires)
open HoareUnloop3Coherent (oldN)

section run3
variable (TB : Tables) (v : String → Nat) (h : OPGeo v) (F : Nat) (aenv : ArrEnv)
  (cc3 : Ctx) (hv3 : ∀ s, cc3.lookupVar s = (w3v TB v s : ℂ))
  (ht3 : ∀ n, cc3.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)) (hT3 : TB.At cc3)
  (hr3 : ∀ (k : Nat) α, SProp'.holds l3Defs (rowFuel F (Symbolic.Env.update (w3v TB v) "rec" k))
    (ampC (cc3.withVar "rec" (k : ℂ)) α) draft.requires)
  (hrb3 : cc3.recBase = w3v TB v "top") (G3 : L3Geo (w3v TB v))
  (hend3 : endN (w3v TB v) ≤ w3v TB v "recBase") (R3 : L3Rel v (w3v TB v))
  (S : Finset (Nat × Nat × Nat)) (a : Nat × Nat × Nat → ℂ) (dw : Nat × Nat × Nat → Nat)
  (hp : 0 < TB.pr (v "i") ∧ TB.pr (v "i") ≤ 2 ^ v "ell") (hW3a : 2 ≤ v "W3a")

include h R3 hv3 ht3 hT3 hr3 hrb3 G3 hend3 hp hW3a in
/-- the third loop on the master family whose member `x` holds the dlog word `dw x` -/
theorem run3_word (B2 : List Nat) (hB2 : ∀ x ∈ B2, v "cb" ≤ x ∧ x < cb3 v)
    (rho2 : DensityMat (v "dim"))
    (I2 : BrInv [] B2 S (fun _ ↦ a)
      (fun _ x ↦ oneLab v (givenW (w3v TB v)) x.1 x.2.1 (dw x) x.2.2 0 0) rho2) :
    BrInv ([] ++ givenW (w3v TB v)) (restWires (v "dim") (outWires (w3v TB v)) ++ B2) S
      (fun M x ↦ a x * l3κ TB (Symbolic.Env.update (w3v TB v) "rec" M)
        (dw x % 2 ^ (v "W3a" * v "w3")))
      (fun M x ↦ oneLab v (givenW (w3v TB v)) x.1 x.2.1 (dw x) x.2.2
        (oldN TB (v "w3") (v "i") (dw x) (v "W3a" - 2)) M)
      (c_eval (HoareLoop3A2ParentContract.command (w3v TB v) aenv) rho2) := by
  have := h.top_dim; have := h.recs_fit; have := h.rb_top; have := h.recTop_dim
  have hb := one_prime_band v h; have hr := rb_ge' v h
  have hc : cb3 v ≤ v "cb" + pW v := by unfold cb3 cb2 pW; omega
  -- rail 1 of the loop's dlog cells holds the low bits of `dw x`
  have hdl (x : Nat × Nat × Nat) : ∀ c, c < w3v TB v "W3a" * w3v TB v "w3" →
      oneLab v (givenW (w3v TB v)) x.1 x.2.1 (dw x) x.2.2 0 0
        (w3v TB v "dlogBase" + 1 + 3 * c) = (dw x).testBit c := by
    intro c hc'
    have := h.exp_dlog; have := h.dlog_acc; have := R3.dlogw
    rw [R3.W3a, R3.w3] at hc'
    rw [R3.dlog]
    have hn : v "dlogBase" + 1 + 3 * c ∉ givenW (w3v TB v) := fun hm ↦ by
      have := wpos_top v (w3v TB v) h R3 _ hm; have := h.res_help; have := h.help_addr
      have := h.addr_top; have := h.acc_res; omega
    unfold oneLab
    rw [ite_eq_right hn, ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩, ite_eq_left (by omega)]
    congr 1
    omega
  have I3 := l3_stage F cc3 (w3v TB v) aenv hv3 ht3 TB hT3 hr3 hrb3 G3 hend3 [] B2 (by simp)
    (fun x hx ↦ by have := hB2 x hx; rw [R3.dim]; omega) (by simp)
    (fun x hx ↦ B2_spect TB v h R3 x (hB2 x hx)) (by simp) S (fun _ ↦ a) _ rho2 I2
    (fun m _ x hx ↦ by
      have hA := l3_cadm (w3v TB v)
        (oneLab v (givenW (w3v TB v)) x.1 x.2.1 (dw x) x.2.2 0 0)
        (fun q _ hZ ↦ l3_zero v (w3v TB v) h R3 x.1 x.2.1 (dw x) x.2.2 q hZ)
      exact ⟨(Finset.mem_product.mp hA.1).2, fun q hq ↦ hA.2 q hq⟩)
  refine FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr I3 (fun x hx ↦ by
      rw [List.nil_append] at hx; exact G3.given_dim x hx)
    (fun M _ x _ ↦ ?_) (fun M _ x _ q hq ↦ ?_)
  · simp only [List.length_nil, pow_zero, Nat.div_one]
    rw [canon3_dlog (w3v TB v) _ _ (hdl x)]
    rfl
  · simp only [List.length_nil, pow_zero, Nat.div_one]
    -- the residue of the canonical word is the residue of `dw x`
    have hpy : oldN TB (w3v TB v "w3") (w3v TB v "i")
        (canon3 (w3v TB v) (oneLab v (givenW (w3v TB v)) x.1 x.2.1 (dw x) x.2.2 0 0)).2
        (w3v TB v "W3a" - 2) = oldN TB (v "w3") (v "i") (dw x) (v "W3a" - 2) := by
      rw [canon3_dlog (w3v TB v) _ _ (hdl x)]
      show oldN TB (v "w3") (v "i") (dw x % 2 ^ (v "W3a" * v "w3"))
        (v "W3a" - 2) = oldN TB (v "w3") (v "i") (dw x) (v "W3a" - 2)
      rw [show v "W3a" * v "w3" = (v "W3a" - 2 + 2) * v "w3" by
        congr 1; omega, oldN_mod]
    have hpl : oldN TB (v "w3") (v "i") (dw x) (v "W3a" - 2) < 2 ^ (v "ell" + 1) := by
      unfold oldN
      exact lt_of_lt_of_le (Nat.mod_lt _ hp.1)
        (le_trans hp.2 (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [hpy]
    exact l3_move v (w3v TB v) h R3 x.1 x.2.1 _ x.2.2 M _ hpl q (by rw [← R3.dim]; exact hq)

include h R3 hv3 ht3 hT3 hr3 hrb3 G3 hend3 hp hW3a in
/-- Gidney2025's `run3` is `run3_word` at the word `E2 y` its second loop leaves. -/
example (md : Nat) (dA : Nat → Nat) (B2 : List Nat) (hB2 : ∀ x ∈ B2, v "cb" ≤ x ∧ x < cb3 v)
    (rho2 : DensityMat (v "dim"))
    (I2 : BrInv [] B2 S (fun _ ↦ a)
      (fun _ x ↦ oneLab v (givenW (w3v TB v)) x.1 x.2.1 (E2 v aenv md dA x.2.1) x.2.2 0 0) rho2) :
    BrInv ([] ++ givenW (w3v TB v)) (restWires (v "dim") (outWires (w3v TB v)) ++ B2) S
      (fun M x ↦ a x * l3κ TB (Symbolic.Env.update (w3v TB v) "rec" M)
        (E2 v aenv md dA x.2.1 % 2 ^ (v "W3a" * v "w3")))
      (fun M x ↦ oneLab v (givenW (w3v TB v)) x.1 x.2.1 (E2 v aenv md dA x.2.1) x.2.2
        (py3 TB v aenv md dA x.2.1) M)
      (c_eval (HoareLoop3A2ParentContract.command (w3v TB v) aenv) rho2) :=
  run3_word TB v h F aenv cc3 hv3 ht3 hT3 hr3 hrb3 G3 hend3 R3 S a
    (fun x ↦ E2 v aenv md dA x.2.1) hp hW3a B2 hB2 rho2 I2

end run3

#verify_clean run3_word

end FormalRV.Audit.AliceBob.Semantic.OnePrime
