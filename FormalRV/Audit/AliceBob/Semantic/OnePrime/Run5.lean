import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Body.OnePrimeRunC

/-!
# The reverse third loop of `abOnePrime` on the master label at any dlog word

`abOnePrime` calls `gUnloop3` between its two swaps, while one bit of the discrete-logarithm word
is parked at the top position of its register. The label of a member `x` is the unit's master
label `oneLab` holding a dlog word `dw x`, an accumulator word `A4 x`, the residue
`oldN TB w3 i (dw x) (W3a - 2)` the third loop wrote from that word, and the reading of the third
loop's records.

`run5_word` runs the reverse third loop on that family, for every word function `dw` of the
member: read at each reading `M` of the forward records, the loop clears the residue band, and
its sign at `dw x % 2 ^ (W3a * w3)` cancels the forward branch sign `l3κ` up to the reading's own
sign `κrec` (`sign_cancel`). The loop reads the low `W3a * w3` cells of rail 1 of the register
only (`canon3_dlog`), and the master label keeps the remaining cells as it found them
(`u3_move`), so the statement has no hypothesis on the size of `dw x`.

It follows Gidney2025's `OnePrimeRunC` (`run5`, the same statement at `dw x = E2 y`). The call
values `w5v`, the stage `u3_stage`, the label lemmas `u3_adm`, `u3_move`, `canon3_dlog`, the sign
lemma `sign_cancel` and the restatements `U3Rel_bind`, `brInv_keys` are Gidney2025's, which hold
at every dlog word. The closing `example` reads `run5` off `run5_word`.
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
open HoareLoop3Coherent (BrInv givenW)
open HoareUnloop3Coherent (draftTop tpOutKet sgnS tpFuel recWires oldN l3Defs)
open HoareUnloop3RoundsCells (withU2)

section run5
variable (TB : Tables) (v : String → Nat) (h : OPGeo v) (F : Nat) (aenv : ArrEnv) (tb : Nat → Nat)
  (cc5 : Ctx) (hv5 : ∀ s, cc5.lookupVar s = (w5v TB v s : ℂ))
  (ht5 : ∀ n, cc5.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hb5 : ∀ n, cc5.lookupArr "Tbar" n = (tb n : ℂ)) (hT5 : TB.At cc5)
  (hr5 : ∀ (m : Nat) α, SProp'.holds l3Defs (tpFuel F (Symbolic.Env.update (w5v TB v) "rec" m))
    (ampC (cc5.withVar "rec" (m : ℂ)) α) draftTop.requires)
  (U3 : U3Rel v (w5v TB v) (givenW (w3v TB v)))
  (hcb : w5v TB v "cb" ≤ w5v TB v "dim")
  (hdd : w5v TB v "dlogBase" + 1 + 3 * (w5v TB v "W3a" * w5v TB v "w3") ≤ w5v TB v "dim")
  (hWR : ∀ x ∈ restWires (w5v TB v "dim") (Ket.wires l3Defs (tpFuel F (w5v TB v)) cc5 tpOutKet),
    ∀ q ∈ givenW (w3v TB v), q ≠ x)
  (S : Finset (Nat × Nat × Nat)) (a : Nat × Nat × Nat → ℂ) (dw : Nat × Nat × Nat → Nat)
  (A4 : Nat × Nat × Nat → Nat) (hp : 0 < TB.pr (v "i") ∧ TB.pr (v "i") ≤ 2 ^ v "ell")

include h U3 hv5 ht5 hb5 hT5 hr5 hcb hdd hWR hp in
/-- the reverse third loop on the master family whose member `x` holds the dlog word `dw x` -/
theorem run5_word (B4 : List Nat) (hB4d : ∀ x ∈ B4, x < v "dim")
    (hB4W : ∀ x ∈ B4, ∀ q ∈ givenW (w3v TB v), q ≠ x) (hB4s : ∀ x ∈ B4, SpectU3 (w5v TB v) x)
    (rho4 : DensityMat (v "dim"))
    (I4 : BrInv (givenW (w3v TB v)) B4 S
      (fun M x ↦ a x * l3κ TB (Symbolic.Env.update (w3v TB v) "rec" M)
        (dw x % 2 ^ (v "W3a" * v "w3")))
      (fun M x ↦ oneLab v (givenW (w3v TB v)) x.1 x.2.1 (dw x) (A4 x)
        (oldN TB (v "w3") (v "i") (dw x) (v "W3a" - 2)) M) rho4) :
    BrInv (givenW (w3v TB v))
      (restWires (w5v TB v "dim") (Ket.wires l3Defs (tpFuel F (w5v TB v)) cc5 tpOutKet) ++ B4) S
      (fun M x ↦ κrec (w3v TB v) M * a x)
      (fun M x ↦ oneLab v (givenW (w3v TB v)) x.1 x.2.1 (dw x) (A4 x) 0 M)
      (c_eval (HoareUnloop3TopLowering.command (w5v TB v) aenv tb) rho4) := by
  have hWn : (recWires (withU2 (w5v TB v) 0)).Nodup := U3.recw ▸ U3.nodup
  have hWd : ∀ x ∈ recWires (withU2 (w5v TB v) 0), x < w5v TB v "dim" := by
    rw [U3.recw]
    intro x hx
    have := h.rb_top; have := h.recTop_dim; have := h.recs_fit
    have hb := one_prime_band v h; have hr := rb_ge' v h
    have hc : cb4 v ≤ v "cb" + pW v := by unfold cb4 cb3 cb2 pW; omega
    have : cb3 v ≤ cb4 v := by unfold cb4; omega
    have hrs : rs v = (v "W3a" - 2) * v "W3b" + 2 := rfl
    rw [U3.dim]
    rcases U3.wpos x hx with h1 | h1 <;> omega
  have hdW : ∀ c, c < w5v TB v "W3a" * w5v TB v "w3" →
      w5v TB v "dlogBase" + 1 + 3 * c ∉ recWires (withU2 (w5v TB v) 0) := by
    intro c hc hm
    rw [U3.recw] at hm
    have := (u3_wpos v (w5v TB v) _ h U3 _ hm).1
    have := h.dlog_acc; have := h.acc_res; have := h.res_help; have := h.help_addr
    have := h.addr_top; have := U3.dlogw
    rw [U3.W3a, U3.w3, U3.dlog] at *
    omega
  -- rail 1 of the loop's dlog cells holds the low bits of `dw x`
  have hdl (x : Nat × Nat × Nat) (k : Nat) : ∀ c, c < w5v TB v "W3a" * w5v TB v "w3" →
      oneLab v (givenW (w3v TB v)) x.1 x.2.1 (dw x) (A4 x)
        (oldN TB (v "w3") (v "i") (dw x) (v "W3a" - 2))
        k (w5v TB v "dlogBase" + 1 + 3 * c) = (dw x).testBit c := by
    intro c hc'
    have := h.exp_dlog; have := h.dlog_acc; have := U3.dlogw
    rw [U3.W3a, U3.w3] at hc'
    rw [U3.dlog]
    have hn : v "dlogBase" + 1 + 3 * c ∉ givenW (w3v TB v) := fun hm ↦ by
      have := (u3_wpos v (w5v TB v) _ h U3 _ hm).1; have := h.res_help; have := h.help_addr
      have := h.addr_top; have := h.acc_res; omega
    unfold oneLab
    rw [ite_eq_right hn, ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩, ite_eq_left (by omega)]
    congr 1
    omega
  have hpl (x : Nat × Nat × Nat) :
      oldN TB (v "w3") (v "i") (dw x) (v "W3a" - 2) < 2 ^ (v "ell" + 1) := by
    unfold oldN
    exact lt_of_lt_of_le (Nat.mod_lt _ hp.1)
      (le_trans hp.2 (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have I4' : BrInv (recWires (withU2 (w5v TB v) 0)) B4 S
      (fun M x ↦ a x * l3κ TB (Symbolic.Env.update (w3v TB v) "rec" M)
        (dw x % 2 ^ (v "W3a" * v "w3")))
      (fun M x ↦ oneLab v (givenW (w3v TB v)) x.1 x.2.1 (dw x) (A4 x)
        (oldN TB (v "w3") (v "i") (dw x) (v "W3a" - 2)) M) rho4 := brInv_keys U3.recw.symm I4
  have I5 := u3_stage F cc5 (w5v TB v) aenv tb hv5 ht5 hb5 TB hT5 hr5 hWn hcb hWd hdW hdd
    (fun x hx q hq ↦ hWR x hx q (U3.recw ▸ hq)) B4 hB4d
    (fun x hx q hq ↦ hB4W x hx q (U3.recw ▸ hq)) hB4s S _ _ rho4 I4' (fun m _ x _ ↦ by
      have hA := u3_adm TB v (Symbolic.Env.update (w5v TB v) "rec" m) _ h
        (U3Rel_bind v (w5v TB v) _ U3 m) x.1 x.2.1 (dw x) (A4 x)
        (oldN TB (v "w3") (v "i") (dw x) (v "W3a" - 2)) m (by simp [Symbolic.Env.update]) rfl
      exact ⟨(Finset.mem_product.mp hA.1).2, fun q hq ↦ hA.2 q hq⟩)
  have I6 := FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr I5 hWd
    (amp' := fun M x ↦ κrec (w3v TB v) M * a x)
    (lab' := fun M x ↦ oneLab v (givenW (w3v TB v)) x.1 x.2.1 (dw x) (A4 x) 0 M)
    (fun M _ x _ ↦ by
      show a x * l3κ _ _ _ * sgnS _ _ (canon3 (w5v TB v) _).2 = _
      rw [canon3_dlog (w5v TB v) _ _ (hdl x M), mul_assoc,
        show sgnS TB (Symbolic.Env.update (w5v TB v) "rec" M)
            (dw x % 2 ^ (w5v TB v "W3a" * w5v TB v "w3")) =
          sgnS TB (Symbolic.Env.update (w5v TB v) "rec" M) (dw x % 2 ^ (v "W3a" * v "w3"))
          from rfl,
        sign_cancel TB (w3v TB v) (w5v TB v) rfl rfl rfl rfl rfl M, mul_comm])
    (fun M _ x _ q hq ↦ u3_move TB v (Symbolic.Env.update (w5v TB v) "rec" M) _ h
      (U3Rel_bind v (w5v TB v) _ U3 M) x.1 x.2.1 _ (A4 x)
      (oldN TB (v "w3") (v "i") (dw x) (v "W3a" - 2)) M (by simp [Symbolic.Env.update]) (hpl x) q
      (by rw [← U3.dim]; exact hq))
  exact brInv_keys U3.recw I6

include h U3 hv5 ht5 hb5 hT5 hr5 hcb hdd hWR hp in
/-- Gidney2025's `run5` is `run5_word` at the word `E2 y` its second loop leaves. -/
example (md : Nat) (dA : Nat → Nat) (B4 : List Nat) (hB4d : ∀ x ∈ B4, x < v "dim")
    (hB4W : ∀ x ∈ B4, ∀ q ∈ givenW (w3v TB v), q ≠ x) (hB4s : ∀ x ∈ B4, SpectU3 (w5v TB v) x)
    (rho4 : DensityMat (v "dim"))
    (I4 : BrInv (givenW (w3v TB v)) B4 S
      (fun M x ↦ a x * l3κ TB (Symbolic.Env.update (w3v TB v) "rec" M)
        (E2 v aenv md dA x.2.1 % 2 ^ (v "W3a" * v "w3")))
      (fun M x ↦ oneLab v (givenW (w3v TB v)) x.1 x.2.1 (E2 v aenv md dA x.2.1) (A4 x)
        (py3 TB v aenv md dA x.2.1) M) rho4) :
    BrInv (givenW (w3v TB v))
      (restWires (w5v TB v "dim") (Ket.wires l3Defs (tpFuel F (w5v TB v)) cc5 tpOutKet) ++ B4) S
      (fun M x ↦ κrec (w3v TB v) M * a x)
      (fun M x ↦ oneLab v (givenW (w3v TB v)) x.1 x.2.1 (E2 v aenv md dA x.2.1) (A4 x) 0 M)
      (c_eval (HoareUnloop3TopLowering.command (w5v TB v) aenv tb) rho4) :=
  run5_word TB v h F aenv tb cc5 hv5 ht5 hb5 hT5 hr5 U3 hcb hdd hWR S a
    (fun x ↦ E2 v aenv md dA x.2.1) A4 hp B4 hB4d hB4W hB4s rho4 I4

end run5

#verify_clean run5_word

end FormalRV.Audit.AliceBob.Semantic.OnePrime
