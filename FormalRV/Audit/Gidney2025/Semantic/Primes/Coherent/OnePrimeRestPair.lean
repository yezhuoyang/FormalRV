import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.OnePrimeRestChain
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.OnePrimeStageP

/-!
# The five later `gOnePrime` calls on a pair of members

This module states the five later calls of `gOnePrime` on a pair of members: polarized over two-member
families, the rest chain (`rest_chain`) moves the pair of the first loop's output labels to the pair of the
unit's output labels once the five calls' records are forgotten (`rest_pair`). `rest_stage` gives the same
calls as a stage of the branch invariant. A caller that holds other wires (other primes' registers and
records) lifts these rows with `stage_local`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open HoareDlogTables (Tables)
open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs gL1Req gL4Req)
open HoareLoop3Coherent (BrInv givenW outWires draft l3Defs rowFuel)
open HoareUnloop3Coherent (draftTop tpOutKet tpFuel)
open HoareLoop4LawNumeric (bindValues)
open HoareLoop4Admission (stepSize)

/-! ### Two-member families -/

/-- a Bool-indexed family of two distinct members is the family on their pair -/
theorem superOf_two_ne {dim : Nat} {ι : Type} [DecidableEq ι] (p q : ι) (hpq : p ≠ q)
    (L : ι → Nat → Bool) (b : Bool → ℂ) :
    superOf dim Finset.univ b (fun z ↦ L (if z then q else p)) =
      superOf dim {p, q} (fun x ↦ if x = q then b true else b false) L := by
  unfold superOf
  rw [Finset.sum_pair hpq, Finset.sum_pair hpq, Finset.sum_pair hpq, Fintype.sum_bool,
    Fintype.sum_bool, Fintype.sum_bool]
  simp only [if_true, if_false, if_neg hpq, Bool.false_eq_true]
  abel

/-- a Bool-indexed family of one member twice is the family on that member, at the summed
amplitude -/
theorem superOf_two_eq {dim : Nat} {ι : Type} (p : ι) (L : ι → Nat → Bool) (b : Bool → ℂ) :
    superOf dim Finset.univ b (fun _ ↦ L p) =
      superOf dim {p} (fun _ ↦ b false + b true) L := by
  unfold superOf
  rw [Finset.sum_singleton, Finset.sum_singleton, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool]
  simp only [star_add, ← add_smul]
  congr 1
  ring

section restpair
variable (TB : Tables) (v : String → Nat) (N : OPNum v) (Vv : OPVal TB v) (hp : 2 ≤ TB.pr (v "i"))
  (hpl : TB.pr (v "i") ≤ 2 ^ v "ell") (hpc : TB.pr (v "i") - 1 < 2 ^ v "cl")
  (F1 F2 F3 F4 F5 F6 : Nat) (aenv : ArrEnv) (tb : Nat → Nat)
  (cc1 : Ctx) (hv1 : ∀ s, cc1.lookupVar s = (w1v v s : ℂ))
  (ht1 : ∀ n, cc1.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)) (hT1 : TB.At cc1)
  (hr1 : ∀ α, SProp'.holds gDefs (HoareLoop1Contract.fuel F1 (w1v v))
    (HoareLoop1Contract.ampCtx cc1 (w1v v) α) gL1Req.requires)
  (c2 : Ctx) (hv2 : HoareLoop2Coherent.Values c2 (v "dim") (v "D") (v "cl") (TB.pr (v "i") - 1)
    (v "dlogBase") (cb2 v))
  (hr2 : ∀ α, SProp'.holds gDefs (HoareLoop2Coherent.fuel F2 (v "D") (v "cl")) (ampC c2 α)
    HoareLoop2Coherent.loopRow.requires)
  (cc3 : Ctx) (hv3 : ∀ s, cc3.lookupVar s = (w3v TB v s : ℂ))
  (ht3 : ∀ n, cc3.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)) (hT3 : TB.At cc3)
  (hr3 : ∀ (k : Nat) α, SProp'.holds l3Defs (rowFuel F3 (bindValues (w3v TB v) "rec" k))
    (ampC (cc3.withVar "rec" (k : ℂ)) α) draft.requires)
  (hrb3 : cc3.recBase = w3v TB v "top")
  (cc4 : Ctx) (hv4 : ∀ s, cc4.lookupVar s = (w4v v s : ℂ))
  (ht4 : ∀ n, cc4.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hb4 : ∀ n, cc4.lookupArr "Tbar" n = (tb n : ℂ)) (hT4 : TB.At cc4)
  (hr4 : ∀ α, SProp'.holds gDefs (HoareLoop4StepCells.fuel F4 (w4v v)) (ampC cc4 α)
    gL4Req.requires)
  (cc5 : Ctx) (hv5 : ∀ s, cc5.lookupVar s = (w5v TB v s : ℂ))
  (ht5 : ∀ n, cc5.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hb5 : ∀ n, cc5.lookupArr "Tbar" n = (tb n : ℂ)) (hT5 : TB.At cc5)
  (hr5 : ∀ (m : Nat) α, SProp'.holds HoareUnloop3Coherent.l3Defs
    (tpFuel F5 (bindValues (w5v TB v) "rec" m))
    (ampC (cc5.withVar "rec" (m : ℂ)) α) draftTop.requires)
  (c6 : Ctx) (hv6 : HoareUnloop2Coherent.Values c6 (v "dim") (v "D") (v "cl") (TB.pr (v "i") - 1)
    (v "dlogBase") (cb6 v))
  (hr6 : ∀ α, SProp'.holds gDefs (HoareUnloop2Coherent.fuel F6 (v "D") (v "cl")) (ampC c6 α)
    HoareUnloop2Coherent.loopRow.requires)

/-- a member's label after the first loop -/
noncomputable def rIn (x : Nat × Nat × Nat) : Nat → Bool :=
  oneLab v (givenW (w3v TB v)) x.1 x.2.1 (D1 v aenv (dAf TB v) x.2.1) x.2.2 0 0

/-- a member's label after the unit -/
noncomputable def rOut (x : Nat × Nat × Nat) : Nat → Bool :=
  oneLab v [] x.1 x.2.1 (dAf1 TB v x.2.1)
    ((x.2.2 + accSum TB v (TB.gr (v "i") ^ dAf1 TB v x.2.1 % TB.pr (v "i")) (v "W4")) % v "trunc")
    0 0

include N Vv hp hpl hpc hv1 ht1 hT1 hr1 hv2 hr2 hv3 ht3 hT3 hr3 hrb3 hv4 ht4 hb4 hT4 hr4 hv5 ht5 hb5
  hT5 hr5 hv6 hr6 in
/-- the five later calls on a pair of members: the pair of the first loop's output labels
moves to the pair of the unit's output labels, the five calls' records forgotten -/
theorem rest_pair (p q : Nat × Nat × Nat) (hpm : p.2.1 < 2 ^ v "m" ∧ p.2.2 < v "trunc")
    (hqm : q.2.1 < 2 ^ v "m" ∧ q.2.2 < v "trunc") :
    forgetRest (v "dim") (restRecs TB v F2 F5 F6 c2 cc5 c6)
        (c_eval (restBody TB v aenv tb) (outerOf (v "dim") (rIn TB v aenv p) (rIn TB v aenv q))) =
      forgetRest (v "dim") (restRecs TB v F2 F5 F6 c2 cc5 c6)
        (outerOf (v "dim") (rOut TB v p) (rOut TB v q)) := by
  set R := restRecs TB v F2 F5 F6 c2 cc5 c6
  -- the chain on any family of members in range
  have chain : ∀ (S : Finset (Nat × Nat × Nat)) (a : Nat × Nat × Nat → ℂ),
      (∀ x ∈ S, x.2.1 < 2 ^ v "m" ∧ x.2.2 < v "trunc") →
      forgetRest (v "dim") R (c_eval (restBody TB v aenv tb) (superOf (v "dim") S a (rIn TB v aenv))) =
        forgetRest (v "dim") R (superOf (v "dim") S a (rOut TB v)) := fun S a hS ↦
    rest_chain TB v N Vv hp hpl hpc F1 F2 F3 F4 F5 F6 aenv tb cc1 hv1 ht1 hT1 hr1 c2 hv2 hr2 cc3
      hv3 ht3 hT3 hr3 hrb3 cc4 hv4 ht4 hb4 hT4 hr4 cc5 hv5 ht5 hb5 hT5 hr5 c6 hv6 hr6 S a hS _
      (HoareLoop3Coherent.brInv_input S a (rIn TB v aenv))
  -- tags for the two members
  let tg : Bool → Nat → Bool := fun z _ ↦ z
  have hp := ReadoutGraphSupport.pair_of_two_family
    ((ReadoutGraphSupport.evalLin (resetChain (v "dim") R)).comp
      (ReadoutGraphSupport.evalLin (restBody TB v aenv tb)))
    (ReadoutGraphSupport.evalLin (resetChain (v "dim") R)) (tg false) (tg true)
    (fun t ↦ rIn TB v aenv (if t 0 then q else p)) (fun t ↦ rOut TB v (if t 0 then q else p))
    (fun _ ↦ 1) (fun b ↦ by
      show forgetRest (v "dim") R (c_eval (restBody TB v aenv tb) (superOf (v "dim") Finset.univ b
          (fun z ↦ rIn TB v aenv (if (if z then tg true else tg false) 0 then q else p)))) =
        forgetRest (v "dim") R (superOf (v "dim") Finset.univ (fun z ↦ b z * 1)
          (fun z ↦ rOut TB v (if (if z then tg true else tg false) 0 then q else p)))
      have e1 : (fun z : Bool ↦ rIn TB v aenv (if (if z then tg true else tg false) 0 then q else p)) =
          fun z ↦ rIn TB v aenv (if z then q else p) := by
        funext z; cases z <;> rfl
      have e2 : (fun z : Bool ↦ rOut TB v (if (if z then tg true else tg false) 0 then q else p)) =
          fun z ↦ rOut TB v (if z then q else p) := by
        funext z; cases z <;> rfl
      simp only [mul_one]
      rw [e1, e2]
      by_cases hpq : p = q
      · subst hpq
        simp only [ite_self]
        rw [superOf_two_eq p (rIn TB v aenv) b, superOf_two_eq p (rOut TB v) b]
        exact chain {p} _ (fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact hpm)
      · rw [superOf_two_ne p q hpq (rIn TB v aenv) b, superOf_two_ne p q hpq (rOut TB v) b]
        exact chain {p, q} _ (fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with h | h
          · rw [h]; exact hpm
          · rw [Finset.mem_singleton.mp h]; exact hqm))
  change forgetRest (v "dim") R (c_eval (restBody TB v aenv tb)
      (outerOf (v "dim") (rIn TB v aenv p) (rIn TB v aenv q))) =
    forgetRest (v "dim") R ((1 * star 1) • outerOf (v "dim") (rOut TB v p) (rOut TB v q)) at hp
  rw [hp, star_one, mul_one, one_smul]

include N hp in
/-- the first loop's output label with the third loop's given records named reads them clean:
it is the label with no record named -/
theorem rIn_eq (x : Nat × Nat × Nat) (q : Nat) :
    rIn TB v aenv x q = oneLab v [] x.1 x.2.1 (D1 v aenv (dAf TB v) x.2.1) x.2.2 0 0 q := by
  unfold rIn
  by_cases hq : q ∈ givenW (w3v TB v)
  · have g := N.geo
    have := g.rb_top; have := g.recs_fit
    have hb := one_prime_band v g
    have hcs : v "cb" ≤ cb3 v ∧ cb4 v ≤ v "cb" + pW v := by
      constructor
      · unfold cb3 cb2; omega
      · have := cb6_end v; unfold cb6 cb5 at this; omega
    have hrs : rs v = (v "W3a" - 2) * v "W3b" + 2 := rfl
    have hW := w3_given4 TB v N hp q hq
    have hlhs : oneLab v (givenW (w3v TB v)) x.1 x.2.1 (D1 v aenv (dAf TB v) x.2.1) x.2.2 0 0 q
        = false := by
      unfold oneLab; rw [if_pos hq, Nat.zero_testBit]
    rw [hlhs]
    unfold oneLab
    have htop : v "top" ≤ q := wpos_top v (w3v TB v) g (w3_rel TB v N hp) q hq
    rw [if_neg List.not_mem_nil]
    have := g.exp_dlog; have := g.dlog_acc; have := g.acc_res; have := g.res_help
    have := g.help_addr; have := g.addr_top; have := g.top_cb
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]
    split_ifs with h1 h2
    · rfl
    · rfl
    · exfalso
      rcases hW with h | h
      · exact h2 ⟨h.1, by omega⟩
      · exact h1 ⟨by omega, by omega⟩
  · unfold oneLab
    rw [if_neg hq, if_neg List.not_mem_nil]

include N hp hv2 hr2 hv5 ht5 hb5 hT5 hr5 hv6 hr6 in
/-- the five calls' records lie in this prime's record band or its third-loop band -/
theorem restRecs_band (x : Nat) (hx : x ∈ restRecs TB v F2 F5 F6 c2 cc5 c6) :
    (v "cb" ≤ x ∧ x < v "cb" + pW v) ∨ (rb v ≤ x ∧ x < rb v + rs v) := by
  have g := N.geo
  have hrs : rs v = (v "W3a" - 2) * v "W3b" + 2 := rfl
  have hcs : v "cb" ≤ cb2 v ∧ cb2 v ≤ cb3 v ∧ cb3 v ≤ cb4 v ∧ cb4 v ≤ cb5 v ∧ cb5 v ≤ cb6 v ∧
      cb6 v + l2W v = v "cb" + pW v := by
    exact ⟨by unfold cb2; omega, by unfold cb3; omega, by unfold cb4; omega, by unfold cb5; omega,
      by unfold cb6; omega, cb6_end v⟩
  unfold restRecs at hx
  rcases List.mem_append.mp hx with h6 | hx
  · have := rest6 F6 c6 v (TB.pr (v "i") - 1) hv6 hr6 x h6
    exact Or.inl ⟨by omega, by omega⟩
  rcases List.mem_append.mp hx with hw | hx
  · rcases w3_given4 TB v N hp x hw with h | h
    · exact Or.inr ⟨h.1, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
  rcases List.mem_append.mp hx with h5 | hx
  · have := (rest5 F5 cc5 TB v N hp aenv tb hv5 ht5 hb5 hT5 hr5 x h5).1
    exact Or.inl ⟨by omega, by omega⟩
  rcases List.mem_append.mp hx with h4 | hx
  · rw [HoareAddNoCarryCoherent.mem_recs] at h4
    obtain ⟨k, hk, rfl⟩ := h4
    have hband4 : v "W4" * stepSize (w4v v) = HoareUnloop3RecordSource.fourthWidth v := (w4_rel TB v N hp).band
    have h45 : cb5 v = cb4 v + HoareUnloop3RecordSource.fourthWidth v := rfl
    exact Or.inl ⟨by omega, by omega⟩
  rcases List.mem_append.mp hx with h3 | hx
  · have := rest3 TB v N hp x h3
    exact Or.inl ⟨by omega, by omega⟩
  rcases List.mem_append.mp hx with h2 | hx
  · have := rest2 F2 c2 v (TB.pr (v "i") - 1) hv2 hr2 x h2
    exact Or.inl ⟨by omega, by omega⟩
  · exact absurd hx List.not_mem_nil

include N hp hv2 hr2 hv5 ht5 hb5 hT5 hr5 hv6 hr6 in
/-- the five calls' records are this prime's: in its region, below the register's top -/
theorem restRecs_reg (x : Nat) (hx : x ∈ restRecs TB v F2 F5 F6 c2 cc5 c6) :
    RegP v x ∧ x < v "dim" := by
  have g := N.geo
  have := g.rb_top; have := g.recs_fit; have := g.recTop_dim
  have hb := one_prime_band v g
  have hr := rb_ge' v g
  rcases restRecs_band TB v N hp F2 F5 F6 aenv tb c2 hv2 hr2 cc5 hv5 ht5 hb5 hT5 hr5 c6 hv6 hr6 x hx
    with h | h
  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩))))), by omega⟩
  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1, by omega⟩))))), by omega⟩

include N hp hv2 hr2 hv5 ht5 hb5 hT5 hr5 hv6 hr6 in
/-- the five calls' records are wires of the prime's band list `oR` -/
theorem restRecs_oR (x : Nat) (hx : x ∈ restRecs TB v F2 F5 F6 c2 cc5 c6) : x ∈ oR v := by
  have hd := (restRecs_reg TB v N hp F2 F5 F6 aenv tb c2 hv2 hr2 cc5 hv5 ht5 hb5 hT5 hr5 c6 hv6 hr6
    x hx).2
  unfold oR
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hd, decide_eq_true
    (restRecs_band TB v N hp F2 F5 F6 aenv tb c2 hv2 hr2 cc5 hv5 ht5 hb5 hT5 hr5 c6 hv6 hr6 x hx)⟩

include N Vv hp hpl hpc hv1 ht1 hT1 hr1 hv2 hr2 hv3 ht3 hT3 hr3 hrb3 hv4 ht4 hb4 hT4 hr4 hv5 ht5 hb5
  hT5 hr5 hv6 hr6 in
/-- the five later calls as a stage of the branch invariant, from their framed pair rows: every
admitted label holding the first loop's output on this prime's region moves to the unit's output -/
theorem rest_stage (W B : List Nat) (hW : ∀ x ∈ W, x < v "dim") (hB : ∀ x ∈ B, x < v "dim")
    (hWB : ∀ x ∈ B, ∀ q ∈ W, q ≠ x) (hBreg : ∀ x ∈ B, ¬ RegP v x)
    (hWreg : ∀ x ∈ W, ¬ RegP v x)
    {κ : Type} (T : Finset κ) (amp : Nat → κ → ℂ) (lb : Nat → κ → Nat → Bool)
    (rho : DensityMat (v "dim")) (I : BrInv W B T amp lb rho)
    (hlab : ∀ m < 2 ^ W.length, ∀ x ∈ T, wordsP v (lb m x) ∈ SxP v ∧
      ∀ q, q < v "dim" →
        rIn TB v aenv (bitWord (lb m x) (v "dim"), wordsP v (lb m x)) q = lb m x q) :
    BrInv W (restRecs TB v F2 F5 F6 c2 cc5 c6 ++ B) T amp
      (fun m x ↦ rOut TB v (bitWord (lb m x) (v "dim"), wordsP v (lb m x)))
      (c_eval (restBody TB v aenv tb) rho) := by
  have hR := restRecs_reg TB v N hp F2 F5 F6 aenv tb c2 hv2 hr2 cc5 hv5 ht5 hb5 hT5 hr5 c6 hv6 hr6
  have I1 := stage_local W B (restRecs TB v F2 F5 F6 c2 cc5 c6) hW hB (fun x hx ↦ (hR x hx).2) hWB
    (fun x hx q hq he ↦ hWreg q hq (he ▸ (hR x hx).1)) (RegP v) hBreg hWreg (SxP v) (wordsP v)
    (wordsP_reg v N)
    (fun z x ↦ rIn TB v aenv (z, x)) (fun z x ↦ rOut TB v (z, x))
    (fun z x q hq ↦ by
      beta_reduce; rw [rIn_eq TB v N hp aenv]; exact oneLab_spect v _ _ _ _ q hq)
    (fun z z' x q hq ↦ by
      beta_reduce; rw [rIn_eq TB v N hp aenv, rIn_eq TB v N hp aenv]
      exact oneLab_reg v _ _ _ _ _ q hq)
    (fun z x q hq ↦ oneLab_spect v _ _ _ _ q hq)
    (fun z z' x q hq ↦ oneLab_reg v _ _ _ _ _ q hq)
    (fun _ ↦ 1) (restBody TB v aenv tb)
    (fun z _ x hx z' _ x' hx' ↦ by
      rw [star_one, mul_one, one_smul]
      have hx1 := Finset.mem_product.mp hx
      have hx2 := Finset.mem_product.mp hx'
      exact rest_pair TB v N Vv hp hpl hpc F1 F2 F3 F4 F5 F6 aenv tb cc1 hv1 ht1 hT1 hr1 c2 hv2 hr2
        cc3 hv3 ht3 hT3 hr3 hrb3 cc4 hv4 ht4 hb4 hT4 hr4 cc5 hv5 ht5 hb5 hT5 hr5 c6 hv6 hr6
        (z, x) (z', x') ⟨Finset.mem_range.mp hx1.1, Finset.mem_range.mp hx1.2⟩
        ⟨Finset.mem_range.mp hx2.1, Finset.mem_range.mp hx2.2⟩)
    T amp lb rho I hlab
  exact FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr I1 hW (fun _ _ _ _ ↦ mul_one _)
    (fun _ _ _ _ _ _ ↦ rfl)

end restpair

#verify_clean rest_pair
#verify_clean rest_stage
#verify_clean restRecs_oR

end FormalRV.Audit.Gidney2025.OnePrimeFramed
