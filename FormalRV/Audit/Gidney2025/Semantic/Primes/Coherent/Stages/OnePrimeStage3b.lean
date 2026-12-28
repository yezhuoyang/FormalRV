import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Stages.OnePrimeStage3

/-!
# The third loop as a branching stage

This module makes the third loop a branching stage of the branch invariant (`l3_stage`): its parsed
given row, read at every reading `k` of its records (the row bound at `rec = k`), gives the branch
rows, and the row bound at any reading forgets the same wires (`l3Rest_rec`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.QParam.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.BasisForget (restWires_lt mem_restWires)
open HoareLoop3Coherent (lab0 outLab givenW keyBranch keyL S0 endN mzB outWires coherentRow
  l3Defs rowFuel BrInv loopRow_requires_of_coherentRow layout_of_coherentRow modulus_eq named_iff)
open HoareLoop4LawNumeric (bind_values)
open HoareDlogTables (Tables)

/-- a label holding a reading on distinct record wires has that reading as its key -/
theorem keyL_of_bits (ws : List Nat) (hws : ws.Nodup) (f : Nat → Bool) (m : Nat)
    (hm : m < 2 ^ ws.length) (hf : ∀ q ∈ ws, f q = m.testBit (ws.idxOf q)) : keyL ws f = m := by
  unfold keyL
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < ws.length
  · rw [testBit_bitWord _ _ _ hj]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    rw [hf _ (List.getElem_mem hj), hws.idxOf_getElem j hj]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitWord_lt _ _)
      (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- the third loop's output label reads its given records as the reading -/
theorem outLab_key {w : String → Nat} (G : L3Geo w) (hend : endN w ≤ w "recBase")
    (py k z d : Nat) (hk : k < 2 ^ (givenW w).length) :
    keyL (givenW w) (outLab w py k z d) = k := by
  have := G.mz_lo; have := G.mz_hi
  refine keyL_of_bits _ G.nodup _ k hk (fun q hq ↦ ?_)
  have hmz : ¬ (mzB w ≤ q ∧ q < mzB w + (w "ell" + 1)) := by
    rcases G.given q hq with h | h <;> omega
  rw [outLab_ite w G.nodup, ite_eq_right hmz, ite_eq_left hq]

section rec
variable (F : Nat) (cc : Ctx) (w : String → Nat) (aenv : ArrEnv)
  (hw : ∀ s, cc.lookupVar s = (w s : ℂ))
  (ht : ∀ n, cc.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (TB : Tables) (hT : TB.At cc)
  (hr : ∀ (k : Nat) α, SProp'.holds l3Defs (rowFuel F (Symbolic.Env.update w "rec" k))
    (ampC (cc.withVar "rec" (k : ℂ)) α) coherentRow.requires)
include hw ht hT hr

/-- the row bound at any reading forgets the same wires: those its `ensures` leaves unnamed -/
theorem l3Rest_rec (k : Nat) :
    l3Rest F (cc.withVar "rec" (k : ℂ)) (Symbolic.Env.update w "rec" k) =
      restWires (w "dim") (outWires w) := by
  have hw' : ∀ s, (cc.withVar "rec" (k : ℂ)).lookupVar s = (Symbolic.Env.update w "rec" k s : ℂ) :=
    bind_values cc w hw "rec" k
  have ht' : ∀ n, (cc.withVar "rec" (k : ℂ)).lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ) :=
    fun n ↦ by simpa [Ctx.withVar, Ctx.lookupArr] using ht n
  have hwa : ∀ s, (ampC (cc.withVar "rec" (k : ℂ)) 0).lookupVar s =
      (Symbolic.Env.update w "rec" k s : ℂ) := fun s ↦ hw' s
  have hold := loopRow_requires_of_coherentRow _ _ (hr k 0)
  obtain ⟨h, htop⟩ := layout_of_coherentRow _ _ (Symbolic.Env.update w "rec" k) hwa (hr k 0)
  obtain ⟨hmod, hmle⟩ := modulus_eq (F + 2 * Symbolic.Env.update w "rec" k "W3a" +
    2 * Symbolic.Env.update w "rec" k "W3b" + 40) _ (Symbolic.Env.update w "rec" k) hwa h aenv
    (fun n ↦ ht' n) TB hT hold
  have hp1 : 1 < TB.pr (Symbolic.Env.update w "rec" k "i") := by have := h.modulus_pos; omega
  have hcap : TB.pr (Symbolic.Env.update w "rec" k "i") ≤
      2 ^ (Symbolic.Env.update w "rec" k "W3b" * Symbolic.Env.update w "rec" k "w3") := by
    rw [← hmod]; exact hmle.trans (Nat.pow_le_pow_right (by norm_num) h.covers_residue)
  have hpg : 2 * Symbolic.Env.update w "rec" k "w3" + 1 ≤
    2 ^ (2 * Symbolic.Env.update w "rec" k "w3") :=
    Nat.lt_two_pow_self
  have ha := h.outer_count
  obtain ⟨G, hG⟩ : ∃ G, rowFuel F (Symbolic.Env.update w "rec" k) = G + 1 :=
    ⟨rowFuel F (Symbolic.Env.update w "rec" k) -
      1, by unfold rowFuel HoareLoop3TableAgreement.fuel; omega⟩
  have hGb : 2 * Symbolic.Env.update w "rec" k "W3a" + 2 * Symbolic.Env.update w "rec" k "W3b" +
    20 ≤ G := by
    unfold rowFuel HoareLoop3TableAgreement.fuel at hG; omega
  have eo : outWires (Symbolic.Env.update w "rec" k) = outWires w := rfl
  have ed : Symbolic.Env.update w "rec" k "dim" = w "dim" := rfl
  unfold l3Rest restWires
  rw [hG, ed]
  apply List.filter_congr
  intro q _
  rw [decide_eq_decide, named_iff G _ (Symbolic.Env.update w "rec" k) hw' hpg ha TB hT hp1 hcap hGb,
    eo]

/-- the third loop as a branching stage of the branch invariant, from its parsed given row -/
theorem l3_stage (hrb : cc.recBase = w "top") (G3 : L3Geo w) (hend : endN w ≤ w "recBase")
    (W B : List Nat) (hW : ∀ x ∈ W, x < w "dim") (hB : ∀ x ∈ B, x < w "dim")
    (hWB : ∀ x ∈ B, ∀ q ∈ W, q ≠ x) (hBs : ∀ x ∈ B, Spect3 w x) (hWs : ∀ x ∈ W, Spect3 w x)
    {κ : Type} (T : Finset κ) (amp : Nat → κ → ℂ) (lb : Nat → κ → Nat → Bool)
    (rho : DensityMat (w "dim")) (I : BrInv W B T amp lb rho)
    (hlab : ∀ m < 2 ^ W.length, ∀ x ∈ T,
      (canon3 w (lb m x)).2 ∈ Finset.range (2 ^ (w "W3a" * w "w3")) ∧
      ∀ q, q < w "dim" →
        lab0 w (bitWord (lb m x) (w "dim")) (canon3 w (lb m x)).2 q = lb m x q) :
    BrInv (W ++ givenW w) (restWires (w "dim") (outWires w) ++ B) T
      (fun M x ↦ amp (M % 2 ^ W.length) x *
        l3κ TB (Symbolic.Env.update w "rec" (M / 2 ^ W.length))
        (canon3 w (lb (M % 2 ^ W.length) x)).2)
      (fun M x ↦ outLab w (HoareUnloop3Coherent.oldN TB (w "w3") (w "i")
          (canon3 w (lb (M % 2 ^ W.length) x)).2 (w "W3a" - 2)) (M / 2 ^ W.length)
        (bitWord (lb (M % 2 ^ W.length) x) (w "dim")) (canon3 w (lb (M % 2 ^ W.length) x)).2)
      (c_eval (HoareLoop3BodyParentContract.command w aenv) rho) := by
  have hbr (k : Nat) := l3_branch F (cc.withVar "rec" (k : ℂ)) (Symbolic.Env.update w "rec" k) aenv
    (bind_values cc w hw "rec" k) (fun n ↦ by simpa [Ctx.withVar, Ctx.lookupArr] using! ht n)
    TB hT (by simpa [Ctx.withVar, Symbolic.Env.update] using! hrb) (hr k)
  have hmem (z x : Nat) (hz : z < 2 ^ w "dim") (hx : x ∈ Finset.range (2 ^ (w "W3a" * w "w3")))
      (k : Nat) : (z, x) ∈ S0 (Symbolic.Env.update w "rec" k) :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr hz, hx⟩
  exact stage_local_branch W B (restWires (w "dim") (outWires w)) (givenW w) hW hB
    (fun x hx ↦ restWires_lt _ _ x hx) G3.given_dim hWB
    (fun x hx q hq he ↦ (mem_restWires _ _ x hx).2 (he ▸ outWires_of_spect q (hWs q hq)))
    (fun x hx q hq he ↦ given_not_spect G3 q hq (he ▸ hBs x hx))
    (fun x hx q hq he ↦ (mem_restWires _ _ x hx).2 (he ▸ given_outWires G3 q hq))
    (fun q ↦ ¬ Spect3 w q) (fun x hx hn ↦ hn (hBs x hx)) (fun x hx hn ↦ hn (hWs x hx))
    (Finset.range (2 ^ (w "W3a" * w "w3"))) (fun f ↦ (canon3 w f).2) (words3_reg G3)
    (fun z d ↦ lab0 w z d)
    (fun k z d ↦ outLab w (HoareUnloop3Coherent.oldN TB (w "w3") (w "i") d (w "W3a" - 2)) k z d)
    (fun z x q hq ↦ lab0_spect3 w z x q (not_not.mp hq))
    (fun z z' x q hq ↦ lab0_reg3 w z z' x q hq)
    (fun k z x q hq ↦ outLab_spect3 G3 _ k z x q (not_not.mp hq))
    (fun k z z' x q hq ↦ outLab_reg3 G3 _ k z z' x q hq)
    (fun k hk z x ↦ outLab_key G3 hend _ k z x hk)
    (fun k d ↦ l3κ TB (Symbolic.Env.update w "rec" k) d)
    (HoareLoop3BodyParentContract.command w aenv)
    (fun z hz x hx z' hz' x' hx' ↦ (hbr 0 (z, x) (z', x') (hmem z x hz hx 0)
      (hmem z' x' hz' hx' 0)).1)
    (fun k hk z hz x hx z' hz' x' hx' ↦ by
      have hb := (hbr k (z, x) (z', x') (hmem z x hz hx k) (hmem z' x' hz' hx' k)).2
      rw [l3Rest_rec F cc w aenv hw ht TB hT hr k] at hb
      exact hb)
    T amp lb rho I hlab

end rec

#verify_clean keyL_of_bits
#verify_clean outLab_key
#verify_clean l3Rest_rec
#verify_clean l3_stage

end FormalRV.Audit.Gidney2025.OnePrimeFramed
