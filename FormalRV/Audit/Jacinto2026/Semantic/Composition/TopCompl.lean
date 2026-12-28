import FormalRV.Audit.Jacinto2026.Semantic.Composition.Top
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Semiclassical.ReferenceCompl

/-!
# The coset deviation of `jacinto2026`, through the complement

`Top.jc_top_semantic` spends the padding as `2^{-ehB}`, the most its guard `4^(ehB+1)·K ≤ 2^cm`
admits: `2^{-3}` per run at `c_pad = 28`. The final state is the same one (`Top.jc_final_family`),
and a normalised state's failure mass moves by less: it reads a recoverable outcome with probability
at least `1 − (√ehTail + √(2K/2^cm))²`, `K = 2·numMults·(numWinMul + 2)` (`jc_recoverable_compl`),
with no guard. This keeps the deviation in the number of additions `K` and the padding, not in a
rounded power of two: at zero tail it is `2·K·2^{-cm}`, `2^{-cm+1}` per step.
`jc_recoverable_compl_full` discharges the gadget contracts.

The parsed row's `outcomes` clause is unchanged, and so is its proof.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Jacinto2026.Driver

open FormalRV.Audit.GidneyEkera2021 FormalRV.Audit.Shared
open scoped ComplexOrder BigOperators Classical
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.Hoare
open FormalRV.QParam.GateLang
open FormalRV.Audit.Jacinto2026.Semantic (jcGadgets jcProgram jcDefs jcTop)
open FormalRV.Audit.Shared.WordContract (word)
open FormalRV.Audit.Shared.Semiclassical
  (qpeW qpeRecs qpeRecs_mem qpePhi qpePos qpeRegs QPELayout qpe_bound_compl)
open Matrix
open FormalRV.Shor.EkeraHastad.Recover (Recoverable ehTail)
open FormalRV.QParam (elabAt)

/-- The probability of the recoverable event of a run of the command `B` on `|0⟩`. -/
noncomputable def jcRunEvent (F : Nat) (c : Ctx) (dim : Nat) (B : BaseCom dim) : ℝ :=
  (eventProb jcDefs (F + 6) c dim (c_eval B (word dim 0 * (word dim 0)ᴴ))
    FormalRV.Audit.ReadBaseEvent.eventRec).re

/-- **The final state of `jacinto2026` reads a recoverable outcome with probability at least
`1 − (√ehTail + √(2K/2^cm))²`**, `K = 2·numMults·(numWinMul + 2)`, for every context meeting the top
`requires`, under the two gadget contracts. -/
theorem jc_recoverable_compl (F fuel f0 : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx)
    (v : String → Nat) (T : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, jcTop.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF jcDefs (F + 6) c width))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hreq : SProp'.holds jcDefs (F + 6) c jcTop.requires)
    (hcon : JcContracts (v "dim") aenv v T f0) :
    ∃ B : BaseCom (v "dim"),
      (elabAt jcGadgets aenv (fuel + f0 + 13) env jcProgram).toBaseCom aenv (v "dim") venv 0 =
        some B ∧
      Runway.rwComplBound (ehTail (v "ehL") (v "ehM") (v "ehA") (v "ehR0"))
          (2 * v "numMults" * (v "numWinMul" + 2)) (v "cm") ≤
        jcRunEvent F c (v "dim") B := by
  have R := jc_req_of_requires F c v T hv hT hreq
  -- the point
  have hb := R.bits
  have hwE := R.wExp
  have hwM := R.wMul
  have hnA := R.nA
  have hL := R.ehL
  have hM := R.ehM
  have hjL := R.jL
  have hcm0 := R.cm0
  have hcmb := R.cmb
  have hnE : v "nA" + v "ehL" = 3029 := by rw [hnA, hL, hM]
  have hnM : v "numMults" = 606 := by rw [R.nM, hnE, hwE]
  have hnF : v "numFullExp" = 605 := by have := R.nFE; omega
  have hqF : ∀ k < v "numFullExp", qpeW (v "wExp") (jcNE v) k = v "wExp" := by
    intro k hk
    unfold qpeW jcNE
    rw [hnE, hwE]
    rw [hnF] at hk
    split_ifs <;> omega
  have hqL : qpeW (v "wExp") (jcNE v) (v "numFullExp") = jcNE v - v "numFullExp" * v "wExp" := by
    unfold qpeW jcNE
    rw [hnE, hwE, hnF]
    decide
  have hX := R.wr
  have hrb := R.rb
  have hiR := R.initRec
  have hrecS := R.recS
  have hxa := R.xa
  have hab := R.ab
  have hbc := R.bc
  have htc := R.tc
  have hfit := R.fit
  have hN1 : 1 < v "N" := by have := R.g1; have := R.gN; omega
  have hrec : c.recBase = jcRb v := by
    obtain ⟨width, hw, hr⟩ := hrecord
    have hq : jcTop.qWidth = some (.add (.var "tBase") (.var "bits")) := rfl
    rw [hq] at hw
    cases Option.some.inj hw
    simpa only [evalF_add_any, evalF_var_any, hv, ← Nat.cast_add, toN_natCast] using hr
  -- the program's final state
  obtain ⟨CA, CB, Mf, hlow, hfam0, hBall⟩ := jc_final_family F fuel f0 env venv aenv c v T hv hargs
    hrecord hT hreq hcon
  have eRb : jcRb v = v "tBase" + v "bits" := rfl
  have eNS : jcNS v = v "jL" - 1 + v "bits" := rfl
  have eNE : jcNE v = v "nA" + v "ehL" := rfl
  have eC0 : jcC0 v = v "tBase" + v "bits" + 2 * v "initRec" := rfl
  have hL1 : 1 * v "jL" = v "jL" := Nat.one_mul _
  obtain ⟨ρf, hρf⟩ : ∃ ρ, ρ = c_eval (jcProgCom (v "dim") (v "aBase") (v "expWire")
      (jcRb v + v "readBase") (v "nA") (v "wExp") (jcNE v) (v "numFullExp") CA CB Mf)
      (word (v "dim") 0 * (word (v "dim") 0)ᴴ) := ⟨_, rfl⟩
  have hfam := hfam0
  rw [← hρf] at hfam
  have hpsd : ρf.PosSemidef := by
    rw [hρf]
    exact FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving _ _
      (Matrix.posSemidef_self_mul_conjTranspose _)
  -- the bound
  obtain ⟨p, q, hpp, hqq, hpq, hNpq, hD⟩ := R.factors
  have hcop : (v "g").Coprime (v "N") := Nat.coprime_of_mul_modEq_one (v "gInv") R.ginv
  have hcover : Runway.vwWidthN 1 (v "bits") (v "jL") ≤ v "numWinMul" * v "wMul" := by
    have h1 := Nat.div_add_mod (v "jL" + v "wMul" - 1) (v "wMul")
    have h2 := Nat.mod_lt (v "jL" + v "wMul" - 1) (show 0 < v "wMul" by omega)
    rw [← R.nWc, Nat.mul_comm] at h1
    simp only [FormalRV.Audit.Shared.Runway.vwWidthN, Nat.sub_self, Nat.zero_mul, Nat.zero_add]
    omega
  have LY' : QPELayout (v "aBase") (v "bBase") (1 * v "jL") (v "expWire") (v "wExp")
      (jcRb v + v "readBase") (v "ehL" + v "ehM" + v "ehL") := by
    rw [hL1]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hfam' := hfam
  rw [eNE, hnA] at hfam'
  have hbound0 := qpe_bound_compl T c (P := 1) (G := v "bits") (L := v "jL") (cm := v "cm")
    (N := v "N") (g := v "g") (gInv := v "gInv") (d := v "ehD") (wM := v "wMul")
    (nM := v "numMults") (nW := v "numWinMul") (tSize := v "tSize") (ℓ := v "ehL") (m := v "ehM")
    (A := v "ehA") (r₀ := v "ehR0") (J0 := 1) LY' (Nat.two_pow_pos _)
    (by omega) (by omega) (by omega) (by omega) hjL (by norm_num) (by omega) (by omega)
    (by omega) hN1 hpp hqq hpq hNpq R.odd hD hcop R.ginv
    (le_of_lt (by rw [Nat.one_mul]; exact R.Nbits)) (Or.inl rfl) hcover
    (fun k hk pass hpass j hj a ha ↦ by
      have h := R.table k hk pass hpass j hj a (by rw [R.ts]; exact ha)
      rw [show (v "bits" + v "bits" - 1) / v "bits" = 1 by rw [hb], hnA] at h
      exact h)
    (by omega) (by rw [hL, hM, hnM, hwE]; norm_num) R.ehD (by rw [← hnA]; exact R.guard)
    (by rw [← hnA]; exact R.nA5) R.ehA R.ehR0 R.ehR0M
    ρf _ (fun w hw ↦ by have := hBall w hw; omega) (fun w hw ↦ Or.inl (hBall w hw).2) hfam'
  -- the outcome
  have hev := FormalRV.Audit.ReadBaseEvent.eventProb_eq_band F c (v "dim") (v "readBase") (v "nA")
    (v "ehM") (v "ehL") (v "ehD") (v "ehA") (v "ehR0") (hv _) (hv _) (hv _) (hv _) (hv _) (hv _)
    (hv _) (by rw [hrec]; omega) ρf
  rw [hnA] at hev
  refine ⟨_, hlow, ?_⟩
  unfold jcRunEvent
  rw [← hρf, jacinto_resource_definitions, hev]
  simp only [Complex.re_sum, apply_ite, Complex.zero_re]
  rw [hrec]
  have hK : 2 * v "numMults" * (1 * v "numWinMul" + 1 + 1) = 2 * v "numMults" *
    (v "numWinMul" + 2) := by
    ring
  rw [hK] at hbound0
  exact hbound0

/-- `jc_recoverable_compl` with both gadget contracts discharged, as `Top.jc_top_semantic_full`. -/
theorem jc_recoverable_compl_full (F fuel : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx)
    (v : String → Nat) (T KC KCbar : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, jcTop.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF jcDefs (F + 6) c width))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hTT : ∀ r, FormalRV.Core.Symbolic.tableOf aenv "T" r = T r)
    (hKC : ∀ r, c.lookupArr "KC" r = (KC r : ℂ))
    (hKCb : ∀ r, c.lookupArr "KCbar" r = (KCbar r : ℂ))
    (hKCT : ∀ r, FormalRV.Core.Symbolic.tableOf aenv "KC" r = KC r)
    (hKCbT : ∀ r, FormalRV.Core.Symbolic.tableOf aenv "KCbar" r = KCbar r)
    (hreq : SProp'.holds jcDefs (F + 6) c jcTop.requires) :
    ∃ B : BaseCom (v "dim"),
      (elabAt jcGadgets aenv (fuel + (40 + 184) + 13) env jcProgram).toBaseCom aenv
      (v "dim") venv 0 = some B ∧
      Runway.rwComplBound (ehTail (v "ehL") (v "ehM") (v "ehA") (v "ehR0"))
          (2 * v "numMults" * (v "numWinMul" + 2)) (v "cm") ≤
        jcRunEvent F c (v "dim") B := by
  obtain ⟨k1, k2⟩ := jc_tables_of_requires F c v KC KCbar hv hKC hKCb hreq
  have R := jc_req_of_requires F c v T hv hT hreq
  exact jc_recoverable_compl F fuel (40 + 184) env venv aenv c v T hv hargs hrecord hT hreq
    (jc_contracts_of_cosets R hTT (jc_coset_contracts R aenv
      (fun r hr ↦ by rw [kcT, hKCT]; exact k1 r hr)
      (fun r hr ↦ by rw [kcbT, kcT, hKCbT, hKCT]; exact k2 r hr)))

#verify_clean jc_recoverable_compl
#verify_clean jc_recoverable_compl_full

end FormalRV.Audit.Jacinto2026.Driver
