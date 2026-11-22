import FormalRV.Audit.IonQ.Semantic.Composition.Requires
import FormalRV.Audit.IonQ.Semantic.Compilation.Admission.Contracts
import Mathlib.Tactic.Ring

/-!
# IonQ admission: what the top `requires` gives

`IqAdm v`: the clauses of the `ionq` row's `requires` the admission reads, as facts about the
values `v`: the sizes of the arithmetic and the modulus, the fit of the GCD's registers and tape,
the widths of the windows, and the four record budgets.  `iq_adm_of_requires` reads them off the
parsed `requires`, clause by clause.

`sq_budget` and `aff_budget`: the budget clauses for `bSq` and `bAff` bound the records of the
square-subtract and of one point addition as the gadgets lay them out (`Contracts.lenSqLow`,
`lenSqHigh`, `lenSqCross`, `lenAffine`).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation.Admission

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.IonQ.Semantic.Bindings (iqDefs iqTop)

/-- **The clauses of the top `requires` the admission reads.** -/
structure IqAdm (v : String → Nat) : Prop where
  nb4 : 4 ≤ v "nb"
  even : v "nb" % 2 = 0
  kap1 : 1 ≤ v "kappa"
  kapHalf : v "kappa" + 1 ≤ v "nb" / 2
  del1 : 1 ≤ v "delta"
  delHalf : v "delta" ≤ v "nb" / 2
  tau3 : 3 ≤ v "tauz"
  tauFit : 2 * v "kappa" + v "tauz" ≤ v "nb"
  d1 : v "tcD1" ≤ v "tcD0"
  d2 : v "tcD2" ≤ v "tcD0"
  d3 : v "tcD3" ≤ v "tcD0"
  d4 : v "tcD4" ≤ v "tcD0"
  dFit : v "tcD0" + v "nb" / 2 + 2 + v "rho" < v "nb"
  hw2 : 2 ≤ v "hwid"
  gw : v "gwid" = v "tcD0" + v "hwid"
  gwFit : v "gwid" + v "rho" < v "nb"
  gG2 : 2 ≤ v "gG"
  tr1 : 1 ≤ v "gTr"
  trFit : v "gTr" ≤ v "nb" + 2
  mKap : v "nb" + 4 + v "kappa" ≤ v "gM"
  mRho : v "nb" + 4 + v "rho" ≤ v "gM"
  mGw : v "nb" + 4 + v "gwid" ≤ v "gM"
  mG : v "nb" + v "gwid" ≤ v "gM"
  shrink : 1000 * (3 * v "gG" - 1) / 1413 ≤ v "nb" + v "gPad"
  tape : (5 * v "gG" + 1) / 2 ≤ v "gM"
  w2 : 2 ≤ v "wWin"
  ww : v "wWin" ≤ v "w0"
  bRec : v "nb" + 1 + 3 * v "gG" * (v "nb" + 2 + v "gTr") ≤ v "bRec"
  bRpl : 3 * v "gG" * (v "nb" + 2 * v "kappa" + v "delta" + v "tauz" - 2) ≤ v "bRpl"
  bSq : 4 * (v "nb" / 2 * (v "nb" / 2 + 3) / 2) +
      2 * ((v "nb" / 2 + 1) * (v "nb" / 2 + 1 + 3) / 2) + 16 * v "nb" + 55 * v "kappa" +
      9 * v "delta" + 16 * v "rho" + 10 * v "hwid" + 11 * v "gwid" + 10 ≤ v "bSq"
  bAff : 3 * 2 ^ v "wWin" + 4 * (v "nb" + 3 * v "kappa" + v "delta") +
      3 * (v "nb" + v "kappa" + v "delta") + (v "kappa" + v "tauz") + 4 * v "bRec" +
      2 * v "bRpl" + v "bSq" + 5 * v "nb" + (2 ^ (v "wWin" - 1) + 1) * v "wWin" ≤ v "bAff"
  cc1 : v "cc" % 2 = 1
  cck : 2 * v "cc" ≤ 2 ^ v "kappa"

/-- The value of one side of a numeric clause, leaf by leaf; a subtraction leaves its
no-truncation side condition. -/
local macro "iqval " x:ident : tactic => `(tactic| repeat' (first
  | exact evalF_lit_any _ _ _ _
  | exact $x _
  | apply evalF_add_nat
  | apply evalF_mul_nat
  | apply valN_pow
  | (refine valN_fdiv _ _ _ _ _ _ _ ?_ ?_ (by decide))
  | (refine valN_mod _ _ _ _ _ _ _ ?_ ?_ (by decide))
  | (refine valN_sub _ _ _ _ _ _ _ ?_ ?_ ?_)))

/-- **The parsed `requires` gives the clauses.** -/
theorem iq_adm_of_requires (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hreq : SProp'.holds iqDefs F c iqTop.requires) : IqAdm v := by
  have h := hreq
  unfold iqTop at h
  simp only [SProp'.holds] at h
  obtain ⟨h0, h1, h2, h3, -, h5, h6, h7, h8, h9, -, -, -, -, -, -, h16, h17, h18, h19, h20, h21,
    h22, -, h24, h25, -, h27, h28, h29, h30, h31, h32, -, h34, h35, h36, h37, h38, h39, h40, h41,
    -⟩ := h
  have x (s : String) := valN_var iqDefs F c s (v s) (hv s)
  have nb4 : 4 ≤ v "nb" := le_of_holds _ _ _ _ _ _ _ (by iqval x) (by iqval x) h0
  have even : v "nb" % 2 = 0 := eq_of_holds _ _ _ _ _ _ _ (by iqval x) (by iqval x) h1
  have cc1 : v "cc" % 2 = 1 := eq_of_holds _ _ _ _ _ _ _ (by iqval x) (by iqval x) h2
  have cck : 2 * v "cc" ≤ 2 ^ v "kappa" := le_of_holds _ _ _ _ _ _ _ (by iqval x) (by iqval x) h3
  have kap1 : 1 ≤ v "kappa" := by
    rcases Nat.eq_zero_or_pos (v "kappa") with hk | hk
    · rw [hk, pow_zero] at cck
      omega
    · exact hk
  have gG2 : 2 ≤ v "gG" := le_of_holds _ _ _ _ _ _ _ (by iqval x) (by iqval x) h25
  have w2 : 2 ≤ v "wWin" := le_of_holds _ _ _ _ _ _ _ (by iqval x) (by iqval x) h36
  exact
    { nb4 := nb4
      even := even
      kap1 := kap1
      kapHalf := le_of_holds _ _ _ _ _ _ _ (by iqval x) (by iqval x) h7
      del1 := le_of_holds _ _ _ _ _ _ _ (by iqval x) (by iqval x) h5
      delHalf := le_of_holds _ _ _ _ _ _ _ (by iqval x) (by iqval x) h6
      tau3 := le_of_holds _ _ _ _ _ _ _ (by iqval x) (by iqval x) h8
      tauFit := le_of_holds _ _ _ _ _ _ _ (by iqval x) (by iqval x) h9
      d1 := le_of_holds _ _ _ _ _ _ _ (by iqval x) (by iqval x) h16
      d2 := le_of_holds _ _ _ _ _ _ _ (by iqval x) (by iqval x) h17
      d3 := le_of_holds _ _ _ _ _ _ _ (by iqval x) (by iqval x) h18
      d4 := le_of_holds _ _ _ _ _ _ _ (by iqval x) (by iqval x) h19
      dFit := lt_of_holds _ _ _ _ _ _ _ (by iqval x) (by iqval x) h20
      hw2 := le_of_holds _ _ _ _ _ _ _ (by iqval x) (by iqval x) h21
      gw := eq_of_holds _ _ _ _ _ _ _ (by iqval x) (by iqval x) h22
      gwFit := lt_of_holds _ _ _ _ _ _ _ (by iqval x) (by iqval x) h24
      gG2 := gG2
      tr1 := le_of_holds _ _ _ _ _ _ _ (by iqval x) (by iqval x) h27
      trFit := le_of_holds _ _ _ _ _ _ _ (by iqval x) (by iqval x) h28
      mKap := le_of_holds _ _ _ _ _ _ _ (by iqval x) (by iqval x) h29
      mRho := le_of_holds _ _ _ _ _ _ _ (by iqval x) (by iqval x) h30
      mGw := le_of_holds _ _ _ _ _ _ _ (by iqval x) (by iqval x) h31
      mG := le_of_holds _ _ _ _ _ _ _ (by iqval x) (by iqval x) h32
      shrink := le_of_holds _ _ _ _ _ _ _ (by iqval x <;> omega) (by iqval x) h34
      tape := le_of_holds _ _ _ _ _ _ _ (by iqval x) (by iqval x) h35
      w2 := w2
      ww := le_of_holds _ _ _ _ _ _ _ (by iqval x) (by iqval x) h37
      bRec := le_of_holds _ _ _ _ _ _ _ (by iqval x) (by iqval x) h38
      bRpl := le_of_holds _ _ _ _ _ _ _ (by iqval x <;> omega) (by iqval x) h39
      bSq := le_of_holds _ _ _ _ _ _ _ (by iqval x) (by iqval x) h40
      bAff := le_of_holds _ _ _ _ _ _ _ (by iqval x <;> omega) (by iqval x) h41
      cc1 := cc1
      cck := cck }

/-- **The square-subtract's records lie within the clause's bound**: the three parts' counts, as
their headers write them, drop the subtracted constants of the bound's terms. -/
theorem sq_budget (n kap del rr gw hw bSq : Nat) (he : n % 2 = 0)
    (h : 4 * (n / 2 * (n / 2 + 3) / 2) + 2 * ((n / 2 + 1) * (n / 2 + 1 + 3) / 2) + 16 * n +
      55 * kap + 9 * del + 16 * rr + 10 * hw + 11 * gw + 10 ≤ bSq) :
    lenSqLow n kap del rr + lenSqHigh n kap del rr gw hw + lenSqCross n kap del rr ≤ bSq := by
  have h1 : lenSqLow n kap del rr ≤
      2 * (n / 2 * (n / 2 + 3) / 2) + 4 * n + 14 * kap + 2 * del + 5 * rr := by
    unfold lenSqLow
    omega
  have h2 : lenSqHigh n kap del rr gw hw ≤
      2 * (n / 2 * (n / 2 + 3) / 2) + 8 * n + 28 * kap + 6 * del + 6 * rr + 10 * hw + 11 * gw := by
    unfold lenSqHigh
    omega
  have h3 : lenSqCross n kap del rr ≤
      2 * ((n / 2 + 1) * (n / 2 + 1 + 3) / 2) + 4 * n + 13 * kap + del + 5 * rr + 10 := by
    unfold lenSqCross
    omega
  omega

/-- **One point addition's records lie within the clause's bound.** -/
theorem aff_budget (nb kappa delta tauz W bSq bRec bRpl bAff : Nat)
    (h : 3 * 2 ^ W + 4 * (nb + 3 * kappa + delta) + 3 * (nb + kappa + delta) + (kappa + tauz) +
      4 * bRec + 2 * bRpl + bSq + 5 * nb + (2 ^ (W - 1) + 1) * W ≤ bAff) :
    lenAffine nb kappa delta tauz W bSq bRec bRpl ≤ bAff := by
  have e : 2 ^ (W - 1) * (W - 1) + (W - 1) ≤ (2 ^ (W - 1) + 1) * W := by
    have h1 : (2 ^ (W - 1) + 1) * (W - 1) ≤ (2 ^ (W - 1) + 1) * W :=
      Nat.mul_le_mul_left _ (Nat.sub_le W 1)
    have h2 : (2 ^ (W - 1) + 1) * (W - 1) = 2 ^ (W - 1) * (W - 1) + (W - 1) := by ring
    omega
  unfold lenAffine
  omega

#verify_clean iq_adm_of_requires
#verify_clean sq_budget
#verify_clean aff_budget

end FormalRV.Audit.IonQ.Compilation.Admission
