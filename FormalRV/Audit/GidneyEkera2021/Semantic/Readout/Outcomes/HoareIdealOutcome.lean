import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.HoareCosetIQFT
import FormalRV.QParamSpec.Basis.Readout.ExpMeasureReadout
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.Readout
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.HoareReadoutEvent
import FormalRV.QParamSpec.Basis.Readout.ReadoutEventFrame
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.ReadoutOutcomes
import FormalRV.Shor.EkeraHastad.NonzeroSuccess

/-!
# GE2021 ideal IQFT outcome: the nonzero good-pair event has probability ≥ 1/8

This module proves that the actual ideal IQFT and exponent measurement of GE2021 satisfy the source's
selected nonzero good-pair event. `bitWord_testBit_mod` and `bitWord_testBit_high` identify the source
word decoder with the low residue and the high quotient of a packed reading;
`packed_nonzero_good_event_ge_eighth` keeps the analytic one-eighth bound when the two readout words are
packed into one physical band; and `ideal_iqft_selected_ge_eighth` bounds the selected exponent-band
probability of the parsed IQFT command (`giqftCom`) below by `1/8` on the maintained `idealCosetKet`
input. The arithmetic comparison must establish closeness to `idealCosetKet`; no probability or
output-distribution premise is introduced here.
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.HoareIdealOutcome

open scoped BigOperators Classical
open Matrix
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParam (elabAt)
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.GidneyEkera2021.HoareCosetIQFT
open FormalRV.Audit.GidneyEkera2021.SemanticProof (giqftCom geGadgets)
open FormalRV.Audit.GidneyEkera2021.ResourceProof (geDefs geTopReq measLaChainN)
open FormalRV.Shor.EkeraHastad.EkeraHastad (EHGoodPair)
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (ehProb)
open FormalRV.Shor.EkeraHastad.NonzeroSuccess

/-- The existing source word decoder computes the low natural-number residue. -/
theorem bitWord_testBit_mod (v n : Nat) : bitWord (Nat.testBit v) n = v % 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · rw [testBit_bitWord _ _ _ hi]
    simp [Nat.testBit_mod_two_pow, hi]
  · rw [testBit_bitWord_high _ _ _ (by omega)]
    simp [Nat.testBit_mod_two_pow, hi]

/-- The source's high word is natural division of the bounded packed reading. -/
theorem bitWord_testBit_high (v na nb : Nat) (hv : v < 2 ^ (na + nb)) :
    bitWord (fun i ↦ Nat.testBit v (na + i)) nb = v / 2 ^ na := by
  have hbits : (fun i ↦ Nat.testBit v (na + i)) = Nat.testBit (v / 2 ^ na) := by
    funext i
    simp only [Nat.testBit_div_two_pow, Nat.add_comm]
  rw [hbits, bitWord_testBit_mod]
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  simpa only [pow_add, Nat.mul_comm] using hv

/-- The exact source decoder and event selection retain the established analytic
one-eighth bound when the two readout words are packed into one physical band. -/
theorem packed_nonzero_good_event_ge_eighth (ℓ m d : Nat)
    (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hd0 : 0 < d) (hd : d < 2 ^ m) :
    (1 / 8 : ℝ) ≤
      ∑ v ∈ Finset.range (2 ^ ((ℓ + m) + ℓ)),
        if EHGoodPair m ℓ d (bitWord (Nat.testBit v) (ℓ + m))
            (bitWord (fun i ↦ Nat.testBit v ((ℓ + m) + i)) ℓ) ∧
              bitWord (Nat.testBit v) (ℓ + m) ≠ 0
        then ehProb ℓ m d (v % 2 ^ (ℓ + m)) (v / 2 ^ (ℓ + m)) else 0 := by
  have h := eh_nonzero_good_event_ge_eighth ℓ m d hℓ hm hd0 hd
  convert h using 1
  let f := fun j k : Nat ↦ if EHGoodPair m ℓ d j k ∧ j ≠ 0
    then ehProb ℓ m d j k else 0
  have hdecode :
      (∑ v ∈ Finset.range (2 ^ ((ℓ + m) + ℓ)),
        if EHGoodPair m ℓ d (bitWord (Nat.testBit v) (ℓ + m))
            (bitWord (fun i ↦ Nat.testBit v ((ℓ + m) + i)) ℓ) ∧
              bitWord (Nat.testBit v) (ℓ + m) ≠ 0
        then ehProb ℓ m d (v % 2 ^ (ℓ + m)) (v / 2 ^ (ℓ + m)) else 0) =
      ∑ v : Fin (2 ^ ((ℓ + m) + ℓ)),
        f (v.val % 2 ^ (ℓ + m)) (v.val / 2 ^ (ℓ + m)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro v _
    rw [bitWord_testBit_mod, bitWord_testBit_high _ _ _ v.isLt]
  rw [hdecode]
  have hpack :
      (∑ v : Fin (2 ^ ((ℓ + m) + ℓ)),
        f (v.val % 2 ^ (ℓ + m)) (v.val / 2 ^ (ℓ + m))) =
      ∑ v : Fin (2 ^ (ℓ + m)) × Fin (2 ^ ℓ), f v.1.val v.2.val := by
    symm
    apply Fintype.sum_equiv (packedOutputEquiv (ℓ + m) ℓ)
    intro v
    rw [(packedOutputEquiv_values (ℓ + m) ℓ v).2.1,
      (packedOutputEquiv_values (ℓ + m) ℓ v).2.2]
  rw [hpack, Fintype.sum_prod_type,
    Fin.sum_univ_eq_sum_range (fun j ↦ ∑ k : Fin (2 ^ ℓ), f j k.val) (2 ^ (ℓ + m))]
  apply Finset.sum_congr rfl
  intro j _
  exact Fin.sum_univ_eq_sum_range (f j) (2 ^ ℓ)

/-- The selected physical exponent-band probability of the actual IQFT command is
at least one eighth on the maintained ideal two-coset reference input. -/
theorem ideal_iqft_selected_ge_eighth (activeHigh : Bool)
    (dim bits cm N pBase wBase EW we nm g ℓ m d : Nat) [NeZero N]
    (bg : Nat → Bool) (hg : g.Coprime N) (hN : 1 < N)
    (hd0 : 0 < d) (hd : d < 2 ^ m) (hm : 2 ≤ m)
    (hguard : ∀ t : Nat, t < 2 ^ (ℓ + m) + d * (2 ^ ℓ - 1) → t = 0 ∨ g ^ t % N ≠ 1)
    (hsep : pBase + bits ≤ wBase) (hbefore : wBase + bits ≤ EW)
    (hfit : EW + ((ℓ + m) + ℓ) ≤ dim) (hcap : N * 2 ^ cm ≤ 2 ^ bits)
    (hwe : 0 < we) (hna : 0 < ℓ + m) (hmod : (ℓ + m) % we = 0)
    (hsize : nm * we = (ℓ + m) + ℓ) (hℓ : 0 < ℓ) :
    let ψ := idealCosetKet activeHigh dim bits cm N pBase wBase EW g ℓ m d bg hg
    (1 / 8 : ℝ) ≤ ∑ v ∈ Finset.range (2 ^ ((ℓ + m) + ℓ)),
      if EHGoodPair m ℓ d (bitWord (Nat.testBit v) (ℓ + m))
          (bitWord (fun i ↦ Nat.testBit v ((ℓ + m) + i)) ℓ) ∧
            bitWord (Nat.testBit v) (ℓ + m) ≠ 0
      then (bandReadsProb dim ((List.range ((ℓ + m) + ℓ)).map (fun i ↦ EW + i)) v
        (c_eval (giqftCom dim we EW nm (ℓ + m)) (ψ * ψᴴ))).re else 0 := by
  intro ψ
  have h := packed_nonzero_good_event_ge_eighth ℓ m d hℓ hm hd0 hd
  convert h using 1
  apply Finset.sum_congr rfl
  intro v hv
  have hp := parsed_iqft_coset_probability activeHigh dim bits cm N pBase wBase EW
    we nm g ℓ m d bg hg hN hd hguard hsep hbefore hfit hcap hwe hna hmod hsize hℓ
      ⟨v, Finset.mem_range.mp hv⟩
  dsimp only at hp
  split_ifs
  · exact congrArg Complex.re hp
  · rfl

section ParsedMeasurement

variable (F gf : Nat) (c : Ctx) (activeHigh : Bool)
variable (dim bits cm N pBase wBase EW RB we wm W nm nw g ℓ m d : Nat) [NeZero N]
variable (bg : Nat → Bool) (hg : g.Coprime N)
variable (hweCtx : c.lookupVar "wExp" = (we : ℂ))
variable (hwmCtx : c.lookupVar "wMul" = (wm : ℂ)) (hWCtx : c.lookupVar "W" = (W : ℂ))
variable (hnmCtx : c.lookupVar "numMults" = (nm : ℂ))
variable (hnwCtx : c.lookupVar "numWinMul" = (nw : ℂ))
variable (hnaCtx : c.lookupVar "nA" = ((ℓ + m : Nat) : ℂ))
variable (hMCtx : c.lookupVar "ehM" = (m : ℂ))
variable (hLCtx : c.lookupVar "ehL" = (ℓ : ℂ)) (hDCtx : c.lookupVar "ehD" = (d : ℂ))
variable (hreq : SProp'.holds geDefs (F + 6) c geTopReq.requires)
variable (hsep : pBase + bits ≤ wBase) (hbefore : wBase + bits ≤ EW)
variable (hfitE : EW + ((ℓ + m) + ℓ) ≤ dim)
variable (hfitC : c.recBase + measLaChainN we wm W nm nw + ((ℓ + m) + ℓ) ≤ dim)
variable (hafterR : EW + ((ℓ + m) + ℓ) ≤ RB)
variable (hRC : RB + ((ℓ + m) + ℓ) ≤ c.recBase + measLaChainN we wm W nm nw)
variable (hbgR : ∀ i < (ℓ + m) + ℓ, bg (RB + i) = false)
variable (hbgC : ∀ i < (ℓ + m) + ℓ,
  bg (c.recBase + measLaChainN we wm W nm nw + i) = false)
variable (hwe : 0 < we) (hna : 0 < ℓ + m) (hmod : (ℓ + m) % we = 0)
variable (hsize : nm * we = (ℓ + m) + ℓ) (hℓ : 0 < ℓ)
variable (env venv : VarEnv) (aenv : ArrEnv)
variable (hNg : FormalRV.QParamSpec.BasisMeasBasis.emNEg.eval env [] = (ℓ + m) + ℓ)
variable (hEWg : ∀ k, (GExpr.var "expWire").eval (("g", k) :: env) [] = EW)
variable (hCBg : ∀ k, (GExpr.var "cb").eval (("g", k) :: env) [] =
  c.recBase + measLaChainN we wm W nm nw)
variable (hRBg : ∀ k, (GExpr.var "recBase").eval (("g", k) :: env) [] = RB)
variable (C : BaseCom dim)
variable (hcompiled : ((GadgetEnv.find geGadgets "gExpAllMeasure").map (·.body)).bind
  (fun body ↦ (elabAt geGadgets aenv (gf + 6) env body).toBaseCom aenv dim venv 0) = some C)

include hweCtx hwmCtx hWCtx hnmCtx hnwCtx hnaCtx hMCtx hLCtx hDCtx hreq
  hsep hbefore hfitE hfitC hafterR hRC hbgR hbgC hwe hna hmod hsize hℓ
  hNg hEWg hCBg hRBg hcompiled

end ParsedMeasurement

#verify_clean bitWord_testBit_mod
#verify_clean bitWord_testBit_high
#verify_clean packed_nonzero_good_event_ge_eighth
#verify_clean ideal_iqft_selected_ge_eighth

end FormalRV.Audit.GidneyEkera2021.HoareIdealOutcome
