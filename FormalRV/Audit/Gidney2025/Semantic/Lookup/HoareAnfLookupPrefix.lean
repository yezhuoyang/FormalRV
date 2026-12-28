import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareProductActionConsume
import FormalRV.Audit.Gidney2025.Semantic.Lookup.HoareLookupCoherent
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.ChainUnlookup

/-!
# Live-product ANF lookup prefix

This module proves the live-product lookup prefix that the third loop's step proof uses. Product
preparation consumes its canonical source row, and the inline ANF table that follows is proved from
its maintained lowered body (`table_channel`) and keeps the product tree live. The label `loaded`
after the product and the table holds the power products on the product band (`tree`), the ANF word
on the output cells (`word`), and the input elsewhere (`table_off`, `outside`);
`channel_of_product_row` gives the prefix's channel from the parsed product row.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareAnfLookupPrefix

open scoped BigOperators
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf)
open TransplantedLeafSpecs (g25PowerProductReq)
open TransplantedLeafSpecs.Row (gDefsHere)
open FormalRV.Audit.SharedGadgets.SemanticProof (ppAct_off ppUpto ppProd_eq)
open FormalRV.Audit.SharedGadgets.LookupPP (ppAct)
open FormalRV.Audit.Gidney2025.LookupPP (ppAct_bands tblAcc_congr)
open TableLoop (tblAll tblAllCom tbl_outer_fold tblAcc_eq_anfFold_bit)
open SubmaskPP (subProd_eq_ppProd)
open AnfFold (anfFoldN)

noncomputable def loaded (k W off ab pp tOff : Nat) (tanf : Nat → Nat)
    (f : Nat → Bool) : Nat → Bool :=
  tblAll tanf tOff pp off 3 W (2 ^ k) (ppAct k ab pp f)

theorem table_off (k W off ab pp tOff : Nat) (tanf : Nat → Nat)
    (hsep : off + 3 * W ≤ pp) (f : Nat → Bool) (q : Nat)
    (hq : ∀ i < W, q ≠ off + 3 * i) :
    loaded k W off ab pp tOff tanf f q = ppAct k ab pp f q :=
  (tbl_outer_fold tanf tOff pp off 3 W (by decide) hsep _ (2 ^ k)).1 q hq

theorem outside (k W off ab pp tOff : Nat) (tanf : Nat → Nat)
    (hk : 0 < k) (ha : ab + k ≤ pp) (hsep : off + 3 * W ≤ pp)
    (f : Nat → Bool) (q : Nat) (hq : ∀ i < W, q ≠ off + 3 * i)
    (hp : q < pp ∨ pp + 2 ^ k ≤ q) : loaded k W off ab pp tOff tanf f q = f q := by
  rw [table_off k W off ab pp tOff tanf hsep f q hq]
  apply ppAct_off k ab pp hk ha f q
  rintro ⟨j, hj, he⟩
  omega

theorem tree (k W off ab pp tOff : Nat) (tanf : Nat → Nat)
    (hk : 0 < k) (ha : ab + k ≤ pp) (hsep : off + 3 * W ≤ pp)
    (f : Nat → Bool) (ad : Nat)
    (hpp : ∀ j < 2 ^ k, f (pp + j) = false)
    (had : ∀ j < k, f (ab + j) = ad.testBit j) :
    ∀ j < 2 ^ k, loaded k W off ab pp tOff tanf f (pp + j) = ppUpto ad j k := by
  intro j hj
  rw [table_off k W off ab pp tOff tanf hsep f _ (fun i hi ↦ by omega)]
  exact (ppAct_bands k ab pp ad hk ha f hpp had).1 j hj

theorem word (k W off ab pp tOff : Nat) (tanf : Nat → Nat)
    (hk : 0 < k) (ha : ab + k ≤ pp) (hsep : off + 3 * W ≤ pp)
    (f : Nat → Bool) (ad : Nat)
    (hpp : ∀ j < 2 ^ k, f (pp + j) = false)
    (had : ∀ j < k, f (ab + j) = ad.testBit j)
    (hz : ∀ j < W, f (off + 3 * j) = false) :
    ∀ j < W, loaded k W off ab pp tOff tanf f (off + 3 * j) =
      (anfFoldN tanf k W tOff ad (2 ^ k)).testBit j := by
  intro j hj
  have hsel : ∀ s, SubmaskPP.subProd ad s k = if ppUpto ad s k then 1 else 0 := by
    intro s
    rw [subProd_eq_ppProd, ppProd_eq]
  unfold loaded
  rw [(tbl_outer_fold tanf tOff pp off 3 W (by decide) hsep _ (2 ^ k)).2 j hj]
  have hfix : ppAct k ab pp f (off + 3 * j) = f (off + 3 * j) := by
    apply ppAct_off k ab pp hk ha f
    rintro ⟨s, hs, he⟩
    omega
  rw [hfix, hz j hj, Bool.false_xor,
    tblAcc_congr tanf tOff j _ (fun s ↦ ppUpto ad s k) (2 ^ k)
      (fun s hs ↦ (ppAct_bands k ab pp ad hk ha f hpp had).1 s hs)]
  exact tblAcc_eq_anfFold_bit tanf k W tOff ad _ hsel j hj (2 ^ k)

theorem table_channel {I : Type} (dim k W off pp tOff : Nat) (tanf : Nat → Nat)
    (hsep : off + 3 * W ≤ pp) (hfit : pp + 2 ^ k ≤ dim)
    (S : Finset I) (a : I → ℂ) (f : I → Nat → Bool) :
    c_eval (tblAllCom dim tanf tOff pp off 3 W (2 ^ k)) (superOf dim S a f) =
      superOf dim S a (fun i ↦ tblAll tanf tOff pp off 3 W (2 ^ k) (f i)) := by
  unfold superOf
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun j hj ↦ ?_)
  rw [c_eval_smul, HoareLookupCoherent.table_pair dim tanf tOff pp off 3 W (2 ^ k)
    (by decide) hsep hfit]

theorem channel_of_product_row (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (hk : 0 < v "k")
    (ha : v "addrBase" + v "k" ≤ v "ppBase")
    (hfit : v "ppBase" + 2 ^ v "k" ≤ v "dim")
    (W off tOff : Nat) (hsep : off + 3 * W ≤ v "ppBase") (tanf : Nat → Nat)
    {I : Type} (S : Finset I) (a : I → ℂ) (f : I → Nat → Bool)
    (hpp : ∀ i ∈ S, ∀ j < 2 ^ v "k", f i (v "ppBase" + j) = false)
    (C : BaseCom (v "dim"))
    (row : Block g25PowerProductReq gDefsHere (F + 2) c (v "dim") C) :
    c_eval (.useq C (tblAllCom (v "dim") tanf tOff (v "ppBase") off 3 W (2 ^ v "k")))
      (superOf (v "dim") S a f) = superOf (v "dim") S a
        (fun i ↦ loaded (v "k") W off (v "addrBase") (v "ppBase") tOff tanf (f i)) := by
  rw [c_eval_useq,
    HoareProductActionConsume.compute_on_action F c v hv hk ha hfit S a f hpp C row]
  exact table_channel (v "dim") (v "k") W off (v "ppBase") tOff tanf hsep hfit S a _

#verify_clean table_off
#verify_clean outside
#verify_clean tree
#verify_clean word
#verify_clean table_channel
#verify_clean channel_of_product_row

end FormalRV.Audit.Gidney2025.HoareAnfLookupPrefix
