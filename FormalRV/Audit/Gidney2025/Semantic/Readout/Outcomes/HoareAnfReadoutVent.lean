import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1Coherent

/-!
# The ANF readout vent on coherent families

This module proves the ANF readout vent on arbitrary coherent families, reusing the maintained lowered
commands: `row_pair` and `row_sign` read one vent row on a pair, `family_fold` folds the vent over the
family, `cancellation` shows that the vent phase cancels the readout phase of the ANF-folded dlog word, and
`vent_cancels` states that `ventCommand` returns the phase-bearing family to its unphased form. No
third-loop source row or body binding is claimed here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareAnfReadoutVent

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (ppUpto ppProd_eq)
open HoareLoop1Lowering (zRow ventCommand mxBase mxCommand)
open HoareLoop1Coherent (zph prod_sign fold_phase_pair cif_phase_superOf superOf_congr_amp)
open HoareXReadoutInstrument (branch phase chain_family branch_record branch_off)
open TableLoop (tblAcc tblAcc_eq_anfFold_bit)
open SubmaskPP (subProd_eq_ppProd)
open AnfFold (anfFoldN)

theorem row_pair (v : String → Nat) (aenv : ArrEnv) (j b : Nat)
    (hfit : v "ppBase" + 2 ^ v "w1" ≤ v "dim") (f g : Nat → Bool) :
    c_eval (zRow v j aenv b) (outerOf (v "dim") f g) =
      (zph v (arrAt aenv "Tanf") j b f * star (zph v (arrAt aenv "Tanf") j b g)) •
        outerOf (v "dim") f g := by
  unfold zRow zph
  refine fold_phase_pair (v "dim") _
    (fun s f ↦ if (arrAt aenv "Tanf" (v "tOff" + j * 2 ^ v "w1" + s)).testBit b
      then rzPhase (-Real.pi) (f (v "ppBase" + s)) else 1) (2 ^ v "w1") ?_ f g
  intro s hs f g
  by_cases ht : (arrAt aenv "Tanf" (v "tOff" + j * 2 ^ v "w1" + s)).testBit b = true
  · simp only [ht, ↓reduceIte]
    exact embedU_Rz_pair (v "dim") (v "ppBase" + s) (by omega) (-Real.pi) f g
  · simp only [ht, Bool.false_eq_true, ↓reduceIte, star_one, mul_one, one_smul]
    rfl

theorem row_sign (v : String → Nat) (tanf : Nat → Nat) (j b ad : Nat)
    (f : Nat → Bool) (hb : b < v "D")
    (htree : ∀ s < 2 ^ v "w1", f (v "ppBase" + s) = ppUpto ad s (v "w1")) :
    zph v tanf j b f =
      if (anfFoldN tanf (v "w1") (v "D") (v "tOff" + j * 2 ^ v "w1") ad
        (2 ^ v "w1")).testBit b then -1 else 1 := by
  have hsel : ∀ s, SubmaskPP.subProd ad s (v "w1") =
      if ppUpto ad s (v "w1") then 1 else 0 :=
    fun s ↦ by rw [subProd_eq_ppProd, ppProd_eq]
  rw [← tblAcc_eq_anfFold_bit tanf (v "w1") (v "D") _ ad _ hsel b hb,
    ← prod_sign tanf]
  unfold zph
  refine Finset.prod_congr rfl (fun s hs ↦ ?_)
  rw [htree s (Finset.mem_range.mp hs)]
  cases ppUpto ad s (v "w1")
  · simp [rzPhase]
  · rw [rzPhase_neg_pi_true]
    simp

theorem family_fold {I : Type} (v : String → Nat) (aenv : ArrEnv) (j m : Nat)
    (hfit : v "ppBase" + 2 ^ v "w1" ≤ v "dim")
    (hrec : mxBase v j + v "D" ≤ v "dim")
    (S : Finset I) (a : I → ℂ) (f : I → Nat → Bool)
    (hr : ∀ x ∈ S, ∀ b < v "D", f x (mxBase v j + b) = m.testBit b) :
    ∀ n, n ≤ v "D" →
      c_eval ((List.range n).foldl (fun acc b ↦ Com.useq acc
          (Com.meas (mxBase v j + b) (zRow v j aenv b) Com.cskip)) Com.cskip)
        (superOf (v "dim") S a f) =
      superOf (v "dim") S (fun x ↦ a x * ∏ b ∈ Finset.range n,
        if m.testBit b then zph v (arrAt aenv "Tanf") j b (f x) else 1) f := by
  intro n
  induction n with
  | zero =>
    intro _
    change superOf (v "dim") S a f = _
    exact superOf_congr_amp _ _ _ _ _ (fun x _ ↦ by simp)
  | succ n ih =>
    intro hn
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, c_eval_useq,
      ih (by omega), cif_phase_superOf (v "dim") S _ f (mxBase v j + n) (by omega)
        (zRow v j aenv n) (zph v (arrAt aenv "Tanf") j n)
        (row_pair v aenv j n hfit) (m.testBit n) (fun x hx ↦ hr x hx n (by omega))]
    refine superOf_congr_amp _ _ _ _ _ (fun x _ ↦ ?_)
    dsimp only
    rw [Finset.prod_range_succ, mul_assoc]

theorem cancellation (v : String → Nat) (tanf : Nat → Nat) (j m ad : Nat)
    (f g : Nat → Bool)
    (hword : ∀ b < v "D", f (v "dlogBase" + 3 * b) =
      (anfFoldN tanf (v "w1") (v "D") (v "tOff" + j * 2 ^ v "w1") ad
        (2 ^ v "w1")).testBit b)
    (htree : ∀ s < 2 ^ v "w1", g (v "ppBase" + s) = ppUpto ad s (v "w1")) :
    phase (v "dlogBase") 3 (v "D") m f *
      (∏ b ∈ Finset.range (v "D"), if m.testBit b then zph v tanf j b g else 1) = 1 := by
  unfold phase
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one (fun b hb ↦ ?_)
  rw [hword b (Finset.mem_range.mp hb),
    row_sign v tanf j b ad g (Finset.mem_range.mp hb) htree]
  cases m.testBit b <;>
    cases (anfFoldN tanf (v "w1") (v "D") (v "tOff" + j * 2 ^ v "w1") ad
      (2 ^ v "w1")).testBit b <;> simp

theorem vent_cancels {I : Type} (v : String → Nat) (aenv : ArrEnv) (j m : Nat)
    (hfit : v "ppBase" + 2 ^ v "w1" ≤ v "dim")
    (hrec : mxBase v j + v "D" ≤ v "dim")
    (S : Finset I) (a : I → ℂ) (f g : I → Nat → Bool) (ad : I → Nat)
    (hr : ∀ x ∈ S, ∀ b < v "D", g x (mxBase v j + b) = m.testBit b)
    (hword : ∀ x ∈ S, ∀ b < v "D", f x (v "dlogBase" + 3 * b) =
      (anfFoldN (arrAt aenv "Tanf") (v "w1") (v "D")
        (v "tOff" + j * 2 ^ v "w1") (ad x) (2 ^ v "w1")).testBit b)
    (htree : ∀ x ∈ S, ∀ s < 2 ^ v "w1", g x (v "ppBase" + s) =
      ppUpto (ad x) s (v "w1")) :
    c_eval (ventCommand v j aenv)
      (superOf (v "dim") S (fun x ↦ a x * phase (v "dlogBase") 3 (v "D") m (f x)) g) =
      superOf (v "dim") S a g := by
  unfold ventCommand
  rw [family_fold v aenv j m hfit hrec S _ g hr (v "D") le_rfl]
  refine superOf_congr_amp _ _ _ _ _ (fun x hx ↦ ?_)
  dsimp only
  rw [mul_assoc, cancellation v (arrAt aenv "Tanf") j m (ad x) (f x) (g x)
    (hword x hx) (htree x hx), mul_one]


#verify_clean row_pair
#verify_clean row_sign
#verify_clean family_fold
#verify_clean cancellation
#verify_clean vent_cancels

end FormalRV.Audit.Gidney2025.HoareAnfReadoutVent
