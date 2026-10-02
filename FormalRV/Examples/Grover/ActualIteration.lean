import FormalRV.Examples.Grover.Proof
import FormalRV.Examples.Grover.Init
import FormalRV.Verifier.ProofGate

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FormalRV.Examples.Grover.ActualIteration
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisTransport
open FormalRV.QParamSpec.CorpusShor
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.QParam.Ex1 (bandAssign)
open FormalRV.Examples.Grover.Spec.L1
open FormalRV.Examples.Grover.Spec.L2 (l1Update)
open Matrix

/-- The actual corpus oracle marks exactly the selected input word. -/
theorem oracle_basis (dim n s anc j : Nat) (hn : n ≤ dim) (ha : n ≤ anc)
    (hj : j < 2^n) (hs : s < 2^n) (M : Square dim)
    (hM : ∀ (g : Nat → Bool) (b : Bool), (∀ p, p < n-2 → g (anc+p) = false) →
      (b = true ↔ ∀ i, i < n → g i = true) →
      M * f_to_vec dim g = (if b then (-1:ℂ) else 1) • f_to_vec dim g) :
    (maskMat dim s n * M * maskMat dim s n) * f_to_vec dim (bandAssign 0 n j) =
      (if j = s then (-1:ℂ) else 1) • f_to_vec dim (bandAssign 0 n j) := by
  have hz : ∀ p, p < n-2 → maskFold s n (bandAssign 0 n j) (anc+p) = false := by
    intro p _
    rw [maskFold_ge s _ n (anc+p) (by omega)]
    exact Spec.Read.bandAssign_high 0 n j (anc+p) (by omega)
  have hb : ∀ i, i < n → maskFold s n (bandAssign 0 n j) i =
      xor (Nat.testBit j i) (!Nat.testBit s i) := by
    intro i hi
    rw [maskFold_at s _ n i hi, Spec.Read.bandAssign_low n j i hi]
  have hm : decide (j=s) = true ↔ ∀ i, i<n → maskFold s n (bandAssign 0 n j) i = true := by
    constructor
    · intro he i hi
      have hjs : j=s := of_decide_eq_true he
      rw [hb i hi,hjs]
      cases Nat.testBit s i <;> rfl
    · intro he
      apply decide_eq_true
      apply eq_of_lowBits n j s hj hs
      intro i hi
      have h := he i hi
      rw [hb i hi] at h
      revert h
      cases Nat.testBit j i <;> cases Nat.testBit s i <;> simp
  have h := oracleMat_act dim s n hn M (bandAssign 0 n j) (decide (j=s)) (hM _ _ hz hm)
  simpa only [decide_eq_true_eq] using h

theorem oracle_super (dim n s : Nat) (M : Square dim)
    (hM : ∀ j, j<2^n → M * f_to_vec dim (bandAssign 0 n j) =
      (if j=s then (-1:ℂ) else 1) • f_to_vec dim (bandAssign 0 n j)) (α : Nat → ℂ) :
    M * superOf dim (Finset.range (2^n)) α (bandAssign 0 n) * Mᴴ =
      superOf dim (Finset.range (2^n)) (fun j => if j=s then -α j else α j) (bandAssign 0 n) := by
  rw [superOf_eq_ket,conj_outer,superOf_eq_ket]
  have hv : M * (∑ j ∈ Finset.range (2^n), α j • f_to_vec dim (bandAssign 0 n j)) =
      ∑ j ∈ Finset.range (2^n), (if j=s then -α j else α j) • f_to_vec dim (bandAssign 0 n j) := by
    rw [Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Matrix.mul_smul,hM j (Finset.mem_range.mp hj),smul_smul]
    split_ifs <;> simp
  rw [hv]

theorem model_step (dim n s anc : Nat) (hn : n ≤ dim) (ha : n ≤ anc) (hs : s<2^n)
    (K D : BaseCom dim) (MK MD : Square dim) (hK : ConjBy K MK) (hD : ConjBy D MD)
    (hM : ∀ (g : Nat → Bool) (b : Bool), (∀ p, p<n-2 → g (anc+p)=false) →
      (b=true ↔ ∀ i, i<n → g i=true) →
      MK * f_to_vec dim g = (if b then (-1:ℂ) else 1) • f_to_vec dim g)
    (hMD : ∀ j, j<2^n → MD * f_to_vec dim (bandAssign 0 n j) =
      f_to_vec dim (bandAssign 0 n j) - ((2:ℂ)/(2:ℂ)^n) •
        ∑ y ∈ Finset.range (2^n), f_to_vec dim (bandAssign 0 n y)) :
    Init.PSk dim 0 n s 1
      (Com.useq (Com.useq (maskCom dim s n) (Com.useq K (maskCom dim s n))) D) := by
  intro α
  show c_eval D (c_eval (Com.useq (maskCom dim s n) (Com.useq K (maskCom dim s n))) _) = _
  have ho := conjBy_useq (maskCom_conj dim s n) (conjBy_useq hK (maskCom_conj dim s n))
  rw [ho, oracle_super dim n s _ (fun j hj => oracle_basis dim n s anc j hn ha hj hs MK hM),hD]
  exact diffusion_on_superOf dim 0 n MD _ (fun j hj => hMD j (Finset.mem_range.mp hj))

theorem lower_large (dim m s anc F : Nat) (env envL : VarEnv) :
    (elabAt grGadgets [] (F+14) env
      (Circ.call "groverIterate" [.lit (m+3),.lit s,.lit anc] MapExpr.idM)).toBaseCom [] dim envL 0 =
      some (Com.useq (Com.useq (maskCom dim s (m+3))
        (Com.useq (mczFullCom dim m anc) (maskCom dim s (m+3))))
        (gdCom dim (m+3) (mczCom dim m anc))) := by
  obtain ⟨d,hfind,hparams,hbody⟩ := groverIterate_defines_C
  rw [FormalRV.QParam.elab_call_idM grGadgets [] (F+13) env hfind _ (m:=MapExpr.idM) rfl,
    hparams,hbody]
  change (elabAt grGadgets [] (F+12+1) env
    (Circ.call "groverOracle" [.lit (m+3),.lit s,.lit anc] MapExpr.idM ⨾
     Circ.call "groverDiffusion" [.lit (m+3),.lit anc] MapExpr.idM)).toBaseCom [] dim envL 0 = _
  rw [FormalRV.QParam.elab_seq]
  exact FormalRV.QParamSpec.BasisRail.toBaseCom_seq [] envL 0 _ _ _ _ (groverOracle_lower_G dim m s anc F env envL)
    (groverDiffusion_lower_G dim m anc F env envL)

theorem lower_two (dim s anc F : Nat) (env envL : VarEnv) :
    (elabAt grGadgets [] (F+14) env
      (Circ.call "groverIterate" [.lit 2,.lit s,.lit anc] MapExpr.idM)).toBaseCom [] dim envL 0 =
      some (Com.useq (Com.useq (maskCom dim s 2)
        (Com.useq (czCom dim 0 1) (maskCom dim s 2))) (gdCom dim 2 (czCom dim 0 1))) := by
  obtain ⟨d,hfind,hparams,hbody⟩ := groverIterate_defines_C
  rw [FormalRV.QParam.elab_call_idM grGadgets [] (F+13) env hfind _ (m:=MapExpr.idM) rfl,
    hparams,hbody]
  change (elabAt grGadgets [] (F+12+1) env
    (Circ.call "groverOracle" [.lit 2,.lit s,.lit anc] MapExpr.idM ⨾
     Circ.call "groverDiffusion" [.lit 2,.lit anc] MapExpr.idM)).toBaseCom [] dim envL 0 = _
  rw [FormalRV.QParam.elab_seq]
  exact FormalRV.QParamSpec.BasisRail.toBaseCom_seq [] envL 0 _ _ _ _ (groverOracle_lower_G_n2 dim s anc F env envL)
    (groverDiffusion_lower_G_n2 dim anc F env envL)

theorem actual_step (dim n s anc F : Nat) (env envL : VarEnv)
    (nE sE aE : GExpr) (hen : nE.eval env []=n) (hes : sE.eval env []=s) (hea : aE.eval env []=anc)
    (hn : 2≤n) (ha : n≤anc) (hd : anc+n≤dim) (hs : s<2^n) :
    Init.KSk dim 0 n s 1 [] envL 0
      (elabAt grGadgets [] (F+14) env (Circ.call "groverIterate" [nE,sE,aE] MapExpr.idM)) := by
  have he : elabAt grGadgets [] (F+14) env (Circ.call "groverIterate" [nE,sE,aE] MapExpr.idM) =
      elabAt grGadgets [] (F+14) env
        (Circ.call "groverIterate" [.lit n,.lit s,.lit anc] MapExpr.idM) := by
    change elabAt grGadgets [] (F+14) env
      (Circ.call "groverIterate" [.lit (nE.eval env []),.lit (sE.eval env []),.lit (aE.eval env [])]
        MapExpr.idM) = _
    rw [hen,hes,hea]
  rw [he]
  clear he hen hes hea
  intro C hC
  rcases Nat.lt_or_ge n 3 with hsmall | hlarge
  · have hn2 : n=2 := by omega
    subst n
    have hc := (lower_two dim s anc F env envL).symm.trans hC
    cases Option.some.inj hc
    exact model_step dim 2 s anc (by omega) ha hs _ _ _ _ (conjBy_embedU _) (gd_conj_n2 dim)
      (fun g b _ hb => czMat_sign_bits dim (by omega) (by omega) g b hb)
      (fun j hj => gdMat2_on_input_band dim j (by omega) hj)
  · obtain ⟨m,rfl⟩ : ∃ m,n=m+3 := ⟨n-3,by omega⟩
    have hc := (lower_large dim m s anc F env envL).symm.trans hC
    cases Option.some.inj hc
    exact model_step dim (m+3) s anc (by omega) ha hs _ _ _ _ (mcz_conj dim m anc)
      (gd_conj dim m anc)
      (fun g b hz hb => mczMat_sign_bits dim m anc ha hd g (fun p hp => hz p (by omega)) b hb)
      (fun j hj => gdMat_on_input_band dim m anc j ha hd hj)

#verify_clean actual_step

end FormalRV.Examples.Grover.ActualIteration
