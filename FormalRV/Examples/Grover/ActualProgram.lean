import FormalRV.Examples.Grover.ActualIteration
import FormalRV.Verifier.ProofGate

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FormalRV.Examples.Grover.ActualProgram
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.QParam.Ex1 (bandAssign)
open FormalRV.Examples.Grover.Spec
open FormalRV.Examples.Grover.Spec.L2
open FormalRV.Examples.Grover.Init

/-- The call-free initialization is independent of the gadget dictionary. -/
theorem initial_band (g : Nat) (env : VarEnv) :
    elabAt grGadgets [] (g+2) env (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))) =
    elabAt groverGenv [] (g+2) env (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))) := by
  simp only [FormalRV.QParam.elab_forRange,FormalRV.QParam.elab_H]

/-- The call-free readout has the declared-width record origin on both rails. -/
theorem record_band (g : Nat) (env : VarEnv) :
    elabAt grGadgets [] (g+5) env
      (Circ.forRange "i" (.lit 0) (.var "n")
        (Circ.mzInto (.var "i") (((GExpr.var "rec").add (.var "n")).add (.var "i")))) =
    elabAt groverGenv [] (g+5) env
      (Circ.forRange "i" (.lit 0) (.var "n")
        (Circ.mzInto (.var "i") (((GExpr.var "rec").add (.var "n")).add (.var "i")))) := by
  simp only [FormalRV.QParam.elab_forRange,Circ.mzInto,FormalRV.QParam.elab_seq,
    FormalRV.QParam.elab_measure,FormalRV.QParam.elab_cif,FormalRV.QParam.elab_X]

theorem iterations (dim n k s anc rec : Nat) (hn : 2≤n) (ha : n≤anc)
    (hd : anc+n≤dim) (hs : s<2^n) :
    KSk dim 0 n s k [] (groverEnv n k s anc rec) 0
      (elabAt grGadgets [] 30 (groverEnv n k s anc rec)
        (Circ.forRange "r" (.lit 0) (.var "k")
          (Circ.call "groverIterate" [.var "n",.var "s",.var "anc"] MapExpr.idM))) := by
  rw [FormalRV.QParam.elab_forRange]
  change KSk dim 0 n s k [] (groverEnv n k s anc rec) 0
    (FormalRV.QParam.unrollAsc (fun i => elabAt grGadgets [] 29
      (("r",0+i)::groverEnv n k s anc rec)
      (Circ.call "groverIterate" [.var "n",.var "s",.var "anc"] MapExpr.idM)) (k-0))
  rw [Nat.sub_zero]
  apply ks_unrollAsc
  intro i _
  exact ActualIteration.actual_step dim n s anc 15 _ _ _ _ _ rfl rfl rfl hn ha hd hs

/-- The actual current20 program computes the proven Grover success probability. -/
theorem reads_probability (dim n k s anc rec : Nat)
    (hn : 2≤n) (ha : n≤anc) (har : anc+(n-2)≤rec)
    (hd : rec+n+n≤dim) (hs : s<2^n) (C : BaseCom dim)
    (hC : (elabAt grGadgets [] 32 (groverEnv n k s anc rec) grProgC).toBaseCom [] dim
      (groverEnv n k s anc rec) 0 = some C) :
    readsProb dim (rec+n) n s (c_eval C (pureOf dim (fun _ => false))) =
      Complex.ofReal (groverProb n k) := by
  rw [grProgC_eq,grProgTerm,FormalRV.QParam.elab_seq,FormalRV.QParam.elab_seq] at hC
  obtain ⟨Ch,Crest,hCh,hCrest,rfl⟩ := FormalRV.QParamSpec.BasisAncillaFreshness.lower_seq_inv [] hC
  obtain ⟨Cloop,Crec,hCloop,hCrec,rfl⟩ := FormalRV.QParamSpec.BasisAncillaFreshness.lower_seq_inv [] hCrest
  rw [initial_band 29] at hCh
  rw [record_band 25] at hCrec
  have hstate := grover_hBand_makes_uniform dim n k s anc rec 29 (by omega) Ch hCh
  have hloop := iterations dim n k s anc rec hn ha (by omega) hs Cloop hCloop
  show readsProb dim (rec+n) n s (c_eval Crec (c_eval Cloop (c_eval Ch _))) = _
  rw [hstate,hloop _,Spec.Read.grover_readsProb_of_premeasurement dim n k s anc rec 25 hd hs _ Crec hCrec,
    iterate_l1Update_uniform n s hs k]
  show ((-1:ℂ)^k * twoValR s (L3.groverAmp n k) s) *
    star ((-1:ℂ)^k * twoValR s (L3.groverAmp n k) s) = _
  rw [marked_amp_eq n s k,L3.groverProb_eq_sq hn k]
  have hstar : star ((-1:ℂ)^k)=(-1:ℂ)^k := by rw [star_pow]; norm_num
  rw [star_mul',hstar,Complex.star_def,Complex.conj_ofReal]
  push_cast
  ring_nf
  rw [mul_comm k 2,pow_mul]
  norm_num

#verify_clean iterations
#verify_clean reads_probability

end FormalRV.Examples.Grover.ActualProgram
