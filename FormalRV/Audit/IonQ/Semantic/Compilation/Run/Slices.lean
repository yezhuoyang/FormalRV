import FormalRV.Audit.IonQ.Semantic.Compilation.Run.ModNeg

/-!
# The runs of the squarer's slice arithmetic on words

The square-subtract adds slices of a product into a target register, and subtracts one by
complementing the target, adding, and complementing again.

* `complCVal`, `ComplCLay`, `complC_run`: **`iqComplC(n, kap, K, tB, cB, zB, cb)`**: `K` is added
  into the target's `kap` low bits, the carries out of them dropped, and every bit of the
  target is complemented.  The carries and the pad are left clear, the `kap − 1` records hold
  the outcomes, and the coefficient is `(√2/2)^(kap − 1)`: no sign.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation.Run

open FormalRV.Framework FormalRV.Shor.Program.GateLang
open FormalRV.Descent.Passes.GroundExec
open FormalRV.QParamSpec.Hoare (Word)
open FormalRV.Audit.IonQ.Semantic.Bindings (iqGadgets)
open FormalRV.Audit.Shared.MeasAdder
open GEWordContract (setRegN testBit_setRegN)

variable (ae : ArrEnv) (dim : Nat) (tape : Nat → Bool)

/-! ## The complement after the constant -/

/-- **The target after `iqComplC`**: `K` added into the `kap` low bits, the carries out of them
dropped, then every bit complemented. -/
def complCVal (n kap K T : Nat) : Nat := cmplN n (setRegN T 0 kap (K + T))

/-- **The registers of `iqComplC` on the device**: the target `[tB, tB + n)`, the carries
`[cB, cB + kap − 1)`, the pad `[zB, zB + kap)` and the records `[cb, cb + kap − 1)`, pairwise
disjoint. -/
structure ComplCLay (n kap tB cB zB cb dim : Nat) : Prop where
  tLt : tB + n ≤ dim
  cLt : cB + (kap - 1) ≤ dim
  zLt : zB + kap ≤ dim
  rLt : cb + (kap - 1) ≤ dim
  tc : tB + n ≤ cB ∨ cB + (kap - 1) ≤ tB
  tz : tB + n ≤ zB ∨ zB + kap ≤ tB
  tr : tB + n ≤ cb ∨ cb + (kap - 1) ≤ tB
  cz : cB + (kap - 1) ≤ zB ∨ zB + kap ≤ cB
  cr : cB + (kap - 1) ≤ cb ∨ cb + (kap - 1) ≤ cB
  zr : zB + kap ≤ cb ∨ cb + (kap - 1) ≤ zB

set_option maxHeartbeats 2000000 in
/-- **`iqComplC(n, kap, K, tB, cB, zB, cb)` on words**, called on the caller's wires.  The
target `T` on `[tB, tB + n)` becomes `complCVal n kap K T`; the carries and the pad are clear
before and after, the records hold the outcomes of the constant's addition, and the coefficient
is `(√2/2)^(kap − 1)`. -/
theorem complC_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n kap K tB cB zB cb : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, kap, K, tB, cB, zB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hkap : 2 ≤ kap) (hkn : kap ≤ n)
    (lay : ComplCLay n kap tB cB zB cb dim) (T : Nat) (s : WState) (hs : s.pend = none)
    (hT : ∀ i < n, s.word (tB + i) = T.testBit i)
    (hC : ∀ j < kap - 1, s.word (cB + j) = false) (hZ : ∀ k < kap, s.word (zB + k) = false)
    (hR : ∀ k < kap - 1, s.word (cb + k) = false) :
    (exec iqGadgets ae dim true tape (d + 5) (.call "iqComplC" args (.gen x)) env W s).Is s
      (∀ k < kap - 1, tape (s.pos + 2 * k + 1) = tape (s.pos + 2 * k))
      ((Real.sqrt 2 / 2 : ℂ) ^ (kap - 1))
      (seg cb (kap - 1) (fun k ↦ tape (s.pos + 2 * k))
        (seg tB n (complCVal n kap K T).testBit s.word))
      (2 * (kap - 1)) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqComplC" = some d0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (d + 4) env W s hd0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  simp only at hT hC hZ hR
  have tLt := lay.tLt
  have cLt := lay.cLt
  have zLt := lay.zLt
  have rLt := lay.rLt
  have hC' : ∀ u, cB ≤ u → u < cB + (kap - 1) → g u = false := fun u h1 h2 ↦ by
    have := hC (u - cB) (by omega)
    rwa [show cB + (u - cB) = u by omega] at this
  have hZ' : ∀ u, zB ≤ u → u < zB + kap → g u = false := fun u h1 h2 ↦ by
    have := hZ (u - zB) (by omega)
    rwa [show zB + (u - zB) = u by omega] at this
  -- the words between the statements
  obtain ⟨g1, hg1⟩ : ∃ g1 : Word, g1 = seg zB kap K.testBit g := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g2 : Word, g2 = seg tB kap (K + T).testBit
      (seg cb (kap - 1) (fun k ↦ tape (pos + 2 * k)) g1) := ⟨_, rfl⟩
  obtain ⟨g3, hg3⟩ : ∃ g3 : Word, g3 = seg tB kap (K + T).testBit
      (seg cb (kap - 1) (fun k ↦ tape (pos + 2 * k)) g) := ⟨_, rfl⟩
  -- the constant on the pad
  have conv1 : wr (fun k ↦ zB + k) (fun k ↦ xor (g (zB + k)) (K.testBit k)) kap g = g1 := by
    rw [wr_seg, hg1]
    exact seg_congr fun k hk ↦ by rw [hZ k hk, Bool.false_xor]
  -- the constant's addition
  have hr2 : Rails (tri zB tB cB) kap (kap - 1) dim := by
    have tc := lay.tc
    have tz := lay.tz
    have cz := lay.cz
    exact rails_tri dim (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hrc2 : RecsOff (tri zB tB cB) kap (kap - 1) cb (kap - 1) dim := by
    have tr := lay.tr
    have cr := lay.cr
    have zr := lay.zr
    exact recsOff_tri dim (by omega) (by omega) (by omega) (by omega)
  have hw2 : g1 = lab3 (wA (tri zB tB cB)) (wB (tri zB tB cB)) (wC (tri zB tB cB)) kap
      (kap - 1) g1 K.testBit T.testBit (fun _ ↦ false) :=
    lab3_of_reads (fun i hi ↦ by rw [wA_tri]; seg_read [hg1])
      (fun i hi ↦ by
        have tz := lay.tz
        rw [wB_tri]
        seg_read [hg1]
        exact hT i (by omega))
      (fun j hj ↦ by
        have cz := lay.cz
        rw [wC_tri]
        seg_read [hg1]
        exact hC j hj)
  have hclr2 : ∀ k < kap - 1, g1 (cb + k) = false := fun k hk ↦ by
    have zr := lay.zr
    seg_read [hg1]
    exact hR k hk
  have conv2 : lab3 (wA (tri zB tB cB)) (wB (tri zB tB cB)) (wC (tri zB tB cB)) kap (kap - 1)
      (wr (fun k ↦ cb + k) (fun k ↦ tape (pos + 2 * k)) (kap - 1) g1) K.testBit
      (K + T).testBit (fun _ ↦ false) = g2 := by
    rw [lab3_seg (fun i _ ↦ wA_tri _ _ _ i) (fun i _ ↦ wB_tri _ _ _ i)
      (fun j _ ↦ wC_tri _ _ _ j), wr_seg, hg2]
    have tc := lay.tc
    have tz := lay.tz
    have cz := lay.cz
    have cr := lay.cr
    have zr := lay.zr
    funext u
    have hcase : (cB ≤ u ∧ u < cB + (kap - 1)) ∨ (tB ≤ u ∧ u < tB + kap) ∨
        (zB ≤ u ∧ u < zB + kap) ∨ (¬ (cB ≤ u ∧ u < cB + (kap - 1)) ∧
          ¬ (tB ≤ u ∧ u < tB + kap) ∧ ¬ (zB ≤ u ∧ u < zB + kap)) := by omega
    rcases hcase with hu | hu | hu | hu
    · seg_read [hg1]
      exact (hC' u hu.1 hu.2).symm
    · seg_read []
    · seg_read [hg1]
    · seg_read []
  -- the constant off the pad
  have r2pad : ∀ k < kap, g2 (zB + k) = K.testBit k := fun k hk ↦ by
    have tz := lay.tz
    have zr := lay.zr
    seg_read [hg2, hg1]
  have conv3 : wr (fun k ↦ zB + k) (fun k ↦ xor (g2 (zB + k)) (K.testBit k)) kap g2 = g3 := by
    rw [wr_seg]
    have tz := lay.tz
    have zr := lay.zr
    funext u
    by_cases hu : zB ≤ u ∧ u < zB + kap
    · rw [seg_in hu.1 hu.2, r2pad (u - zB) (by omega), Bool.xor_self]
      seg_read [hg3]
      exact (hZ' u hu.1 hu.2).symm
    · have hu' : u < zB ∨ zB + kap ≤ u := by omega
      rw [seg_out hu', hg2, hg3, hg1]
      simp only [seg, hu, if_false]
  -- the complement
  have r3 : ∀ i < n, g3 (tB + i) = (setRegN T 0 kap (K + T)).testBit i := fun i hi ↦ by
    have tr := lay.tr
    rw [testBit_setRegN]
    by_cases hik : i < kap
    · rw [if_pos ⟨Nat.zero_le _, by omega⟩, Nat.sub_zero]
      seg_read [hg3]
    · rw [if_neg (by omega)]
      seg_read [hg3]
      exact hT i hi
  have conv4 : wr (fun k ↦ tB + k) (fun k ↦ !g3 (tB + k)) n g3 =
      seg cb (kap - 1) (fun k ↦ tape (pos + 2 * k))
        (seg tB n (complCVal n kap K T).testBit g) := by
    rw [wr_seg]
    have tr := lay.tr
    funext u
    by_cases hu : tB ≤ u ∧ u < tB + n
    · rw [seg_in hu.1 hu.2, r3 (u - tB) (by omega)]
      seg_read []
      exact (testBit_cmplN (by omega)).symm
    · have hu' : u < tB ∨ tB + n ≤ u := by omega
      have hu2 : ¬ (tB ≤ u ∧ u < tB + kap) := by omega
      rw [seg_out hu', hg3]
      simp only [seg, hu, hu2, if_false]
  -- the run, statement by statement
  rw [exec_seq]
  refine WRun.Is.after_word ((xorConst_run ae dim tape (d + 2) _ (fun u ↦ u) _ _ zB 1 kap K ?_
    (fun u ↦ u) ?_ (fun k ↦ zB + k) ?_ ?_ ?_ ⟨c, g, none, pos⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨c, g, none, pos⟩ G)) conv1)) ?_
  · simp [nexpr_eval]
  · exact funext fun u ↦ (idxVar_eval ae u _).symm
  · intro k _
    show zB + 1 * k = zB + k
    rw [Nat.one_mul]
  · exact fun i j _ _ e ↦ Nat.add_left_cancel e
  · intro k hk
    show zB + k < dim
    omega
  rw [exec_seq]
  refine WRun.Is.then_word ((addNoCarry_run ae dim tape hr2 hkap cb hrc2 K T g1 d _ (fun u ↦ u)
    _ _ ?_ ?_ ⟨c, g1, none, pos⟩ rfl hw2 hclr2).congr Iff.rfl (fun _ ↦ rfl) (fun _ ↦ conv2) rfl)
    ((exec_seq_st iqGadgets ae dim true tape (d + 3) _ (fun u ↦ u) _ _ _
      ((xorConst_run ae dim tape (d + 2) _ (fun u ↦ u) _ _ zB 1 kap K ?_ (fun u ↦ u) ?_
        (fun k ↦ zB + k) ?_ ?_ ?_
        ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1), g2, none, pos + 2 * (kap - 1)⟩ rfl).trans
        (congrArg (fun G ↦ WRun.st (WState.setWord
          ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1), g2, none, pos + 2 * (kap - 1)⟩ G)) conv3))).trans
      ((xLoop_run ae dim tape (d + 3) _ (fun u ↦ u) _ _ _ n ?_ (fun k ↦ tB + k) ?_ ?_ ?_
        ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1), g3, none, pos + 2 * (kap - 1)⟩ rfl).trans
        (congrArg (fun G ↦ WRun.st (WState.setWord
          ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1), g3, none, pos + 2 * (kap - 1)⟩ G)) conv4)))
  · simp [nexpr_eval]
  · funext z
    simp [nexpr_eval, tri, idxVar]
  · simp [nexpr_eval]
  · exact funext fun u ↦ (idxVar_eval ae u _).symm
  · intro k _
    show zB + 1 * k = zB + k
    rw [Nat.one_mul]
  · exact fun i j _ _ e ↦ Nat.add_left_cancel e
  · intro k hk
    show zB + k < dim
    omega
  · simp [nexpr_eval]
  · intro k hk
    simp [nexpr_eval]
  · exact fun i j _ _ e ↦ Nat.add_left_cancel e
  · intro k hk
    show tB + k < dim
    omega

#verify_clean complC_run

end FormalRV.Audit.IonQ.Compilation.Run
