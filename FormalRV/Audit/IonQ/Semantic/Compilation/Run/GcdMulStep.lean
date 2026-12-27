import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdDivAdd

/-!
# The step of the modular multiplication, on words

`gcdMulStep_shaped`: `iqGcdMulStep`, the step of the division in reverse: the operand and the
accumulator's low wires swapped under the second flag, the accumulator doubled (`HalveMod`), the
operand added between two complements unless the first flag is set, and zero and the modulus
swapped (`ZeroPSwap`) when the step asks for it.  A run with the description `mulStepDesc` and
no sign, under the hypothesis that its wrap addition leaves none (`wrapOk`) and, for the swap of
zero and the modulus, that the top bits of `2^n − K` equal its low bit.  The values are closed
forms of the registers' numbers; that they are a step of the multiplication of residues is not
proved here.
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

/-- An expression of the program evaluated: by `simp`, with `omega` for what is left. -/
local macro "ev" : tactic =>
  `(tactic| first | (simp [nexpr_eval]; done) | (simp [nexpr_eval]; omega))

/-! ## The step of the multiplication -/

/-- **The accumulator of `n + 1` wires after `iqGcdMulStep`**, from the operand and the
accumulator after the swap under the second flag: doubled, the operand added between two
complements unless the first flag is set, and zero and the modulus swapped when the step asks
for it. -/
def mulStepVal (n kap tau fix K : Nat) (z : Bool) (A B : Nat) : Nat :=
  fixLow n tau fix K z (xorLow (!z) n (addLow n kap K A (xorLow (!z) n (doubleVal n kap K B))))

/-- The description of `iqGcdMulStep` after the doubling: the wrap addition, then the releases
of the swap of zero and the modulus when the step asks for it. -/
def mulTailDesc (n kap del tau fix : Nat) : Nat → Nat → Desc :=
  if fix = 0 then wrapDesc tape n kap del
  else Desc.then (wrapDesc tape n kap del) (relDesc tape tau)

theorem mulTailDesc_fits (n kap del tau fix : Nat) :
    Desc.Fits (mulTailDesc tape n kap del tau fix) := by
  unfold mulTailDesc
  split_ifs
  · exact wrapDesc_fits tape n kap del
  · exact (wrapDesc_fits tape n kap del).then (relDesc_fits tape tau)

theorem mulTailDesc_k (n kap del tau fix p cb : Nat) :
    (mulTailDesc tape n kap del tau fix p cb).k ≤ (n + kap + del - 1) + tau := by
  unfold mulTailDesc
  split_ifs
  · exact Nat.le_add_right _ _
  · exact Nat.le_refl _

/-- The description of `iqGcdMulStep`: the doubling's releases, then `mulTailDesc`. -/
def mulStepDesc (n kap del tau fix : Nat) : Nat → Nat → Desc :=
  Desc.then (relDesc tape (kap - 1)) (mulTailDesc tape n kap del tau fix)

theorem mulStepDesc_fits (n kap del tau fix : Nat) :
    Desc.Fits (mulStepDesc tape n kap del tau fix) :=
  (relDesc_fits tape (kap - 1)).then (mulTailDesc_fits tape n kap del tau fix)

set_option maxHeartbeats 4000000 in
/-- **`iqGcdMulStep(n, kap, del, tau, fix, K, aB, bB, cB, zA, zM, cb)` on words**, called on the
caller's wires.  With `z` and `m` the flag wires `zA` and `zM`: the operand and the `n` low
wires of the accumulator are swapped under `m`, and the accumulator becomes `mulStepVal`.  A
run with the description `mulStepDesc` and no sign when the wrap addition leaves none; the swap
of zero and the modulus asks that the top `tau` bits of `2^n − K` equal its low bit. -/
theorem gcdMulStep_shaped (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr)
    (x : GExpr) (n kap del tau fix K aB bB cB zA zM cb rw cb0 : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) =
      [n, kap, del, tau, fix, K, aB, bB, cB, zA, zM, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hkap : 2 ≤ kap) (hk : 2 * kap + 1 ≤ n)
    (hdel : 2 ≤ del) (hdw : del ≤ n) (htau : 2 ≤ tau) (htn : tau + 1 ≤ n)
    (L : DLay n rw aB bB cB zA cb0 dim) (hcb1 : cb0 ≤ cb)
    (hcb2 : cb + (n + 2 * kap + del + tau - 2) ≤ cb0 + rw) (hm : zM < dim)
    (hma : zM < aB ∨ aB + n ≤ zM) (hmb : zM < bB ∨ bB + (n + 1) ≤ zM)
    (hP : fix ≠ 0 →
      ∀ j, n - tau ≤ j → j < n → (2 ^ n - K).testBit j = (2 ^ n - K).testBit 0)
    (A B : Nat) (s : WState) (hs : s.pend = none) (hA : ∀ i < n, s.word (aB + i) = A.testBit i)
    (hB : ∀ i < n + 1, s.word (bB + i) = B.testBit i) (hC : ∀ j < n, s.word (cB + j) = false)
    (hR : ∀ k < n + 2 * kap + del + tau - 2, s.word (cb + k) = false)
    (hok : wrapOk n kap del 0 K (cswapA (s.word zM) A B)
      (xorLow (!s.word zA) n (doubleVal n kap K (cswapB n (s.word zM) A B)))) :
    Shaped (exec iqGadgets ae dim true tape (dp + 8) (.call "iqGcdMulStep" args (.gen x)) env W
        s) s (mulStepDesc tape n kap del tau fix s.pos cb)
      (seg bB (n + 1) (mulStepVal n kap tau fix K (s.word zA) (cswapA (s.word zM) A B)
          (cswapB n (s.word zM) A B)).testBit
        (seg aB n (cswapA (s.word zM) A B).testBit
          ((mulStepDesc tape n kap del tau fix s.pos cb).F s.word))) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqGcdMulStep" = some d0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (dp + 7) env W s hd0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  simp only at hA hB hC hR hok
  -- the layout's facts are named where they are used: `omega` splits every disjunction it sees
  have lbLt := L.bLt
  have lcLt := L.cLt
  have lrLt := L.rLt
  have lay1 : ModLay n (n + kap + del - 1) aB bB cB (cb + (kap - 1)) dim :=
    { aLt := L.aLt
      bLt := by omega
      cLt := L.cLt
      rLt := by omega
      ab := by have := L.ab; omega
      ac := L.ac
      ar := by have := L.ar; omega
      bc := by have := L.bc; omega
      br := by have := L.br; omega
      cr := by have := L.cr; omega }
  have layH : HLay n kap rw bB cB cb0 dim :=
    { bLt := L.bLt
      cLt := by omega
      rLt := L.rLt
      bC := by have := L.bc; omega
      bR := L.br
      cR := by have := L.cr; omega }
  -- the values
  obtain ⟨z, hzv⟩ : ∃ z : Bool, z = g zA := ⟨_, rfl⟩
  obtain ⟨A1, hA1⟩ : ∃ A1 : Nat, A1 = cswapA (g zM) A B := ⟨_, rfl⟩
  obtain ⟨B1, hB1⟩ : ∃ B1 : Nat, B1 = cswapB n (g zM) A B := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ B2 : Nat, B2 = doubleVal n kap K B1 := ⟨_, rfl⟩
  obtain ⟨B3, hB3⟩ : ∃ B3 : Nat, B3 = xorLow (!z) n B2 := ⟨_, rfl⟩
  obtain ⟨B4, hB4⟩ : ∃ B4 : Nat, B4 = addLow n kap K A1 B3 := ⟨_, rfl⟩
  obtain ⟨B5, hB5⟩ : ∃ B5 : Nat, B5 = xorLow (!z) n B4 := ⟨_, rfl⟩
  obtain ⟨B6, hB6⟩ : ∃ B6 : Nat, B6 = fixLow n tau fix K z B5 := ⟨_, rfl⟩
  have hok3 : wrapOk n kap del 0 K A1 B3 := by
    rw [hB3, hB2, hB1, hA1, hzv]
    exact hok
  -- the words
  obtain ⟨Ra, hRa⟩ : ∃ Ra : Word, Ra = seg aB n A1.testBit g := ⟨_, rfl⟩
  obtain ⟨w1, hw1⟩ : ∃ w1 : Word, w1 = seg bB (n + 1) B1.testBit Ra := ⟨_, rfl⟩
  have conv1 : cswapW (g zM) aB bB n g = w1 := by
    rw [hw1, hRa, hB1, hA1]
    exact cswapW_low (g zM) g A B hA hB L.ab
  have r1b : ∀ i < n + 1, w1 (bB + i) = B1.testBit i := fun i hi ↦ by seg_read [hw1]
  have r1c : ∀ j < 2 * kap, w1 (cB + j) = false := fun j hj ↦ by
    have := L.bc
    have := L.ac
    seg_read [hw1, hRa]
    exact hC j (by omega)
  have r1r : ∀ k < kap - 1, w1 (cb + k) = false := fun k hk ↦ by
    have := L.br
    have := L.ar
    seg_read [hw1, hRa]
    exact hR k (by omega)
  obtain ⟨R1, hR1⟩ : ∃ R1 : Word, R1 = seg cb (kap - 1) (relOut tape pos) Ra := ⟨_, rfl⟩
  obtain ⟨w2, hw2⟩ : ∃ w2 : Word, w2 = seg bB (n + 1) B2.testBit R1 := ⟨_, rfl⟩
  have conv2 : seg bB (n + 1) (doubleVal n kap K B1).testBit
      (seg cb (kap - 1) (relOut tape pos) w1) = w2 := by
    rw [hw1, seg_comm (b := cb) (n := kap - 1) (b' := bB) (n' := n + 1) (by have := L.br; omega),
      seg_idem,
      hw2, hR1, hB2]
  have r2b : ∀ i < n + 1, w2 (bB + i) = B2.testBit i := fun i hi ↦ by seg_read [hw2]
  have r2z : w2 zA = z := by
    have := L.zb
    have := L.zr
    have := L.za
    seg_read [hw2, hR1, hRa]
    exact hzv.symm
  obtain ⟨w3, hw3⟩ : ∃ w3 : Word, w3 = seg bB (n + 1) B3.testBit R1 := ⟨_, rfl⟩
  have conv3 : seg bB (n + 1) (xorLow (!w2 zA) n B2).testBit w2 = w3 := by
    rw [r2z, hw2, seg_idem, hw3, hB3]
  have r3a : ∀ i < n, w3 (aB + i) = A1.testBit i := fun i hi ↦ by
    have := L.ab
    have := L.ar
    seg_read [hw3, hR1, hRa]
  have r3b : ∀ i < n + 1, w3 (bB + i) = B3.testBit i := fun i hi ↦ by seg_read [hw3]
  have r3c : ∀ j < n, w3 (cB + j) = false := fun j hj ↦ by
    have := L.bc
    have := L.cr
    have := L.ac
    seg_read [hw3, hR1, hRa]
    exact hC j hj
  have r3r : ∀ k < n + kap + del - 1, w3 (cb + (kap - 1) + k) = false := fun k hk ↦ by
    have := L.br
    have := L.ar
    seg_read [hw3, hR1, hRa]
    rw [Nat.add_assoc]
    exact hR _ (by omega)
  obtain ⟨R2, hR2⟩ : ∃ R2 : Word,
      R2 = seg (cb + (kap - 1)) (n + kap + del - 1)
        (wrapRec n kap (fun j ↦ tape (pos + 2 * (kap - 1) + j))) R1 := ⟨_, rfl⟩
  obtain ⟨w4, hw4⟩ : ∃ w4 : Word, w4 = seg bB (n + 1) B4.testBit R2 := ⟨_, rfl⟩
  have conv4 : seg (cb + (kap - 1)) (n + kap + del - 1)
      (wrapRec n kap (fun j ↦ tape (pos + 2 * (kap - 1) + j)))
      (seg bB n (wrapVal n kap 0 K A1 B3).testBit w3) = w4 := by
    have h := seg_window_self (b := bB) (n := n + 1) (t := 0) (k := n) (by omega) w3 B3
      (wrapVal n kap 0 K A1 B3) r3b
    rw [Nat.add_zero] at h
    rw [h, hw3, seg_idem, seg_comm (by have := L.br; omega), hw4, hR2, hB4]
    rfl
  have r4b : ∀ i < n + 1, w4 (bB + i) = B4.testBit i := fun i hi ↦ by seg_read [hw4]
  have r4z : w4 zA = z := by
    have := L.zb
    have := L.zr
    have := L.za
    seg_read [hw4, hR2, hR1, hRa]
    exact hzv.symm
  obtain ⟨w5, hw5⟩ : ∃ w5 : Word, w5 = seg bB (n + 1) B5.testBit R2 := ⟨_, rfl⟩
  have conv5 : seg bB (n + 1) (xorLow (!w4 zA) n B4).testBit w4 = w5 := by
    rw [r4z, hw4, seg_idem, hw5, hB5]
  have hFT : RecT (cb + (kap - 1)) ((n + kap + del - 1) + tau)
      (mulTailDesc tape n kap del tau fix (pos + 2 * (kap - 1)) (cb + (kap - 1))).F :=
    (mulTailDesc_fits tape n kap del tau fix (pos + 2 * (kap - 1)) (cb + (kap - 1))).mono
      (Nat.le_refl _) (by
        have := mulTailDesc_k tape n kap del tau fix (pos + 2 * (kap - 1)) (cb + (kap - 1))
        omega)
  have topEq : seg bB (n + 1) B6.testBit
      ((mulTailDesc tape n kap del tau fix (pos + 2 * (kap - 1)) (cb + (kap - 1))).F R1) =
      seg bB (n + 1) B6.testBit (seg aB n A1.testBit
        ((mulTailDesc tape n kap del tau fix (pos + 2 * (kap - 1)) (cb + (kap - 1))).F
          (seg cb (kap - 1) (relOut tape pos) g))) := by
    have := L.ar
    rw [hR1, hRa, seg_comm (b := cb) (n := kap - 1) (b' := aB) (n' := n) (by omega),
      hFT.comm _ _ (by omega)]
  -- the run
  refine Shaped.word (f := seg bB (n + 1) B6.testBit
    ((mulTailDesc tape n kap del tau fix (pos + 2 * (kap - 1)) (cb + (kap - 1))).F R1)) ?_
    (topEq.trans (by rw [hB6, hB5, hB4, hB3, hB2, hB1, hA1, hzv]; rfl))
  show Shaped _ _
    (Desc.then (relDesc tape (kap - 1)) (mulTailDesc tape n kap del tau fix) pos cb) _
  rw [exec_seq]
  refine Shaped.after_word ((cswap_run ae dim tape (dp + 5) _ (fun u ↦ u) _ _ n zM aB bB ?_ ?_
    L.aLt (by omega) hm (by have := L.ab; omega) hma (by omega) ⟨c, g, none, pos⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨c, g, none, pos⟩ G)) conv1)) ?_
  · ev
  · exact fun u ↦ idxVar_eval ae u _
  rw [exec_seq]
  refine Shaped.bind (A := relDesc tape (kap - 1)) (B := mulTailDesc tape n kap del tau fix)
    (cb := cb) ((Rel.shaped tape (doubleMod_run ae dim tape (dp + 2) _ (fun u ↦ u) _ _ n kap K bB
      cB cb rw cb0 ?_ ?_ hkap (by omega) layH hcb1 (by omega) B1 ⟨c, w1, none, pos⟩ rfl r1b r1c
      r1r)).word conv2) ?_
  · ev
  · exact fun u ↦ idxVar_eval ae u _
  rw [exec_seq]
  refine Shaped.after_word ((cxxLow_run ae dim tape (dp + 6) _ _ _ _ _ _ n zA bB ?_ ?_ ?_ ?_ lbLt
    L.zLt L.zb B2 ⟨_, w2, none, _⟩ rfl r2b).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨_, w2, none, _⟩ G)) conv3)) ?_
  · ev
  · intro k hk
    ev
  · intro k hk
    ev
  · intro k hk
    ev
  rw [exec_seq]
  by_cases hfix : fix = 0
  · have hB6' : B6 = B5 := hB6.trans (ite_eq_left hfix)
    rw [show mulTailDesc tape n kap del tau fix = wrapDesc tape n kap del from ite_eq_left hfix]
    refine Shaped.word (f := w5) ?_ (by rw [hw5, hR2, hB6']; rfl)
    refine Shaped.then_word ((Shaped.of_is (modAddAt_run ae dim tape dp _ (fun u ↦ u) _ _ n kap
      del K (cb + (kap - 1)) aB bB cB ?_ ?_ hkap hk hdel hdw lay1 A1 B3 ⟨_, w3, none, _⟩ rfl r3a
      (fun i hi ↦ r3b i (by omega)) r3c r3r)
      (wrapDesc tape n kap del (pos + 2 * (kap - 1)) (cb + (kap - 1))) Iff.rfl
      (by rw [sgn_wrapOk hok3, mul_one]; rfl) rfl).word conv4) ?_
    · ev
    · exact fun u ↦ idxVar_eval ae u _
    refine (exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (s₁ := WState.setWord ⟨_, w4, none, _⟩ w5)
      ((cxxLow_run ae dim tape (dp + 6) _ _ _ _ _ _ n zA bB ?_ ?_ ?_ ?_ lbLt L.zLt L.zb B4
        ⟨_, w4, none, _⟩ rfl r4b).trans
        (congrArg (fun G ↦ WRun.st (WState.setWord ⟨_, w4, none, _⟩ G)) conv5))).trans ?_
    · ev
    · intro k hk
      ev
    · intro k hk
      ev
    · intro k hk
      ev
    rw [exec_ite, ite_eq_right (by simp [GPred.eval, nexpr_eval, hfix])]
    rfl
  · have hB6' : B6 = setRegN B5 0 n (zswapVal n tau K z B5) := hB6.trans (ite_eq_right hfix)
    rw [show mulTailDesc tape n kap del tau fix =
      Desc.then (wrapDesc tape n kap del) (relDesc tape tau) from ite_eq_right hfix]
    obtain ⟨R3, hR3⟩ : ∃ R3 : Word,
        R3 = seg (cb + (kap - 1) + (n + kap + del - 1)) tau
          (relOut tape (pos + 2 * (kap - 1) + (2 * (n + kap + del) - 1))) R2 := ⟨_, rfl⟩
    obtain ⟨w6, hw6⟩ : ∃ w6 : Word, w6 = seg bB (n + 1) B6.testBit R3 := ⟨_, rfl⟩
    have r5b : ∀ i < n + 1, w5 (bB + i) = B5.testBit i := fun i hi ↦ by seg_read [hw5]
    have r5z : w5 zA = z := by
      have := L.zb
      have := L.zr
      have := L.za
      seg_read [hw5, hR2, hR1, hRa]
      exact hzv.symm
    have r5c : ∀ j < tau, w5 (cB + j) = false := fun j hj ↦ by
      have := L.bc
      have := L.cr
      have := L.ac
      seg_read [hw5, hR2, hR1, hRa]
      exact hC j (by omega)
    have r5r : ∀ k < tau, w5 (cb + (kap - 1) + (n + kap + del - 1) + k) = false :=
      fun k hk ↦ by
        have := L.br
        have := L.ar
        seg_read [hw5, hR2, hR1, hRa]
        rw [show cb + (kap - 1) + (n + kap + del - 1) + k =
          cb + ((kap - 1) + (n + kap + del - 1) + k) by omega]
        exact hR _ (by omega)
    have conv6 : seg (cb + (kap - 1) + (n + kap + del - 1)) tau
        (relOut tape (pos + 2 * (kap - 1) + (2 * (n + kap + del) - 1)))
        (seg bB n (zswapVal n tau K (w5 zA) B5).testBit w5) = w6 := by
      have h := seg_window_self (b := bB) (n := n + 1) (t := 0) (k := n) (by omega) w5 B5
        (zswapVal n tau K (w5 zA) B5) r5b
      rw [Nat.add_zero] at h
      rw [h, r5z, hw5, seg_idem,
        seg_comm (b := cb + (kap - 1) + (n + kap + del - 1)) (n := tau) (b' := bB) (n' := n + 1)
          (by have := L.br; omega), hw6, hR3, hB6']
    refine Shaped.word (f := w6) ?_ (by rw [hw6, hR3, hR2]; rfl)
    refine Shaped.bind (A := wrapDesc tape n kap del) (B := relDesc tape tau)
      ((Shaped.of_is (modAddAt_run ae dim tape dp _ (fun u ↦ u) _ _ n kap del K (cb + (kap - 1))
        aB bB cB ?_ ?_ hkap hk hdel hdw lay1 A1 B3 ⟨_, w3, none, _⟩ rfl r3a
        (fun i hi ↦ r3b i (by omega)) r3c r3r)
        (wrapDesc tape n kap del (pos + 2 * (kap - 1)) (cb + (kap - 1))) Iff.rfl
        (by rw [sgn_wrapOk hok3, mul_one]; rfl) rfl).word conv4) ?_
    · ev
    · exact fun u ↦ idxVar_eval ae u _
    rw [exec_seq]
    refine Shaped.after_word ((cxxLow_run ae dim tape (dp + 6) _ _ _ _ _ _ n zA bB ?_ ?_ ?_ ?_
      lbLt L.zLt L.zb B4 ⟨_, w4, none, _⟩ rfl r4b).trans
      (congrArg (fun G ↦ WRun.st (WState.setWord ⟨_, w4, none, _⟩ G)) conv5)) ?_
    · ev
    · intro k hk
      ev
    · intro k hk
      ev
    · intro k hk
      ev
    rw [exec_ite, ite_eq_left (by simp [GPred.eval, nexpr_eval, hfix])]
    refine (Rel.shaped tape (zeroPSwap_run ae dim tape (dp + 4) _ (fun u ↦ u) _ _ n tau K zA bB cB
      (cb + (kap - 1) + (n + kap + del - 1)) ?_ ?_ htau htn L.zLt (by omega) (by omega)
      (by omega) (by have := L.zb; omega) (by have := L.zc; omega) (by have := L.zr; omega)
      (by have := L.bc; omega) (by have := L.br; omega) (by have := L.cr; omega) (hP hfix) B5
      ⟨_, w5, none, _⟩ rfl (fun i hi ↦ r5b i (by omega)) r5c r5r)).word conv6
    · ev
    · exact fun u ↦ idxVar_eval ae u _

#verify_clean gcdMulStep_shaped

end FormalRV.Audit.IonQ.Compilation.Run
