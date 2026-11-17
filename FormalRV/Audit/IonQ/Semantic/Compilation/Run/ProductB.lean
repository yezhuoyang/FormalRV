import FormalRV.Audit.IonQ.Semantic.Compilation.Run.Slices

/-!
# The runs of the product's addition and subtraction on words

The square-subtract adds a product `S` of `ns` bits into the target modulo `2^n − K`: its low
half by a wrap addition into the target's top half, and its high part, which stands for
`2^n·(…) ≡ K·(…)`, once for each signed binary digit of `K`, added into the window from the
digit's position or subtracted from it (`Slices.addBDigit_run`).  The digits `tcE0 … tcE4`
(signs) and `tcD0 … tcD4` (positions) are constants of the program.

* `addBPlus_run`: **`iqAddBPlus`**: the wrap addition, then the five digits.  The target becomes
  `digitsVal sg t … 5 (wrapVal …)`; the only sign is the wrap addition's.
* `addBMinus_run`: **`iqAddBMinus`**: the wrap subtraction, then the five digits with their
  signs flipped.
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

set_option maxHeartbeats 4000000 in
/-- **`iqAddBPlus(n, ns, kap, del, rr, K, sB, tB, cB, zB, cb)` on words**, called on the caller's
wires, `n` even and `w = ns − n/2`.  The product `S` on `[sB, sB + ns)` is added into the target
`T` on `[tB, tB + n)`: its low half by the wrap addition into the top half, then its high part
by the five digits, digit `i` at the position `t i` with the sign `sg i`.  The carries and the
pad are clear before and after; each digit's records are in its own slot. -/
theorem addBPlus_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n ns kap del rr K sB tB cB zB cb cw zw w tot : Nat) (sg t : Nat → Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, ns, kap, del, rr, K, sB, tB, cB, zB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u)
    (hE0 : (GExpr.var "tcE0").eval env ae = sg 0) (hE1 : (GExpr.var "tcE1").eval env ae = sg 1)
    (hE2 : (GExpr.var "tcE2").eval env ae = sg 2) (hE3 : (GExpr.var "tcE3").eval env ae = sg 3)
    (hE4 : (GExpr.var "tcE4").eval env ae = sg 4) (hD0 : (GExpr.var "tcD0").eval env ae = t 0)
    (hD1 : (GExpr.var "tcD1").eval env ae = t 1) (hD2 : (GExpr.var "tcD2").eval env ae = t 2)
    (hD3 : (GExpr.var "tcD3").eval env ae = t 3) (hD4 : (GExpr.var "tcD4").eval env ae = t 4)
    (hw : w = ns - n / 2) (hns : n / 2 ≤ ns) (hn : n / 2 + n / 2 = n)
    (htot : tot = n / 2 + kap + del - 1 + 5 * (2 * (kap - 1) + (w + rr - 1)))
    (hkap : 2 ≤ kap) (hkh : kap ≤ n / 2) (hdel : 2 ≤ del) (hdh : del ≤ n / 2)
    (hwr : 2 ≤ w + rr) (htn : ∀ k < 5, t k + (w + rr) ≤ n) (hcw1 : n / 2 ≤ cw)
    (hcw2 : w + rr - 1 ≤ cw) (hzw1 : kap ≤ zw) (hzw2 : rr ≤ zw)
    (L : SliceLay ns n cw zw tot sB tB cB zB cb dim) (S T : Nat) (s : WState)
    (hs : s.pend = none) (hS : ∀ i < ns, s.word (sB + i) = S.testBit i)
    (hT : ∀ i < n, s.word (tB + i) = T.testBit i) (hC : ∀ j < cw, s.word (cB + j) = false)
    (hZ : ∀ k < zw, s.word (zB + k) = false) (hR : ∀ k < tot, s.word (cb + k) = false) :
    (exec iqGadgets ae dim true tape (d + 8) (.call "iqAddBPlus" args (.gen x)) env W s).Is s
      (wrapLive (n / 2) kap del tape s.pos ∧
        relLive tape (s.pos + (2 * (n / 2 + kap + del) - 1)) (digits5R sg kap (w + rr - 1)))
      ((Real.sqrt 2 / 2 : ℂ) ^ (n / 2 + kap + del - 1) *
          sgn (tape (s.pos + 2 * (n / 2 + kap - 2)) &&
            xor (wrapCarry (n / 2) (n / 2) S T) (wrapCmp (n / 2) kap del (n / 2) K S T)) *
        (Real.sqrt 2 / 2 : ℂ) ^ digits5R sg kap (w + rr - 1))
      (seg tB n (digitsVal sg t n kap K w rr (S >>> (n / 2)) 5
          (wrapVal (n / 2) kap (n / 2) K S T)).testBit
        (digitsRec tape sg kap (w + rr - 1) cb (n / 2 + kap + del - 1)
          (2 * (kap - 1) + (w + rr - 1)) (s.pos + (2 * (n / 2 + kap + del) - 1)) 5
          (seg cb (n / 2 + kap + del - 1) (wrapRec (n / 2) kap (fun j ↦ tape (s.pos + j)))
            s.word)))
      (2 * (n / 2 + kap + del) - 1 + 2 * digits5R sg kap (w + rr - 1)) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqAddBPlus" = some d0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (d + 7) env W s hd0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  simp only at hS hT hC hZ hR
  simp [nexpr_eval] at hE0 hE1 hE2 hE3 hE4 hD0 hD1 hD2 hD3 hD4
  have layW : WrapLay (n / 2) kap del (n / 2) sB tB cB zB cb dim := by
    have L' : SliceLay (n / 2) (n / 2 + n / 2) cw zw tot sB tB cB zB cb dim := by
      rw [hn]
      exact L.slice (a := 0) (by omega)
    exact L'.wrap hcw1 hzw1 (Nat.le_refl _) (by omega)
  have inv0 : SliceInv ns cw zw tot sB cB zB cb 0 S g := ⟨hS, hC, hZ, fun k _ hk ↦ hR k hk⟩
  have inv1 : SliceInv ns cw zw tot sB cB zB cb (n / 2 + kap + del - 1) S
      (seg cb (n / 2 + kap + del - 1) (wrapRec (n / 2) kap (fun j ↦ tape (pos + j))) g) :=
    inv0.step L _ (by omega) (by omega)
  have tR := L.tR
  have conv0 : seg cb (n / 2 + kap + del - 1) (wrapRec (n / 2) kap (fun j ↦ tape (pos + j)))
      (seg tB (n / 2 + n / 2) (wrapVal (n / 2) kap (n / 2) K S T).testBit g) =
      seg tB n (wrapVal (n / 2) kap (n / 2) K S T).testBit
        (seg cb (n / 2 + kap + del - 1) (wrapRec (n / 2) kap (fun j ↦ tape (pos + j))) g) := by
    rw [hn]
    exact seg_comm (by omega)
  rw [exec_seq]
  refine WRun.Is.bind ((wrapAdd_run ae dim tape (d + 1) _ (fun u ↦ u) _ _ (n / 2) kap del K sB
    (n / 2) tB cB zB cb ?_ ?_ hkap hkh hdel hdh layW S T ⟨c, g, none, pos⟩ rfl
    (fun i hi ↦ hS i (by omega)) (fun i hi ↦ hT i (by omega)) (fun j hj ↦ hC j (by omega))
    (fun k hk ↦ hZ k (by omega)) (fun k hk ↦ hR k (by omega))).congr Iff.rfl (fun _ ↦ rfl)
    (fun _ ↦ conv0) rfl) (fun _ ↦ ?_)
  · simp [nexpr_eval]
  · exact fun u ↦ idxVar_eval ae u _
  refine addBDigits5_run ae dim tape d _ (fun u ↦ u) _ _ _ _ _ _ _ _ _ _ n ns kap rr K sB tB cB
    zB cb cw zw w (sB + n / 2) tot (n / 2 + kap + del - 1) (2 * (kap - 1) + (w + rr - 1)) sg t
    (fun k ↦ cb + n / 2 + kap + del - 1 + k * (2 * kap + ns - n / 2 + rr - 3)) ?_ ?_ ?_ ?_ ?_ ?_
    hw rfl hns rfl ?_ ?_ ?_ ?_ ?_ hkap (by omega) hwr htn (by omega) hcw2 hzw1 hzw2 L (by omega) S
    (wrapVal (n / 2) kap (n / 2) K S T) _ inv1 _ rfl rfl
  · simp [nexpr_eval, hE0, hD0]
  · simp [nexpr_eval, hE1, hD1]
  · simp [nexpr_eval, hE2, hD2]
  · simp [nexpr_eval, hE3, hD3]
  · simp [nexpr_eval, hE4, hD4]
  · intro k hk
    show cb + n / 2 + kap + del - 1 + k * (2 * kap + ns - n / 2 + rr - 3) =
      cb + (n / 2 + kap + del - 1 + k * (2 * (kap - 1) + (w + rr - 1)))
    rw [show 2 * kap + ns - n / 2 + rr - 3 = 2 * (kap - 1) + (w + rr - 1) by omega]
    omega
  · exact fun u ↦ idxVar_eval ae u _
  · exact fun u ↦ idxVar_eval ae u _
  · exact fun u ↦ idxVar_eval ae u _
  · exact fun u ↦ idxVar_eval ae u _
  · exact fun u ↦ idxVar_eval ae u _

set_option maxHeartbeats 4000000 in
/-- **`iqAddBMinus(n, ns, kap, del, rr, K, sB, tB, cB, zB, cb)` on words**, called on the
caller's wires, `n` even and `w = ns − n/2`.  The product `S` is subtracted from the target:
its low half by the wrap subtraction, then its high part by the five digits with their signs
flipped (`1 − sg i`). -/
theorem addBMinus_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n ns kap del rr K sB tB cB zB cb cw zw w tot : Nat) (sg t : Nat → Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, ns, kap, del, rr, K, sB, tB, cB, zB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u)
    (hE0 : (GExpr.var "tcE0").eval env ae = sg 0) (hE1 : (GExpr.var "tcE1").eval env ae = sg 1)
    (hE2 : (GExpr.var "tcE2").eval env ae = sg 2) (hE3 : (GExpr.var "tcE3").eval env ae = sg 3)
    (hE4 : (GExpr.var "tcE4").eval env ae = sg 4) (hD0 : (GExpr.var "tcD0").eval env ae = t 0)
    (hD1 : (GExpr.var "tcD1").eval env ae = t 1) (hD2 : (GExpr.var "tcD2").eval env ae = t 2)
    (hD3 : (GExpr.var "tcD3").eval env ae = t 3) (hD4 : (GExpr.var "tcD4").eval env ae = t 4)
    (hw : w = ns - n / 2) (hns : n / 2 ≤ ns) (hn : n / 2 + n / 2 = n)
    (htot : tot = 3 * kap + n / 2 + del - 3 + 5 * (2 * (kap - 1) + (w + rr - 1)))
    (hkap : 2 ≤ kap) (hkh : kap ≤ n / 2) (hdel : 2 ≤ del) (hdh : del ≤ n / 2)
    (hwr : 2 ≤ w + rr) (htn : ∀ k < 5, t k + (w + rr) ≤ n) (hcw1 : n / 2 ≤ cw)
    (hcw2 : w + rr - 1 ≤ cw) (hzw1 : kap ≤ zw) (hzw2 : rr ≤ zw)
    (L : SliceLay ns n cw zw tot sB tB cB zB cb dim) (S T : Nat) (s : WState)
    (hs : s.pend = none) (hS : ∀ i < ns, s.word (sB + i) = S.testBit i)
    (hT : ∀ i < n, s.word (tB + i) = T.testBit i) (hC : ∀ j < cw, s.word (cB + j) = false)
    (hZ : ∀ k < zw, s.word (zB + k) = false) (hR : ∀ k < tot, s.word (cb + k) = false) :
    (exec iqGadgets ae dim true tape (d + 8) (.call "iqAddBMinus" args (.gen x)) env W s).Is s
      (((∀ k < kap - 1, tape (s.pos + 2 * k + 1) = tape (s.pos + 2 * k)) ∧
          wrapLive (n / 2) kap del tape (s.pos + 2 * (kap - 1)) ∧
          ∀ k < kap - 1,
            tape (s.pos + 2 * (kap - 1) + (2 * (n / 2 + kap + del) - 1) + 2 * k + 1) =
              tape (s.pos + 2 * (kap - 1) + (2 * (n / 2 + kap + del) - 1) + 2 * k)) ∧
        relLive tape
          (s.pos + (2 * (kap - 1) + (2 * (n / 2 + kap + del) - 1) + 2 * (kap - 1)))
          (digits5R (fun i ↦ 1 - sg i) kap (w + rr - 1)))
      ((Real.sqrt 2 / 2 : ℂ) ^ (3 * kap + n / 2 + del - 3) *
          sgn (tape (s.pos + 2 * (kap - 1) + 2 * (n / 2 + kap - 2)) &&
            xor (wrapCarry (n / 2) (n / 2) S (complCVal (n / 2 + n / 2) kap K T))
              (wrapCmp (n / 2) kap del (n / 2) K S (complCVal (n / 2 + n / 2) kap K T))) *
        (Real.sqrt 2 / 2 : ℂ) ^ digits5R (fun i ↦ 1 - sg i) kap (w + rr - 1))
      (seg tB n (digitsVal (fun i ↦ 1 - sg i) t n kap K w rr (S >>> (n / 2)) 5
          (wrapSubVal (n / 2) kap (n / 2) K S T)).testBit
        (digitsRec tape (fun i ↦ 1 - sg i) kap (w + rr - 1) cb (3 * kap + n / 2 + del - 3)
          (2 * (kap - 1) + (w + rr - 1))
          (s.pos + (2 * (kap - 1) + (2 * (n / 2 + kap + del) - 1) + 2 * (kap - 1))) 5
          (seg (cb + 2 * kap + n / 2 + del - 2) (kap - 1)
            (fun k ↦ tape (s.pos + 2 * (kap - 1) + (2 * (n / 2 + kap + del) - 1) + 2 * k))
            (seg (cb + kap - 1) (n / 2 + kap + del - 1)
              (wrapRec (n / 2) kap (fun j ↦ tape (s.pos + 2 * (kap - 1) + j)))
              (seg cb (kap - 1) (fun k ↦ tape (s.pos + 2 * k)) s.word)))))
      (2 * (kap - 1) + (2 * (n / 2 + kap + del) - 1) + 2 * (kap - 1) +
        2 * digits5R (fun i ↦ 1 - sg i) kap (w + rr - 1)) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqAddBMinus" = some d0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (d + 7) env W s hd0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  simp only at hS hT hC hZ hR
  simp [nexpr_eval] at hE0 hE1 hE2 hE3 hE4 hD0 hD1 hD2 hD3 hD4
  have layS : SliceLay (n / 2) (n / 2 + n / 2) cw zw (3 * kap + n / 2 + del - 3) sB tB cB zB cb
      dim :=
    (L.slice (a := 0) (sw' := n / 2) (by omega)).sub (t := 0) (n' := n / 2 + n / 2) (cw' := cw)
      (zw' := zw) (cb' := cb) (rw' := 3 * kap + n / 2 + del - 3) (by omega) (Nat.le_refl _)
      (Nat.le_refl _) (Nat.le_refl _) (by omega)
  have sR := L.sR
  have cR := L.cR
  have zR := L.zR
  have tR := L.tR
  have inv1 : SliceInv ns cw zw tot sB cB zB cb (3 * kap + n / 2 + del - 3) S
      (seg (cb + 2 * kap + n / 2 + del - 2) (kap - 1)
        (fun k ↦ tape (pos + 2 * (kap - 1) + (2 * (n / 2 + kap + del) - 1) + 2 * k))
        (seg (cb + kap - 1) (n / 2 + kap + del - 1)
          (wrapRec (n / 2) kap (fun j ↦ tape (pos + 2 * (kap - 1) + j)))
          (seg cb (kap - 1) (fun k ↦ tape (pos + 2 * k)) g))) := by
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, fun k hk1 hk2 ↦ ?_⟩
    · rw [seg_out (by omega), seg_out (by omega), seg_out (by omega)]
      exact hS j hj
    · rw [seg_out (by omega), seg_out (by omega), seg_out (by omega)]
      exact hC j hj
    · rw [seg_out (by omega), seg_out (by omega), seg_out (by omega)]
      exact hZ j hj
    · rw [seg_out (by omega), seg_out (by omega), seg_out (by omega)]
      exact hR k hk2
  have conv0 : seg (cb + 2 * kap + n / 2 + del - 2) (kap - 1)
      (fun k ↦ tape (pos + 2 * (kap - 1) + (2 * (n / 2 + kap + del) - 1) + 2 * k))
      (seg (cb + kap - 1) (n / 2 + kap + del - 1)
        (wrapRec (n / 2) kap (fun j ↦ tape (pos + 2 * (kap - 1) + j)))
        (seg cb (kap - 1) (fun k ↦ tape (pos + 2 * k))
          (seg tB (n / 2 + n / 2) (wrapSubVal (n / 2) kap (n / 2) K S T).testBit g))) =
      seg tB n (wrapSubVal (n / 2) kap (n / 2) K S T).testBit
        (seg (cb + 2 * kap + n / 2 + del - 2) (kap - 1)
          (fun k ↦ tape (pos + 2 * (kap - 1) + (2 * (n / 2 + kap + del) - 1) + 2 * k))
          (seg (cb + kap - 1) (n / 2 + kap + del - 1)
            (wrapRec (n / 2) kap (fun j ↦ tape (pos + 2 * (kap - 1) + j)))
            (seg cb (kap - 1) (fun k ↦ tape (pos + 2 * k)) g))) := by
    have hA : cb + (kap - 1) ≤ tB ∨ tB + n ≤ cb := by omega
    have hB : cb + kap - 1 + (n / 2 + kap + del - 1) ≤ tB ∨ tB + n ≤ cb + kap - 1 := by omega
    have hC' : cb + 2 * kap + n / 2 + del - 2 + (kap - 1) ≤ tB ∨
        tB + n ≤ cb + 2 * kap + n / 2 + del - 2 := by omega
    rw [hn, seg_comm hA, seg_comm hB, seg_comm hC']
  rw [exec_seq]
  refine WRun.Is.bind ((wrapSub_run ae dim tape d _ (fun u ↦ u) _ _ kap del K (n / 2) (n / 2) sB
    tB cB zB cb cw zw ?_ ?_ hkap hkh hdel hdh hcw1 hzw1 layS S T ⟨c, g, none, pos⟩ rfl
    (fun i hi ↦ hS i (by omega)) (fun i hi ↦ hT i (by omega)) hC hZ
    (fun k hk ↦ hR k (by omega))).congr Iff.rfl (fun _ ↦ rfl) (fun _ ↦ conv0) rfl) (fun _ ↦ ?_)
  · simp [nexpr_eval]
    omega
  · exact fun u ↦ idxVar_eval ae u _
  refine addBDigits5_run ae dim tape d _ (fun u ↦ u) _ _ _ _ _ _ _ _ _ _ n ns kap rr K sB tB cB
    zB cb cw zw w (sB + n / 2) tot (3 * kap + n / 2 + del - 3) (2 * (kap - 1) + (w + rr - 1))
    (fun i ↦ 1 - sg i) t
    (fun k ↦ cb + 3 * kap + n / 2 + del - 3 + k * (2 * kap + ns - n / 2 + rr - 3)) ?_ ?_ ?_ ?_ ?_
    ?_ hw rfl hns rfl ?_ ?_ ?_ ?_ ?_ hkap (by omega) hwr htn (by omega) hcw2 hzw1 hzw2 L
    (by omega) S (wrapSubVal (n / 2) kap (n / 2) K S T) _ inv1 _ rfl rfl
  · simp [nexpr_eval, hE0, hD0]
  · simp [nexpr_eval, hE1, hD1]
  · simp [nexpr_eval, hE2, hD2]
  · simp [nexpr_eval, hE3, hD3]
  · simp [nexpr_eval, hE4, hD4]
  · intro k hk
    show cb + 3 * kap + n / 2 + del - 3 + k * (2 * kap + ns - n / 2 + rr - 3) =
      cb + (3 * kap + n / 2 + del - 3 + k * (2 * (kap - 1) + (w + rr - 1)))
    rw [show 2 * kap + ns - n / 2 + rr - 3 = 2 * (kap - 1) + (w + rr - 1) by omega]
    omega
  · exact fun u ↦ idxVar_eval ae u _
  · exact fun u ↦ idxVar_eval ae u _
  · exact fun u ↦ idxVar_eval ae u _
  · exact fun u ↦ idxVar_eval ae u _
  · exact fun u ↦ idxVar_eval ae u _

#verify_clean addBPlus_run
#verify_clean addBMinus_run

end FormalRV.Audit.IonQ.Compilation.Run
