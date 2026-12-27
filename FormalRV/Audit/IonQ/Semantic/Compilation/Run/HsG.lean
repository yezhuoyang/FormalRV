import FormalRV.Audit.IonQ.Semantic.Compilation.Run.Accum

/-!
# The runs of the scratch registers of the high half on words

When the high half `S` of a square is added back as `K·S`, the bits of `S` that fall off the
target's top at each digit are collected in the register `H` (`iqHsDigit`, `iqHsCompute`), and
`K·H` in the register `G` (`iqGDigit`, `iqGCompute`); after `G` is subtracted from the target
both are emptied by the same digits in reverse with their signs flipped.

* `hsR`, `hsVal`, `hsDigit_run`: **`iqHsDigit`**: the top `d` bits of `S` added into `H`, or
  subtracted; nothing when `d = 0`.
* `hsDigits5_run`, `hsCompute_run`, `hsUncompute_run`: the five digits; `hs_roundtrip`: the
  uncompute restores `H` modulo `2^hw`.
* `gVal`, `gDigit_run`, `gDigits5_run`, `gCompute_run`, `gUncompute_run`, `g_roundtrip`: the same
  for `G`, into whose bits from the digit's position `H` is added or subtracted.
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

/-! ## The register `H`: the bits that fall off the top -/

/-- The releases of a digit of `H`: none at the position `0`. -/
def hsR (d hw : Nat) : Nat := if d = 0 then 0 else hw - 1

/-- `H` after a digit at the position `d`: the top `d` bits of `S` added, or subtracted. -/
def hsVal (sg d n hw S H : Nat) : Nat :=
  if d = 0 then H else accVal sg d (hw - d) (S >>> (n - d)) H

theorem hsR_le (d hw : Nat) : hsR d hw ≤ hw - 1 := by
  unfold hsR
  split_ifs <;> omega

set_option maxHeartbeats 1000000 in
/-- **`iqHsDigit(n, hw, sg, d, sB, hB, cB, zB, cb)` on words**, called on the caller's wires: the
top `d` bits of `S` on `[sB, sB + n)`, padded to `hw` wires, are added into `H` on
`[hB, hB + hw)` when `sg = 0` and subtracted otherwise; nothing is done when `d = 0`. -/
theorem hsDigit_run (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n hw sg d sB hB cB zB cb : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, hw, sg, d, sB, hB, cB, zB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hdn : d ≤ n) (hdh : d ≤ hw)
    (hhw : 2 ≤ hw) (lay : SliceLay n hw (hw - 1) hw (hw - 1) sB hB cB zB cb dim) (S H : Nat)
    (s : WState) (hs : s.pend = none) (hS : ∀ i < n, s.word (sB + i) = S.testBit i)
    (hH : ∀ i < hw, s.word (hB + i) = H.testBit i) (hC : ∀ j < hw - 1, s.word (cB + j) = false)
    (hZ : ∀ j < hw, s.word (zB + j) = false) (hR : ∀ k < hw - 1, s.word (cb + k) = false) :
    Rel tape (exec iqGadgets ae dim true tape (dp + 5) (.call "iqHsDigit" args (.gen x)) env W s)
      s (hsR d hw)
      (seg hB hw (hsVal sg d n hw S H).testBit (seg cb (hsR d hw) (relOut tape s.pos) s.word)) := by
  obtain ⟨g0, hg0⟩ : ∃ g0, GadgetEnv.find iqGadgets "iqHsDigit" = some g0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (dp + 4) env W s hg0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hg0
  simp at hg0
  subst hg0
  simp only [hargs]
  have hp : (GPred.nonzero (.var "d")).eval
      (List.zip ["n", "hw", "sg", "d", "sB", "hB", "cB", "zB", "cb"]
        [n, hw, sg, d, sB, hB, cB, zB, cb] ++ env) ae = (d != 0) := by
    simp [GPred.eval, nexpr_eval]
  rw [exec_ite, hp]
  unfold hsR hsVal
  by_cases hd0 : d = 0
  · rw [ite_eq_right (by simp [hd0]), ite_eq_left hd0, ite_eq_left hd0, exec_skip]
    exact Rel.skip tape hs (by rw [seg_zero]; exact seg_self hH)
  · rw [ite_eq_left (by simp [hd0]), ite_eq_right hd0, ite_eq_right hd0]
    have lay' : SliceLay d hw (hw - 1) (hw - d) (hw - 1) (sB + n - d) hB cB zB cb dim := by
      rw [show sB + n - d = sB + (n - d) by omega]
      exact (lay.slice (a := n - d) (sw' := d) (by omega)).sub (t := 0) (n' := hw)
        (cw' := hw - 1) (zw' := hw - d) (cb' := cb) (rw' := hw - 1)
        (Nat.le_of_eq (Nat.zero_add hw)) (Nat.le_refl _) (by omega) (Nat.le_refl _)
        (Nat.le_refl _)
    refine accIte_run ae dim tape dp _ (fun u ↦ u) (.var "sg") sg (by simp [nexpr_eval]) _ _ _ _
      _ _ _ _ d (hw - d) hw (sB + n - d) hB cB zB cb (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hhw lay'
      (S >>> (n - d)) H s hs ?_ hH hC (fun j hj ↦ hZ j (by omega)) hR
    · simp [nexpr_eval]
    · intro z
      simp [nexpr_eval, triPad, idxVar]
    · simp [nexpr_eval]
    · exact fun u ↦ idxVar_eval ae u _
    · simp [nexpr_eval]
    · intro z
      simp [nexpr_eval, triPad, idxVar]
    · simp [nexpr_eval]
    · exact fun u ↦ idxVar_eval ae u _
    · intro i hi
      rw [Nat.testBit_shiftRight, show sB + n - d + i = sB + (n - d + i) by omega]
      exact hS _ (by omega)

set_option maxHeartbeats 1000000 in
/-- **Digit `k` of a chain on `H`**, from the word the first `k` digits leave. -/
theorem hsDigit_step (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n hw sB hB cB zB cb cw zw tot lo p0 slot : Nat) (sg t : Nat → Nat) (k : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, hw, sg k, t k, sB, hB, cB, zB, slot])
    (hslot : slot = cb + (lo + k * (hw - 1)))
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hdn : t k ≤ n) (hdh : t k ≤ hw)
    (hhw : 2 ≤ hw) (hcw : hw - 1 ≤ cw) (hzw : hw ≤ zw)
    (L : SliceLay n hw cw zw tot sB hB cB zB cb dim) (hk : lo + (k + 1) * (hw - 1) ≤ tot)
    (S H : Nat) (R0 : Word) (inv : SliceInv n cw zw tot sB cB zB cb lo S R0) (s : WState)
    (hs : s.pend = none)
    (hword : s.word = seg hB hw (chainVal (fun i ↦ hsVal (sg i) (t i) n hw S) k H).testBit
      (chainRec tape (fun i ↦ hsR (t i) hw) cb lo (hw - 1) p0 k R0))
    (hpos : s.pos = chainPos (fun i ↦ hsR (t i) hw) p0 k) :
    Rel tape (exec iqGadgets ae dim true tape (dp + 5) (.call "iqHsDigit" args (.gen x)) env W s)
      s (hsR (t k) hw)
      (seg hB hw (chainVal (fun i ↦ hsVal (sg i) (t i) n hw S) (k + 1) H).testBit
        (chainRec tape (fun i ↦ hsR (t i) hw) cb lo (hw - 1) p0 (k + 1) R0)) := by
  subst hslot
  have hmul : (k + 1) * (hw - 1) = k * (hw - 1) + (hw - 1) := Nat.succ_mul k (hw - 1)
  have hdr := hsR_le (t k) hw
  have invk := chainRec_inv tape L inv (fun i ↦ hsR (t i) hw) (hw - 1) p0
    (fun j ↦ hsR_le (t j) hw) k (by omega)
  have lay : SliceLay n hw (hw - 1) hw (hw - 1) sB hB cB zB (cb + (lo + k * (hw - 1))) dim :=
    L.sub (t := 0) (n' := hw) (cw' := hw - 1) (zw' := hw) (cb' := cb + (lo + k * (hw - 1)))
      (rw' := hw - 1) (Nat.le_of_eq (Nat.zero_add hw)) hcw hzw (by omega) (by omega)
  have sT := L.sT
  have tC := L.tC
  have tZ := L.tZ
  have tR := L.tR
  have hS : ∀ i < n, s.word (sB + i) = S.testBit i := fun i hi ↦ by
    rw [hword, seg_out (by omega)]
    exact invk.x i hi
  have hH : ∀ i < hw, s.word (hB + i) =
      (chainVal (fun i ↦ hsVal (sg i) (t i) n hw S) k H).testBit i := fun i hi ↦ by
    rw [hword, seg_at hi]
  have hC : ∀ j < hw - 1, s.word (cB + j) = false := fun j hj ↦ by
    rw [hword, seg_out (by omega)]
    exact invk.c j (by omega)
  have hZ : ∀ j < hw, s.word (zB + j) = false := fun j hj ↦ by
    rw [hword, seg_out (by omega)]
    exact invk.z j (by omega)
  have hR : ∀ j < hw - 1, s.word (cb + (lo + k * (hw - 1)) + j) = false := fun j hj ↦ by
    rw [hword, seg_out (by omega), Nat.add_assoc]
    exact invk.r _ (by omega) (by omega)
  have key := hsDigit_run ae dim tape dp env W args x n hw (sg k) (t k) sB hB cB zB
    (cb + (lo + k * (hw - 1))) hargs hW hdn hdh hhw lay S
    (chainVal (fun i ↦ hsVal (sg i) (t i) n hw S) k H) s hs hS hH hC hZ hR
  unfold Rel at key ⊢
  refine key.congr Iff.rfl (fun _ ↦ rfl) (fun _ ↦ ?_) rfl
  rw [hword, hpos]
  exact seg_absorb (by omega)

/-- The releases of the five digits of `H`. -/
def hs5R (t : Nat → Nat) (hw : Nat) : Nat :=
  hsR (t 0) hw + (hsR (t 1) hw + (hsR (t 2) hw + (hsR (t 3) hw + hsR (t 4) hw)))

/-- **Five digits of `H` one after the other.** -/
theorem hsDigits5_run (dp : Nat) (env : VarEnv) (W : Nat → Nat) (a0 a1 a2 a3 a4 : List GExpr)
    (x0 x1 x2 x3 x4 : GExpr) (n hw sB hB cB zB cb cw zw tot lo : Nat) (sg t slot : Nat → Nat)
    (h0 : a0.map (fun e ↦ e.eval env ae) = [n, hw, sg 0, t 0, sB, hB, cB, zB, slot 0])
    (h1 : a1.map (fun e ↦ e.eval env ae) = [n, hw, sg 1, t 1, sB, hB, cB, zB, slot 1])
    (h2 : a2.map (fun e ↦ e.eval env ae) = [n, hw, sg 2, t 2, sB, hB, cB, zB, slot 2])
    (h3 : a3.map (fun e ↦ e.eval env ae) = [n, hw, sg 3, t 3, sB, hB, cB, zB, slot 3])
    (h4 : a4.map (fun e ↦ e.eval env ae) = [n, hw, sg 4, t 4, sB, hB, cB, zB, slot 4])
    (hslot : ∀ k < 5, slot k = cb + (lo + k * (hw - 1)))
    (hW0 : ∀ u, W (x0.eval ((idxVar, u) :: env) ae) = u)
    (hW1 : ∀ u, W (x1.eval ((idxVar, u) :: env) ae) = u)
    (hW2 : ∀ u, W (x2.eval ((idxVar, u) :: env) ae) = u)
    (hW3 : ∀ u, W (x3.eval ((idxVar, u) :: env) ae) = u)
    (hW4 : ∀ u, W (x4.eval ((idxVar, u) :: env) ae) = u) (hdn : ∀ k < 5, t k ≤ n)
    (hdh : ∀ k < 5, t k ≤ hw) (hhw : 2 ≤ hw) (hcw : hw - 1 ≤ cw) (hzw : hw ≤ zw)
    (L : SliceLay n hw cw zw tot sB hB cB zB cb dim) (htot : lo + 5 * (hw - 1) ≤ tot)
    (S H : Nat) (R0 : Word) (inv : SliceInv n cw zw tot sB cB zB cb lo S R0) (s : WState)
    (hs : s.pend = none) (hword : s.word = seg hB hw H.testBit R0) :
    Rel tape (exec iqGadgets ae dim true tape (dp + 5)
        (.seq (.call "iqHsDigit" a0 (.gen x0)) (.seq (.call "iqHsDigit" a1 (.gen x1))
          (.seq (.call "iqHsDigit" a2 (.gen x2)) (.seq (.call "iqHsDigit" a3 (.gen x3))
            (.call "iqHsDigit" a4 (.gen x4)))))) env W s) s (hs5R t hw)
      (seg hB hw (chainVal (fun i ↦ hsVal (sg i) (t i) n hw S) 5 H).testBit
        (chainRec tape (fun i ↦ hsR (t i) hw) cb lo (hw - 1) s.pos 5 R0)) :=
  relChain5 tape iqGadgets ae dim true (dp + 4) env W _ _ _ _ _ (fun i ↦ hsR (t i) hw)
    (fun k ↦ seg hB hw (chainVal (fun i ↦ hsVal (sg i) (t i) n hw S) k H).testBit
      (chainRec tape (fun i ↦ hsR (t i) hw) cb lo (hw - 1) s.pos k R0)) s.pos
    (fun s' hs' hw' hp' ↦ hsDigit_step ae dim tape dp env W a0 x0 n hw sB hB cB zB cb cw zw tot
      lo s.pos (slot 0) sg t 0 h0 (hslot 0 (by omega)) hW0 (hdn 0 (by omega)) (hdh 0 (by omega))
      hhw hcw hzw L (by omega) S H R0 inv s' hs' hw' hp')
    (fun s' hs' hw' hp' ↦ hsDigit_step ae dim tape dp env W a1 x1 n hw sB hB cB zB cb cw zw tot
      lo s.pos (slot 1) sg t 1 h1 (hslot 1 (by omega)) hW1 (hdn 1 (by omega)) (hdh 1 (by omega))
      hhw hcw hzw L (by omega) S H R0 inv s' hs' hw' hp')
    (fun s' hs' hw' hp' ↦ hsDigit_step ae dim tape dp env W a2 x2 n hw sB hB cB zB cb cw zw tot
      lo s.pos (slot 2) sg t 2 h2 (hslot 2 (by omega)) hW2 (hdn 2 (by omega)) (hdh 2 (by omega))
      hhw hcw hzw L (by omega) S H R0 inv s' hs' hw' hp')
    (fun s' hs' hw' hp' ↦ hsDigit_step ae dim tape dp env W a3 x3 n hw sB hB cB zB cb cw zw tot
      lo s.pos (slot 3) sg t 3 h3 (hslot 3 (by omega)) hW3 (hdn 3 (by omega)) (hdh 3 (by omega))
      hhw hcw hzw L (by omega) S H R0 inv s' hs' hw' hp')
    (fun s' hs' hw' hp' ↦ hsDigit_step ae dim tape dp env W a4 x4 n hw sB hB cB zB cb cw zw tot
      lo s.pos (slot 4) sg t 4 h4 (hslot 4 (by omega)) hW4 (hdn 4 (by omega)) (hdh 4 (by omega))
      hhw hcw hzw L (by omega) S H R0 inv s' hs' hw' hp')
    s hs hword rfl

set_option maxHeartbeats 1000000 in
/-- **`iqHsCompute(n, hw, sB, hB, cB, zB, cb)` on words**: the five digits `tcE0 … tcE4`,
`tcD0 … tcD4` of `H`, from a word whose register `H` holds `H` over `R0`. -/
theorem hsCompute_run (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n hw sB hB cB zB cb cw zw tot : Nat) (sg t : Nat → Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, hw, sB, hB, cB, zB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u)
    (hE0 : (GExpr.var "tcE0").eval env ae = sg 0) (hE1 : (GExpr.var "tcE1").eval env ae = sg 1)
    (hE2 : (GExpr.var "tcE2").eval env ae = sg 2) (hE3 : (GExpr.var "tcE3").eval env ae = sg 3)
    (hE4 : (GExpr.var "tcE4").eval env ae = sg 4) (hD0 : (GExpr.var "tcD0").eval env ae = t 0)
    (hD1 : (GExpr.var "tcD1").eval env ae = t 1) (hD2 : (GExpr.var "tcD2").eval env ae = t 2)
    (hD3 : (GExpr.var "tcD3").eval env ae = t 3) (hD4 : (GExpr.var "tcD4").eval env ae = t 4)
    (hdn : ∀ k < 5, t k ≤ n) (hdh : ∀ k < 5, t k ≤ hw) (hhw : 2 ≤ hw) (hcw : hw - 1 ≤ cw)
    (hzw : hw ≤ zw) (L : SliceLay n hw cw zw tot sB hB cB zB cb dim)
    (htot : 5 * (hw - 1) ≤ tot) (S H : Nat) (R0 : Word)
    (inv : SliceInv n cw zw tot sB cB zB cb 0 S R0) (s : WState) (hs : s.pend = none)
    (hword : s.word = seg hB hw H.testBit R0) :
    Rel tape (exec iqGadgets ae dim true tape (dp + 6) (.call "iqHsCompute" args (.gen x)) env W
        s) s (hs5R t hw)
      (seg hB hw (chainVal (fun i ↦ hsVal (sg i) (t i) n hw S) 5 H).testBit
        (chainRec tape (fun i ↦ hsR (t i) hw) cb 0 (hw - 1) s.pos 5 R0)) := by
  obtain ⟨g0, hg0⟩ : ∃ g0, GadgetEnv.find iqGadgets "iqHsCompute" = some g0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (dp + 5) env W s hg0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hg0
  simp at hg0
  subst hg0
  simp only [hargs]
  simp [nexpr_eval] at hE0 hE1 hE2 hE3 hE4 hD0 hD1 hD2 hD3 hD4
  refine hsDigits5_run ae dim tape dp _ (fun u ↦ u) _ _ _ _ _ _ _ _ _ _ n hw sB hB cB zB cb cw
    zw tot 0 sg t (fun k ↦ cb + k * (hw - 1)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hdn hdh hhw hcw
    hzw L (by omega) S H R0 inv s hs hword
  · simp [nexpr_eval, hE0, hD0]
  · simp [nexpr_eval, hE1, hD1]
  · simp [nexpr_eval, hE2, hD2]
  · simp [nexpr_eval, hE3, hD3]
  · simp [nexpr_eval, hE4, hD4]
  · intro k hk
    show cb + k * (hw - 1) = cb + (0 + k * (hw - 1))
    omega
  · exact fun u ↦ idxVar_eval ae u _
  · exact fun u ↦ idxVar_eval ae u _
  · exact fun u ↦ idxVar_eval ae u _
  · exact fun u ↦ idxVar_eval ae u _
  · exact fun u ↦ idxVar_eval ae u _

set_option maxHeartbeats 1000000 in
/-- **`iqHsUncompute(n, hw, sB, hB, cB, zB, cb)` on words**: the five digits in reverse with
their signs flipped. -/
theorem hsUncompute_run (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr)
    (x : GExpr) (n hw sB hB cB zB cb cw zw tot : Nat) (sg t : Nat → Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, hw, sB, hB, cB, zB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u)
    (hE0 : (GExpr.var "tcE0").eval env ae = sg 0) (hE1 : (GExpr.var "tcE1").eval env ae = sg 1)
    (hE2 : (GExpr.var "tcE2").eval env ae = sg 2) (hE3 : (GExpr.var "tcE3").eval env ae = sg 3)
    (hE4 : (GExpr.var "tcE4").eval env ae = sg 4) (hD0 : (GExpr.var "tcD0").eval env ae = t 0)
    (hD1 : (GExpr.var "tcD1").eval env ae = t 1) (hD2 : (GExpr.var "tcD2").eval env ae = t 2)
    (hD3 : (GExpr.var "tcD3").eval env ae = t 3) (hD4 : (GExpr.var "tcD4").eval env ae = t 4)
    (hdn : ∀ k < 5, t k ≤ n) (hdh : ∀ k < 5, t k ≤ hw) (hhw : 2 ≤ hw) (hcw : hw - 1 ≤ cw)
    (hzw : hw ≤ zw) (L : SliceLay n hw cw zw tot sB hB cB zB cb dim)
    (htot : 5 * (hw - 1) ≤ tot) (S H : Nat) (R0 : Word)
    (inv : SliceInv n cw zw tot sB cB zB cb 0 S R0) (s : WState) (hs : s.pend = none)
    (hword : s.word = seg hB hw H.testBit R0) :
    Rel tape (exec iqGadgets ae dim true tape (dp + 6) (.call "iqHsUncompute" args (.gen x)) env
        W s) s (hs5R (fun i ↦ t (4 - i)) hw)
      (seg hB hw (chainVal (fun i ↦ hsVal (1 - sg (4 - i)) (t (4 - i)) n hw S) 5 H).testBit
        (chainRec tape (fun i ↦ hsR (t (4 - i)) hw) cb 0 (hw - 1) s.pos 5 R0)) := by
  obtain ⟨g0, hg0⟩ : ∃ g0, GadgetEnv.find iqGadgets "iqHsUncompute" = some g0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (dp + 5) env W s hg0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hg0
  simp at hg0
  subst hg0
  simp only [hargs]
  simp [nexpr_eval] at hE0 hE1 hE2 hE3 hE4 hD0 hD1 hD2 hD3 hD4
  refine hsDigits5_run ae dim tape dp _ (fun u ↦ u) _ _ _ _ _ _ _ _ _ _ n hw sB hB cB zB cb cw
    zw tot 0 (fun i ↦ 1 - sg (4 - i)) (fun i ↦ t (4 - i)) (fun k ↦ cb + k * (hw - 1)) ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun k hk ↦ hdn (4 - k) (by omega))
    (fun k hk ↦ hdh (4 - k) (by omega)) hhw hcw hzw L (by omega) S H R0 inv s hs hword
  · simp [nexpr_eval, hE4, hD4]
  · simp [nexpr_eval, hE3, hD3]
  · simp [nexpr_eval, hE2, hD2]
  · simp [nexpr_eval, hE1, hD1]
  · simp [nexpr_eval, hE0, hD0]
  · intro k hk
    show cb + k * (hw - 1) = cb + (0 + k * (hw - 1))
    omega
  · exact fun u ↦ idxVar_eval ae u _
  · exact fun u ↦ idxVar_eval ae u _
  · exact fun u ↦ idxVar_eval ae u _
  · exact fun u ↦ idxVar_eval ae u _
  · exact fun u ↦ idxVar_eval ae u _

/-- A digit of `H` reads the low `hw` bits of `H` only. -/
theorem hs_congr {sg d n hw S Y Y' : Nat} (hd : d ≤ hw) (h : Y % 2 ^ hw = Y' % 2 ^ hw) :
    hsVal sg d n hw S Y % 2 ^ hw = hsVal sg d n hw S Y' % 2 ^ hw := by
  unfold hsVal
  split_ifs
  · exact h
  · have e : d + (hw - d) = hw := by omega
    have key := acc_congr (sg := sg) (w := d) (rr := hw - d) (X := S >>> (n - d)) (Y := Y)
      (Y' := Y') (by rw [e]; exact h)
    rw [e] at key
    exact key

/-- The digit of the opposite sign undoes a digit of `H`, modulo `2^hw`. -/
theorem hs_inv (sg d n hw S Y : Nat) (hd : d ≤ hw) :
    hsVal (1 - sg) d n hw S (hsVal sg d n hw S Y) % 2 ^ hw = Y % 2 ^ hw := by
  unfold hsVal
  split_ifs
  · rfl
  · have e : d + (hw - d) = hw := by omega
    have key := acc_inv sg d (hw - d) (S >>> (n - d)) Y
    rw [e] at key
    exact key

/-- **The uncompute restores `H`**, modulo `2^hw`. -/
theorem hs_roundtrip (sg t : Nat → Nat) (n hw S H : Nat) (hdh : ∀ k < 5, t k ≤ hw) :
    chainVal (fun i ↦ hsVal (1 - sg (4 - i)) (t (4 - i)) n hw S) 5
        (chainVal (fun i ↦ hsVal (sg i) (t i) n hw S) 5 H) % 2 ^ hw = H % 2 ^ hw := by
  have e4 := hs_inv (sg 4) (t 4) n hw S (chainVal (fun i ↦ hsVal (sg i) (t i) n hw S) 4 H)
    (hdh 4 (by omega))
  have e3 := (hs_congr (sg := 1 - sg 3) (d := t 3) (n := n) (S := S) (hdh 3 (by omega)) e4).trans
    (hs_inv (sg 3) (t 3) n hw S (chainVal (fun i ↦ hsVal (sg i) (t i) n hw S) 3 H)
      (hdh 3 (by omega)))
  have e2 := (hs_congr (sg := 1 - sg 2) (d := t 2) (n := n) (S := S) (hdh 2 (by omega)) e3).trans
    (hs_inv (sg 2) (t 2) n hw S (chainVal (fun i ↦ hsVal (sg i) (t i) n hw S) 2 H)
      (hdh 2 (by omega)))
  have e1 := (hs_congr (sg := 1 - sg 1) (d := t 1) (n := n) (S := S) (hdh 1 (by omega)) e2).trans
    (hs_inv (sg 1) (t 1) n hw S (chainVal (fun i ↦ hsVal (sg i) (t i) n hw S) 1 H)
      (hdh 1 (by omega)))
  exact (hs_congr (sg := 1 - sg 0) (d := t 0) (n := n) (S := S) (hdh 0 (by omega)) e1).trans
    (hs_inv (sg 0) (t 0) n hw S H (hdh 0 (by omega)))

/-! ## The register `G`: the constant times `H` -/

/-- `G` after a digit at the position `d`: `H` added into its bits from `d`, or subtracted. -/
def gVal (sg gw hw d H G : Nat) : Nat :=
  setRegN G d (gw - d) (accVal sg hw (gw - d - hw) H (G >>> d))

set_option maxHeartbeats 1000000 in
/-- **`iqGDigit(gw, hw, sg, d, hB, gB, cB, zB, cb)` on words**, called on the caller's wires: `H`
on `[hB, hB + hw)`, padded to `gw − d` wires, is added into the bits of `G` from `d` when
`sg = 0` and subtracted otherwise. -/
theorem gDigit_run (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (gw hw sg d hB gB cB zB cb : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [gw, hw, sg, d, hB, gB, cB, zB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hd : hw + d ≤ gw) (hgw : 2 ≤ gw - d)
    (lay : SliceLay hw gw (gw - 1) gw (gw - 1) hB gB cB zB cb dim) (H G : Nat) (s : WState)
    (hs : s.pend = none) (hH : ∀ i < hw, s.word (hB + i) = H.testBit i)
    (hG : ∀ i < gw, s.word (gB + i) = G.testBit i) (hC : ∀ j < gw - 1, s.word (cB + j) = false)
    (hZ : ∀ j < gw, s.word (zB + j) = false) (hR : ∀ k < gw - 1, s.word (cb + k) = false) :
    Rel tape (exec iqGadgets ae dim true tape (dp + 5) (.call "iqGDigit" args (.gen x)) env W s)
      s (gw - d - 1)
      (seg gB gw (gVal sg gw hw d H G).testBit
        (seg cb (gw - d - 1) (relOut tape s.pos) s.word)) := by
  obtain ⟨g0, hg0⟩ : ∃ g0, GadgetEnv.find iqGadgets "iqGDigit" = some g0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (dp + 4) env W s hg0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hg0
  simp at hg0
  subst hg0
  simp only [hargs]
  have lay' : SliceLay hw (gw - d) (gw - d - 1) (gw - d - hw) (gw - d - 1) hB (gB + d) cB zB cb
      dim :=
    lay.sub (t := d) (n' := gw - d) (cw' := gw - d - 1) (zw' := gw - d - hw) (cb' := cb)
      (rw' := gw - d - 1) (by omega) (by omega) (by omega) (Nat.le_refl _) (by omega)
  have hY : ∀ i < gw - d, s.word (gB + d + i) = (G >>> d).testBit i := fun i hi ↦ by
    rw [Nat.testBit_shiftRight, Nat.add_assoc]
    exact hG (d + i) (by omega)
  have tR := lay.tR
  have h2 : seg gB gw G.testBit (seg cb (gw - d - 1) (relOut tape s.pos) s.word) =
      seg cb (gw - d - 1) (relOut tape s.pos) s.word :=
    seg_self fun i hi ↦ by
      rw [seg_out (by omega)]
      exact hG i hi
  unfold Rel
  refine WRun.Is.congr (accIte_run ae dim tape dp _ (fun u ↦ u) (.var "sg") sg
    (by simp [nexpr_eval]) _ _ _ _ _ _ _ _ hw (gw - d - hw) (gw - d) hB (gB + d) cB zB cb
    (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hgw lay' H (G >>> d) s hs hH hY
    (fun j hj ↦ hC j (by omega)) (fun j hj ↦ hZ j (by omega)) (fun k hk ↦ hR k (by omega)))
    Iff.rfl (fun _ ↦ rfl) (fun _ ↦ ?_) rfl
  · simp [nexpr_eval]
  · intro z
    simp [nexpr_eval, triPad, idxVar]
  · simp [nexpr_eval]
  · exact fun u ↦ idxVar_eval ae u _
  · simp [nexpr_eval]
  · intro z
    simp [nexpr_eval, triPad, idxVar]
  · simp [nexpr_eval]
  · exact fun u ↦ idxVar_eval ae u _
  · exact (congrArg (seg (gB + d) (gw - d)
      (accVal sg hw (gw - d - hw) H (G >>> d)).testBit) h2.symm).trans
      ((seg_sub (by omega)).trans
        (seg_congr fun i hi ↦ (testBit_setRegN G d (gw - d) _ i).symm))

set_option maxHeartbeats 1000000 in
/-- **Digit `k` of a chain on `G`**, from the word the first `k` digits leave. -/
theorem gDigit_step (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (gw hw hB gB cB zB cb cw zw tot lo p0 slot : Nat) (sg t : Nat → Nat) (k : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [gw, hw, sg k, t k, hB, gB, cB, zB, slot])
    (hslot : slot = cb + (lo + k * (gw - 1)))
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hd : hw + t k ≤ gw)
    (hgw : 2 ≤ gw - t k) (hcw : gw - 1 ≤ cw) (hzw : gw ≤ zw)
    (L : SliceLay hw gw cw zw tot hB gB cB zB cb dim) (hk : lo + (k + 1) * (gw - 1) ≤ tot)
    (H G : Nat) (R0 : Word) (inv : SliceInv hw cw zw tot hB cB zB cb lo H R0) (s : WState)
    (hs : s.pend = none)
    (hword : s.word = seg gB gw (chainVal (fun i ↦ gVal (sg i) gw hw (t i) H) k G).testBit
      (chainRec tape (fun i ↦ gw - t i - 1) cb lo (gw - 1) p0 k R0))
    (hpos : s.pos = chainPos (fun i ↦ gw - t i - 1) p0 k) :
    Rel tape (exec iqGadgets ae dim true tape (dp + 5) (.call "iqGDigit" args (.gen x)) env W s)
      s (gw - t k - 1)
      (seg gB gw (chainVal (fun i ↦ gVal (sg i) gw hw (t i) H) (k + 1) G).testBit
        (chainRec tape (fun i ↦ gw - t i - 1) cb lo (gw - 1) p0 (k + 1) R0)) := by
  subst hslot
  have hmul : (k + 1) * (gw - 1) = k * (gw - 1) + (gw - 1) := Nat.succ_mul k (gw - 1)
  have invk := chainRec_inv tape L inv (fun i ↦ gw - t i - 1) (gw - 1) p0
    (fun j ↦ by show gw - t j - 1 ≤ gw - 1; omega) k (by omega)
  have lay : SliceLay hw gw (gw - 1) gw (gw - 1) hB gB cB zB (cb + (lo + k * (gw - 1))) dim :=
    L.sub (t := 0) (n' := gw) (cw' := gw - 1) (zw' := gw) (cb' := cb + (lo + k * (gw - 1)))
      (rw' := gw - 1) (Nat.le_of_eq (Nat.zero_add gw)) hcw hzw (by omega) (by omega)
  have sT := L.sT
  have tC := L.tC
  have tZ := L.tZ
  have tR := L.tR
  have hH : ∀ i < hw, s.word (hB + i) = H.testBit i := fun i hi ↦ by
    rw [hword, seg_out (by omega)]
    exact invk.x i hi
  have hG : ∀ i < gw, s.word (gB + i) =
      (chainVal (fun i ↦ gVal (sg i) gw hw (t i) H) k G).testBit i := fun i hi ↦ by
    rw [hword, seg_at hi]
  have hC : ∀ j < gw - 1, s.word (cB + j) = false := fun j hj ↦ by
    rw [hword, seg_out (by omega)]
    exact invk.c j (by omega)
  have hZ : ∀ j < gw, s.word (zB + j) = false := fun j hj ↦ by
    rw [hword, seg_out (by omega)]
    exact invk.z j (by omega)
  have hR : ∀ j < gw - 1, s.word (cb + (lo + k * (gw - 1)) + j) = false := fun j hj ↦ by
    rw [hword, seg_out (by omega), Nat.add_assoc]
    exact invk.r _ (by omega) (by omega)
  have key := gDigit_run ae dim tape dp env W args x gw hw (sg k) (t k) hB gB cB zB
    (cb + (lo + k * (gw - 1))) hargs hW hd hgw lay H
    (chainVal (fun i ↦ gVal (sg i) gw hw (t i) H) k G) s hs hH hG hC hZ hR
  unfold Rel at key ⊢
  refine key.congr Iff.rfl (fun _ ↦ rfl) (fun _ ↦ ?_) rfl
  rw [hword, hpos]
  exact seg_absorb (by omega)

/-- The releases of the five digits of `G`. -/
def g5R (t : Nat → Nat) (gw : Nat) : Nat :=
  gw - t 0 - 1 + (gw - t 1 - 1 + (gw - t 2 - 1 + (gw - t 3 - 1 + (gw - t 4 - 1))))

/-- **Five digits of `G` one after the other.** -/
theorem gDigits5_run (dp : Nat) (env : VarEnv) (W : Nat → Nat) (a0 a1 a2 a3 a4 : List GExpr)
    (x0 x1 x2 x3 x4 : GExpr) (gw hw hB gB cB zB cb cw zw tot lo : Nat) (sg t slot : Nat → Nat)
    (h0 : a0.map (fun e ↦ e.eval env ae) = [gw, hw, sg 0, t 0, hB, gB, cB, zB, slot 0])
    (h1 : a1.map (fun e ↦ e.eval env ae) = [gw, hw, sg 1, t 1, hB, gB, cB, zB, slot 1])
    (h2 : a2.map (fun e ↦ e.eval env ae) = [gw, hw, sg 2, t 2, hB, gB, cB, zB, slot 2])
    (h3 : a3.map (fun e ↦ e.eval env ae) = [gw, hw, sg 3, t 3, hB, gB, cB, zB, slot 3])
    (h4 : a4.map (fun e ↦ e.eval env ae) = [gw, hw, sg 4, t 4, hB, gB, cB, zB, slot 4])
    (hslot : ∀ k < 5, slot k = cb + (lo + k * (gw - 1)))
    (hW0 : ∀ u, W (x0.eval ((idxVar, u) :: env) ae) = u)
    (hW1 : ∀ u, W (x1.eval ((idxVar, u) :: env) ae) = u)
    (hW2 : ∀ u, W (x2.eval ((idxVar, u) :: env) ae) = u)
    (hW3 : ∀ u, W (x3.eval ((idxVar, u) :: env) ae) = u)
    (hW4 : ∀ u, W (x4.eval ((idxVar, u) :: env) ae) = u) (hd : ∀ k < 5, hw + t k ≤ gw)
    (hgw : ∀ k < 5, 2 ≤ gw - t k) (hcw : gw - 1 ≤ cw) (hzw : gw ≤ zw)
    (L : SliceLay hw gw cw zw tot hB gB cB zB cb dim) (htot : lo + 5 * (gw - 1) ≤ tot)
    (H G : Nat) (R0 : Word) (inv : SliceInv hw cw zw tot hB cB zB cb lo H R0) (s : WState)
    (hs : s.pend = none) (hword : s.word = seg gB gw G.testBit R0) :
    Rel tape (exec iqGadgets ae dim true tape (dp + 5)
        (.seq (.call "iqGDigit" a0 (.gen x0)) (.seq (.call "iqGDigit" a1 (.gen x1))
          (.seq (.call "iqGDigit" a2 (.gen x2)) (.seq (.call "iqGDigit" a3 (.gen x3))
            (.call "iqGDigit" a4 (.gen x4)))))) env W s) s (g5R t gw)
      (seg gB gw (chainVal (fun i ↦ gVal (sg i) gw hw (t i) H) 5 G).testBit
        (chainRec tape (fun i ↦ gw - t i - 1) cb lo (gw - 1) s.pos 5 R0)) :=
  relChain5 tape iqGadgets ae dim true (dp + 4) env W _ _ _ _ _ (fun i ↦ gw - t i - 1)
    (fun k ↦ seg gB gw (chainVal (fun i ↦ gVal (sg i) gw hw (t i) H) k G).testBit
      (chainRec tape (fun i ↦ gw - t i - 1) cb lo (gw - 1) s.pos k R0)) s.pos
    (fun s' hs' hw' hp' ↦ gDigit_step ae dim tape dp env W a0 x0 gw hw hB gB cB zB cb cw zw tot
      lo s.pos (slot 0) sg t 0 h0 (hslot 0 (by omega)) hW0 (hd 0 (by omega)) (hgw 0 (by omega))
      hcw hzw L (by omega) H G R0 inv s' hs' hw' hp')
    (fun s' hs' hw' hp' ↦ gDigit_step ae dim tape dp env W a1 x1 gw hw hB gB cB zB cb cw zw tot
      lo s.pos (slot 1) sg t 1 h1 (hslot 1 (by omega)) hW1 (hd 1 (by omega)) (hgw 1 (by omega))
      hcw hzw L (by omega) H G R0 inv s' hs' hw' hp')
    (fun s' hs' hw' hp' ↦ gDigit_step ae dim tape dp env W a2 x2 gw hw hB gB cB zB cb cw zw tot
      lo s.pos (slot 2) sg t 2 h2 (hslot 2 (by omega)) hW2 (hd 2 (by omega)) (hgw 2 (by omega))
      hcw hzw L (by omega) H G R0 inv s' hs' hw' hp')
    (fun s' hs' hw' hp' ↦ gDigit_step ae dim tape dp env W a3 x3 gw hw hB gB cB zB cb cw zw tot
      lo s.pos (slot 3) sg t 3 h3 (hslot 3 (by omega)) hW3 (hd 3 (by omega)) (hgw 3 (by omega))
      hcw hzw L (by omega) H G R0 inv s' hs' hw' hp')
    (fun s' hs' hw' hp' ↦ gDigit_step ae dim tape dp env W a4 x4 gw hw hB gB cB zB cb cw zw tot
      lo s.pos (slot 4) sg t 4 h4 (hslot 4 (by omega)) hW4 (hd 4 (by omega)) (hgw 4 (by omega))
      hcw hzw L (by omega) H G R0 inv s' hs' hw' hp')
    s hs hword rfl

set_option maxHeartbeats 1000000 in
/-- **`iqGCompute(gw, hw, hB, gB, cB, zB, cb)` on words**: the five digits of `G`. -/
theorem gCompute_run (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (gw hw hB gB cB zB cb cw zw tot : Nat) (sg t : Nat → Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [gw, hw, hB, gB, cB, zB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u)
    (hE0 : (GExpr.var "tcE0").eval env ae = sg 0) (hE1 : (GExpr.var "tcE1").eval env ae = sg 1)
    (hE2 : (GExpr.var "tcE2").eval env ae = sg 2) (hE3 : (GExpr.var "tcE3").eval env ae = sg 3)
    (hE4 : (GExpr.var "tcE4").eval env ae = sg 4) (hD0 : (GExpr.var "tcD0").eval env ae = t 0)
    (hD1 : (GExpr.var "tcD1").eval env ae = t 1) (hD2 : (GExpr.var "tcD2").eval env ae = t 2)
    (hD3 : (GExpr.var "tcD3").eval env ae = t 3) (hD4 : (GExpr.var "tcD4").eval env ae = t 4)
    (hd : ∀ k < 5, hw + t k ≤ gw) (hgw : ∀ k < 5, 2 ≤ gw - t k) (hcw : gw - 1 ≤ cw)
    (hzw : gw ≤ zw) (L : SliceLay hw gw cw zw tot hB gB cB zB cb dim)
    (htot : 5 * (gw - 1) ≤ tot) (H G : Nat) (R0 : Word)
    (inv : SliceInv hw cw zw tot hB cB zB cb 0 H R0) (s : WState) (hs : s.pend = none)
    (hword : s.word = seg gB gw G.testBit R0) :
    Rel tape (exec iqGadgets ae dim true tape (dp + 6) (.call "iqGCompute" args (.gen x)) env W
        s) s (g5R t gw)
      (seg gB gw (chainVal (fun i ↦ gVal (sg i) gw hw (t i) H) 5 G).testBit
        (chainRec tape (fun i ↦ gw - t i - 1) cb 0 (gw - 1) s.pos 5 R0)) := by
  obtain ⟨g0, hg0⟩ : ∃ g0, GadgetEnv.find iqGadgets "iqGCompute" = some g0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (dp + 5) env W s hg0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hg0
  simp at hg0
  subst hg0
  simp only [hargs]
  simp [nexpr_eval] at hE0 hE1 hE2 hE3 hE4 hD0 hD1 hD2 hD3 hD4
  refine gDigits5_run ae dim tape dp _ (fun u ↦ u) _ _ _ _ _ _ _ _ _ _ gw hw hB gB cB zB cb cw
    zw tot 0 sg t (fun k ↦ cb + k * (gw - 1)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hd hgw hcw hzw L
    (by omega) H G R0 inv s hs hword
  · simp [nexpr_eval, hE0, hD0]
  · simp [nexpr_eval, hE1, hD1]
  · simp [nexpr_eval, hE2, hD2]
  · simp [nexpr_eval, hE3, hD3]
  · simp [nexpr_eval, hE4, hD4]
  · intro k hk
    show cb + k * (gw - 1) = cb + (0 + k * (gw - 1))
    omega
  · exact fun u ↦ idxVar_eval ae u _
  · exact fun u ↦ idxVar_eval ae u _
  · exact fun u ↦ idxVar_eval ae u _
  · exact fun u ↦ idxVar_eval ae u _
  · exact fun u ↦ idxVar_eval ae u _

set_option maxHeartbeats 1000000 in
/-- **`iqGUncompute(gw, hw, hB, gB, cB, zB, cb)` on words**: the five digits in reverse with
their signs flipped. -/
theorem gUncompute_run (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (gw hw hB gB cB zB cb cw zw tot : Nat) (sg t : Nat → Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [gw, hw, hB, gB, cB, zB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u)
    (hE0 : (GExpr.var "tcE0").eval env ae = sg 0) (hE1 : (GExpr.var "tcE1").eval env ae = sg 1)
    (hE2 : (GExpr.var "tcE2").eval env ae = sg 2) (hE3 : (GExpr.var "tcE3").eval env ae = sg 3)
    (hE4 : (GExpr.var "tcE4").eval env ae = sg 4) (hD0 : (GExpr.var "tcD0").eval env ae = t 0)
    (hD1 : (GExpr.var "tcD1").eval env ae = t 1) (hD2 : (GExpr.var "tcD2").eval env ae = t 2)
    (hD3 : (GExpr.var "tcD3").eval env ae = t 3) (hD4 : (GExpr.var "tcD4").eval env ae = t 4)
    (hd : ∀ k < 5, hw + t k ≤ gw) (hgw : ∀ k < 5, 2 ≤ gw - t k) (hcw : gw - 1 ≤ cw)
    (hzw : gw ≤ zw) (L : SliceLay hw gw cw zw tot hB gB cB zB cb dim)
    (htot : 5 * (gw - 1) ≤ tot) (H G : Nat) (R0 : Word)
    (inv : SliceInv hw cw zw tot hB cB zB cb 0 H R0) (s : WState) (hs : s.pend = none)
    (hword : s.word = seg gB gw G.testBit R0) :
    Rel tape (exec iqGadgets ae dim true tape (dp + 6) (.call "iqGUncompute" args (.gen x)) env W
        s) s (g5R (fun i ↦ t (4 - i)) gw)
      (seg gB gw (chainVal (fun i ↦ gVal (1 - sg (4 - i)) gw hw (t (4 - i)) H) 5 G).testBit
        (chainRec tape (fun i ↦ gw - t (4 - i) - 1) cb 0 (gw - 1) s.pos 5 R0)) := by
  obtain ⟨g0, hg0⟩ : ∃ g0, GadgetEnv.find iqGadgets "iqGUncompute" = some g0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (dp + 5) env W s hg0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hg0
  simp at hg0
  subst hg0
  simp only [hargs]
  simp [nexpr_eval] at hE0 hE1 hE2 hE3 hE4 hD0 hD1 hD2 hD3 hD4
  refine gDigits5_run ae dim tape dp _ (fun u ↦ u) _ _ _ _ _ _ _ _ _ _ gw hw hB gB cB zB cb cw
    zw tot 0 (fun i ↦ 1 - sg (4 - i)) (fun i ↦ t (4 - i)) (fun k ↦ cb + k * (gw - 1)) ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun k hk ↦ hd (4 - k) (by omega))
    (fun k hk ↦ hgw (4 - k) (by omega)) hcw hzw L (by omega) H G R0 inv s hs hword
  · simp [nexpr_eval, hE4, hD4]
  · simp [nexpr_eval, hE3, hD3]
  · simp [nexpr_eval, hE2, hD2]
  · simp [nexpr_eval, hE1, hD1]
  · simp [nexpr_eval, hE0, hD0]
  · intro k hk
    show cb + k * (gw - 1) = cb + (0 + k * (gw - 1))
    omega
  · exact fun u ↦ idxVar_eval ae u _
  · exact fun u ↦ idxVar_eval ae u _
  · exact fun u ↦ idxVar_eval ae u _
  · exact fun u ↦ idxVar_eval ae u _
  · exact fun u ↦ idxVar_eval ae u _

/-- A digit of `G` reads the low `gw` bits of `G` only. -/
theorem g_congr {sg gw hw d H G G' : Nat} (hd : hw + d ≤ gw)
    (h : G % 2 ^ gw = G' % 2 ^ gw) :
    gVal sg gw hw d H G % 2 ^ gw = gVal sg gw hw d H G' % 2 ^ gw := by
  have e : hw + (gw - d - hw) = gw - d := by omega
  have hwin : (G >>> d) % 2 ^ (hw + (gw - d - hw)) = (G' >>> d) % 2 ^ (hw + (gw - d - hw)) :=
    mod_eq_of_testBit fun j hj ↦ by
      rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight]
      exact testBit_of_mod_eq h (by omega)
  have hacc := acc_congr (sg := sg) (w := hw) (rr := gw - d - hw) (X := H) hwin
  refine mod_eq_of_testBit fun i hi ↦ ?_
  unfold gVal
  rw [testBit_setRegN, testBit_setRegN]
  split_ifs with hc
  · exact testBit_of_mod_eq hacc (by omega)
  · exact testBit_of_mod_eq h hi

/-- The digit of the opposite sign undoes a digit of `G`, modulo `2^gw`. -/
theorem g_inv (sg gw hw d H G : Nat) (hd : hw + d ≤ gw) :
    gVal (1 - sg) gw hw d H (gVal sg gw hw d H G) % 2 ^ gw = G % 2 ^ gw := by
  have e : hw + (gw - d - hw) = gw - d := by omega
  have hwin : (gVal sg gw hw d H G >>> d) % 2 ^ (hw + (gw - d - hw)) =
      accVal sg hw (gw - d - hw) H (G >>> d) % 2 ^ (hw + (gw - d - hw)) :=
    mod_eq_of_testBit fun j hj ↦ by
      unfold gVal
      rw [Nat.testBit_shiftRight, testBit_setRegN, ite_eq_left ⟨by omega, by omega⟩,
        Nat.add_sub_cancel_left]
  have hacc := (acc_congr (sg := 1 - sg) (w := hw) (rr := gw - d - hw) (X := H) hwin).trans
    (acc_inv sg hw (gw - d - hw) H (G >>> d))
  refine mod_eq_of_testBit fun i hi ↦ ?_
  rw [gVal, testBit_setRegN]
  split_ifs with hc
  · rw [testBit_of_mod_eq hacc (by omega), Nat.testBit_shiftRight]
    congr 1
    omega
  · rw [gVal, testBit_setRegN, ite_eq_right hc]

/-- **The uncompute restores `G`**, modulo `2^gw`. -/
theorem g_roundtrip (sg t : Nat → Nat) (gw hw H G : Nat) (hd : ∀ k < 5, hw + t k ≤ gw) :
    chainVal (fun i ↦ gVal (1 - sg (4 - i)) gw hw (t (4 - i)) H) 5
        (chainVal (fun i ↦ gVal (sg i) gw hw (t i) H) 5 G) % 2 ^ gw = G % 2 ^ gw := by
  have e4 := g_inv (sg 4) gw hw (t 4) H (chainVal (fun i ↦ gVal (sg i) gw hw (t i) H) 4 G)
    (hd 4 (by omega))
  have e3 := (g_congr (sg := 1 - sg 3) (d := t 3) (H := H) (hd 3 (by omega)) e4).trans
    (g_inv (sg 3) gw hw (t 3) H (chainVal (fun i ↦ gVal (sg i) gw hw (t i) H) 3 G)
      (hd 3 (by omega)))
  have e2 := (g_congr (sg := 1 - sg 2) (d := t 2) (H := H) (hd 2 (by omega)) e3).trans
    (g_inv (sg 2) gw hw (t 2) H (chainVal (fun i ↦ gVal (sg i) gw hw (t i) H) 2 G)
      (hd 2 (by omega)))
  have e1 := (g_congr (sg := 1 - sg 1) (d := t 1) (H := H) (hd 1 (by omega)) e2).trans
    (g_inv (sg 1) gw hw (t 1) H (chainVal (fun i ↦ gVal (sg i) gw hw (t i) H) 1 G)
      (hd 1 (by omega)))
  exact (g_congr (sg := 1 - sg 0) (d := t 0) (H := H) (hd 0 (by omega)) e1).trans
    (g_inv (sg 0) gw hw (t 0) H G (hd 0 (by omega)))

#verify_clean hsDigit_run
#verify_clean hsDigit_step
#verify_clean gDigit_run
#verify_clean gDigit_step
#verify_clean gDigits5_run
#verify_clean gCompute_run
#verify_clean gUncompute_run
#verify_clean g_roundtrip
#verify_clean hsDigits5_run
#verify_clean hsCompute_run
#verify_clean hsUncompute_run
#verify_clean hs_roundtrip

end FormalRV.Audit.IonQ.Compilation.Run
