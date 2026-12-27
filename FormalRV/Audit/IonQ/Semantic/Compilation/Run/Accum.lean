import FormalRV.Audit.IonQ.Semantic.Compilation.Run.Slices

/-!
# Accumulating a slice into a window: the padded addition and its conjugate

The scratch registers of the square-subtract are filled and emptied by a padded addition
(`Slices.padAdd_run`) or by the same addition between two complements of the window, which
subtracts.

* `accVal sg w rr X Y`: the window after a step: `X` added (`sg = 0`) or subtracted.
* `key_mod`, `acc_congr`, `acc_inv`: modulo `2^(w + rr)` a step reads the window's bits only,
  and the step of the opposite sign undoes it.
* `padSub_run`: complement, padded addition, complement.
* `accIte_run`: the branch on a program constant between the two.
* `chainVal`, `chainRec`, `chainRec_inv`, `chainRec_recT`: a chain of steps on one target, each
  with its records in its own slot.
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

/-! ## The values -/

/-- The window after an accumulating step: the slice added, or subtracted by complementing the
window before and after the addition. -/
def accVal (sg w rr X Y : Nat) : Nat :=
  if sg = 0 then X % 2 ^ w + Y else cmplN (w + rr) (X % 2 ^ w + cmplN (w + rr) Y)

/-- Numbers with the same `m` low bits. -/
theorem testBit_of_mod_eq {m x y i : Nat} (h : x % 2 ^ m = y % 2 ^ m) (hi : i < m) :
    x.testBit i = y.testBit i := by
  have h' := congrArg (fun v ↦ v.testBit i) h
  simpa [Nat.testBit_mod_two_pow, hi] using! h'

theorem mod_eq_of_testBit {m x y : Nat} (h : ∀ i < m, x.testBit i = y.testBit i) :
    x % 2 ^ m = y % 2 ^ m :=
  Nat.eq_of_testBit_eq fun i ↦ by
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < m
    · simp [hi, h i hi]
    · simp [hi]

theorem cmplN_lt (m v : Nat) : cmplN m v < 2 ^ m := by
  have := Nat.two_pow_pos m
  unfold cmplN
  omega

theorem cmplN_congr {m v v' : Nat} (h : v % 2 ^ m = v' % 2 ^ m) : cmplN m v = cmplN m v' := by
  unfold cmplN
  rw [h]

/-- An addition after the complement of a sum: `a + ¬(a + b) = ¬b` modulo `P`. -/
theorem key_mod (P a b : Nat) (hP : 0 < P) :
    (a + (P - 1 - (a + b) % P)) % P = P - 1 - b % P := by
  have h1 := Nat.div_add_mod (a + b) P
  have h2 := Nat.div_add_mod b P
  have hu := Nat.mod_lt (a + b) hP
  have hb := Nat.mod_lt b hP
  have hq : b / P ≤ (a + b) / P := Nat.div_le_div_right (Nat.le_add_left b a)
  have h3 : ((a + b) / P - b / P) * P = P * ((a + b) / P) - P * (b / P) := by
    rw [Nat.sub_mul, Nat.mul_comm, Nat.mul_comm (b / P)]
  have h4 : P * (b / P) ≤ P * ((a + b) / P) := Nat.mul_le_mul_left P hq
  have e : a + (P - 1 - (a + b) % P) = (P - 1 - b % P) + ((a + b) / P - b / P) * P := by omega
  rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- A step reads the window's low bits only. -/
theorem acc_congr {sg w rr X Y Y' : Nat} (h : Y % 2 ^ (w + rr) = Y' % 2 ^ (w + rr)) :
    accVal sg w rr X Y % 2 ^ (w + rr) = accVal sg w rr X Y' % 2 ^ (w + rr) := by
  unfold accVal
  split_ifs
  · rw [Nat.add_mod, h, ← Nat.add_mod]
  · rw [cmplN_congr h]

/-- **The step of the opposite sign undoes a step**, modulo `2^(w + rr)`. -/
theorem acc_inv (sg w rr X Y : Nat) :
    accVal (1 - sg) w rr X (accVal sg w rr X Y) % 2 ^ (w + rr) = Y % 2 ^ (w + rr) := by
  have hP := Nat.two_pow_pos (w + rr)
  have hY := Nat.mod_lt Y hP
  unfold accVal
  by_cases h0 : sg = 0
  · rw [ite_eq_left h0, ite_eq_right (by omega)]
    unfold cmplN
    rw [key_mod _ _ _ hP, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [ite_eq_right h0, ite_eq_left (by omega)]
    unfold cmplN
    rw [key_mod _ _ _ hP, Nat.mod_eq_of_lt (a := 2 ^ (w + rr) - 1 - Y % 2 ^ (w + rr)) (by omega)]
    omega

/-! ## The subtracting step -/

set_option maxHeartbeats 2000000 in
/-- **Complement, padded addition, complement**: the slice is subtracted from the window.  A run
of `w + rr − 1` releases. -/
theorem padSub_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (a1 a2 a3 : List GExpr)
    (x1 x2 x3 : GExpr) (w rr sA tW cB zB cb : Nat)
    (h1 : a1.map (fun e ↦ e.eval env ae) = [tW, 1, w + rr, 2 ^ (w + rr) - 1])
    (hW1 : ∀ u, W (x1.eval ((idxVar, u) :: env) ae) = u)
    (h2 : a2.map (fun e ↦ e.eval env ae) = [w + rr, cb])
    (hx2 : ∀ z, W (x2.eval ((idxVar, z) :: env) ae) = triPad w sA tW cB zB z)
    (h3 : a3.map (fun e ↦ e.eval env ae) = [tW, 1, w + rr, 2 ^ (w + rr) - 1])
    (hW3 : ∀ u, W (x3.eval ((idxVar, u) :: env) ae) = u) (hn : 2 ≤ w + rr)
    (lay : SliceLay w (w + rr) (w + rr - 1) rr (w + rr - 1) sA tW cB zB cb dim) (X Y : Nat)
    (s : WState) (hs : s.pend = none) (hX : ∀ i < w, s.word (sA + i) = X.testBit i)
    (hY : ∀ i < w + rr, s.word (tW + i) = Y.testBit i)
    (hC : ∀ j < w + rr - 1, s.word (cB + j) = false) (hZ : ∀ j < rr, s.word (zB + j) = false)
    (hR : ∀ k < w + rr - 1, s.word (cb + k) = false) :
    Rel tape (exec iqGadgets ae dim true tape (d + 4)
        (.seq (.call "iqXorConst" a1 (.gen x1))
          (.seq (.call "gidneyAddNoCarry" a2 (.gen x2)) (.call "iqXorConst" a3 (.gen x3))))
        env W s) s (w + rr - 1)
      (seg tW (w + rr) (cmplN (w + rr) (X % 2 ^ w + cmplN (w + rr) Y)).testBit
        (seg cb (w + rr - 1) (relOut tape s.pos) s.word)) := by
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  simp only at hX hY hC hZ hR
  have tLt := lay.tLt
  have ones : ∀ k < w + rr, (2 ^ (w + rr) - 1).testBit k = true := fun k hk ↦ by
    rw [Nat.testBit_two_pow_sub_one]
    simp [hk]
  obtain ⟨g1, hg1⟩ : ∃ g1 : Word, g1 = seg tW (w + rr) (cmplN (w + rr) Y).testBit g := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g2 : Word, g2 = seg tW (w + rr)
      (X % 2 ^ w + cmplN (w + rr) Y).testBit (seg cb (w + rr - 1) (relOut tape pos) g) :=
    ⟨_, rfl⟩
  have conv1 : wr (fun k ↦ tW + k)
      (fun k ↦ xor (g (tW + k)) ((2 ^ (w + rr) - 1).testBit k)) (w + rr) g = g1 := by
    rw [wr_seg, hg1]
    exact seg_congr fun k hk ↦ by rw [hY k hk, ones k hk, Bool.xor_true, testBit_cmplN hk]
  have hX1 : ∀ i < w, g1 (sA + i) = X.testBit i := fun i hi ↦ by
    have := lay.sT
    rw [hg1, seg_out (by omega)]
    exact hX i hi
  have hY1 : ∀ i < w + rr, g1 (tW + i) = (cmplN (w + rr) Y).testBit i := fun i hi ↦ by
    rw [hg1, seg_at hi]
  have hC1 : ∀ j < w + rr - 1, g1 (cB + j) = false := fun j hj ↦ by
    have := lay.tC
    rw [hg1, seg_out (by omega)]
    exact hC j hj
  have hZ1 : ∀ j < rr, g1 (zB + j) = false := fun j hj ↦ by
    have := lay.tZ
    rw [hg1, seg_out (by omega)]
    exact hZ j hj
  have hR1 : ∀ k < w + rr - 1, g1 (cb + k) = false := fun k hk ↦ by
    have := lay.tR
    rw [hg1, seg_out (by omega)]
    exact hR k hk
  have conv2 : seg tW (w + rr) (X % 2 ^ w + cmplN (w + rr) Y).testBit
      (seg cb (w + rr - 1) (relOut tape pos) g1) = g2 := by
    rw [hg1, hg2]
    exact seg_absorb lay.tR.symm
  have conv3 : wr (fun k ↦ tW + k)
      (fun k ↦ xor (g2 (tW + k)) ((2 ^ (w + rr) - 1).testBit k)) (w + rr) g2 =
      seg tW (w + rr) (cmplN (w + rr) (X % 2 ^ w + cmplN (w + rr) Y)).testBit
        (seg cb (w + rr - 1) (relOut tape pos) g) := by
    rw [wr_seg]
    have e : seg tW (w + rr) (fun k ↦ xor (g2 (tW + k)) ((2 ^ (w + rr) - 1).testBit k)) g2 =
        seg tW (w + rr) (cmplN (w + rr) (X % 2 ^ w + cmplN (w + rr) Y)).testBit g2 :=
      seg_congr fun k hk ↦ by
        rw [hg2, seg_at hk, ones k hk, Bool.xor_true, testBit_cmplN hk]
    rw [e, hg2, seg_idem]
  unfold Rel
  rw [exec_seq]
  refine WRun.Is.after_word ((xorConst_run ae dim tape (d + 2) env W a1 x1 tW 1 (w + rr)
    (2 ^ (w + rr) - 1) h1 (fun u ↦ u) (funext hW1).symm (fun k ↦ tW + k)
    (fun k _ ↦ by show tW + 1 * k = tW + k; rw [Nat.one_mul])
    (fun i j _ _ e ↦ Nat.add_left_cancel e) (fun k hk ↦ by show tW + k < dim; omega)
    ⟨c, g, none, pos⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨c, g, none, pos⟩ G)) conv1)) ?_
  rw [exec_seq]
  exact WRun.Is.then_word
    (WRun.Is.congr (padAdd_run ae dim tape d env W a2 x2 w rr sA tW cB zB cb h2 hx2 hn lay X
      (cmplN (w + rr) Y) ⟨c, g1, none, pos⟩ rfl hX1 hY1 hC1 hZ1 hR1) Iff.rfl (fun _ ↦ rfl)
      (fun _ ↦ conv2) rfl)
    ((xorConst_run ae dim tape (d + 2) env W a3 x3 tW 1 (w + rr) (2 ^ (w + rr) - 1) h3
      (fun u ↦ u) (funext hW3).symm (fun k ↦ tW + k)
      (fun k _ ↦ by show tW + 1 * k = tW + k; rw [Nat.one_mul])
      (fun i j _ _ e ↦ Nat.add_left_cancel e) (fun k hk ↦ by show tW + k < dim; omega)
      ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (w + rr - 1), g2, none, pos + 2 * (w + rr - 1)⟩ rfl).trans
      (congrArg (fun G ↦ WRun.st (WState.setWord
        ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (w + rr - 1), g2, none, pos + 2 * (w + rr - 1)⟩ G)) conv3))

/-- **An accumulating step**, the branch on a program constant: the padded addition when the
constant is zero, the subtracting form otherwise.  The window of `m = w + rr` wires becomes
`accVal sg w rr X Y`. -/
theorem accIte_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (e : GExpr) (sg : Nat)
    (he : e.eval env ae = sg) (a0 a1 a2 a3 : List GExpr) (x0 x1 x2 x3 : GExpr)
    (w rr m sA tW cB zB cb : Nat) (hm : m = w + rr)
    (h0 : a0.map (fun e ↦ e.eval env ae) = [m, cb])
    (hx0 : ∀ z, W (x0.eval ((idxVar, z) :: env) ae) = triPad w sA tW cB zB z)
    (h1 : a1.map (fun e ↦ e.eval env ae) = [tW, 1, m, 2 ^ m - 1])
    (hW1 : ∀ u, W (x1.eval ((idxVar, u) :: env) ae) = u)
    (h2 : a2.map (fun e ↦ e.eval env ae) = [m, cb])
    (hx2 : ∀ z, W (x2.eval ((idxVar, z) :: env) ae) = triPad w sA tW cB zB z)
    (h3 : a3.map (fun e ↦ e.eval env ae) = [tW, 1, m, 2 ^ m - 1])
    (hW3 : ∀ u, W (x3.eval ((idxVar, u) :: env) ae) = u) (hn : 2 ≤ m)
    (lay : SliceLay w m (m - 1) rr (m - 1) sA tW cB zB cb dim) (X Y : Nat) (s : WState)
    (hs : s.pend = none) (hX : ∀ i < w, s.word (sA + i) = X.testBit i)
    (hY : ∀ i < m, s.word (tW + i) = Y.testBit i) (hC : ∀ j < m - 1, s.word (cB + j) = false)
    (hZ : ∀ j < rr, s.word (zB + j) = false) (hR : ∀ k < m - 1, s.word (cb + k) = false) :
    Rel tape (exec iqGadgets ae dim true tape (d + 4)
        (.ite (.isZero e) (.call "gidneyAddNoCarry" a0 (.gen x0))
          (.seq (.call "iqXorConst" a1 (.gen x1))
            (.seq (.call "gidneyAddNoCarry" a2 (.gen x2)) (.call "iqXorConst" a3 (.gen x3)))))
        env W s) s (m - 1)
      (seg tW m (accVal sg w rr X Y).testBit (seg cb (m - 1) (relOut tape s.pos) s.word)) := by
  subst hm
  have hp : (GPred.isZero e).eval env ae = (sg == 0) := by
    show (e.eval env ae == 0) = _
    rw [he]
  rw [exec_ite, hp]
  unfold accVal
  by_cases hz : sg = 0
  · rw [ite_eq_left (by simp [hz]), ite_eq_left hz]
    exact padAdd_run ae dim tape d env W a0 x0 w rr sA tW cB zB cb h0 hx0 hn lay X Y s hs hX hY
      hC hZ hR
  · rw [ite_eq_right (by simp [hz]), ite_eq_right hz]
    exact padSub_run ae dim tape d env W a1 a2 a3 x1 x2 x3 w rr sA tW cB zB cb h1 hW1 h2 hx2 h3
      hW3 hn lay X Y s hs hX hY hC hZ hR

/-! ## A chain of steps on one target -/

/-- The target after `k` steps, step `i` taking the target `T` to `val i T`. -/
def chainVal (val : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0, T => T
  | k + 1, T => val k (chainVal val k T)

/-- The records of `k` steps over the word `R`: step `i` writes `cnt i` records from the wire
`cb + lo + i·stride`. -/
def chainRec (cnt : Nat → Nat) (cb lo stride p : Nat) : Nat → Word → Word
  | 0, R => R
  | k + 1, R => seg (cb + (lo + k * stride)) (cnt k) (relOut tape (chainPos cnt p k))
      (chainRec cnt cb lo stride p k R)

/-- The steps' records keep the slice register, the carries, the pad and the later slots. -/
theorem chainRec_inv {sw n cw zw tot sA tB cB zB cb dim lo S : Nat} {R : Word}
    (L : SliceLay sw n cw zw tot sA tB cB zB cb dim)
    (h : SliceInv sw cw zw tot sA cB zB cb lo S R) (cnt : Nat → Nat) (stride p : Nat)
    (hcnt : ∀ j, cnt j ≤ stride) :
    ∀ k, lo + k * stride ≤ tot →
      SliceInv sw cw zw tot sA cB zB cb (lo + k * stride) S
        (chainRec tape cnt cb lo stride p k R)
  | 0, _ => by
      rw [Nat.zero_mul, Nat.add_zero]
      exact h
  | k + 1, hk => by
      have hmul : (k + 1) * stride = k * stride + stride := Nat.succ_mul k stride
      have hc := hcnt k
      exact (chainRec_inv L h cnt stride p hcnt k (by omega)).step L
        (relOut tape (chainPos cnt p k)) (by omega) (by omega)

/-- The steps' records are a change of the records `[cb + lo, cb + lo + k·stride)` only. -/
theorem chainRec_recT (cnt : Nat → Nat) (cb lo stride p : Nat) (hcnt : ∀ j, cnt j ≤ stride) :
    ∀ k, RecT (cb + lo) (k * stride) (chainRec tape cnt cb lo stride p k)
  | 0 => ⟨fun _ _ _ ↦ rfl, fun _ _ h u h1 h2 ↦ h u h1 h2⟩
  | k + 1 => by
      have hmul : (k + 1) * stride = k * stride + stride := Nat.succ_mul k stride
      have hc := hcnt k
      have h1 : RecT (cb + lo) ((k + 1) * stride)
          (seg (cb + (lo + k * stride)) (cnt k) (relOut tape (chainPos cnt p k))) :=
        RecT.ofSeg _ (by omega) (by omega)
      have h2 : RecT (cb + lo) ((k + 1) * stride) (chainRec tape cnt cb lo stride p k) :=
        (chainRec_recT cnt cb lo stride p hcnt k).mono (Nat.le_refl _) (by omega)
      show RecT (cb + lo) ((k + 1) * stride)
        (fun R ↦ seg (cb + (lo + k * stride)) (cnt k) (relOut tape (chainPos cnt p k))
          (chainRec tape cnt cb lo stride p k R))
      exact RecT.comp h1 h2

#verify_clean key_mod
#verify_clean chainRec_inv
#verify_clean chainRec_recT
#verify_clean acc_congr
#verify_clean acc_inv
#verify_clean padSub_run
#verify_clean accIte_run

end FormalRV.Audit.IonQ.Compilation.Run
