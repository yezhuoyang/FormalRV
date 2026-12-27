import FormalRV.Audit.IonQ.Semantic.Compilation.Run.Frame
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.Square

/-!
# The reversible leaves of the binary GCD, on words

The gadgets of the recorded GCD that measure nothing: they only change the word.

* `ccx_run`, `x_run`: a `CCX` and an `X` whose wires are known.
* `cswapW`, `cswap_run`: `iqCswap(n, ctl, aB, bB)` swaps two registers when the control wire
  is set.
* `shrW`, `shrLoop_run`: the ascending chain of `CX` pairs on a register of `m + 1` wires.
  Wire `i < m` takes the XOR of the bottom wire and wire `i + 1`, and the top wire takes the
  bottom wire: a shift down by one when the bottom wire is clear.
* `shlS`, `shlLoop_run`: the descending chain, its inverse: a shift up by one when the top wire
  is clear.
-/

set_option autoImplicit false

namespace FormalRV.Audit.IonQ.Compilation.Run

open FormalRV.Framework FormalRV.Shor.Program.GateLang
open FormalRV.Descent.Passes.GroundExec
open FormalRV.QParamSpec.Hoare (Word)
open FormalRV.Audit.IonQ.Semantic.Bindings (iqGadgets)
open FormalRV.Audit.Shared.MeasAdder

variable (ae : ArrEnv) (dim : Nat) (tape : Nat → Bool)

/-! ## Gates whose wires are known -/

/-- A `CCX` whose wires are known. -/
theorem ccx_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (a b t : GExpr) (ca cb ct : Nat)
    (ha : W (a.eval env ae) = ca) (hb : W (b.eval env ae) = cb) (ht : W (t.eval env ae) = ct)
    (hca : ca < dim) (hcb : cb < dim) (hct : ct < dim) (hab : ca ≠ cb) (hat : ca ≠ ct)
    (hbt : cb ≠ ct) (s : WState) (hs : s.pend = none) :
    exec iqGadgets ae dim true tape (d + 1) (.CCX a b t) env W s =
      .st (s.setWord (update s.word ct (xor (s.word ct) (s.word ca && s.word cb)))) := by
  rw [exec_CCX iqGadgets ae dim true tape d env W hs a b t (by rw [ha]; exact hca)
    (by rw [hb]; exact hcb) (by rw [ht]; exact hct) (by rw [ha, hb]; exact hab)
    (by rw [ha, ht]; exact hat) (by rw [hb, ht]; exact hbt), ha, hb, ht]

/-- An `X` whose wire is known. -/
theorem x_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (q : GExpr) (cq : Nat)
    (hq : W (q.eval env ae) = cq) (hlt : cq < dim) (s : WState) (hs : s.pend = none) :
    exec iqGadgets ae dim true tape (d + 1) (.X q) env W s =
      .st (s.setWord (update s.word cq (!s.word cq))) := by
  rw [exec_X iqGadgets ae dim true tape d env W hs q (by rw [hq]; exact hlt), hq]

/-! ## The controlled swap -/

/-- The word with the first `k` wires of two registers swapped when `c` holds. -/
def cswapW (c : Bool) (aB bB k : Nat) (g : Word) : Word :=
  if c = true then seg bB k (fun i ↦ g (aB + i)) (seg aB k (fun i ↦ g (bB + i)) g) else g

theorem cswapW_true (aB bB k : Nat) (g : Word) :
    cswapW true aB bB k g = seg bB k (fun i ↦ g (aB + i)) (seg aB k (fun i ↦ g (bB + i)) g) :=
  ite_eq_left rfl

theorem cswapW_false (aB bB k : Nat) (g : Word) : cswapW false aB bB k g = g :=
  ite_eq_right Bool.false_ne_true

theorem cswapW_zero (c : Bool) (aB bB : Nat) (g : Word) : cswapW c aB bB 0 g = g := by
  cases c
  · exact cswapW_false _ _ _ _
  · rw [cswapW_true, seg_zero, seg_zero]

theorem cswapW_at (c : Bool) {aB bB n k : Nat} (g : Word) (dAB : Disj aB n bB n) (hk : k < n) :
    cswapW c aB bB k g (aB + k) = g (aB + k) ∧ cswapW c aB bB k g (bB + k) = g (bB + k) := by
  cases c
  · rw [cswapW_false]
    exact ⟨rfl, rfl⟩
  · rw [cswapW_true]
    constructor
    · rw [seg_out (by omega), seg_out (by omega)]
    · rw [seg_out (by omega), seg_out (by omega)]

theorem cswapW_off (c : Bool) {aB bB n k u : Nat} (g : Word) (hk : k ≤ n)
    (hA : u < aB ∨ aB + n ≤ u) (hB : u < bB ∨ bB + n ≤ u) : cswapW c aB bB k g u = g u := by
  cases c
  · rw [cswapW_false]
  · rw [cswapW_true, seg_out (by omega), seg_out (by omega)]

theorem cswapW_succ_off (c : Bool) {aB bB k u : Nat} (g : Word) (ha : u ≠ aB + k)
    (hb : u ≠ bB + k) : cswapW c aB bB (k + 1) g u = cswapW c aB bB k g u := by
  cases c
  · rw [cswapW_false, cswapW_false]
  · rw [cswapW_true, cswapW_true]
    simp only [seg]
    split_ifs <;> first | rfl | (exfalso; omega)

/-- The three gates of the swap of one pair of wires. -/
theorem cswapW_step (c : Bool) {aB bB n k : Nat} (g : Word) (dAB : Disj aB n bB n)
    (hk : k < n) :
    update (update (update (cswapW c aB bB k g) (aB + k) (xor (g (aB + k)) (g (bB + k))))
        (bB + k) (xor (g (bB + k)) (c && xor (g (aB + k)) (g (bB + k))))) (aB + k)
        (xor (xor (g (aB + k)) (g (bB + k)))
          (xor (g (bB + k)) (c && xor (g (aB + k)) (g (bB + k))))) =
      cswapW c aB bB (k + 1) g := by
  have hne : bB + k ≠ aB + k := by omega
  funext u
  by_cases ha : u = aB + k
  · subst ha
    rw [update_eq]
    cases c
    · rw [cswapW_false]
      cases g (aB + k) <;> cases g (bB + k) <;> rfl
    · rw [cswapW_true, seg_out (by omega), seg_at (Nat.lt_succ_self k)]
      cases g (aB + k) <;> cases g (bB + k) <;> rfl
  · rw [update_neq _ _ _ _ ha]
    by_cases hb : u = bB + k
    · subst hb
      rw [update_eq]
      cases c
      · rw [cswapW_false]
        cases g (aB + k) <;> cases g (bB + k) <;> rfl
      · rw [cswapW_true, seg_at (Nat.lt_succ_self k)]
        cases g (aB + k) <;> cases g (bB + k) <;> rfl
    · rw [update_neq _ _ _ _ hb, update_neq _ _ _ _ ha, cswapW_succ_off c g ha hb]

/-- The swapped registers as values. -/
theorem cswapW_val (c : Bool) {aB bB n : Nat} (g : Word) (A B : Nat)
    (hA : ∀ i < n, g (aB + i) = A.testBit i) (hB : ∀ i < n, g (bB + i) = B.testBit i) :
    cswapW c aB bB n g =
      seg bB n (if c = true then A else B).testBit
        (seg aB n (if c = true then B else A).testBit g) := by
  cases c
  · rw [cswapW_false, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, seg_self hA,
      seg_self hB]
  · rw [cswapW_true, ite_eq_left rfl, ite_eq_left rfl, seg_congr hA, seg_congr hB]

set_option maxHeartbeats 2000000 in
/-- **`iqCswap(n, ctl, aB, bB)` on words**, called on the caller's wires: the registers on
`[aB, aB + n)` and `[bB, bB + n)` are swapped when the wire `ctl` is set. -/
theorem cswap_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n ctl aB bB : Nat) (hargs : args.map (fun e ↦ e.eval env ae) = [n, ctl, aB, bB])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hA : aB + n ≤ dim) (hB : bB + n ≤ dim)
    (hc : ctl < dim) (dAB : Disj aB n bB n) (hcA : ctl < aB ∨ aB + n ≤ ctl)
    (hcB : ctl < bB ∨ bB + n ≤ ctl) (s : WState) (hs : s.pend = none) :
    exec iqGadgets ae dim true tape (d + 2) (.call "iqCswap" args (.gen x)) env W s =
      .st (s.setWord (cswapW (s.word ctl) aB bB n s.word)) := by
  obtain ⟨g0, hg0⟩ : ∃ g0, GadgetEnv.find iqGadgets "iqCswap" = some g0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (d + 1) env W s hg0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hg0
  simp at hg0
  subst hg0
  simp only [hargs]
  obtain ⟨cf, g, p, pos⟩ := s
  cases hs
  refine forRange_word iqGadgets ae dim true tape d _ (fun u ↦ u) ⟨cf, g, none, pos⟩ _ _ _ _ n 0
    rfl (by simp [nexpr_eval]) (fun k ↦ cswapW (g ctl) aB bB k g) (fun k hk s' hs' hw' ↦ ?_) rfl
    (cswapW_zero _ _ _ _).symm
  obtain ⟨c', f', p', pos'⟩ := s'
  cases hs'
  simp only at hw'
  subst hw'
  obtain ⟨rA, rB⟩ := cswapW_at (g ctl) g dAB hk
  have rC : cswapW (g ctl) aB bB k g ctl = g ctl := cswapW_off (g ctl) g (Nat.le_of_lt hk) hcA hcB
  obtain ⟨W1, hW1⟩ : ∃ W1 : Word, W1 = update (cswapW (g ctl) aB bB k g) (aB + k)
      (xor (g (aB + k)) (g (bB + k))) := ⟨_, rfl⟩
  obtain ⟨W2, hW2⟩ : ∃ W2 : Word, W2 = update W1 (bB + k)
      (xor (g (bB + k)) (g ctl && xor (g (aB + k)) (g (bB + k)))) := ⟨_, rfl⟩
  have r1a : W1 (aB + k) = xor (g (aB + k)) (g (bB + k)) := by rw [hW1, update_eq]
  have r1b : W1 (bB + k) = g (bB + k) := by rw [hW1, update_neq _ _ _ _ (by omega), rB]
  have r1c : W1 ctl = g ctl := by rw [hW1, update_neq _ _ _ _ (by omega), rC]
  have r2a : W2 (aB + k) = xor (g (aB + k)) (g (bB + k)) := by
    rw [hW2, update_neq _ _ _ _ (by omega), r1a]
  have r2b : W2 (bB + k) = xor (g (bB + k)) (g ctl && xor (g (aB + k)) (g (bB + k))) := by
    rw [hW2, update_eq]
  refine (exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (s₁ := ⟨c', W1, none, pos'⟩) ((cx_run ae dim tape d _
    (fun u ↦ u) _ _ (bB + k) (aB + k) ?_ ?_ (by omega) (by omega) (by omega) _ rfl).trans
    ?_)).trans ?_
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · show WRun.st ⟨c', update (cswapW (g ctl) aB bB k g) (aB + k)
      (xor (cswapW (g ctl) aB bB k g (aB + k)) (cswapW (g ctl) aB bB k g (bB + k))), none,
      pos'⟩ = _
    rw [rA, rB, hW1]
  refine (exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (s₁ := ⟨c', W2, none, pos'⟩) ((ccx_run ae dim tape d
    _ (fun u ↦ u) _ _ _ ctl (aB + k) (bB + k) ?_ ?_ ?_ hc (by omega) (by omega) (by omega)
    (by omega) (by omega) _ rfl).trans ?_)).trans ?_
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · show WRun.st ⟨c', update W1 (bB + k) (xor (W1 (bB + k)) (W1 ctl && W1 (aB + k))), none,
      pos'⟩ = _
    rw [r1a, r1b, r1c, hW2]
  refine (cx_run ae dim tape d _ (fun u ↦ u) _ _ (bB + k) (aB + k) ?_ ?_ (by omega) (by omega)
    (by omega) _ rfl).trans ?_
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  show WRun.st ⟨c', update W2 (aB + k) (xor (W2 (aB + k)) (W2 (bB + k))), none, pos'⟩ = _
  rw [r2a, r2b, hW2, hW1]
  exact congrArg (fun G ↦ WRun.st (⟨c', G, none, pos'⟩ : WState)) (cswapW_step (g ctl) g dAB hk)

/-! ## The shift chains -/

/-- The word after the ascending chain of `CX` pairs on the `m + 1` wires from `b`: wire `i < m`
holds the XOR of the bottom wire and wire `i + 1`, and the top wire holds the bottom wire. -/
def shrW (b m : Nat) (g : Word) : Word :=
  seg b (m + 1) (fun i ↦ if i < m then xor (g b) (g (b + i + 1)) else g b) g

theorem shrW_zero (b : Nat) (g : Word) : shrW b 0 g = g := by
  unfold shrW
  exact seg_self fun i hi ↦ by
    have h0 : i = 0 := by omega
    subst h0
    simp

/-- One pair of the ascending chain. -/
theorem shrW_step (b k : Nat) (g : Word) :
    update (update (shrW b k g) (b + k) (xor (g b) (g (b + k + 1)))) (b + k + 1) (g b) =
      shrW b (k + 1) g := by
  funext u
  by_cases h1 : u = b + k + 1
  · subst h1
    rw [update_eq, shrW, seg_in (by omega) (by omega), ite_eq_right (by omega)]
  · rw [update_neq _ _ _ _ h1]
    by_cases h0 : u = b + k
    · subst h0
      rw [update_eq, shrW, seg_in (by omega) (by omega), ite_eq_left (by omega),
        Nat.add_sub_cancel_left]
    · rw [update_neq _ _ _ _ h0]
      by_cases hin : b ≤ u ∧ u < b + k
      · rw [shrW, shrW, seg_in hin.1 (by omega), seg_in hin.1 (by omega), ite_eq_left (by omega),
          ite_eq_left (by omega)]
      · rw [shrW, shrW, seg_out (by omega), seg_out (by omega)]

set_option maxHeartbeats 2000000 in
/-- **The ascending chain of `CX` pairs on words**: for `k < m`, `CX (b + k + 1) (b + k)` then
`CX (b + k) (b + k + 1)`. -/
theorem shrLoop_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (v : String)
    (top a1 t1 a2 t2 : GExpr) (b m : Nat) (htop : top.eval env ae = m)
    (ha1 : ∀ k < m, W (a1.eval ((v, 0 + k) :: env) ae) = b + k + 1)
    (ht1 : ∀ k < m, W (t1.eval ((v, 0 + k) :: env) ae) = b + k)
    (ha2 : ∀ k < m, W (a2.eval ((v, 0 + k) :: env) ae) = b + k)
    (ht2 : ∀ k < m, W (t2.eval ((v, 0 + k) :: env) ae) = b + k + 1) (hlt : b + m + 1 ≤ dim)
    (s : WState) (hs : s.pend = none) :
    exec iqGadgets ae dim true tape (d + 1)
        (.forRange v (.lit 0) top (.seq (.CX a1 t1) (.CX a2 t2))) env W s =
      .st (s.setWord (shrW b m s.word)) := by
  obtain ⟨cf, g, p, pos⟩ := s
  cases hs
  refine forRange_word iqGadgets ae dim true tape d env W ⟨cf, g, none, pos⟩ v (.lit 0) top _ m 0
    rfl (by rw [htop, Nat.zero_add]) (fun k ↦ shrW b k g) (fun k hk s' hs' hw' ↦ ?_) rfl
    (shrW_zero b g).symm
  obtain ⟨c', f', p', pos'⟩ := s'
  cases hs'
  simp only at hw'
  subst hw'
  have rk : shrW b k g (b + k) = g b := by
    rw [shrW, seg_in (by omega) (by omega), ite_eq_right (by omega)]
  have rk1 : shrW b k g (b + k + 1) = g (b + k + 1) := by rw [shrW, seg_out (by omega)]
  obtain ⟨W1, hW1⟩ : ∃ W1 : Word,
      W1 = update (shrW b k g) (b + k) (xor (g b) (g (b + k + 1))) := ⟨_, rfl⟩
  have r1a : W1 (b + k) = xor (g b) (g (b + k + 1)) := by rw [hW1, update_eq]
  have r1b : W1 (b + k + 1) = g (b + k + 1) := by
    rw [hW1, update_neq _ _ _ _ (by omega), rk1]
  refine (exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (s₁ := ⟨c', W1, none, pos'⟩) ((cx_run ae dim tape d _
    W a1 t1 (b + k + 1) (b + k) (ha1 k hk) (ht1 k hk) (by omega) (by omega) (by omega) _
    rfl).trans ?_)).trans ?_
  · show WRun.st ⟨c', update (shrW b k g) (b + k)
      (xor (shrW b k g (b + k)) (shrW b k g (b + k + 1))), none, pos'⟩ = _
    rw [rk, rk1, hW1]
  refine (cx_run ae dim tape d _ W a2 t2 (b + k) (b + k + 1) (ha2 k hk) (ht2 k hk) (by omega)
    (by omega) (by omega) _ rfl).trans ?_
  show WRun.st ⟨c', update W1 (b + k + 1) (xor (W1 (b + k + 1)) (W1 (b + k))), none, pos'⟩ = _
  rw [r1a, r1b, hW1,
    show xor (g (b + k + 1)) (xor (g b) (g (b + k + 1))) = g b by
      cases g b <;> cases g (b + k + 1) <;> rfl]
  exact congrArg (fun G ↦ WRun.st (⟨c', G, none, pos'⟩ : WState)) (shrW_step b k g)

/-- The word after `j` pairs of the descending chain on the `m + 1` wires from `b`: the wires
above `m − j` hold the XOR of the top wire and the wire below them, and wire `m − j` holds the
top wire. -/
def shlS (b m j : Nat) (g : Word) : Word := fun u ↦
  if b + (m - j) < u ∧ u ≤ b + m then xor (g (b + m)) (g (u - 1))
  else if u = b + (m - j) then g (b + m) else g u

theorem shlS_zero (b m : Nat) (g : Word) : shlS b m 0 g = g := by
  funext u
  unfold shlS
  split_ifs with h1 h2
  · omega
  · rw [h2, Nat.sub_zero]
  · rfl

/-- One pair of the descending chain. -/
theorem shlS_step (b m j : Nat) (g : Word) (hj : j < m) :
    update (update (shlS b m j g) (b + (m - 1 - j) + 1)
        (xor (g (b + m)) (g (b + (m - 1 - j))))) (b + (m - 1 - j)) (g (b + m)) =
      shlS b m (j + 1) g := by
  funext u
  simp only [shlS, update]
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 2; omega)

set_option maxHeartbeats 2000000 in
/-- **The descending chain of `CX` pairs on words**: for `k` from `m − 1` down to `0`,
`CX (b + k) (b + k + 1)` then `CX (b + k + 1) (b + k)`. -/
theorem shlLoop_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (v : String)
    (top a1 t1 a2 t2 : GExpr) (b m : Nat) (htop : top.eval env ae = m)
    (ha1 : ∀ k < m, W (a1.eval ((v, k) :: env) ae) = b + k)
    (ht1 : ∀ k < m, W (t1.eval ((v, k) :: env) ae) = b + k + 1)
    (ha2 : ∀ k < m, W (a2.eval ((v, k) :: env) ae) = b + k + 1)
    (ht2 : ∀ k < m, W (t2.eval ((v, k) :: env) ae) = b + k) (hlt : b + m + 1 ≤ dim)
    (s : WState) (hs : s.pend = none) :
    exec iqGadgets ae dim true tape (d + 1)
        (.forRangeDown v top (.seq (.CX a1 t1) (.CX a2 t2))) env W s =
      .st (s.setWord (shlS b m m s.word)) := by
  obtain ⟨cf, g, p, pos⟩ := s
  cases hs
  refine forRangeDown_word iqGadgets ae dim true tape d env W ⟨cf, g, none, pos⟩ v top _ m htop
    (fun j ↦ shlS b m j g) (fun j hj s' hs' hw' ↦ ?_) rfl (shlS_zero b m g).symm
  obtain ⟨c', f', p', pos'⟩ := s'
  cases hs'
  simp only at hw'
  subst hw'
  have hi : m - 1 - j < m := by omega
  have rk : shlS b m j g (b + (m - 1 - j)) = g (b + (m - 1 - j)) := by
    unfold shlS
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have rk1 : shlS b m j g (b + (m - 1 - j) + 1) = g (b + m) := by
    unfold shlS
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  obtain ⟨W1, hW1⟩ : ∃ W1 : Word, W1 = update (shlS b m j g) (b + (m - 1 - j) + 1)
      (xor (g (b + m)) (g (b + (m - 1 - j)))) := ⟨_, rfl⟩
  have r1a : W1 (b + (m - 1 - j) + 1) = xor (g (b + m)) (g (b + (m - 1 - j))) := by
    rw [hW1, update_eq]
  have r1b : W1 (b + (m - 1 - j)) = g (b + (m - 1 - j)) := by
    rw [hW1, update_neq _ _ _ _ (by omega), rk]
  refine (exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (s₁ := ⟨c', W1, none, pos'⟩) ((cx_run ae dim tape d _
    W a1 t1 (b + (m - 1 - j)) (b + (m - 1 - j) + 1) (ha1 _ hi) (ht1 _ hi) (by omega) (by omega)
    (by omega) _ rfl).trans ?_)).trans ?_
  · show WRun.st ⟨c', update (shlS b m j g) (b + (m - 1 - j) + 1)
      (xor (shlS b m j g (b + (m - 1 - j) + 1)) (shlS b m j g (b + (m - 1 - j)))), none,
      pos'⟩ = _
    rw [rk, rk1, hW1]
  refine (cx_run ae dim tape d _ W a2 t2 (b + (m - 1 - j) + 1) (b + (m - 1 - j)) (ha2 _ hi)
    (ht2 _ hi) (by omega) (by omega) (by omega) _ rfl).trans ?_
  show WRun.st ⟨c', update W1 (b + (m - 1 - j))
    (xor (W1 (b + (m - 1 - j))) (W1 (b + (m - 1 - j) + 1))), none, pos'⟩ = _
  rw [r1a, r1b, hW1,
    show xor (g (b + (m - 1 - j))) (xor (g (b + m)) (g (b + (m - 1 - j)))) = g (b + m) by
      cases g (b + m) <;> cases g (b + (m - 1 - j)) <;> rfl]
  exact congrArg (fun G ↦ WRun.st (⟨c', G, none, pos'⟩ : WState)) (shlS_step b m j g hj)

#verify_clean cswap_run
#verify_clean shrLoop_run
#verify_clean shlLoop_run

end FormalRV.Audit.IonQ.Compilation.Run
