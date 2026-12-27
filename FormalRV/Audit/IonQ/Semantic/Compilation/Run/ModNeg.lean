import FormalRV.Audit.IonQ.Semantic.Compilation.Run.ModSub

/-!
# The run of the modular negation on words

`iqModNegAt` complements a register modulo `2^n − K` (with the constant `K − 1`), and adds the
modulus when the result is the modulus's other representative of zero: when its top `tau` bits
all equal its low bit.  That condition is computed by a ladder of ANDs on the carry wires and
released by measurement.

* `topEqLow_run`: **`iqTopEqLowAt`**: each of the register's top `tau` bits becomes whether it
  equals the low bit.
* `ladd`, `andLadder_run`: **`iqAndLadderAt`**: the ANDs of the top bits, from the top, on the
  ladder wires `[cB + n − tau, cB + n − 1)`; the lowest holds the AND of all `tau` bits.
* `ladderRel`, `andLadderRelease_run`: **`iqAndLadderReleaseAt`**: from a ladder that holds the
  ANDs of the top bits as they are now, every ladder wire is released by measurement; each
  holds the AND of its operands, so the coefficient is `(√2/2)^(tau − 1)` with no sign.
* `topAll`, `negVal`, `negAt_run`: **`iqModNegAt`**: the register becomes `negVal`, the
  complement with `K − 1` XORed with `2^n − K` when its top `tau` bits all equal its low bit.
  The XOR keeps that condition when the top `tau` bits of `2^n − K` equal its low bit (the
  hypothesis `hP`), so the ladder is released from the ANDs it holds and no sign is left.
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

/-! ## The top bits compared with the low bit -/

/-- **`iqTopEqLowAt(n, tau, bB)` on words**, called on the caller's wires: each of the top
`tau` bits of the register `[bB, bB + n)` becomes whether it equals the low bit. -/
theorem topEqLow_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n tau bB : Nat) (hargs : args.map (fun e ↦ e.eval env ae) = [n, tau, bB])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (htau : tau + 1 ≤ n) (hb : bB + n ≤ dim)
    (s : WState) (hs : s.pend = none) :
    exec iqGadgets ae dim true tape (d + 2) (.call "iqTopEqLowAt" args (.gen x)) env W s =
      .st (s.setWord (seg (bB + n - tau) tau
        (fun j ↦ !(xor (s.word (bB + n - tau + j)) (s.word bB))) s.word)) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqTopEqLowAt" = some d0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (d + 1) env W s hd0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  obtain ⟨φ, hφ⟩ : ∃ φ : Nat → Bool, φ = fun u ↦ !(xor (s.word u) (s.word bB)) := ⟨_, rfl⟩
  have hφu : ∀ u, φ u = !(xor (s.word u) (s.word bB)) := fun u ↦ by rw [hφ]
  rw [exec_forRange]
  have hrange : (GExpr.var "tau").eval (List.zip ["n", "tau", "bB"] [n, tau, bB] ++ env) ae -
      (GExpr.lit 0).eval (List.zip ["n", "tau", "bB"] [n, tau, bB] ++ env) ae = tau := by
    simp [nexpr_eval]
  rw [hrange]
  refine (runList_word (s := s)
    (g := fun k ↦ seg (bB + n - k) k (fun j ↦ φ (bB + n - k + j)) s.word) tau
    (fun k hk s' hs' hw' ↦ ?_) hs seg_zero.symm).trans (by subst hφ; rfl)
  beta_reduce at hw' ⊢
  obtain ⟨c', f', p', n'⟩ := s'
  cases hs'
  simp only at hw'
  subst hw'
  have et : (GExpr.sub (.sub (.add (.var "bB") (.var "n")) (.lit 1)) (.var "i")).eval
      (("i", (GExpr.lit 0).eval (List.zip ["n", "tau", "bB"] [n, tau, bB] ++ env) ae + k) ::
        (List.zip ["n", "tau", "bB"] [n, tau, bB] ++ env)) ae = bB + n - 1 - k := by
    simp [nexpr_eval]
  have eb : (GExpr.var "bB").eval
      (("i", (GExpr.lit 0).eval (List.zip ["n", "tau", "bB"] [n, tau, bB] ++ env) ae + k) ::
        (List.zip ["n", "tau", "bB"] [n, tau, bB] ++ env)) ae = bB := by
    simp [nexpr_eval]
  have ht : bB + n - 1 - k < dim := by omega
  have hbl : bB < dim := by omega
  have hne : bB ≠ bB + n - 1 - k := by omega
  have r1 : seg (bB + n - k) k (fun j ↦ φ (bB + n - k + j)) s.word (bB + n - 1 - k) =
      s.word (bB + n - 1 - k) := seg_out (by omega)
  have r2 : seg (bB + n - k) k (fun j ↦ φ (bB + n - k + j)) s.word bB = s.word bB :=
    seg_out (by omega)
  simp only [exec, execC, WRun.bind_st, WState.setWord, et, eb, ht, hbl, hne, ne_eq,
    not_false_eq_true, and_self, ite_true, update_eq, update_idem, r1, r2]
  refine congrArg (fun w ↦ WRun.st ⟨c', w, none, n'⟩) ?_
  rw [← hφu, show bB + n - 1 - k = bB + n - k - 1 by omega,
    show bB + n - (k + 1) = bB + n - k - 1 by omega]
  exact seg_grow_down (by omega)

/-! ## The ladder of ANDs -/

/-- The ladder's values: the AND of the `k` values of `e` below `top`. -/
def ladd (e : Nat → Bool) (top : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => ladd e top k && e (top - 1 - k)

/-- The ladder reads its values below `top` only. -/
theorem ladd_congr {e e' : Nat → Bool} {top : Nat} :
    ∀ (k : Nat), (∀ i < k, e (top - 1 - i) = e' (top - 1 - i)) → ladd e top k = ladd e' top k
  | 0, _ => rfl
  | k + 1, h => by
      show (ladd e top k && e (top - 1 - k)) = (ladd e' top k && e' (top - 1 - k))
      rw [ladd_congr k (fun i hi ↦ h i (by omega)), h k (Nat.lt_succ_self k)]

/-- **`iqAndLadderAt(n, tau, bB, cB)` on words**, called on the caller's wires.  The ladder wire
`cB + n − k` holds the AND of the register's `k` top bits, `2 ≤ k ≤ tau`: the wire
`cB + n − tau` holds the AND of all `tau`.  The ladder wires are clear before. -/
theorem andLadder_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n tau bB cB : Nat) (hargs : args.map (fun e ↦ e.eval env ae) = [n, tau, bB, cB])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (htau : 2 ≤ tau) (htn : tau ≤ n)
    (hb : bB + n ≤ dim) (hc : cB + n ≤ dim) (hbc : bB + n ≤ cB ∨ cB + n ≤ bB) (s : WState)
    (hs : s.pend = none) (hclr : ∀ j < tau - 1, s.word (cB + n - tau + j) = false) :
    exec iqGadgets ae dim true tape (d + 2) (.call "iqAndLadderAt" args (.gen x)) env W s =
      .st (s.setWord (seg (cB + n - tau) (tau - 1)
        (fun j ↦ ladd (fun m ↦ s.word (bB + m)) n (tau - j)) s.word)) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqAndLadderAt" = some d0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (d + 1) env W s hd0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  simp only at hclr
  have hclr' : ∀ u, cB + n - tau ≤ u → u < cB + n - 1 → g u = false := fun u h1 h2 ↦ by
    have := hclr (u - (cB + n - tau)) (by omega)
    rwa [show cB + n - tau + (u - (cB + n - tau)) = u by omega] at this
  obtain ⟨φ, hφ⟩ : ∃ φ : Nat → Bool, φ = fun u ↦ ladd (fun m ↦ g (bB + m)) n (cB + n - u) :=
    ⟨_, rfl⟩
  have hφu : ∀ u, φ u = ladd (fun m ↦ g (bB + m)) n (cB + n - u) := fun u ↦ by rw [hφ]
  -- the first AND
  have e1 : (GExpr.sub (.add (.var "bB") (.var "n")) (.lit 1)).eval
      (List.zip ["n", "tau", "bB", "cB"] [n, tau, bB, cB] ++ env) ae = bB + n - 1 := by
    simp [nexpr_eval]
  have e2 : (GExpr.sub (.add (.var "bB") (.var "n")) (.lit 2)).eval
      (List.zip ["n", "tau", "bB", "cB"] [n, tau, bB, cB] ++ env) ae = bB + n - 2 := by
    simp [nexpr_eval]
  have e3 : (GExpr.sub (.add (.var "cB") (.var "n")) (.lit 2)).eval
      (List.zip ["n", "tau", "bB", "cB"] [n, tau, bB, cB] ++ env) ae = cB + n - 2 := by
    simp [nexpr_eval]
  have first : exec iqGadgets ae dim true tape (d + 1)
      (.CCX (.sub (.add (.var "bB") (.var "n")) (.lit 1))
        (.sub (.add (.var "bB") (.var "n")) (.lit 2))
        (.sub (.add (.var "cB") (.var "n")) (.lit 2)))
      (List.zip ["n", "tau", "bB", "cB"] [n, tau, bB, cB] ++ env) (fun u ↦ u)
      ⟨c, g, none, pos⟩ =
      .st ⟨c, seg (cB + n - 2) 1 (fun j ↦ φ (cB + n - 2 + j)) g, none, pos⟩ := by
    have h1 : bB + n - 1 < dim := by omega
    have h2 : bB + n - 2 < dim := by omega
    have h3 : cB + n - 2 < dim := by omega
    have h12 : bB + n - 1 ≠ bB + n - 2 := by omega
    have h13 : bB + n - 1 ≠ cB + n - 2 := by omega
    have h23 : bB + n - 2 ≠ cB + n - 2 := by omega
    simp only [exec, execC, WState.setWord, e1, e2, e3, h1, h2, h3, h12, h13, h23, ne_eq,
      not_false_eq_true, and_self, ite_true, hclr' (cB + n - 2) (by omega) (by omega),
      Bool.false_xor]
    refine congrArg (fun w ↦ WRun.st ⟨c, w, none, pos⟩) ?_
    have hval : (g (bB + n - 1) && g (bB + n - 2)) = φ (cB + n - 1 - 1) := by
      rw [hφu, show cB + n - (cB + n - 1 - 1) = 2 by omega]
      show _ = ((true && g (bB + (n - 1 - 0))) && g (bB + (n - 1 - 1)))
      rw [Bool.true_and, show bB + (n - 1 - 0) = bB + n - 1 by omega,
        show bB + (n - 1 - 1) = bB + n - 2 by omega]
    have key := seg_grow_down (b := cB + n - 1) (n := 0) (φ := φ) (f := g) (by omega)
    rw [seg_zero] at key
    rw [hval, show cB + n - 2 = cB + n - 1 - 1 by omega]
    exact key
  rw [exec_seq, first, WRun.bind_st, exec_forRange]
  have hrange : (GExpr.var "tau").eval
      (List.zip ["n", "tau", "bB", "cB"] [n, tau, bB, cB] ++ env) ae -
      (GExpr.lit 2).eval (List.zip ["n", "tau", "bB", "cB"] [n, tau, bB, cB] ++ env) ae =
      tau - 2 := by
    simp [nexpr_eval]
  rw [hrange]
  refine (runList_word (s := ⟨c, seg (cB + n - 2) 1 (fun j ↦ φ (cB + n - 2 + j)) g, none, pos⟩)
    (g := fun k ↦ seg (cB + n - (2 + k)) (2 + k - 1) (fun j ↦ φ (cB + n - (2 + k) + j)) g)
    (tau - 2) (fun k hk s' hs' hw' ↦ ?_) rfl rfl).trans ?_
  · beta_reduce at hw' ⊢
    obtain ⟨c', f', p', n'⟩ := s'
    cases hs'
    simp only at hw'
    subst hw'
    have ea : (GExpr.sub (.add (.var "cB") (.var "n")) (.var "i")).eval
        (("i", (GExpr.lit 2).eval
            (List.zip ["n", "tau", "bB", "cB"] [n, tau, bB, cB] ++ env) ae + k) ::
          (List.zip ["n", "tau", "bB", "cB"] [n, tau, bB, cB] ++ env)) ae =
        cB + n - (2 + k) := by
      simp [nexpr_eval]
    have ebb : (GExpr.sub (.sub (.add (.var "bB") (.var "n")) (.lit 1)) (.var "i")).eval
        (("i", (GExpr.lit 2).eval
            (List.zip ["n", "tau", "bB", "cB"] [n, tau, bB, cB] ++ env) ae + k) ::
          (List.zip ["n", "tau", "bB", "cB"] [n, tau, bB, cB] ++ env)) ae =
        bB + n - 1 - (2 + k) := by
      simp [nexpr_eval]
    have etg : (GExpr.sub (.sub (.add (.var "cB") (.var "n")) (.lit 1)) (.var "i")).eval
        (("i", (GExpr.lit 2).eval
            (List.zip ["n", "tau", "bB", "cB"] [n, tau, bB, cB] ++ env) ae + k) ::
          (List.zip ["n", "tau", "bB", "cB"] [n, tau, bB, cB] ++ env)) ae =
        cB + n - 1 - (2 + k) := by
      simp [nexpr_eval]
    have h1 : cB + n - (2 + k) < dim := by omega
    have h2 : bB + n - 1 - (2 + k) < dim := by omega
    have h3 : cB + n - 1 - (2 + k) < dim := by omega
    have h12 : cB + n - (2 + k) ≠ bB + n - 1 - (2 + k) := by omega
    have h13 : cB + n - (2 + k) ≠ cB + n - 1 - (2 + k) := by omega
    have h23 : bB + n - 1 - (2 + k) ≠ cB + n - 1 - (2 + k) := by omega
    have r1 : seg (cB + n - (2 + k)) (2 + k - 1) (fun j ↦ φ (cB + n - (2 + k) + j)) g
        (cB + n - (2 + k)) = φ (cB + n - (2 + k)) := by
      rw [seg_in (Nat.le_refl _) (by omega), Nat.sub_self, Nat.add_zero]
    have r2 : seg (cB + n - (2 + k)) (2 + k - 1) (fun j ↦ φ (cB + n - (2 + k) + j)) g
        (bB + n - 1 - (2 + k)) = g (bB + n - 1 - (2 + k)) := seg_out (by omega)
    have r3 : seg (cB + n - (2 + k)) (2 + k - 1) (fun j ↦ φ (cB + n - (2 + k) + j)) g
        (cB + n - 1 - (2 + k)) = false := by
      rw [seg_out (by omega)]
      exact hclr' _ (by omega) (by omega)
    simp only [exec, execC, WState.setWord, ea, ebb, etg, h1, h2, h3, h12, h13, h23, ne_eq,
      not_false_eq_true, and_self, ite_true, r1, r2, r3, Bool.false_xor]
    refine congrArg (fun w ↦ WRun.st ⟨c', w, none, n'⟩) ?_
    have hval : (φ (cB + n - (2 + k)) && g (bB + n - 1 - (2 + k))) =
        φ (cB + n - (2 + k) - 1) := by
      rw [hφu, hφu, show cB + n - (cB + n - (2 + k)) = 2 + k by omega,
        show cB + n - (cB + n - (2 + k) - 1) = 2 + k + 1 by omega]
      show _ = (ladd (fun m ↦ g (bB + m)) n (2 + k) && g (bB + (n - 1 - (2 + k))))
      rw [show bB + (n - 1 - (2 + k)) = bB + n - 1 - (2 + k) by omega]
    have key := seg_grow_down (b := cB + n - (2 + k)) (n := 2 + k - 1) (φ := φ) (f := g)
      (by omega)
    rw [hval, show cB + n - 1 - (2 + k) = cB + n - (2 + k) - 1 by omega,
      show cB + n - (2 + (k + 1)) = cB + n - (2 + k) - 1 by omega,
      show 2 + (k + 1) - 1 = 2 + k - 1 + 1 by omega]
    exact key
  · show WRun.st (WState.setWord ⟨c, _, none, pos⟩
      (seg (cB + n - (2 + (tau - 2))) (2 + (tau - 2) - 1)
        (fun j ↦ φ (cB + n - (2 + (tau - 2)) + j)) g)) = _
    rw [show 2 + (tau - 2) = tau by omega]
    refine congrArg (fun w ↦ WRun.st ⟨c, w, none, pos⟩) (seg_congr fun j hj ↦ ?_)
    rw [hφu, show cB + n - (cB + n - tau + j) = tau - j by omega]

/-! ## The ladder released -/

/-- **One release of the ladder.**  Release `m` clears the ladder wire `L + m` into the record
`cb + m`; the wire holds the AND of the operand wires `a` and `b`, so no sign is left. -/
theorem ladderRel (d : Nat) (env : VarEnv) (args : List GExpr) (x : GExpr)
    (cb L m r wL a b : Nat) (o : Nat → Bool) (g : Word)
    (hargs : args.map (fun e ↦ e.eval env ae) = [r]) (hr : r = cb + m)
    (hx : ∀ z, x.eval ((idxVar, z) :: env) ae = pick3 a b wL z) (hwL : wL = L + m)
    (ha : a < dim) (hb : b < dim) (hLd : L + m < dim) (hrd : cb + m < dim) (hab : a ≠ b)
    (haL : a ≠ L + m) (hbL : b ≠ L + m) (har : a ≠ cb + m) (hbr : b ≠ cb + m)
    (hdis : L + (m + 1) ≤ cb ∨ cb + (m + 1) ≤ L) (s : WState) (hs : s.pend = none)
    (hword : s.word = seg cb m o (seg L m (fun _ ↦ false) g)) (ho : o m = tape s.pos)
    (hrec : g (cb + m) = false) (hsign : g (L + m) = (s.word a && s.word b)) :
    (exec iqGadgets ae dim true tape (d + 2) (.call "iqAndRelease" args (.gen x)) env
        (fun u ↦ u) s).Is s (tape (s.pos + 1) = tape s.pos) (Real.sqrt 2 / 2 : ℂ)
      (seg cb (m + 1) o (seg L (m + 1) (fun _ ↦ false) g)) 2 := by
  subst hr hwL
  obtain ⟨V', hV'⟩ : ∃ V' : Nat → Nat,
      V' = fun z ↦ (fun u : Nat ↦ u) (x.eval ((idxVar, z) :: env) ae) := ⟨_, rfl⟩
  have hv0 : V' 0 = a := by
    rw [hV']
    show x.eval _ ae = _
    rw [hx, pick3_zero]
  have hv1 : V' 1 = b := by
    rw [hV']
    show x.eval _ ae = _
    rw [hx, pick3_one]
  have hv2 : V' 2 = L + m := by
    rw [hV']
    show x.eval _ ae = _
    rw [hx, pick3_two]
  have o1 : L + m < cb ∨ cb + m ≤ L + m := by omega
  have o2 : L + m < L ∨ L + m ≤ L + m := by omega
  have o3 : cb + m < cb ∨ cb + m ≤ cb + m := by omega
  have o4 : cb + m < L ∨ L + m ≤ cb + m := by omega
  have hwLm : s.word (L + m) = g (L + m) := by rw [hword, seg_out o1, seg_out o2]
  have hwr : s.word (cb + m) = false := by
    rw [hword, seg_out o3, seg_out o4]
    exact hrec
  have cell := andRelease_run ae dim tape d env (fun u ↦ u) args x (cb + m) hargs V' hV'
    (by rw [hv0]; exact ha) (by rw [hv1]; exact hb) (by rw [hv2]; exact hLd)
    (by rw [hv0, hv1]; exact hab) (by rw [hv0, hv2]; exact haL) (by rw [hv1, hv2]; exact hbL)
    hrd (by rw [hv0]; exact har) (by rw [hv1]; exact hbr) (by rw [hv2]; omega) s hs hwr
  rw [hv0, hv1, hv2] at cell
  refine cell.congr Iff.rfl (fun _ ↦ ?_) (fun _ ↦ ?_) rfl
  · rw [hwLm, hsign, Bool.xor_self, Bool.and_false]
    simp [sgn]
  · have h1 : update (seg L m (fun _ ↦ false) g) (L + m) false =
        seg L (m + 1) (fun _ ↦ false) g := seg_grow_up
    rw [hword, upd_seg_out o1, h1, ← ho]
    exact seg_grow_up

set_option maxHeartbeats 2000000 in
/-- **`iqAndLadderReleaseAt(n, tau, cb, bB, cB)` on words**, called on the caller's wires.  From
a ladder that holds the ANDs of the register's top bits as they are now, every ladder wire is
released into its record: the ladder is left clear, the records hold the outcomes, and the
coefficient is `(√2/2)^(tau − 1)`. -/
theorem andLadderRelease_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr)
    (x : GExpr) (n tau cb bB cB : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, tau, cb, bB, cB])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (htau : 3 ≤ tau) (htn : tau ≤ n)
    (hb : bB + n ≤ dim) (hc : cB + n ≤ dim) (hr : cb + (tau - 1) ≤ dim)
    (hbc : bB + n ≤ cB ∨ cB + n ≤ bB) (hbr : bB + n ≤ cb ∨ cb + (tau - 1) ≤ bB)
    (hcr : cB + n ≤ cb ∨ cb + (tau - 1) ≤ cB) (s : WState) (hs : s.pend = none)
    (hlad : ∀ j < tau - 1,
      s.word (cB + n - tau + j) = ladd (fun m ↦ s.word (bB + m)) n (tau - j))
    (hR : ∀ k < tau - 1, s.word (cb + k) = false) :
    (exec iqGadgets ae dim true tape (d + 3) (.call "iqAndLadderReleaseAt" args (.gen x)) env W
        s).Is s (∀ k < tau - 1, tape (s.pos + 2 * k + 1) = tape (s.pos + 2 * k))
      ((Real.sqrt 2 / 2 : ℂ) ^ (tau - 1))
      (seg cb (tau - 1) (fun k ↦ tape (s.pos + 2 * k))
        (seg (cB + n - tau) (tau - 1) (fun _ ↦ false) s.word))
      (2 * (tau - 1)) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqAndLadderReleaseAt" = some d0 :=
    ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (d + 2) env W s hd0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  simp only at hlad hR
  -- a stage reads the word off the wires it has written
  have hst : ∀ (m u : Nat), (u < cb ∨ cb + m ≤ u) → (u < cB + n - tau ∨ cB + n - tau + m ≤ u) →
      seg cb m (fun k ↦ tape (pos + 2 * k)) (seg (cB + n - tau) m (fun _ ↦ false) g) u = g u :=
    fun m u h1 h2 ↦ by rw [seg_out h1, seg_out h2]
  -- at each release the ladder wire holds the AND of its operands
  have hfirst : g (cB + n - tau + 0) = (g (cB + n - tau + 1) && g (bB + n - tau)) := by
    rw [hlad 0 (by omega), hlad 1 (by omega), show tau - 0 = tau - 1 + 1 by omega]
    show (ladd (fun i ↦ g (bB + i)) n (tau - 1) && g (bB + (n - 1 - (tau - 1)))) = _
    rw [show bB + (n - 1 - (tau - 1)) = bB + n - tau by omega]
  have hmid : ∀ m, 1 ≤ m → m + 2 < tau → g (cB + n - tau + m) =
      (seg cb m (fun k ↦ tape (pos + 2 * k)) (seg (cB + n - tau) m (fun _ ↦ false) g)
          (cB + n - tau + m + 1) &&
        seg cb m (fun k ↦ tape (pos + 2 * k)) (seg (cB + n - tau) m (fun _ ↦ false) g)
          (bB + n - tau + m)) := fun m hm1 hm ↦ by
    rw [hst m (cB + n - tau + m + 1) (by omega) (by omega),
      hst m (bB + n - tau + m) (by omega) (by omega), hlad m (by omega),
      show cB + n - tau + m + 1 = cB + n - tau + (m + 1) by omega, hlad (m + 1) (by omega),
      show tau - m = tau - (m + 1) + 1 by omega]
    show (ladd (fun i ↦ g (bB + i)) n (tau - (m + 1)) &&
      g (bB + (n - 1 - (tau - (m + 1))))) = _
    rw [show bB + (n - 1 - (tau - (m + 1))) = bB + n - tau + m by omega]
  have hlast : g (cB + n - tau + (tau - 2)) =
      (seg cb (tau - 2) (fun k ↦ tape (pos + 2 * k))
          (seg (cB + n - tau) (tau - 2) (fun _ ↦ false) g) (bB + n - 1) &&
        seg cb (tau - 2) (fun k ↦ tape (pos + 2 * k))
          (seg (cB + n - tau) (tau - 2) (fun _ ↦ false) g) (bB + n - 2)) := by
    rw [hst (tau - 2) (bB + n - 1) (by omega) (by omega),
      hst (tau - 2) (bB + n - 2) (by omega) (by omega), hlad (tau - 2) (by omega),
      show tau - (tau - 2) = 2 by omega]
    show ((true && g (bB + (n - 1 - 0))) && g (bB + (n - 1 - 1))) = _
    rw [Bool.true_and, show bB + (n - 1 - 0) = bB + n - 1 by omega,
      show bB + (n - 1 - 1) = bB + n - 2 by omega]
  have hconvL : seg cb (1 + (tau - 3)) (fun k ↦ tape (pos + 2 * k))
      (seg (cB + n - tau) (1 + (tau - 3)) (fun _ ↦ false) g) =
      seg cb (tau - 2) (fun k ↦ tape (pos + 2 * k))
        (seg (cB + n - tau) (tau - 2) (fun _ ↦ false) g) := by
    rw [show 1 + (tau - 3) = tau - 2 by omega]
  -- the run: the first release, the loop, the last release
  refine WRun.Is.congr
    (L := tape (pos + 1) = tape pos ∧
      ((∀ kk < tau - 3, tape (pos + 2 + 2 * kk + 1) = tape (pos + 2 + 2 * kk)) ∧
        tape (pos + 2 + 2 * (tau - 3) + 1) = tape (pos + 2 + 2 * (tau - 3))))
    (c := (Real.sqrt 2 / 2 : ℂ) * ((Real.sqrt 2 / 2 : ℂ) ^ (tau - 3) * (Real.sqrt 2 / 2 : ℂ)))
    (f := seg cb (tau - 2 + 1) (fun k ↦ tape (pos + 2 * k))
      (seg (cB + n - tau) (tau - 2 + 1) (fun _ ↦ false) g))
    (n := 2 + (2 * (tau - 3) + 2)) ?_ ?_ (fun _ ↦ ?_) (fun _ ↦ ?_) (by omega)
  · rw [exec_seq]
    refine WRun.Is.bind (ladderRel ae dim tape d _ _ _ cb (cB + n - tau) 0 cb (cB + n - tau)
      (cB + n - tau + 1) (bB + n - tau) (fun k ↦ tape (pos + 2 * k)) g ?_ rfl ?_ rfl (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) ⟨c, g, none, pos⟩ rfl (seg_zero.trans seg_zero).symm rfl (hR 0 (by omega))
      hfirst) (fun _ ↦ ?_)
    · simp [nexpr_eval]
    · intro z
      simp [nexpr_eval, pick3, idxVar]
    rw [exec_seq]
    refine WRun.Is.bind
      (f := seg cb (tau - 2) (fun k ↦ tape (pos + 2 * k))
        (seg (cB + n - tau) (tau - 2) (fun _ ↦ false) g)) ?_ (fun _ ↦ ?_)
    · rw [exec_forRange]
      have hrange : (GExpr.sub (.var "tau") (.lit 2)).eval
          (List.zip ["n", "tau", "cb", "bB", "cB"] [n, tau, cb, bB, cB] ++ env) ae -
          (GExpr.lit 1).eval
            (List.zip ["n", "tau", "cb", "bB", "cB"] [n, tau, cb, bB, cB] ++ env) ae =
          tau - 3 := by
        simp [nexpr_eval]
        omega
      rw [hrange]
      refine (runList_releases tape
        (s := ⟨c * (Real.sqrt 2 / 2 : ℂ), seg cb (0 + 1) (fun k ↦ tape (pos + 2 * k))
          (seg (cB + n - tau) (0 + 1) (fun _ ↦ false) g), none, pos + 2⟩) rfl
        (fun _ ↦ (Real.sqrt 2 / 2 : ℂ)) (fun kk ↦ (Real.sqrt 2 / 2 : ℂ) ^ kk)
        (fun kk ↦ seg cb (1 + kk) (fun k ↦ tape (pos + 2 * k))
          (seg (cB + n - tau) (1 + kk) (fun _ ↦ false) g))
        (pow_zero _) rfl (tau - 3) (fun k _ ↦ pow_succ _ _) (fun kk hkk ↦ ?_)).congr Iff.rfl
        (fun _ ↦ rfl) (fun _ ↦ hconvL) rfl
      beta_reduce
      refine ladderRel ae dim tape d _ _ _ cb (cB + n - tau) (1 + kk) (cb + (1 + kk))
        (cB + n - tau + (1 + kk)) (cB + n - tau + (1 + kk) + 1) (bB + n - tau + (1 + kk))
        (fun k ↦ tape (pos + 2 * k)) g ?_ rfl ?_ rfl (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        ⟨c * (Real.sqrt 2 / 2 : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ kk,
          seg cb (1 + kk) (fun k ↦ tape (pos + 2 * k))
            (seg (cB + n - tau) (1 + kk) (fun _ ↦ false) g), none, pos + 2 + 2 * kk⟩ rfl rfl
        (show tape (pos + 2 * (1 + kk)) = tape (pos + 2 + 2 * kk) from congrArg tape (by omega))
        (hR (1 + kk) (by omega)) (hmid (1 + kk) (by omega) (by omega))
      · simp [nexpr_eval]
      · intro z
        simp [nexpr_eval, pick3, idxVar]
    · refine ladderRel ae dim tape d _ _ _ cb (cB + n - tau) (tau - 2) (cb + tau - 2)
        (cB + n - 2) (bB + n - 1) (bB + n - 2) (fun k ↦ tape (pos + 2 * k)) g ?_ (by omega) ?_
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
        ⟨c * (Real.sqrt 2 / 2 : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ (tau - 3),
          seg cb (tau - 2) (fun k ↦ tape (pos + 2 * k))
            (seg (cB + n - tau) (tau - 2) (fun _ ↦ false) g), none,
          pos + 2 + 2 * (tau - 3)⟩ rfl rfl
        (show tape (pos + 2 * (tau - 2)) = tape (pos + 2 + 2 * (tau - 3)) from
          congrArg tape (by omega))
        (hR (tau - 2) (by omega)) hlast
      · simp [nexpr_eval]
      · intro z
        simp [nexpr_eval, pick3, idxVar]
  · constructor
    · rintro ⟨h0, hl, hlst⟩ k hk
      rcases (by omega : k = 0 ∨ (1 ≤ k ∧ k < tau - 2) ∨ k = tau - 2) with rfl | hk' | rfl
      · exact h0
      · have := hl (k - 1) (by omega)
        rw [show pos + 2 + 2 * (k - 1) = pos + 2 * k by omega] at this
        exact this
      · show tape (pos + 2 * (tau - 2) + 1) = tape (pos + 2 * (tau - 2))
        rw [show pos + 2 * (tau - 2) = pos + 2 + 2 * (tau - 3) by omega]
        exact hlst
    · intro h
      refine ⟨h 0 (by omega), fun kk hkk ↦ ?_, ?_⟩
      · have := h (1 + kk) (by omega)
        rw [show (⟨c, g, none, pos⟩ : WState).pos + 2 * (1 + kk) = pos + 2 + 2 * kk from by
          show pos + 2 * (1 + kk) = _
          omega] at this
        exact this
      · have := h (tau - 2) (by omega)
        rw [show (⟨c, g, none, pos⟩ : WState).pos + 2 * (tau - 2) = pos + 2 + 2 * (tau - 3) from by
          show pos + 2 * (tau - 2) = _
          omega] at this
        exact this
  · rw [show tau - 1 = 1 + (tau - 3) + 1 by omega, pow_add, pow_add, pow_one]
    ring
  · show _ = seg cb (tau - 1) (fun k ↦ tape (pos + 2 * k))
      (seg (cB + n - tau) (tau - 1) (fun _ ↦ false) g)
    rw [show tau - 2 + 1 = tau - 1 by omega]

/-! ## The negation -/

/-- Whether the `tau` bits of `v` below `n` all equal its low bit. -/
def topAll (n tau v : Nat) : Bool := ladd (fun m ↦ !(xor (v.testBit m) (v.testBit 0))) n tau

/-- **The register after `iqModNegAt`**: the complement with the constant `K − 1`, XORed with
`2^n − K` when its top `tau` bits all equal its low bit. -/
def negVal (n kap tau K T : Nat) : Nat :=
  complVal n kap (K - 1) T ^^^
    (if topAll n tau (complVal n kap (K - 1) T) = true then 2 ^ n - K else 0)

/-- The top `tau` bits of `2^n − K` equal its low bit, all set, for an odd `K ≤ 2^(n − tau)`:
the condition of `negAt_run` on the modulus. -/
theorem modulus_top_eq_low {n tau K : Nat} (hn : 1 ≤ n) (hK : K ≤ 2 ^ (n - tau))
    (hodd : K % 2 = 1) :
    ∀ j, n - tau ≤ j → j < n → (2 ^ n - K).testBit j = (2 ^ n - K).testBit 0 := by
  intro j h1 h2
  have hK1 : K - 1 < 2 ^ (n - tau) := by omega
  have hpow : 2 ^ (n - tau) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) h1
  have hjn : 2 ^ j < 2 ^ n := Nat.pow_lt_pow_right (by omega) h2
  have hKn : K - 1 < 2 ^ n := by omega
  have e : 2 ^ n - K = 2 ^ n - (K - 1 + 1) := by omega
  rw [e, Nat.testBit_two_pow_sub_succ hKn, Nat.testBit_two_pow_sub_succ hKn,
    Nat.testBit_lt_two_pow (by omega : K - 1 < 2 ^ j), Nat.testBit_zero]
  simp [h2]
  omega

theorem eqLow_inv (a b : Bool) : (!(xor (!(xor a b)) b)) = a := by
  cases a <;> cases b <;> rfl

theorem xor_cancel_right (a b c : Bool) : xor (xor a c) (xor b c) = xor a b := by
  cases a <;> cases b <;> cases c <;> rfl

set_option maxHeartbeats 4000000 in
/-- **`iqModNegAt(n, kap, tau, K, cb, aB, bB, cB)` on words**, called on the caller's wires.
The register `T` on `[bB, bB + n)` becomes `negVal n kap tau K T`; the carries are clear before
and after and the `kap + tau − 2` records hold the outcomes of the complement and of the
ladder's release.  When the top `tau` bits of `2^n − K` equal its low bit, the XOR keeps the
ladder's condition, every release finds the AND of its operands, and the coefficient is
`(√2/2)^(kap + tau − 2)`: no sign. -/
theorem negAt_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n kap tau K cb aB bB cB : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, kap, tau, K, cb, aB, bB, cB])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hkap : 2 ≤ kap) (hkn : 2 * kap ≤ n)
    (htau : 3 ≤ tau) (htn : tau + 1 ≤ n) (hb : bB + n ≤ dim) (hc : cB + n ≤ dim)
    (hr : cb + (kap + tau - 2) ≤ dim) (hbc : bB + n ≤ cB ∨ cB + n ≤ bB)
    (hbr : bB + n ≤ cb ∨ cb + (kap + tau - 2) ≤ bB)
    (hcr : cB + n ≤ cb ∨ cb + (kap + tau - 2) ≤ cB)
    (hP : ∀ j, n - tau ≤ j → j < n → (2 ^ n - K).testBit j = (2 ^ n - K).testBit 0) (T : Nat)
    (s : WState) (hs : s.pend = none) (hT : ∀ i < n, s.word (bB + i) = T.testBit i)
    (hC : ∀ j < n, s.word (cB + j) = false)
    (hR : ∀ k < kap + tau - 2, s.word (cb + k) = false) :
    (exec iqGadgets ae dim true tape (d + 6) (.call "iqModNegAt" args (.gen x)) env W s).Is s
      ((∀ k < kap - 1, tape (s.pos + 2 * k + 1) = tape (s.pos + 2 * k)) ∧
        ∀ k < tau - 1, tape (s.pos + 2 * (kap - 1) + 2 * k + 1) =
          tape (s.pos + 2 * (kap - 1) + 2 * k))
      ((Real.sqrt 2 / 2 : ℂ) ^ (kap + tau - 2))
      (seg (cb + kap - 1) (tau - 1) (fun k ↦ tape (s.pos + 2 * (kap - 1) + 2 * k))
        (seg cb (kap - 1) (fun k ↦ tape (s.pos + 2 * k))
          (seg bB n (negVal n kap tau K T).testBit s.word)))
      (2 * (kap - 1) + 2 * (tau - 1)) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqModNegAt" = some d0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (d + 5) env W s hd0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  simp only at hT hC hR
  have hC' : ∀ u, cB ≤ u → u < cB + n → g u = false := fun u h1 h2 ↦ by
    have := hC (u - cB) (by omega)
    rwa [show cB + (u - cB) = u by omega] at this
  have lay1 : ComplLay n kap bB cB cb dim :=
    ⟨hb, by omega, by omega, by omega, by omega, by omega⟩
  -- the values
  obtain ⟨v, hv⟩ : ∃ v : Nat, v = complVal n kap (K - 1) T := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Nat → Bool, E = fun m ↦ !(xor (v.testBit m) (v.testBit 0)) := ⟨_, rfl⟩
  have hEu : ∀ m, E m = !(xor (v.testBit m) (v.testBit 0)) := fun m ↦ by rw [hE]
  obtain ⟨A, hA⟩ : ∃ A : Bool, A = ladd E n tau := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v' : Nat, v' = v ^^^ (if A = true then 2 ^ n - K else 0) := ⟨_, rfl⟩
  have hneg : negVal n kap tau K T = v' := by
    rw [hv', hA, hE, hv]
    rfl
  have bv' : ∀ k, v'.testBit k = xor (v.testBit k) (A && (2 ^ n - K).testBit k) := fun k ↦ by
    rw [hv', Nat.testBit_xor]
    cases A <;> simp
  obtain ⟨E', hE'⟩ : ∃ E' : Nat → Bool, E' = fun m ↦ !(xor (v'.testBit m) (v'.testBit 0)) :=
    ⟨_, rfl⟩
  have hE'u : ∀ m, E' m = !(xor (v'.testBit m) (v'.testBit 0)) := fun m ↦ by rw [hE']
  have hEE : ∀ m, n - tau ≤ m → m < n → E' m = E m := fun m h1 h2 ↦ by
    rw [hE'u, hEu, bv' m, bv' 0, hP m h1 h2, xor_cancel_right]
  -- the words between the calls
  obtain ⟨g1, hg1⟩ : ∃ g1 : Word, g1 = seg cb (kap - 1) (fun k ↦ tape (pos + 2 * k))
      (seg bB n v.testBit g) := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g2 : Word, g2 = seg (bB + n - tau) tau (fun j ↦ E (n - tau + j)) g1 :=
    ⟨_, rfl⟩
  obtain ⟨g3, hg3⟩ : ∃ g3 : Word, g3 = seg (cB + n - tau) (tau - 1)
      (fun j ↦ ladd E n (tau - j)) g2 := ⟨_, rfl⟩
  obtain ⟨g4, hg4⟩ : ∃ g4 : Word, g4 = seg (cB + n - tau) (tau - 1)
      (fun j ↦ ladd E n (tau - j)) g1 := ⟨_, rfl⟩
  obtain ⟨g5, hg5⟩ : ∃ g5 : Word, g5 = seg bB n v'.testBit g4 := ⟨_, rfl⟩
  obtain ⟨g6, hg6⟩ : ∃ g6 : Word, g6 = seg (bB + n - tau) tau (fun j ↦ E' (n - tau + j)) g5 :=
    ⟨_, rfl⟩
  obtain ⟨g7, hg7⟩ : ∃ g7 : Word, g7 = seg (cb + kap - 1) (tau - 1)
      (fun k ↦ tape (pos + 2 * (kap - 1) + 2 * k))
      (seg (bB + n - tau) tau (fun j ↦ E' (n - tau + j)) (seg bB n v'.testBit g1)) := ⟨_, rfl⟩
  -- the complement
  have conv1 : seg cb (kap - 1) (fun k ↦ tape (pos + 2 * k))
      (seg bB n (complVal n kap (K - 1) T).testBit g) = g1 := by rw [hg1, hv]
  have r1 : ∀ i < n, g1 (bB + i) = v.testBit i := fun i hi ↦ by seg_read [hg1]
  have r1low : g1 bB = v.testBit 0 := r1 0 (by omega)
  -- the top bits compared
  have conv2 : seg (bB + n - tau) tau (fun j ↦ !(xor (g1 (bB + n - tau + j)) (g1 bB))) g1 =
      g2 := by
    rw [hg2]
    exact seg_congr fun j hj ↦ by
      rw [show bB + n - tau + j = bB + (n - tau + j) by omega, r1 _ (by omega), r1low, hEu]
  have r2top : ∀ m, n - tau ≤ m → m < n → g2 (bB + m) = E m := fun m h1 h2 ↦ by
    seg_read [hg2]
    congr 1
    omega
  have hclr2 : ∀ j < tau - 1, g2 (cB + n - tau + j) = false := fun j hj ↦ by
    seg_read [hg2, hg1]
    exact hC' _ (by omega) (by omega)
  -- the ladder
  have conv3 : seg (cB + n - tau) (tau - 1)
      (fun j ↦ ladd (fun m ↦ g2 (bB + m)) n (tau - j)) g2 = g3 := by
    rw [hg3]
    exact seg_congr fun j hj ↦ ladd_congr _ fun i hi ↦ r2top (n - 1 - i) (by omega) (by omega)
  have r3top : ∀ u, bB + n - tau ≤ u → u < bB + n → g3 u = E (u - bB) := fun u h1 h2 ↦ by
    seg_read [hg3, hg2]
    congr 1
    omega
  have r3low0 : g3 (bB + 0) = v.testBit 0 := by seg_read [hg3, hg2, hg1]
  have r3low : g3 bB = v.testBit 0 := r3low0
  -- the top bits restored
  have conv4 : seg (bB + n - tau) tau (fun j ↦ !(xor (g3 (bB + n - tau + j)) (g3 bB))) g3 =
      g4 := by
    funext u
    by_cases hu : bB + n - tau ≤ u ∧ u < bB + n
    · rw [seg_in hu.1 (by omega), show bB + n - tau + (u - (bB + n - tau)) = u by omega,
        r3top u hu.1 hu.2, r3low, hEu, eqLow_inv]
      seg_read [hg4, hg1]
    · have hu' : u < bB + n - tau ∨ bB + n - tau + tau ≤ u := by omega
      have hu2 : ¬ (bB + n - tau ≤ u ∧ u < bB + n - tau + tau) := by omega
      rw [seg_out hu', hg3, hg4, hg2]
      simp only [seg, hu2, ite_false]
  have r4reg : ∀ k < n, g4 (bB + k) = v.testBit k := fun k hk ↦ by seg_read [hg4, hg1]
  have r4ctl0 : g4 (cB + n - tau + 0) = A := by
    seg_read [hg4, Nat.sub_zero]
    exact hA.symm
  have r4ctl : g4 (cB + n - tau) = A := r4ctl0
  -- the modulus under the ladder's condition
  have conv5 : wr (fun k ↦ bB + k)
      (fun k ↦ xor (g4 (bB + k)) (g4 (cB + n - tau) && (2 ^ n - K).testBit k)) n g4 = g5 := by
    rw [wr_seg, hg5]
    exact seg_congr fun k hk ↦ by
      rw [r4reg k hk, r4ctl, bv']
  have r5 : ∀ i < n, g5 (bB + i) = v'.testBit i := fun i hi ↦ by seg_read [hg5]
  have r5low : g5 bB = v'.testBit 0 := r5 0 (by omega)
  have conv6 : seg (bB + n - tau) tau (fun j ↦ !(xor (g5 (bB + n - tau + j)) (g5 bB))) g5 =
      g6 := by
    rw [hg6]
    exact seg_congr fun j hj ↦ by
      rw [show bB + n - tau + j = bB + (n - tau + j) by omega, r5 _ (by omega), r5low, hE'u]
  -- the ladder released
  have r6top : ∀ m, n - tau ≤ m → m < n → g6 (bB + m) = E' m := fun m h1 h2 ↦ by
    seg_read [hg6]
    congr 1
    omega
  have hlad6 : ∀ j < tau - 1,
      g6 (cB + n - tau + j) = ladd (fun m ↦ g6 (bB + m)) n (tau - j) := fun j hj ↦ by
    have h1 : g6 (cB + n - tau + j) = ladd E n (tau - j) := by seg_read [hg6, hg5, hg4]
    rw [h1]
    exact (ladd_congr _ fun i hi ↦
      (r6top (n - 1 - i) (by omega) (by omega)).trans (hEE _ (by omega) (by omega))).symm
  have hR6 : ∀ k < tau - 1, g6 (cb + kap - 1 + k) = false := fun k hk ↦ by
    seg_read [hg6, hg5, hg4, hg1]
    rw [show cb + kap - 1 + k = cb + (kap - 1 + k) by omega]
    exact hR _ (by omega)
  have conv7 : seg (cb + kap - 1) (tau - 1) (fun k ↦ tape (pos + 2 * (kap - 1) + 2 * k))
      (seg (cB + n - tau) (tau - 1) (fun _ ↦ false) g6) = g7 := by
    rw [hg7]
    funext u
    have hcase : (cb + kap - 1 ≤ u ∧ u < cb + kap - 1 + (tau - 1)) ∨
        (cB + n - tau ≤ u ∧ u < cB + n - tau + (tau - 1)) ∨
        (bB ≤ u ∧ u < bB + n) ∨ (¬ (cb + kap - 1 ≤ u ∧ u < cb + kap - 1 + (tau - 1)) ∧
          ¬ (cB + n - tau ≤ u ∧ u < cB + n - tau + (tau - 1)) ∧ ¬ (bB ≤ u ∧ u < bB + n)) := by
      omega
    rcases hcase with hu | hu | hu | hu
    · seg_read []
    · seg_read [hg1]
      exact (hC' u (by omega) (by omega)).symm
    · by_cases hut : bB + n - tau ≤ u
      · seg_read [hg6]
      · seg_read [hg6, hg5]
    · seg_read [hg6, hg5, hg4]
  have r7top : ∀ u, bB + n - tau ≤ u → u < bB + n → g7 u = E' (u - bB) := fun u h1 h2 ↦ by
    seg_read [hg7]
    congr 1
    omega
  have r7low0 : g7 (bB + 0) = v'.testBit 0 := by seg_read [hg7]
  have r7low : g7 bB = v'.testBit 0 := r7low0
  -- the top bits restored
  have conv8 : seg (bB + n - tau) tau (fun j ↦ !(xor (g7 (bB + n - tau + j)) (g7 bB))) g7 =
      seg (cb + kap - 1) (tau - 1) (fun k ↦ tape (pos + 2 * (kap - 1) + 2 * k))
        (seg cb (kap - 1) (fun k ↦ tape (pos + 2 * k)) (seg bB n v'.testBit g)) := by
    funext u
    by_cases hu : bB + n - tau ≤ u ∧ u < bB + n
    · rw [seg_in hu.1 (by omega), show bB + n - tau + (u - (bB + n - tau)) = u by omega,
        r7top u hu.1 hu.2, r7low, hE'u, eqLow_inv]
      seg_read []
    · have hu' : u < bB + n - tau ∨ bB + n - tau + tau ≤ u := by omega
      rw [seg_out hu']
      have hcase : (cb + kap - 1 ≤ u ∧ u < cb + kap - 1 + (tau - 1)) ∨
          (cb ≤ u ∧ u < cb + (kap - 1)) ∨ (bB ≤ u ∧ u < bB + n - tau) ∨
          (¬ (cb ≤ u ∧ u < cb + (kap + tau - 2)) ∧ ¬ (bB ≤ u ∧ u < bB + n)) := by omega
      rcases hcase with hw | hw | hw | hw
      · seg_read [hg7]
      · seg_read [hg7, hg1]
      · seg_read [hg7]
      · seg_read [hg7, hg1]
  -- the run, call by call
  refine WRun.Is.congr
    (L := (∀ k < kap - 1, tape (pos + 2 * k + 1) = tape (pos + 2 * k)) ∧
      ∀ k < tau - 1, tape (pos + 2 * (kap - 1) + 2 * k + 1) =
        tape (pos + 2 * (kap - 1) + 2 * k))
    (c := (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1) * (Real.sqrt 2 / 2 : ℂ) ^ (tau - 1))
    (f := seg (cb + kap - 1) (tau - 1) (fun k ↦ tape (pos + 2 * (kap - 1) + 2 * k))
      (seg cb (kap - 1) (fun k ↦ tape (pos + 2 * k)) (seg bB n v'.testBit g)))
    (n := 2 * (kap - 1) + 2 * (tau - 1)) ?_ Iff.rfl (fun _ ↦ ?_) (fun _ ↦ ?_) rfl
  · rw [exec_seq]
    refine WRun.Is.bind ((complAt_run ae dim tape d _ (fun u ↦ u) _ _ n kap (K - 1) cb bB cB ?_
      ?_ hkap (by omega) lay1 T ⟨c, g, none, pos⟩ rfl hT (fun j hj ↦ hC j (by omega))
      (fun k hk ↦ hR k (by omega))).congr Iff.rfl (fun _ ↦ rfl) (fun _ ↦ conv1) rfl)
      (fun _ ↦ ?_)
    · simp [nexpr_eval]
    · exact fun u ↦ idxVar_eval ae u _
    rw [exec_seq]
    refine WRun.Is.after_word ((topEqLow_run ae dim tape (d + 3) _ (fun u ↦ u) _ _ n tau bB ?_
      ?_ htn hb ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1), g1, none, pos + 2 * (kap - 1)⟩ rfl).trans
      (congrArg (fun G ↦ WRun.st (WState.setWord
        ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1), g1, none, pos + 2 * (kap - 1)⟩ G)) conv2)) ?_
    · simp [nexpr_eval]
    · exact fun u ↦ idxVar_eval ae u _
    rw [exec_seq]
    refine WRun.Is.after_word ((andLadder_run ae dim tape (d + 3) _ (fun u ↦ u) _ _ n tau bB cB
      ?_ ?_ (by omega) (by omega) hb hc hbc
      ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1), g2, none, pos + 2 * (kap - 1)⟩ rfl hclr2).trans
      (congrArg (fun G ↦ WRun.st (WState.setWord
        ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1), g2, none, pos + 2 * (kap - 1)⟩ G)) conv3)) ?_
    · simp [nexpr_eval]
    · exact fun u ↦ idxVar_eval ae u _
    rw [exec_seq]
    refine WRun.Is.after_word ((topEqLow_run ae dim tape (d + 3) _ (fun u ↦ u) _ _ n tau bB ?_
      ?_ htn hb ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1), g3, none, pos + 2 * (kap - 1)⟩ rfl).trans
      (congrArg (fun G ↦ WRun.st (WState.setWord
        ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1), g3, none, pos + 2 * (kap - 1)⟩ G)) conv4)) ?_
    · simp [nexpr_eval]
    · exact fun u ↦ idxVar_eval ae u _
    rw [exec_seq]
    refine WRun.Is.after_word ((cxConst_run ae dim tape (d + 3) _ (fun u ↦ u) _ _ (cB + n - tau)
      bB 1 n (2 ^ n - K) ?_ (fun u ↦ u) ?_ (cB + n - tau) rfl (fun k ↦ bB + k) ?_ ?_ ?_ ?_ ?_
      ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1), g4, none, pos + 2 * (kap - 1)⟩ rfl).trans
      (congrArg (fun G ↦ WRun.st (WState.setWord
        ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1), g4, none, pos + 2 * (kap - 1)⟩ G)) conv5)) ?_
    · simp [nexpr_eval]
    · exact funext fun u ↦ (idxVar_eval ae u _).symm
    · intro k _
      show bB + 1 * k = bB + k
      rw [Nat.one_mul]
    · exact fun i j _ _ e ↦ Nat.add_left_cancel e
    · intro k hk
      show bB + k < dim
      omega
    · omega
    · intro k hk
      show cB + n - tau ≠ bB + k
      omega
    rw [exec_seq]
    refine WRun.Is.after_word ((topEqLow_run ae dim tape (d + 3) _ (fun u ↦ u) _ _ n tau bB ?_
      ?_ htn hb ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1), g5, none, pos + 2 * (kap - 1)⟩ rfl).trans
      (congrArg (fun G ↦ WRun.st (WState.setWord
        ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1), g5, none, pos + 2 * (kap - 1)⟩ G)) conv6)) ?_
    · simp [nexpr_eval]
    · exact fun u ↦ idxVar_eval ae u _
    rw [exec_seq]
    refine WRun.Is.then_word ((andLadderRelease_run ae dim tape (d + 2) _ (fun u ↦ u) _ _ n tau
      (cb + kap - 1) bB cB ?_ ?_ htau (by omega) hb hc (by omega) hbc (by omega) (by omega)
      ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1), g6, none, pos + 2 * (kap - 1)⟩ rfl hlad6 hR6).congr
      Iff.rfl (fun _ ↦ rfl) (fun _ ↦ conv7) rfl)
      ((topEqLow_run ae dim tape (d + 3) _ (fun u ↦ u) _ _ n tau bB ?_ ?_ htn hb
        ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1) * (Real.sqrt 2 / 2 : ℂ) ^ (tau - 1), g7, none,
          pos + 2 * (kap - 1) + 2 * (tau - 1)⟩ rfl).trans
        (congrArg (fun G ↦ WRun.st (WState.setWord
          ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1) * (Real.sqrt 2 / 2 : ℂ) ^ (tau - 1), g7, none,
            pos + 2 * (kap - 1) + 2 * (tau - 1)⟩ G)) conv8))
    · simp [nexpr_eval]
    · exact fun u ↦ idxVar_eval ae u _
    · simp [nexpr_eval]
    · exact fun u ↦ idxVar_eval ae u _
  · rw [← pow_add, show kap - 1 + (tau - 1) = kap + tau - 2 by omega]
  · show _ = seg (cb + kap - 1) (tau - 1) (fun k ↦ tape (pos + 2 * (kap - 1) + 2 * k))
      (seg cb (kap - 1) (fun k ↦ tape (pos + 2 * k))
        (seg bB n (negVal n kap tau K T).testBit g))
    rw [hneg]

#verify_clean topEqLow_run
#verify_clean andLadder_run
#verify_clean ladderRel
#verify_clean andLadderRelease_run
#verify_clean modulus_top_eq_low
#verify_clean negAt_run

end FormalRV.Audit.IonQ.Compilation.Run
