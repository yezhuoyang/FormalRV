import FormalRV.Audit.IonQ.Semantic.Compilation.Run.Adder

/-!
# The run of the measured comparison on words

`iqMbuLT(d, cb)` releases a wire that holds a carry `h` by measurement, and repairs the sign the
measurement leaves by a comparison of two `d`-bit registers: the wire is measured in the `X`
basis, the carry of `a + ¬b` is computed into it again by the adder's forward sweep, a `Z` under
the record gives the sign of that carry, and `iqCmpReverse` undoes the sweep, each of its
carries released by measurement.

* `pick3`: the placement of `iqAndRelease` on three wires.
* `notB_run`: the loop that complements the target register.
* `cmpRelease`: the release of a comparator's carry, which holds `a ∧ b`
  (`Labels.fwd_release`): the coefficient is `√2/2`.
* `cmpReverse_run`: **`iqCmpReverse(d, cb)`**: from the forward sweep's last stage to the
  operands, the carries clear, the outcomes in the `d` records, the coefficient `(√2/2)^d`.
* `mbuLT_run`: **`iqMbuLT(d, cb)`**: the wire is left clear and the registers as they were, the
  outcomes in the `d + 1` records, and the coefficient is `(√2/2)^(d + 1)` with the sign
  `(−1)^(o ∧ (h ⊕ κ))`, `κ` the carry out of `a + ¬b`: no sign when the released carry is the
  comparison.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation.Run

open FormalRV.Framework FormalRV.Shor.Program.GateLang
open FormalRV.Descent.Passes.GroundExec
open FormalRV.QParamSpec.Hoare (Word)
open FormalRV.Audit.IonQ.Semantic.Bindings (iqGadgets)
open FormalRV.Audit.Shared.MeasAdder
open FormalRV.Examples.MeasAdder.Spec (cxA ccxA)
open FormalRV.QParamSpec.BasisCarryTree (carryAtB carryAtB_zero)

variable (ae : ArrEnv) (dim : Nat) (tape : Nat → Bool)

/-- The placement `pick3(a, b, c)` of `IonQ.prog`: three wires. -/
def pick3 (a b c z : Nat) : Nat := (1 - z) * a + z % 2 * b + z / 2 * c

theorem pick3_zero (a b c : Nat) : pick3 a b c 0 = a := by simp [pick3]

theorem pick3_one (a b c : Nat) : pick3 a b c 1 = b := by simp [pick3]

theorem pick3_two (a b c : Nat) : pick3 a b c 2 = c := by simp [pick3]

/-! ## The complement of the target -/

/-- A register's first `m` values complemented. -/
def notTo (b : Nat → Bool) (m : Nat) : Nat → Bool := fun i ↦ if i < m then !b i else b i

theorem notTo_zero (b : Nat → Bool) : notTo b 0 = b := by
  funext i
  simp [notTo]

theorem notTo_step (b : Nat → Bool) (m : Nat) :
    update (notTo b m) m (!notTo b m m) = notTo b (m + 1) := by
  funext i
  by_cases h : i = m
  · subst h
    simp [update, notTo]
  · simp only [update, h, ite_false, notTo]
    split_ifs <;> first | rfl | omega

/-- **The loop that complements the target register**: `X` on the wire `3·i + 1`, `i < d`. -/
theorem notB_run {V : Nat → Nat} {n m : Nat} (hr : Rails V n m dim) (f a b c : Word) (d : Nat)
    (env : VarEnv) (hn : (GExpr.var "d").eval env ae = n) (s : WState) (hs : s.pend = none)
    (hw : s.word = lab3 (wA V) (wB V) (wC V) n m f a b c) :
    exec iqGadgets ae dim true tape (d + 1)
        (.forRange "i" (.lit 0) (.var "d") (.X (.add (.mul (.lit 3) (.var "i")) (.lit 1)))) env V
        s =
      .st (s.setWord (lab3 (wA V) (wB V) (wC V) n m f a (notTo b n) c)) := by
  rw [exec_forRange, hn, show (GExpr.lit 0).eval env ae = 0 from rfl, Nat.sub_zero]
  refine (runList_word (s := s)
    (e := fun k ↦ exec iqGadgets ae dim true tape (d + 1)
      (.X (.add (.mul (.lit 3) (.var "i")) (.lit 1))) (("i", 0 + k) :: env) V)
    (g := fun k ↦ lab3 (wA V) (wB V) (wC V) n m f a (notTo b k) c) n
    (fun k hk s' hs' hw' ↦ ?_) hs (by
      show _ = lab3 (wA V) (wB V) (wC V) n m f a (notTo b 0) c
      rw [hw, notTo_zero])).trans rfl
  beta_reduce at hw' ⊢
  have e1 : (GExpr.add (.mul (.lit 3) (.var "i")) (.lit 1)).eval (("i", 0 + k) :: env) ae =
      3 * k + 1 := by
    simp [nexpr_eval]
  rw [exec_X iqGadgets ae dim true tape d _ V hs' _ (by rw [e1]; exact hr.bLt k hk), e1, hw']
  refine congrArg (fun g ↦ WRun.st (s'.setWord g)) ?_
  show update (lab3 (wA V) (wB V) (wC V) n m f a (notTo b k) c) (wB V k)
    (!lab3 (wA V) (wB V) (wC V) n m f a (notTo b k) c (wB V k)) = _
  rw [lab3_b hr.sep hk, upd3_b hr.sep hk, notTo_step]

/-! ## The comparator's reverse sweep -/

/-- The forward labels at the top stage read the registers below `n` only. -/
theorem fwd3_top {A B C : Nat → Nat} {n m : Nat} (X Y : Nat) (f c : Nat → Bool) :
    lab3 A B C n m f (sA X Y (n + 1)) (sB X Y (n + 1)) c =
      lab3 A B C n m f (sA X Y n) (sB X Y n) c :=
  lab3_congr (fun i hi ↦ by rw [sA_lt (by omega), sA_lt hi])
    (fun i hi ↦ by rw [sB_lt (by omega), sB_lt hi]) (fun _ _ ↦ rfl)

/-- **The release of a comparator's carry**, at bit `j`, into the record wire `r`.  The carry
holds the AND of its two operand wires, so the release leaves no sign. -/
theorem cmpRelease {V : Nat → Nat} {d : Nat} (hr : Rails V d d dim) (j : Nat) (hj : j < d)
    (r : Nat) (hrl : r < dim) (hra : ∀ i < d, wA V i ≠ r) (hrb : ∀ i < d, wB V i ≠ r)
    (hrc : ∀ i < d, wC V i ≠ r) (dp : Nat) (env : VarEnv) (args : List GExpr) (x : GExpr)
    (hargs : args.map (fun e ↦ e.eval env ae) = [r])
    (hx : ∀ w, x.eval ((idxVar, w) :: env) ae = pick3 (3 * j) (3 * j + 1) (3 * j + 2) w)
    (X Y : Nat) (f' : Word) (s : WState) (hs : s.pend = none)
    (hword : s.word = lab3 (wA V) (wB V) (wC V) d d f' (sA X Y (j + 1)) (sB X Y (j + 1))
      (update (sC X Y (j + 1)) j (xor (carryAtB X Y (j + 1)) (carryAtB X Y j))))
    (hrec : f' r = false) :
    (exec iqGadgets ae dim true tape (dp + 2) (.call "iqAndRelease" args (.gen x)) env V s).Is s
      (tape (s.pos + 1) = tape s.pos) (Real.sqrt 2 / 2 : ℂ)
      (lab3 (wA V) (wB V) (wC V) d d (update f' r (tape s.pos)) (sA X Y (j + 1))
        (sB X Y (j + 1)) (sC X Y j)) 2 := by
  obtain ⟨V', hV'⟩ : ∃ V' : Nat → Nat, V' = fun w ↦ V (x.eval ((idxVar, w) :: env) ae) :=
    ⟨_, rfl⟩
  have hv0 : V' 0 = wA V j := by
    rw [hV']
    show V (x.eval _ ae) = _
    rw [hx, pick3_zero]
  have hv1 : V' 1 = wB V j := by
    rw [hV']
    show V (x.eval _ ae) = _
    rw [hx, pick3_one]
  have hv2 : V' 2 = wC V j := by
    rw [hV']
    show V (x.eval _ ae) = _
    rw [hx, pick3_two]
  have hsr : s.word r = false := by
    rw [hword, lab3_off (fun i hi ↦ (hra i hi).symm) (fun i hi ↦ (hrb i hi).symm)
      (fun i hi ↦ (hrc i hi).symm)]
    exact hrec
  have cell := andRelease_run ae dim tape dp env V args x r hargs V' hV'
    (by rw [hv0]; exact hr.aLt j hj) (by rw [hv1]; exact hr.bLt j hj)
    (by rw [hv2]; exact hr.cLt j hj) (by rw [hv0, hv1]; exact hr.sep.ab j j hj hj)
    (by rw [hv0, hv2]; exact hr.sep.ac j j hj hj) (by rw [hv1, hv2]; exact hr.sep.bc j j hj hj)
    hrl (by rw [hv0]; exact hra j hj) (by rw [hv1]; exact hrb j hj)
    (by rw [hv2]; exact hrc j hj) s hs hsr
  rw [hv0, hv1, hv2] at cell
  refine cell.congr Iff.rfl (fun _ ↦ ?_) (fun _ ↦ ?_) rfl
  · rw [hword, lab3_c hr.sep hj, lab3_a hr.sep hj, lab3_b hr.sep hj, update_eq,
      fwd_release (X := X) (Y := Y) (Nat.lt_succ_self j)]
    simp
  · rw [hword, upd3_c hr.sep hj, upd3_off (fun i hi ↦ (hra i hi).symm)
      (fun i hi ↦ (hrb i hi).symm) (fun i hi ↦ (hrc i hi).symm), update_idem, sC_drop]

/-- The first carry cell of the forward sweep holds the carry of bit `0`. -/
theorem sC_one_self (X Y : Nat) :
    update (sC X Y 1) 0 (xor (carryAtB X Y 1) (carryAtB X Y 0)) = sC X Y 1 := by
  rw [carryAtB_zero, Bool.xor_false]
  funext i
  by_cases h : i = 0
  · subst h
    rw [update_eq, sC_lt Nat.zero_lt_one]
  · rw [update_neq _ _ _ _ h]

set_option maxHeartbeats 2000000 in
/-- **`iqCmpReverse(d, cb)` on words**, under any placement: the forward sweep undone.  From the
sweep's last stage (the carries of `X + Y` on the `d` carry wires, each spread into the next
bit), every carry is released by measurement into its record; the operands are left as they
were, the carries clear, and the coefficient is `(√2/2)^d`. -/
theorem cmpReverse_run {V : Nat → Nat} {d : Nat} (hr : Rails V d d dim) (hd : 2 ≤ d) (cb : Nat)
    (hrc : RecsOff V d d cb d dim) (X Y : Nat) (f : Word) (dp : Nat) (env : VarEnv)
    (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (hargs : args.map (fun e ↦ e.eval env ae) = [d, cb])
    (hV : V = fun w ↦ W (x.eval ((idxVar, w) :: env) ae)) (s : WState) (hs : s.pend = none)
    (hw : s.word = fwd3 (wA V) (wB V) (wC V) d d X Y f d d d)
    (hclr : ∀ k < d, f (cb + k) = false) :
    (exec iqGadgets ae dim true tape (dp + 3) (.call "iqCmpReverse" args (.gen x)) env W s).Is s
      (∀ k < d, tape (s.pos + 2 * k + 1) = tape (s.pos + 2 * k))
      ((Real.sqrt 2 / 2 : ℂ) ^ d)
      (fwd3 (wA V) (wB V) (wC V) d d X Y
        (wr (fun k ↦ cb + k) (fun k ↦ tape (s.pos + 2 * k)) d f) 1 1 0)
      (2 * d) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqCmpReverse" = some d0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (dp + 2) env W s hd0 (by decide) args x (Or.inl rfl),
    ← hV]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  obtain ⟨c, f0, p, pos⟩ := s
  cases hs
  simp only at hw
  subst hw
  rw [exec_forRange]
  have hrange : (GExpr.var "d").eval (List.zip ["d", "cb"] [d, cb] ++ env) ae -
      (GExpr.lit 0).eval (List.zip ["d", "cb"] [d, cb] ++ env) ae = d := by
    simp [nexpr_eval]
  rw [hrange]
  have hg0 : lab3 (wA V) (wB V) (wC V) d d
      (wr (fun j ↦ cb + j) (fun j ↦ tape (pos + 2 * j)) 0 f)
      (sA X Y (d - 0 + 1)) (sB X Y (d - 0 + 1)) (sC X Y (d - 0)) =
      fwd3 (wA V) (wB V) (wC V) d d X Y f d d d := by
    rw [Nat.sub_zero, fwd3_top]
    rfl
  have hword : lab3 (wA V) (wB V) (wC V) d d
      (wr (fun j ↦ cb + j) (fun j ↦ tape (pos + 2 * j)) d f)
      (sA X Y (d - d + 1)) (sB X Y (d - d + 1)) (sC X Y (d - d)) =
      fwd3 (wA V) (wB V) (wC V) d d X Y
        (wr (fun j ↦ cb + j) (fun j ↦ tape (pos + 2 * j)) d f) 1 1 0 := by
    rw [Nat.sub_self]
    rfl
  refine WRun.Is.of_eq rfl ((runList_releases tape
    (s := ⟨c, fwd3 (wA V) (wB V) (wC V) d d X Y f d d d, none, pos⟩) rfl
    (fun _ ↦ (Real.sqrt 2 / 2 : ℂ)) (fun k ↦ (Real.sqrt 2 / 2 : ℂ) ^ k)
    (fun k ↦ lab3 (wA V) (wB V) (wC V) d d
      (wr (fun j ↦ cb + j) (fun j ↦ tape (pos + 2 * j)) k f)
      (sA X Y (d - k + 1)) (sB X Y (d - k + 1)) (sC X Y (d - k)))
    (pow_zero _) hg0 d (fun k _ ↦ pow_succ _ _) (fun k hk ↦ ?_)).congr Iff.rfl (fun _ ↦ rfl)
      (fun _ ↦ hword) rfl)
  -- one cell: bit `d − 1 − k`, record `cb + k`
  have hjd : d - 1 - k < d := by omega
  have hrl : cb + k < dim := by have := hrc.lt; omega
  have hrecf : wr (fun j ↦ cb + j) (fun j ↦ tape (pos + 2 * j)) k f (cb + k) = false := by
    rw [wr_off k (fun j hj ↦ by omega)]
    exact hclr k hk
  -- the expressions of the cell, at the bound formals
  have e_c : (GExpr.add (.mul (.lit 3) (.sub (.sub (.var "d") (.lit 1)) (.var "k"))) (.lit 2)).eval
      (("k", (GExpr.lit 0).eval (List.zip ["d", "cb"] [d, cb] ++ env) ae + k) ::
        (List.zip ["d", "cb"] [d, cb] ++ env)) ae = 3 * (d - 1 - k) + 2 := by
    simp [nexpr_eval]
  have e_b1 : (GExpr.add (.mul (.lit 3) (.sub (.var "d") (.var "k"))) (.lit 1)).eval
      (("k", (GExpr.lit 0).eval (List.zip ["d", "cb"] [d, cb] ++ env) ae + k) ::
        (List.zip ["d", "cb"] [d, cb] ++ env)) ae = 3 * (d - 1 - k + 1) + 1 := by
    simp [nexpr_eval]
    omega
  have e_a1 : (GExpr.mul (.lit 3) (.sub (.var "d") (.var "k"))).eval
      (("k", (GExpr.lit 0).eval (List.zip ["d", "cb"] [d, cb] ++ env) ae + k) ::
        (List.zip ["d", "cb"] [d, cb] ++ env)) ae = 3 * (d - 1 - k + 1) := by
    simp [nexpr_eval]
    omega
  have e_cp : (GExpr.add (.mul (.lit 3) (.sub (.sub (.var "d") (.lit 2)) (.var "k"))) (.lit 2)).eval
      (("k", (GExpr.lit 0).eval (List.zip ["d", "cb"] [d, cb] ++ env) ae + k) ::
        (List.zip ["d", "cb"] [d, cb] ++ env)) ae = 3 * (d - 1 - k - 1) + 2 := by
    simp [nexpr_eval]
    omega
  have e2 : (GExpr.lit 2).eval
      (("k", (GExpr.lit 0).eval (List.zip ["d", "cb"] [d, cb] ++ env) ae + k) ::
        (List.zip ["d", "cb"] [d, cb] ++ env)) ae = 2 := rfl
  have e3 : (GExpr.lit 3).eval
      (("k", (GExpr.lit 0).eval (List.zip ["d", "cb"] [d, cb] ++ env) ae + k) ::
        (List.zip ["d", "cb"] [d, cb] ++ env)) ae = 3 := rfl
  have e4 : (GExpr.lit 4).eval
      (("k", (GExpr.lit 0).eval (List.zip ["d", "cb"] [d, cb] ++ env) ae + k) ::
        (List.zip ["d", "cb"] [d, cb] ++ env)) ae = 4 := rfl
  have p1 : (GPred.nonzero (.sub (.sub (.var "d") (.lit 1)) (.var "k"))).eval
      (("k", (GExpr.lit 0).eval (List.zip ["d", "cb"] [d, cb] ++ env) ae + k) ::
        (List.zip ["d", "cb"] [d, cb] ++ env)) ae = (d - 1 - k != 0) := by
    simp [GPred.eval, nexpr_eval]
  have p2 : (GPred.nonzero (.var "k")).eval
      (("k", (GExpr.lit 0).eval (List.zip ["d", "cb"] [d, cb] ++ env) ae + k) ::
        (List.zip ["d", "cb"] [d, cb] ++ env)) ae = (k != 0) := by
    simp [GPred.eval, nexpr_eval]
  beta_reduce
  rw [exec_seq]
  -- the cell's `CNOT`s, by its place in the sweep, then the release
  have release : ∀ G : Word,
      G = lab3 (wA V) (wB V) (wC V) d d (wr (fun j ↦ cb + j) (fun j ↦ tape (pos + 2 * j)) k f)
        (sA X Y (d - 1 - k + 1)) (sB X Y (d - 1 - k + 1))
        (update (sC X Y (d - 1 - k + 1)) (d - 1 - k)
          (xor (carryAtB X Y (d - 1 - k + 1)) (carryAtB X Y (d - 1 - k)))) →
      (exec iqGadgets ae dim true tape (dp + 1 + 1)
          (.call "iqAndRelease" [.add (.var "cb") (.var "k")]
            (.gen (.add (.add
              (.mul (.sub (.lit 1) (.var "#i"))
                (.mul (.lit 3) (.sub (.sub (.var "d") (.lit 1)) (.var "k"))))
              (.mul (.mod (.var "#i") (.lit 2))
                (.add (.mul (.lit 3) (.sub (.sub (.var "d") (.lit 1)) (.var "k"))) (.lit 1))))
              (.mul (.div (.var "#i") (.lit 2))
                (.add (.mul (.lit 3) (.sub (.sub (.var "d") (.lit 1)) (.var "k"))) (.lit 2))))))
          (("k", (GExpr.lit 0).eval (List.zip ["d", "cb"] [d, cb] ++ env) ae + k) ::
            (List.zip ["d", "cb"] [d, cb] ++ env)) V
          (WState.setWord ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ k, lab3 (wA V) (wB V) (wC V) d d
            (wr (fun j ↦ cb + j) (fun j ↦ tape (pos + 2 * j)) k f)
            (sA X Y (d - k + 1)) (sB X Y (d - k + 1)) (sC X Y (d - k)), none, pos + 2 * k⟩ G)).Is
        (WState.setWord ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ k, lab3 (wA V) (wB V) (wC V) d d
          (wr (fun j ↦ cb + j) (fun j ↦ tape (pos + 2 * j)) k f)
          (sA X Y (d - k + 1)) (sB X Y (d - k + 1)) (sC X Y (d - k)), none, pos + 2 * k⟩ G)
        (tape (pos + 2 * k + 1) = tape (pos + 2 * k)) (Real.sqrt 2 / 2 : ℂ)
        (lab3 (wA V) (wB V) (wC V) d d
          (wr (fun j ↦ cb + j) (fun j ↦ tape (pos + 2 * j)) (k + 1) f)
          (sA X Y (d - (k + 1) + 1)) (sB X Y (d - (k + 1) + 1)) (sC X Y (d - (k + 1)))) 2 := by
    intro G hG
    refine (cmpRelease ae dim tape hr (d - 1 - k) hjd (cb + k) hrl (fun i hi ↦ hrc.a i hi k hk)
      (fun i hi ↦ hrc.b i hi k hk) (fun i hi ↦ hrc.c i hi k hk) dp _ _ _
      (by simp [nexpr_eval]) (fun w ↦ by simp [nexpr_eval, pick3, idxVar]) X Y _ _ rfl hG
      hrecf).congr Iff.rfl (fun _ ↦ rfl) (fun _ ↦ ?_) rfl
    rw [show d - (k + 1) + 1 = d - 1 - k + 1 by omega, show d - (k + 1) = d - 1 - k by omega]
    rfl
  by_cases hk0 : k = 0
  · -- the top cell: no spread to undo
    have hj1 : 1 ≤ d - 1 - k := by omega
    have cj : V (3 * (d - 1 - k) + 2) < dim := hr.cLt (d - 1 - k) (by omega)
    have cjp : V (3 * (d - 1 - k - 1) + 2) < dim := hr.cLt (d - 1 - k - 1) (by omega)
    have h_cc : V (3 * (d - 1 - k - 1) + 2) ≠ V (3 * (d - 1 - k) + 2) := fun e ↦
      absurd (hr.sep.injC (d - 1 - k - 1) (d - 1 - k) (by omega) (by omega) e) (by omega)
    have p1' : (d - 1 - k != 0) = true := by simp; omega
    have p2' : (k != 0) = false := by simp [hk0]
    refine WRun.Is.after_word
      (g := cxA (wC V (d - 1 - k - 1)) (wC V (d - 1 - k)) (lab3 (wA V) (wB V) (wC V) d d
        (wr (fun j ↦ cb + j) (fun j ↦ tape (pos + 2 * j)) k f)
        (sA X Y (d - k + 1)) (sB X Y (d - k + 1)) (sC X Y (d - k)))) ?_ (release _ ?_)
    · simp only [exec, execC, WRun.bind_st, WState.setWord, p1, p2, p1', p2', e_c, e_cp, cj, cjp,
        h_cc, ne_eq, not_false_eq_true, and_self, ite_true, ite_false, Bool.false_eq_true]
      rfl
    · rw [show d - k + 1 = d + 1 by omega, show d - k = d by omega, fwd3_top]
      have h := cmpTopPre3 (X := X) (Y := Y)
        (wr (fun j ↦ cb + j) (fun j ↦ tape (pos + 2 * j)) k f) hr.sep hj1 hjd
      unfold fwd3 at h
      rw [show d - 1 - k + 1 = d by omega] at h ⊢
      exact h
  · by_cases hj0 : d - 1 - k = 0
    · -- the first cell
      have c0 : V 2 < dim := hr.cLt 0 (by omega)
      have b1 : V 4 < dim := hr.bLt 1 (by omega)
      have a1 : V 3 < dim := hr.aLt 1 (by omega)
      have h_cb : V 2 ≠ V 4 := (hr.sep.bc 1 0 (by omega) (by omega)).symm
      have h_ca : V 2 ≠ V 3 := (hr.sep.ac 1 0 (by omega) (by omega)).symm
      have p1' : (d - 1 - k != 0) = false := by simp [hj0]
      have p2' : (k != 0) = true := by simp [hk0]
      refine WRun.Is.after_word
        (g := cxA (wC V 0) (wA V 1) (cxA (wC V 0) (wB V 1) (lab3 (wA V) (wB V) (wC V) d d
          (wr (fun j ↦ cb + j) (fun j ↦ tape (pos + 2 * j)) k f)
          (sA X Y (d - k + 1)) (sB X Y (d - k + 1)) (sC X Y (d - k))))) ?_ (release _ ?_)
      · simp only [exec, execC, WRun.bind_st, WState.setWord, p1, p2, p1', p2', e2, e3, e4, c0, b1,
          a1, h_cb, h_ca, ne_eq, not_false_eq_true, and_self, ite_true, ite_false,
          Bool.false_eq_true]
        rfl
      · rw [show d - k = 1 by omega, hj0]
        have h := cmpFirstPre3 (X := X) (Y := Y)
          (wr (fun j ↦ cb + j) (fun j ↦ tape (pos + 2 * j)) k f) hr.sep hd (by omega)
        unfold fwd3 at h
        rw [h, Nat.zero_add, sC_one_self]
    · -- an interior cell
      have hj1 : 1 ≤ d - 1 - k := by omega
      have cj : V (3 * (d - 1 - k) + 2) < dim := hr.cLt (d - 1 - k) (by omega)
      have bj1 : V (3 * (d - 1 - k + 1) + 1) < dim := hr.bLt (d - 1 - k + 1) (by omega)
      have aj1 : V (3 * (d - 1 - k + 1)) < dim := hr.aLt (d - 1 - k + 1) (by omega)
      have cjp : V (3 * (d - 1 - k - 1) + 2) < dim := hr.cLt (d - 1 - k - 1) (by omega)
      have h_cb : V (3 * (d - 1 - k) + 2) ≠ V (3 * (d - 1 - k + 1) + 1) :=
        (hr.sep.bc (d - 1 - k + 1) (d - 1 - k) (by omega) (by omega)).symm
      have h_ca : V (3 * (d - 1 - k) + 2) ≠ V (3 * (d - 1 - k + 1)) :=
        (hr.sep.ac (d - 1 - k + 1) (d - 1 - k) (by omega) (by omega)).symm
      have h_cc : V (3 * (d - 1 - k - 1) + 2) ≠ V (3 * (d - 1 - k) + 2) := fun e ↦
        absurd (hr.sep.injC (d - 1 - k - 1) (d - 1 - k) (by omega) (by omega) e) (by omega)
      have p1' : (d - 1 - k != 0) = true := by simp [hj0]
      have p2' : (k != 0) = true := by simp [hk0]
      refine WRun.Is.after_word
        (g := cxA (wC V (d - 1 - k - 1)) (wC V (d - 1 - k)) (cxA (wC V (d - 1 - k))
          (wA V (d - 1 - k + 1)) (cxA (wC V (d - 1 - k)) (wB V (d - 1 - k + 1))
            (lab3 (wA V) (wB V) (wC V) d d
              (wr (fun j ↦ cb + j) (fun j ↦ tape (pos + 2 * j)) k f)
              (sA X Y (d - k + 1)) (sB X Y (d - k + 1)) (sC X Y (d - k)))))) ?_ (release _ ?_)
      · simp only [exec, execC, WRun.bind_st, WState.setWord, p1, p2, p1', p2', e_c, e_b1, e_a1,
          e_cp, cj, bj1, aj1, cjp, h_cb, h_ca, h_cc, ne_eq, not_false_eq_true, and_self, ite_true]
        rfl
      · rw [show d - k = d - 1 - k + 1 by omega]
        exact cmpIntPre3 (X := X) (Y := Y)
          (wr (fun j ↦ cb + j) (fun j ↦ tape (pos + 2 * j)) k f) hr.sep hj1 (by omega) hjd

/-! ## The measured comparison -/

/-- The complement of a register is the complement's register. -/
theorem notTo_cmpl {Y Yc d : Nat} (hYc : ∀ i < d, Yc.testBit i = !Y.testBit i) :
    ∀ i < d, notTo Y.testBit d i = Yc.testBit i := fun i hi ↦ by
  rw [hYc i hi]
  simp [notTo, hi]

theorem notTo_cmpl' {Y Yc d : Nat} (hYc : ∀ i < d, Yc.testBit i = !Y.testBit i) :
    ∀ i < d, notTo Yc.testBit d i = Y.testBit i := fun i hi ↦ by
  simp [notTo, hi, hYc i hi]

set_option maxHeartbeats 2000000 in
/-- **`iqMbuLT(d, cb)` on words**, under any placement: a wire that holds `h`, the carry wire
`d − 1`, released by measurement, the sign repaired by a comparison.  From the registers `X` and
`Y` on the rails, the other carries and the `d + 1` records clear, it leaves the registers as
they were, every carry clear, the wire's outcome in the record `cb` and the comparator's in the
`d` records after it.  The coefficient is `(√2/2)^(d + 1)·(−1)^(o ∧ (h ⊕ κ))`, `o` the wire's
outcome and `κ` the carry out of `X + Yc`, `Yc` any number whose `d` low bits are the
complement of `Y`'s: there is no sign when `h` is that carry. -/
theorem mbuLT_run {V : Nat → Nat} {d : Nat} (hr : Rails V d d dim) (hd : 2 ≤ d) (cb : Nat)
    (hrc : RecsOff V d d cb (d + 1) dim) (X Y Yc : Nat)
    (hYc : ∀ i < d, Yc.testBit i = !Y.testBit i) (h : Bool) (f : Word) (dp : Nat)
    (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (hargs : args.map (fun e ↦ e.eval env ae) = [d, cb])
    (hV : V = fun w ↦ W (x.eval ((idxVar, w) :: env) ae)) (s : WState) (hs : s.pend = none)
    (hw : s.word = lab3 (wA V) (wB V) (wC V) d d f X.testBit Y.testBit
      (update (fun _ ↦ false) (d - 1) h))
    (hclr : ∀ k < d + 1, f (cb + k) = false) :
    (exec iqGadgets ae dim true tape (dp + 5) (.call "iqMbuLT" args (.gen x)) env W s).Is s
      (tape (s.pos + 1) = tape s.pos ∧ tape (s.pos + 2) = tape s.pos ∧
        ∀ k < d, tape (s.pos + 3 + 2 * k + 1) = tape (s.pos + 3 + 2 * k))
      ((Real.sqrt 2 / 2 : ℂ) ^ (d + 1) * sgn (tape s.pos && xor h (carryAtB X Yc d)))
      (lab3 (wA V) (wB V) (wC V) d d
        (wr (fun k ↦ cb + 1 + k) (fun k ↦ tape (s.pos + 3 + 2 * k)) d
          (update f cb (tape s.pos)))
        X.testBit Y.testBit (fun _ ↦ false))
      (2 * d + 3) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqMbuLT" = some d0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (dp + 4) env W s hd0 (by decide) args x (Or.inl rfl),
    ← hV]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  obtain ⟨c, f0, p, pos⟩ := s
  cases hs
  simp only at hw
  subst hw
  -- the formals' expressions
  have hd1 : d - 1 < d := by omega
  have eq : (GExpr.sub (.mul (.lit 3) (.var "d")) (.lit 1)).eval
      (List.zip ["d", "cb"] [d, cb] ++ env) ae = 3 * (d - 1) + 2 := by
    simp [nexpr_eval]
    omega
  have ek : (GExpr.var "cb").eval (List.zip ["d", "cb"] [d, cb] ++ env) ae = cb := by
    simp [nexpr_eval]
  have ed : (GExpr.var "d").eval (List.zip ["d", "cb"] [d, cb] ++ env) ae = d := by
    simp [nexpr_eval]
  have e1 : [GExpr.var "d"].map
      (fun e ↦ e.eval (List.zip ["d", "cb"] [d, cb] ++ env) ae) = [d] := by
    simp [nexpr_eval]
  have e2 : [GExpr.var "d", .add (.var "cb") (.lit 1)].map
      (fun e ↦ e.eval (List.zip ["d", "cb"] [d, cb] ++ env) ae) = [d, cb + 1] := by
    simp [nexpr_eval]
  generalize List.zip ["d", "cb"] [d, cb] ++ env = E at eq ek ed e1 e2 ⊢
  -- the records
  have hcbl : cb < dim := by
    have := hrc.lt
    omega
  have hoa : ∀ i < d, cb ≠ wA V i := fun i hi ↦ (hrc.a i hi 0 (by omega)).symm
  have hob : ∀ i < d, cb ≠ wB V i := fun i hi ↦ (hrc.b i hi 0 (by omega)).symm
  have hoc : ∀ j < d, cb ≠ wC V j := fun j hj ↦ (hrc.c j hj 0 (by omega)).symm
  have hrc' : RecsOff V d d (cb + 1) d dim :=
    { lt := by have := hrc.lt; omega
      a := fun j hj k hk e ↦ hrc.a j hj (k + 1) (by omega) (by rw [e]; omega)
      b := fun j hj k hk e ↦ hrc.b j hj (k + 1) (by omega) (by rw [e]; omega)
      c := fun j hj k hk e ↦ hrc.c j hj (k + 1) (by omega) (by rw [e]; omega) }
  obtain ⟨F1, hF1⟩ : ∃ F1 : Word, F1 = update f cb (tape pos) := ⟨_, rfl⟩
  have hF1cb : F1 cb = tape pos := by rw [hF1, update_eq]
  have hF1clr : ∀ k < d, F1 (cb + 1 + k) = false := fun k hk ↦ by
    rw [hF1, update_neq _ _ _ _ (by omega), show cb + 1 + k = cb + (k + 1) by omega]
    exact hclr (k + 1) (by omega)
  -- the wire released
  have hclear := exec_clear iqGadgets ae dim true tape (dp + 3) E V
    (s := ⟨c, lab3 (wA V) (wB V) (wC V) d d f X.testBit Y.testBit
      (update (fun _ ↦ false) (d - 1) h), none, pos⟩) rfl
    (.sub (.mul (.lit 3) (.var "d")) (.lit 1)) (.var "cb")
    (by rw [eq]; exact hr.cLt (d - 1) hd1) (by rw [ek]; exact hcbl)
    (by rw [eq, ek]; exact hrc.c (d - 1) hd1 0 (by omega))
    (by
      rw [ek]
      show lab3 (wA V) (wB V) (wC V) d d f X.testBit Y.testBit
        (update (fun _ ↦ false) (d - 1) h) cb = false
      rw [lab3_off hoa hob hoc]
      exact hclr 0 (by omega))
  rw [eq, ek] at hclear
  have hsel : lab3 (wA V) (wB V) (wC V) d d f X.testBit Y.testBit
      (update (fun _ ↦ false) (d - 1) h) (wC V (d - 1)) = h := by
    rw [lab3_c hr.sep hd1, update_eq]
  have hw1 : update (update (lab3 (wA V) (wB V) (wC V) d d f X.testBit Y.testBit
      (update (fun _ ↦ false) (d - 1) h)) (wC V (d - 1)) false) cb (tape pos) =
      lab3 (wA V) (wB V) (wC V) d d F1 X.testBit Y.testBit (fun _ ↦ false) := by
    rw [upd3_c hr.sep hd1, upd3_off hoa hob hoc, update_idem, hF1]
    exact congrArg (lab3 (wA V) (wB V) (wC V) d d (update f cb (tape pos)) X.testBit Y.testBit)
      (update_self (fun _ ↦ false) (d - 1))
  have hclear' := hclear.congr (L' := tape (pos + 1) = tape pos)
    (c' := (Real.sqrt 2 / 2 : ℂ) * sgn (tape pos && h))
    (f' := lab3 (wA V) (wB V) (wC V) d d F1 X.testBit Y.testBit (fun _ ↦ false)) (n' := 2)
    Iff.rfl (fun _ ↦ congrArg (fun b ↦ (Real.sqrt 2 / 2 : ℂ) * sgn (tape pos && b)) hsel)
    (fun _ ↦ hw1) rfl
  -- the comparison, the sign under the record, and the comparison undone
  have rest : ∀ c' : ℂ, (exec iqGadgets ae dim true tape (dp + 4)
      (.seq (.forRange "i" (.lit 0) (.var "d") (.X (.add (.mul (.lit 3) (.var "i")) (.lit 1))))
        (.seq (.call "gidneyForward" [.var "d"] (.gen (.var "#i")))
          (.seq (.cif (.var "cb") (.Rz (.sub (.mul (.lit 3) (.var "d")) (.lit 1)) (.lit 0)))
            (.seq (.call "iqCmpReverse" [.var "d", .add (.var "cb") (.lit 1)]
                (.gen (.var "#i")))
              (.forRange "i" (.lit 0) (.var "d")
                (.X (.add (.mul (.lit 3) (.var "i")) (.lit 1)))))))) E V
      ⟨c', lab3 (wA V) (wB V) (wC V) d d F1 X.testBit Y.testBit (fun _ ↦ false), none,
        pos + 2⟩).Is
      ⟨c', lab3 (wA V) (wB V) (wC V) d d F1 X.testBit Y.testBit (fun _ ↦ false), none, pos + 2⟩
      (tape (pos + 2) = tape pos ∧
        ∀ k < d, tape (pos + 2 + 1 + 2 * k + 1) = tape (pos + 2 + 1 + 2 * k))
      ((if tape pos = true then sgn (carryAtB X Yc d) else 1) * (Real.sqrt 2 / 2 : ℂ) ^ d)
      (lab3 (wA V) (wB V) (wC V) d d
        (wr (fun k ↦ cb + 1 + k) (fun k ↦ tape (pos + 2 + 1 + 2 * k)) d F1)
        (sA X Yc 1) (notTo (sB X Yc 1) d) (sC X Yc 0))
      (1 + 2 * d) := by
    intro c'
    rw [exec_seq]
    refine WRun.Is.after_word (notB_run ae dim tape hr F1 X.testBit Y.testBit (fun _ ↦ false)
      (dp + 3) E ed
      ⟨c', lab3 (wA V) (wB V) (wC V) d d F1 X.testBit Y.testBit (fun _ ↦ false), none, pos + 2⟩
      rfl rfl) ?_
    have hw2 : lab3 (wA V) (wB V) (wC V) d d F1 X.testBit (notTo Y.testBit d) (fun _ ↦ false) =
        fwd3 (wA V) (wB V) (wC V) d d X Yc F1 1 1 0 := by
      unfold fwd3
      rw [sA_one, sA_zero, sB_one, sB_zero, sC_zero]
      exact lab3_congr (fun _ _ ↦ rfl) (notTo_cmpl hYc) (fun _ _ ↦ rfl)
    rw [exec_seq]
    refine WRun.Is.after_word (forward_run ae dim tape hr hd le_rfl X Yc F1 dp E [.var "d"] e1
      (WState.setWord
        ⟨c', lab3 (wA V) (wB V) (wC V) d d F1 X.testBit Y.testBit (fun _ ↦ false), none,
          pos + 2⟩
        (lab3 (wA V) (wB V) (wC V) d d F1 X.testBit (notTo Y.testBit d) (fun _ ↦ false)))
      rfl hw2) ?_
    rw [exec_seq]
    have hw3cb : fwd3 (wA V) (wB V) (wC V) d d X Yc F1 d d d cb = tape pos := by
      unfold fwd3
      rw [lab3_off hoa hob hoc, hF1cb]
    have hw3c : fwd3 (wA V) (wB V) (wC V) d d X Yc F1 d d d (wC V (d - 1)) =
        carryAtB X Yc d := by
      unfold fwd3
      rw [lab3_c hr.sep hd1, sC_lt hd1, Nat.sub_add_cancel (by omega)]
    have hguard := exec_guardPhase iqGadgets ae dim true tape (dp + 3) E V
      (s := ⟨c', fwd3 (wA V) (wB V) (wC V) d d X Yc F1 d d d, none, pos + 2⟩) rfl (.var "cb")
      (.Rz (.sub (.mul (.lit 3) (.var "d")) (.lit 1)) (.lit 0)) (by rw [ek]; exact hcbl)
      (fun g ↦ sgn (g (V (3 * (d - 1) + 2))))
      (fun s' hs' ↦ by
        rw [exec_Z iqGadgets ae dim true tape (dp + 3) E V hs'
          (.sub (.mul (.lit 3) (.var "d")) (.lit 1)) (.lit 0) rfl
          (by rw [eq]; exact hr.cLt (d - 1) hd1), eq])
    rw [ek] at hguard
    have hguard' := hguard.congr (L' := tape (pos + 2) = tape pos)
      (c' := if tape pos = true then sgn (carryAtB X Yc d) else 1)
      (f' := fwd3 (wA V) (wB V) (wC V) d d X Yc F1 d d d) (n' := 1)
      (by
        show tape (pos + 2) = fwd3 (wA V) (wB V) (wC V) d d X Yc F1 d d d cb ↔ _
        rw [hw3cb])
      (fun _ ↦ by
        show (if fwd3 (wA V) (wB V) (wC V) d d X Yc F1 d d d cb = true then
          sgn (fwd3 (wA V) (wB V) (wC V) d d X Yc F1 d d d (wC V (d - 1))) else 1) = _
        rw [hw3cb, hw3c])
      (fun _ ↦ rfl) rfl
    have hrev := cmpReverse_run ae dim tape hr hd (cb + 1) hrc' X Yc F1 (dp + 1) E V
      [.var "d", .add (.var "cb") (.lit 1)] (.var "#i") e2
      (funext fun w ↦ (congrArg V (idxVar_eval ae w E)).symm)
      ⟨c' * (if tape pos = true then sgn (carryAtB X Yc d) else 1),
        fwd3 (wA V) (wB V) (wC V) d d X Yc F1 d d d, none, pos + 2 + 1⟩ rfl rfl hF1clr
    have hnot2 := notB_run ae dim tape hr
      (wr (fun k ↦ cb + 1 + k) (fun k ↦ tape (pos + 2 + 1 + 2 * k)) d F1)
      (sA X Yc 1) (sB X Yc 1) (sC X Yc 0) (dp + 3) E ed
      ⟨c' * (if tape pos = true then sgn (carryAtB X Yc d) else 1) * (Real.sqrt 2 / 2 : ℂ) ^ d,
        fwd3 (wA V) (wB V) (wC V) d d X Yc
          (wr (fun k ↦ cb + 1 + k) (fun k ↦ tape (pos + 2 + 1 + 2 * k)) d F1) 1 1 0, none,
        pos + 2 + 1 + 2 * d⟩ rfl rfl
    have htail : (exec iqGadgets ae dim true tape (dp + 4)
        (.seq (.call "iqCmpReverse" [.var "d", .add (.var "cb") (.lit 1)] (.gen (.var "#i")))
          (.forRange "i" (.lit 0) (.var "d")
            (.X (.add (.mul (.lit 3) (.var "i")) (.lit 1))))) E V
        ⟨c' * (if tape pos = true then sgn (carryAtB X Yc d) else 1),
          fwd3 (wA V) (wB V) (wC V) d d X Yc F1 d d d, none, pos + 2 + 1⟩).Is
        ⟨c' * (if tape pos = true then sgn (carryAtB X Yc d) else 1),
          fwd3 (wA V) (wB V) (wC V) d d X Yc F1 d d d, none, pos + 2 + 1⟩
        (∀ k < d, tape (pos + 2 + 1 + 2 * k + 1) = tape (pos + 2 + 1 + 2 * k))
        ((Real.sqrt 2 / 2 : ℂ) ^ d)
        (lab3 (wA V) (wB V) (wC V) d d
          (wr (fun k ↦ cb + 1 + k) (fun k ↦ tape (pos + 2 + 1 + 2 * k)) d F1)
          (sA X Yc 1) (notTo (sB X Yc 1) d) (sC X Yc 0))
        (2 * d) := by
      rw [exec_seq]
      exact hrev.then_word hnot2
    exact hguard'.bind fun _ ↦ htail
  refine WRun.Is.of_eq (exec_seq3 iqGadgets ae dim true tape (dp + 3) E V _ _ _ _ _)
    ((hclear'.bind fun _ ↦ rest _).congr Iff.rfl (fun _ ↦ ?_) (fun _ ↦ ?_) (by omega))
  · show _ = (Real.sqrt 2 / 2 : ℂ) ^ (d + 1) * sgn (tape pos && xor h (carryAtB X Yc d))
    rw [pow_succ]
    by_cases ht : tape pos = true
    · rw [ite_eq_left ht, ht, Bool.true_and, Bool.true_and, ← sgn_mul]
      ring
    · have ht0 : tape pos = false := by simpa using! ht
      rw [ite_eq_right ht, ht0, Bool.false_and, Bool.false_and]
      simp only [sgn, Bool.false_eq_true, ite_false]
      ring
  · subst hF1
    exact lab3_congr (fun i _ ↦ by rw [sA_one, sA_zero])
      (fun i hi ↦ by rw [sB_one, sB_zero]; exact notTo_cmpl' hYc i hi)
      (fun j _ ↦ by rw [sC_zero])

#verify_clean notB_run
#verify_clean cmpRelease
#verify_clean cmpReverse_run
#verify_clean mbuLT_run

end FormalRV.Audit.IonQ.Compilation.Run
