import FormalRV.Audit.IonQ.Semantic.Compilation.Run.Compare
import FormalRV.Audit.Semantic.Shared.Arithmetic.MeasuredAdder.Segments
import FormalRV.Audit.Semantic.Shared.FullState.Core.WordContract

/-!
# The run of the approximate modular addition on words

`iqWrapAdd(w, kap, del, K, sA, tW, tL, cB, zB, cb)` adds a `w`-bit addend into the top `w` bits
of a target register and, when the addition carries out, adds the constant `K` into the target's
low `kap` bits, the carries out of them dropped.  The carry wire is then released by measurement,
its sign repaired by a comparison of the top `del` bits of the addend and of the result
(`Compare.mbuLT_run`).

* `tri`, `rails_tri`, `recsOff_tri`: the placement of the adder's three rails on consecutive
  wires.
* `xLoop_run`, `xorConst_run`, `cxConst_run`: a loop of `X` gates and the constant writers
  `iqXorConst` and `iqCxConst`.
* `wrapVal`, `wrapCarry`, `wrapCmp`: the target after the gadget, the carry out of the window
  addition, and the comparison that repairs the released carry's sign.
* `WrapLay`: the gadget's registers on the device; the pad may lie among the carries.
* `wrapAdd_run`: **`iqWrapAdd`**: the target becomes `wrapVal`, every other register is left as
  it was, the records hold the outcomes, and the coefficient is `(√2/2)^(w + kap + del − 1)`
  with the sign `(−1)^(o ∧ (wrapCarry ⊕ wrapCmp))`.  The words between the statements are nests
  of segments (`Segments.seg`); a register is read through them by the wire's place.
* `ModLay`, `modAddAt_run`: **`iqModAddAt`**, the wrap addition on a whole register, its pad on
  the carries.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation.Run

open FormalRV.Framework FormalRV.Shor.Program.GateLang
open FormalRV.Descent.Passes.GroundExec
open FormalRV.QParamSpec.Hoare (Word)
open FormalRV.Audit.IonQ.Semantic.Bindings (iqGadgets)
open FormalRV.Audit.Shared.MeasAdder
open FormalRV.QParamSpec.BasisCarryTree (carryAtB)
open GEWordContract (setRegN testBit_setRegN)

variable (ae : ArrEnv) (dim : Nat) (tape : Nat → Bool)

/-! ## Rails on consecutive wires -/

/-- The placement `tri(a, b, c)` of `IonQ.prog`: the addend's wires from `a`, the target's from
`b`, the carries' from `c`. -/
def tri (a b c z : Nat) : Nat :=
  (1 - z % 3) * (a + z / 3) + z % 3 % 2 * (b + z / 3) + z % 3 / 2 * (c + z / 3)

theorem tri_a (a b c i : Nat) : tri a b c (3 * i) = a + i := by simp [tri]

theorem tri_b (a b c i : Nat) : tri a b c (3 * i + 1) = b + i := by
  have h1 : (3 * i + 1) % 3 = 1 := by omega
  have h2 : (3 * i + 1) / 3 = i := by omega
  simp [tri, h1, h2]

theorem tri_c (a b c i : Nat) : tri a b c (3 * i + 2) = c + i := by
  have h1 : (3 * i + 2) % 3 = 2 := by omega
  have h2 : (3 * i + 2) / 3 = i := by omega
  simp [tri, h1, h2]

theorem wA_tri (a b c i : Nat) : wA (tri a b c) i = a + i := tri_a a b c i

theorem wB_tri (a b c i : Nat) : wB (tri a b c) i = b + i := tri_b a b c i

theorem wC_tri (a b c i : Nat) : wC (tri a b c) i = c + i := tri_c a b c i

/-- Three disjoint registers on the device are rails. -/
theorem rails_tri {a b c n m : Nat} (ha : a + n ≤ dim) (hb : b + n ≤ dim) (hc : c + m ≤ dim)
    (hab : a + n ≤ b ∨ b + n ≤ a) (hac : a + n ≤ c ∨ c + m ≤ a) (hbc : b + n ≤ c ∨ c + m ≤ b) :
    Rails (tri a b c) n m dim :=
  { sep :=
      { injA := fun i j _ _ e ↦ by rw [wA_tri, wA_tri] at e; omega
        injB := fun i j _ _ e ↦ by rw [wB_tri, wB_tri] at e; omega
        injC := fun i j _ _ e ↦ by rw [wC_tri, wC_tri] at e; omega
        ab := fun i j hi hj ↦ by rw [wA_tri, wB_tri]; omega
        ac := fun i j hi hj ↦ by rw [wA_tri, wC_tri]; omega
        bc := fun i j hi hj ↦ by rw [wB_tri, wC_tri]; omega }
    aLt := fun i hi ↦ by rw [wA_tri]; omega
    bLt := fun i hi ↦ by rw [wB_tri]; omega
    cLt := fun j hj ↦ by rw [wC_tri]; omega }

/-- Records off three registers are off their rails. -/
theorem recsOff_tri {a b c n m cb r : Nat} (hl : cb + r ≤ dim) (ha : cb + r ≤ a ∨ a + n ≤ cb)
    (hb : cb + r ≤ b ∨ b + n ≤ cb) (hc : cb + r ≤ c ∨ c + m ≤ cb) :
    RecsOff (tri a b c) n m cb r dim :=
  { lt := hl
    a := fun j hj k hk ↦ by rw [wA_tri]; omega
    b := fun j hj k hk ↦ by rw [wB_tri]; omega
    c := fun j hj k hk ↦ by rw [wC_tri]; omega }

/-! ## The constant writers -/

/-- **A loop of `X` gates**, `X q` for the loop variable below `n`: the wire of step `k`, `T k`,
is flipped. -/
theorem xLoop_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (v : String) (top q : GExpr) (n : Nat)
    (hn : top.eval env ae = n) (T : Nat → Nat)
    (hT : ∀ k < n, W (q.eval ((v, 0 + k) :: env) ae) = T k)
    (hinj : ∀ i j, i < n → j < n → T i = T j → i = j) (hlt : ∀ k < n, T k < dim) (s : WState)
    (hs : s.pend = none) :
    exec iqGadgets ae dim true tape (d + 1) (.forRange v (.lit 0) top (.X q)) env W s =
      .st (s.setWord (wr T (fun k ↦ !s.word (T k)) n s.word)) := by
  obtain ⟨a, ha⟩ : ∃ a : Nat → Bool, a = fun k ↦ !s.word (T k) := ⟨_, rfl⟩
  rw [← ha, exec_forRange, hn, show (GExpr.lit 0).eval env ae = 0 from rfl, Nat.sub_zero]
  refine (runList_word (s := s) (g := fun k ↦ wr T a k s.word) n (fun k hk s' hs' hw' ↦ ?_) hs
    rfl).trans rfl
  beta_reduce at hw' ⊢
  have hGt : wr T a k s.word (T k) = s.word (T k) :=
    wr_off k (fun i hi e ↦ absurd (hinj k i hk (by omega) e) (by omega))
  have hak : a k = !s.word (T k) := by rw [ha]
  rw [exec_X iqGadgets ae dim true tape d _ W hs' _ (by rw [hT k hk]; exact hlt k hk), hT k hk,
    hw', hGt]
  exact congrArg (fun g ↦ WRun.st (s'.setWord g)) (wr_step k hak.symm)

/-- **A loop of `CX` gates from one control**, `CX a q` for the loop variable below `n`: the
wire of step `k`, `T k`, is XORed by the control wire `c`. -/
theorem cxLoop_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (v : String) (top a q : GExpr)
    (n : Nat) (hn : top.eval env ae = n) (c : Nat)
    (ha : ∀ k < n, W (a.eval ((v, 0 + k) :: env) ae) = c) (T : Nat → Nat)
    (hT : ∀ k < n, W (q.eval ((v, 0 + k) :: env) ae) = T k)
    (hinj : ∀ i j, i < n → j < n → T i = T j → i = j) (hlt : ∀ k < n, T k < dim) (hc : c < dim)
    (hcT : ∀ k < n, T k ≠ c) (s : WState) (hs : s.pend = none) :
    exec iqGadgets ae dim true tape (d + 1) (.forRange v (.lit 0) top (.CX a q)) env W s =
      .st (s.setWord (wr T (fun k ↦ xor (s.word (T k)) (s.word c)) n s.word)) := by
  obtain ⟨b, hb⟩ : ∃ b : Nat → Bool, b = fun k ↦ xor (s.word (T k)) (s.word c) := ⟨_, rfl⟩
  rw [← hb, exec_forRange, hn, show (GExpr.lit 0).eval env ae = 0 from rfl, Nat.sub_zero]
  refine (runList_word (s := s) (g := fun k ↦ wr T b k s.word) n (fun k hk s' hs' hw' ↦ ?_) hs
    rfl).trans rfl
  beta_reduce at hw' ⊢
  have hGt : wr T b k s.word (T k) = s.word (T k) :=
    wr_off k (fun i hi e ↦ absurd (hinj k i hk (by omega) e) (by omega))
  have hGc : wr T b k s.word c = s.word c := wr_off k (fun i hi ↦ (hcT i (by omega)).symm)
  have hbk : b k = xor (s.word (T k)) (s.word c) := by rw [hb]
  rw [exec_CX iqGadgets ae dim true tape d _ W hs' _ _ (by rw [ha k hk]; exact hc)
    (by rw [hT k hk]; exact hlt k hk) (by rw [ha k hk, hT k hk]; exact (hcT k hk).symm),
    hT k hk, ha k hk, hw', hGt, hGc]
  exact congrArg (fun g ↦ WRun.st (s'.setWord g)) (wr_step k hbk.symm)

/-- **A loop of `CX` gates from one control, each followed by an `X`**: the wire of step `k`,
`T k`, is XORed by the control wire `c` and complemented. -/
theorem cxxLoop_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (v : String) (top a q q' : GExpr)
    (n : Nat) (hn : top.eval env ae = n) (c : Nat)
    (ha : ∀ k < n, W (a.eval ((v, 0 + k) :: env) ae) = c) (T : Nat → Nat)
    (hT : ∀ k < n, W (q.eval ((v, 0 + k) :: env) ae) = T k)
    (hT' : ∀ k < n, W (q'.eval ((v, 0 + k) :: env) ae) = T k)
    (hinj : ∀ i j, i < n → j < n → T i = T j → i = j) (hlt : ∀ k < n, T k < dim) (hc : c < dim)
    (hcT : ∀ k < n, T k ≠ c) (s : WState) (hs : s.pend = none) :
    exec iqGadgets ae dim true tape (d + 1) (.forRange v (.lit 0) top (.seq (.CX a q) (.X q')))
        env W s =
      .st (s.setWord (wr T (fun k ↦ !xor (s.word (T k)) (s.word c)) n s.word)) := by
  obtain ⟨b, hb⟩ : ∃ b : Nat → Bool, b = fun k ↦ !xor (s.word (T k)) (s.word c) := ⟨_, rfl⟩
  rw [← hb, exec_forRange, hn, show (GExpr.lit 0).eval env ae = 0 from rfl, Nat.sub_zero]
  refine (runList_word (s := s) (g := fun k ↦ wr T b k s.word) n (fun k hk s' hs' hw' ↦ ?_) hs
    rfl).trans rfl
  beta_reduce at hw' ⊢
  obtain ⟨c', f', p', pos'⟩ := s'
  cases hs'
  simp only at hw'
  subst hw'
  have hGt : wr T b k s.word (T k) = s.word (T k) :=
    wr_off k (fun i hi e ↦ absurd (hinj k i hk (by omega) e) (by omega))
  have hGc : wr T b k s.word c = s.word c := wr_off k (fun i hi ↦ (hcT i (by omega)).symm)
  have hbk : b k = !xor (s.word (T k)) (s.word c) := by rw [hb]
  refine (exec_seq_st _ _ _ _ _ _ _ _ _ _ _
    (s₁ := ⟨c', update (wr T b k s.word) (T k) (xor (s.word (T k)) (s.word c)), none, pos'⟩)
    ?_).trans ?_
  · rw [exec_CX iqGadgets ae dim true tape d _ W rfl _ _ (by rw [ha k hk]; exact hc)
      (by rw [hT k hk]; exact hlt k hk) (by rw [ha k hk, hT k hk]; exact (hcT k hk).symm),
      hT k hk, ha k hk]
    show WRun.st ⟨c', update (wr T b k s.word) (T k)
      (xor (wr T b k s.word (T k)) (wr T b k s.word c)), none, pos'⟩ = _
    rw [hGt, hGc]
  rw [exec_X iqGadgets ae dim true tape d _ W rfl _ (by rw [hT' k hk]; exact hlt k hk),
    hT' k hk]
  show WRun.st ⟨c', update (update (wr T b k s.word) (T k) (xor (s.word (T k)) (s.word c)))
    (T k) (!update (wr T b k s.word) (T k) (xor (s.word (T k)) (s.word c)) (T k)), none,
    pos'⟩ = _
  rw [update_eq, update_idem]
  exact congrArg (fun g ↦ WRun.st (⟨c', g, none, pos'⟩ : WState)) (wr_step k hbk.symm)

/-- **`iqXorConst(base, stride, n, K)` on words**, under any placement: the wire of bit `k`,
`T k`, flipped when bit `k` of `K` is set, `k < n`. -/
theorem xorConst_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (base stride n K : Nat) (hargs : args.map (fun e ↦ e.eval env ae) = [base, stride, n, K])
    (U : Nat → Nat) (hU : U = fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) (T : Nat → Nat)
    (hT : ∀ k < n, U (base + stride * k) = T k)
    (hinj : ∀ i j, i < n → j < n → T i = T j → i = j) (hlt : ∀ k < n, T k < dim) (s : WState)
    (hs : s.pend = none) :
    exec iqGadgets ae dim true tape (d + 2) (.call "iqXorConst" args (.gen x)) env W s =
      .st (s.setWord (wr T (fun k ↦ xor (s.word (T k)) (K.testBit k)) n s.word)) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqXorConst" = some d0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (d + 1) env W s hd0 (by decide) args x (Or.inl rfl),
    ← hU]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  obtain ⟨a, ha⟩ : ∃ a : Nat → Bool, a = fun k ↦ xor (s.word (T k)) (K.testBit k) := ⟨_, rfl⟩
  rw [← ha, exec_forRange]
  have hrange : (GExpr.var "n").eval
      (List.zip ["base", "stride", "n", "K"] [base, stride, n, K] ++ env) ae -
      (GExpr.lit 0).eval (List.zip ["base", "stride", "n", "K"] [base, stride, n, K] ++ env) ae =
      n := by
    simp [nexpr_eval]
  rw [hrange]
  refine (runList_word (s := s) (g := fun k ↦ wr T a k s.word) n (fun k hk s' hs' hw' ↦ ?_) hs
    rfl).trans rfl
  beta_reduce at hw' ⊢
  have hp : (GPred.testBit (.var "K") (.var "k")).eval
      (("k", (GExpr.lit 0).eval
          (List.zip ["base", "stride", "n", "K"] [base, stride, n, K] ++ env) ae + k) ::
        (List.zip ["base", "stride", "n", "K"] [base, stride, n, K] ++ env)) ae =
      K.testBit k := by
    simp [GPred.eval, nexpr_eval]
  have eq : (GExpr.add (.var "base") (.mul (.var "stride") (.var "k"))).eval
      (("k", (GExpr.lit 0).eval
          (List.zip ["base", "stride", "n", "K"] [base, stride, n, K] ++ env) ae + k) ::
        (List.zip ["base", "stride", "n", "K"] [base, stride, n, K] ++ env)) ae =
      base + stride * k := by
    simp [nexpr_eval]
  have hGt : wr T a k s.word (T k) = s.word (T k) :=
    wr_off k (fun i hi e ↦ absurd (hinj k i hk (by omega) e) (by omega))
  have hak : a k = xor (s.word (T k)) (K.testBit k) := by rw [ha]
  rw [exec_ite, hp]
  by_cases hb : K.testBit k = true
  · rw [ite_eq_left hb, exec_X iqGadgets ae dim true tape d _ U hs' _
      (by rw [eq, hT k hk]; exact hlt k hk), eq, hT k hk, hw', hGt]
    refine congrArg (fun g ↦ WRun.st (s'.setWord g)) (wr_step k ?_)
    rw [hak, hb, Bool.xor_true]
  · have hb0 : K.testBit k = false := by simpa using! hb
    rw [ite_eq_right hb, exec_skip]
    have hsame : wr T a (k + 1) s.word = s'.word := by
      rw [hw']
      refine (wr_step k ?_).symm.trans (update_self _ _)
      rw [hGt, hak, hb0, Bool.xor_false]
    rw [hsame]
    obtain ⟨c', f', p', n'⟩ := s'
    rfl

/-- **`iqCxConst(ctl, base, stride, n, K)` on words**, under any placement: the wire of bit
`k`, `T k`, XORed by the control wire `cW` when bit `k` of `K` is set, `k < n`. -/
theorem cxConst_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (ctl base stride n K : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [ctl, base, stride, n, K]) (U : Nat → Nat)
    (hU : U = fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) (cW : Nat) (hc : U ctl = cW)
    (T : Nat → Nat) (hT : ∀ k < n, U (base + stride * k) = T k)
    (hinj : ∀ i j, i < n → j < n → T i = T j → i = j) (hlt : ∀ k < n, T k < dim)
    (hcl : cW < dim) (hct : ∀ k < n, cW ≠ T k) (s : WState) (hs : s.pend = none) :
    exec iqGadgets ae dim true tape (d + 2) (.call "iqCxConst" args (.gen x)) env W s =
      .st (s.setWord
        (wr T (fun k ↦ xor (s.word (T k)) (s.word cW && K.testBit k)) n s.word)) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqCxConst" = some d0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (d + 1) env W s hd0 (by decide) args x (Or.inl rfl),
    ← hU]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  obtain ⟨a, ha⟩ : ∃ a : Nat → Bool,
      a = fun k ↦ xor (s.word (T k)) (s.word cW && K.testBit k) := ⟨_, rfl⟩
  rw [← ha, exec_forRange]
  have hrange : (GExpr.var "n").eval
      (List.zip ["ctl", "base", "stride", "n", "K"] [ctl, base, stride, n, K] ++ env) ae -
      (GExpr.lit 0).eval
        (List.zip ["ctl", "base", "stride", "n", "K"] [ctl, base, stride, n, K] ++ env) ae =
      n := by
    simp [nexpr_eval]
  rw [hrange]
  refine (runList_word (s := s) (g := fun k ↦ wr T a k s.word) n (fun k hk s' hs' hw' ↦ ?_) hs
    rfl).trans rfl
  beta_reduce at hw' ⊢
  have hp : (GPred.testBit (.var "K") (.var "k")).eval
      (("k", (GExpr.lit 0).eval
          (List.zip ["ctl", "base", "stride", "n", "K"] [ctl, base, stride, n, K] ++ env) ae +
          k) ::
        (List.zip ["ctl", "base", "stride", "n", "K"] [ctl, base, stride, n, K] ++ env)) ae =
      K.testBit k := by
    simp [GPred.eval, nexpr_eval]
  have eq : (GExpr.add (.var "base") (.mul (.var "stride") (.var "k"))).eval
      (("k", (GExpr.lit 0).eval
          (List.zip ["ctl", "base", "stride", "n", "K"] [ctl, base, stride, n, K] ++ env) ae +
          k) ::
        (List.zip ["ctl", "base", "stride", "n", "K"] [ctl, base, stride, n, K] ++ env)) ae =
      base + stride * k := by
    simp [nexpr_eval]
  have ec : (GExpr.var "ctl").eval
      (("k", (GExpr.lit 0).eval
          (List.zip ["ctl", "base", "stride", "n", "K"] [ctl, base, stride, n, K] ++ env) ae +
          k) ::
        (List.zip ["ctl", "base", "stride", "n", "K"] [ctl, base, stride, n, K] ++ env)) ae =
      ctl := by
    simp [nexpr_eval]
  have hGt : wr T a k s.word (T k) = s.word (T k) :=
    wr_off k (fun i hi e ↦ absurd (hinj k i hk (by omega) e) (by omega))
  have hGc : wr T a k s.word cW = s.word cW := wr_off k (fun i hi ↦ hct i (by omega))
  have hak : a k = xor (s.word (T k)) (s.word cW && K.testBit k) := by rw [ha]
  rw [exec_ite, hp]
  by_cases hb : K.testBit k = true
  · rw [ite_eq_left hb, exec_CX iqGadgets ae dim true tape d _ U hs' _ _
      (by rw [ec, hc]; exact hcl) (by rw [eq, hT k hk]; exact hlt k hk)
      (by rw [ec, hc, eq, hT k hk]; exact hct k hk), eq, ec, hT k hk, hc, hw', hGt, hGc]
    refine congrArg (fun g ↦ WRun.st (s'.setWord g)) (wr_step k ?_)
    rw [hak, hb, Bool.and_true]
  · have hb0 : K.testBit k = false := by simpa using! hb
    rw [ite_eq_right hb, exec_skip]
    have hsame : wr T a (k + 1) s.word = s'.word := by
      rw [hw']
      refine (wr_step k ?_).symm.trans (update_self _ _)
      rw [hGt, hak, hb0, Bool.and_false, Bool.xor_false]
    rw [hsame]
    obtain ⟨c', f', p', n'⟩ := s'
    rfl

/-! ## The wrap addition -/

/-- The complement of the `d` low bits of `v`. -/
def cmplN (d v : Nat) : Nat := 2 ^ d - 1 - v % 2 ^ d

theorem testBit_cmplN {d v i : Nat} (hi : i < d) : (cmplN d v).testBit i = !v.testBit i := by
  unfold cmplN
  rw [show 2 ^ d - 1 - v % 2 ^ d = 2 ^ d - (v % 2 ^ d + 1) by omega,
    Nat.testBit_two_pow_sub_succ (Nat.mod_lt _ (Nat.two_pow_pos d)), Nat.testBit_mod_two_pow]
  simp [hi]

/-- The carry out of the window addition: of the addend `X` and the target's bits from `t`. -/
def wrapCarry (w t X T : Nat) : Bool := carryAtB X (T >>> t) w

/-- **The target after `iqWrapAdd`**: its `w` bits from `t` hold the sum of the addend `X` and
of those bits; when that addition carried out, `K` is added into the `kap` low bits, the
carries out of them dropped. -/
def wrapVal (w kap t K X T : Nat) : Nat :=
  setRegN (setRegN T t w (X + (T >>> t))) 0 kap
    ((if wrapCarry w t X T = true then K else 0) + setRegN T t w (X + (T >>> t)))

/-- The comparison that repairs the released carry's sign: the carry out of the addend's top
`del` bits plus the complement of the result's. -/
def wrapCmp (w kap del t K X T : Nat) : Bool :=
  carryAtB (X >>> (w - del)) (cmplN del (wrapVal w kap t K X T >>> (t + w - del))) del

/-- The records of `iqWrapAdd`: record `k` holds the outcome at the position `2·k` of the run,
the comparator's records at `2·k + 1`. -/
def wrapRec (w kap : Nat) (o : Nat → Bool) (k : Nat) : Bool :=
  if k ≤ w + kap - 2 then o (2 * k) else o (2 * k + 1)

/-- The tapes on which `iqWrapAdd` is live from the position `p`: every tag is its outcome. -/
def wrapLive (w kap del : Nat) (tape : Nat → Bool) (p : Nat) : Prop :=
  (∀ k < w - 1, tape (p + 2 * k + 1) = tape (p + 2 * k)) ∧
    (∀ k < kap - 1, tape (p + 2 * (w - 1) + 2 * k + 1) = tape (p + 2 * (w - 1) + 2 * k)) ∧
    tape (p + 2 * (w - 1) + 2 * (kap - 1) + 1) = tape (p + 2 * (w - 1) + 2 * (kap - 1)) ∧
    tape (p + 2 * (w - 1) + 2 * (kap - 1) + 2) = tape (p + 2 * (w - 1) + 2 * (kap - 1)) ∧
    ∀ k < del, tape (p + 2 * (w - 1) + 2 * (kap - 1) + 3 + 2 * k + 1) =
      tape (p + 2 * (w - 1) + 2 * (kap - 1) + 3 + 2 * k)

/-- **The registers of `iqWrapAdd` on the device**: the addend `[sA, sA + w)`, the target
`[tL, tL + t + w)`, the carries `[cB, cB + w)`, the pad `[zB, zB + kap)` and the records
`[cb, cb + w + kap + del − 1)`.  They are pairwise disjoint, but that the pad may lie among
the carries the constant's addition does not use, below the carry out. -/
structure WrapLay (w kap del t sA tL cB zB cb dim : Nat) : Prop where
  aLt : sA + w ≤ dim
  tLt : tL + (t + w) ≤ dim
  cLt : cB + w ≤ dim
  zLt : zB + kap ≤ dim
  rLt : cb + (w + kap + del - 1) ≤ dim
  sT : sA + w ≤ tL ∨ tL + (t + w) ≤ sA
  sC : sA + w ≤ cB ∨ cB + w ≤ sA
  sZ : sA + w ≤ zB ∨ zB + kap ≤ sA
  sR : sA + w ≤ cb ∨ cb + (w + kap + del - 1) ≤ sA
  tC : tL + (t + w) ≤ cB ∨ cB + w ≤ tL
  tZ : tL + (t + w) ≤ zB ∨ zB + kap ≤ tL
  tR : tL + (t + w) ≤ cb ∨ cb + (w + kap + del - 1) ≤ tL
  cR : cB + w ≤ cb ∨ cb + (w + kap + del - 1) ≤ cB
  zR : zB + kap ≤ cb ∨ cb + (w + kap + del - 1) ≤ zB
  zC : cB + w ≤ zB ∨ zB + kap ≤ cB ∨ (cB + (kap - 1) ≤ zB ∧ zB + kap ≤ cB + w - 1)

/-- Read a nest of segments at a wire whose place the context decides. -/
macro "seg_read" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (disch := omega) only [seg_in, seg_out, Nat.add_sub_cancel_left, $ts,*])

set_option maxHeartbeats 4000000 in
/-- **`iqWrapAdd(w, kap, del, K, sA, tW, tL, cB, zB, cb)` on words**, called on the caller's
wires.  The addend `X` on `[sA, sA + w)` is added into the top `w` bits of the target `T` on
`[tL, tL + t + w)`, `tW = tL + t`; the carries, the pad and the records clear.  It leaves the
target `wrapVal`, every other register as it was, and the outcomes in the records.  The
coefficient is `(√2/2)^(w + kap + del − 1)·(−1)^(o ∧ (h ⊕ κ))`, `o` the outcome of the carry
wire's release, `h` the carry out of the window addition (`wrapCarry`) and `κ` the comparison
of the top `del` bits (`wrapCmp`): there is no sign when the comparison is the carry. -/
theorem wrapAdd_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (w kap del K sA t tL cB zB cb : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [w, kap, del, K, sA, tL + t, tL, cB, zB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hkap : 2 ≤ kap) (hkw : kap ≤ w)
    (hdel : 2 ≤ del) (hdw : del ≤ w) (lay : WrapLay w kap del t sA tL cB zB cb dim)
    (X T : Nat) (s : WState) (hs : s.pend = none)
    (hX : ∀ i < w, s.word (sA + i) = X.testBit i)
    (hT : ∀ i < t + w, s.word (tL + i) = T.testBit i)
    (hC : ∀ j < w, s.word (cB + j) = false) (hZ : ∀ k < kap, s.word (zB + k) = false)
    (hR : ∀ k < w + kap + del - 1, s.word (cb + k) = false) :
    (exec iqGadgets ae dim true tape (d + 6) (.call "iqWrapAdd" args (.gen x)) env W s).Is s
      (wrapLive w kap del tape s.pos)
      ((Real.sqrt 2 / 2 : ℂ) ^ (w + kap + del - 1) *
        sgn (tape (s.pos + 2 * (w + kap - 2)) &&
          xor (wrapCarry w t X T) (wrapCmp w kap del t K X T)))
      (seg cb (w + kap + del - 1) (wrapRec w kap (fun j ↦ tape (s.pos + j)))
        (seg tL (t + w) (wrapVal w kap t K X T).testBit s.word))
      (2 * (w + kap + del) - 1) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqWrapAdd" = some d0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (d + 5) env W s hd0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  simp only at hX hT hC hZ hR
  have hw2 : 2 ≤ w := by omega
  have aLt := lay.aLt
  have tLt := lay.tLt
  have cLt := lay.cLt
  have zLt := lay.zLt
  have rLt := lay.rLt
  -- the registers, by wire
  have hX' : ∀ u, sA ≤ u → u < sA + w → g u = X.testBit (u - sA) := fun u h1 h2 ↦ by
    have := hX (u - sA) (by omega)
    rwa [show sA + (u - sA) = u by omega] at this
  have hT' : ∀ u, tL ≤ u → u < tL + (t + w) → g u = T.testBit (u - tL) := fun u h1 h2 ↦ by
    have := hT (u - tL) (by omega)
    rwa [show tL + (u - tL) = u by omega] at this
  have hC' : ∀ u, cB ≤ u → u < cB + w → g u = false := fun u h1 h2 ↦ by
    have := hC (u - cB) (by omega)
    rwa [show cB + (u - cB) = u by omega] at this
  have hZ' : ∀ u, zB ≤ u → u < zB + kap → g u = false := fun u h1 h2 ↦ by
    have := hZ (u - zB) (by omega)
    rwa [show zB + (u - zB) = u by omega] at this
  -- the values
  obtain ⟨h, hh⟩ : ∃ h : Bool, h = carryAtB X (T >>> t) w := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Nat, S = X + (T >>> t) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Nat, P = if h = true then K else 0 := ⟨_, rfl⟩
  obtain ⟨V1, hV1⟩ : ∃ V1 : Nat, V1 = setRegN T t w S := ⟨_, rfl⟩
  obtain ⟨V2, hV2⟩ : ∃ V2 : Nat, V2 = setRegN V1 0 kap (P + V1) := ⟨_, rfl⟩
  have hval : wrapVal w kap t K X T = V2 := by
    rw [hV2, hV1, hP, hS, hh]
    rfl
  have hcar : wrapCarry w t X T = h := by
    rw [hh]
    rfl
  have hcmp : wrapCmp w kap del t K X T =
      carryAtB (X >>> (w - del)) (cmplN del (V2 >>> (t + w - del))) del := by
    rw [← hval]
    rfl
  have bP : ∀ k, P.testBit k = (h && K.testBit k) := fun k ↦ by
    rw [hP]
    cases h <;> simp
  have bV1 : ∀ q, V1.testBit q = if t ≤ q ∧ q < t + w then S.testBit (q - t) else T.testBit q :=
    fun q ↦ by
      rw [hV1]
      exact testBit_setRegN T t w S q
  have bV2 : ∀ q, V2.testBit q = if q < kap then (P + V1).testBit q else V1.testBit q :=
    fun q ↦ by
      rw [hV2, testBit_setRegN]
      simp only [Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero]
  -- the words between the statements
  obtain ⟨g1, hg1⟩ : ∃ g1 : Word, g1 = seg (cB + w - 1) 1 (fun _ ↦ h)
      (seg (tL + t) w S.testBit (seg cb (w - 1) (fun k ↦ tape (pos + 2 * k)) g)) := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g2 : Word, g2 = seg zB kap P.testBit g1 := ⟨_, rfl⟩
  obtain ⟨g3, hg3⟩ : ∃ g3 : Word, g3 = seg tL kap (P + V1).testBit
      (seg (cb + w - 1) (kap - 1) (fun k ↦ tape (pos + 2 * (w - 1) + 2 * k)) g2) := ⟨_, rfl⟩
  obtain ⟨g4, hg4⟩ : ∃ g4 : Word, g4 = seg tL kap (P + V1).testBit
      (seg (cb + w - 1) (kap - 1) (fun k ↦ tape (pos + 2 * (w - 1) + 2 * k)) g1) := ⟨_, rfl⟩
  -- the window addition
  have hr1 : Rails (tri sA (tL + t) cB) w w dim := by
    have sT := lay.sT
    have sC := lay.sC
    have tC := lay.tC
    exact rails_tri dim (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hrc1 : RecsOff (tri sA (tL + t) cB) w w cb (w - 1) dim := by
    have sR := lay.sR
    have tR := lay.tR
    have cR := lay.cR
    exact recsOff_tri dim (by omega) (by omega) (by omega) (by omega)
  have hw1 : g = lab3 (wA (tri sA (tL + t) cB)) (wB (tri sA (tL + t) cB))
      (wC (tri sA (tL + t) cB)) w w g X.testBit (T >>> t).testBit (fun _ ↦ false) :=
    lab3_of_reads (fun i hi ↦ by rw [wA_tri]; exact hX i hi)
      (fun i hi ↦ by
        rw [wB_tri, Nat.testBit_shiftRight, Nat.add_assoc]
        exact hT (t + i) (by omega))
      (fun j hj ↦ by rw [wC_tri]; exact hC j hj)
  have conv1 : lab3 (wA (tri sA (tL + t) cB)) (wB (tri sA (tL + t) cB))
      (wC (tri sA (tL + t) cB)) w w
      (wr (fun k ↦ cb + k) (fun k ↦ tape (pos + 2 * k)) (w - 1) g) X.testBit
      (X + (T >>> t)).testBit (topCarry X (T >>> t) w) = g1 := by
    rw [lab3_seg (fun i _ ↦ wA_tri _ _ _ i) (fun i _ ↦ wB_tri _ _ _ i)
      (fun j _ ↦ wC_tri _ _ _ j), wr_seg, hg1, ← hS]
    have sT := lay.sT
    have sC := lay.sC
    have sR := lay.sR
    have tC := lay.tC
    have cR := lay.cR
    funext u
    have hcase : u = cB + w - 1 ∨ (cB ≤ u ∧ u < cB + w - 1) ∨ (tL + t ≤ u ∧ u < tL + t + w) ∨
        (sA ≤ u ∧ u < sA + w) ∨ (¬ (cB ≤ u ∧ u < cB + w) ∧ ¬ (tL + t ≤ u ∧ u < tL + t + w) ∧
          ¬ (sA ≤ u ∧ u < sA + w)) := by omega
    rcases hcase with hu | hu | hu | hu | hu
    · subst hu
      seg_read []
      rw [show cB + w - 1 - cB = w - 1 by omega, hh]
      exact update_eq _ _ _
    · seg_read []
      rw [hC' u (by omega) (by omega)]
      exact update_neq _ _ _ _ (by omega)
    · seg_read []
    · seg_read []
      exact (hX' u hu.1 hu.2).symm
    · seg_read []
  have r1pad : ∀ k < kap, g1 (zB + k) = false := fun k hk ↦ by
    have tZ := lay.tZ
    have zR := lay.zR
    have zC := lay.zC
    seg_read [hg1]
    exact hZ k hk
  have r1ctl : g1 (cB + w - 1) = h := by seg_read [hg1]
  have conv2 : wr (fun k ↦ zB + k)
      (fun k ↦ xor (g1 (zB + k)) (g1 (cB + w - 1) && K.testBit k)) kap g1 = g2 := by
    rw [wr_seg, hg2]
    exact seg_congr fun k hk ↦ by rw [r1pad k hk, r1ctl, bP, Bool.false_xor]
  -- the constant's addition
  have hr3 : Rails (tri zB tL cB) kap (kap - 1) dim := by
    have tZ := lay.tZ
    have tC := lay.tC
    have zC := lay.zC
    exact rails_tri dim (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hrc3 : RecsOff (tri zB tL cB) kap (kap - 1) (cb + w - 1) (kap - 1) dim := by
    have tR := lay.tR
    have cR := lay.cR
    have zR := lay.zR
    exact recsOff_tri dim (by omega) (by omega) (by omega) (by omega)
  have hw3 : g2 = lab3 (wA (tri zB tL cB)) (wB (tri zB tL cB)) (wC (tri zB tL cB)) kap
      (kap - 1) g2 P.testBit V1.testBit (fun _ ↦ false) :=
    lab3_of_reads (fun i hi ↦ by rw [wA_tri]; seg_read [hg2])
      (fun i hi ↦ by
        have tZ := lay.tZ
        have tC := lay.tC
        have tR := lay.tR
        rw [wB_tri, bV1]
        by_cases hti : t ≤ i
        · rw [ite_eq_left ⟨hti, by omega⟩]
          seg_read [hg2, hg1]
          congr 1
          omega
        · rw [ite_eq_right (fun hc ↦ hti hc.1)]
          seg_read [hg2, hg1]
          exact hT i (by omega))
      (fun j hj ↦ by
        have tC := lay.tC
        have cR := lay.cR
        have zC := lay.zC
        rw [wC_tri]
        seg_read [hg2, hg1]
        exact hC j (by omega))
  have hclr3 : ∀ k < kap - 1, g2 (cb + w - 1 + k) = false := fun k hk ↦ by
    have tR := lay.tR
    have cR := lay.cR
    have zR := lay.zR
    seg_read [hg2, hg1]
    rw [show cb + w - 1 + k = cb + (w - 1 + k) by omega]
    exact hR _ (by omega)
  have conv3 : lab3 (wA (tri zB tL cB)) (wB (tri zB tL cB)) (wC (tri zB tL cB)) kap (kap - 1)
      (wr (fun k ↦ cb + w - 1 + k) (fun k ↦ tape (pos + 2 * (w - 1) + 2 * k)) (kap - 1) g2)
      P.testBit (P + V1).testBit (fun _ ↦ false) = g3 := by
    rw [lab3_seg (fun i _ ↦ wA_tri _ _ _ i) (fun i _ ↦ wB_tri _ _ _ i)
      (fun j _ ↦ wC_tri _ _ _ j), wr_seg, hg3]
    have tC := lay.tC
    have tZ := lay.tZ
    have cR := lay.cR
    have zR := lay.zR
    have zC := lay.zC
    funext u
    have hcase : (cB ≤ u ∧ u < cB + (kap - 1)) ∨ (tL ≤ u ∧ u < tL + kap) ∨
        (zB ≤ u ∧ u < zB + kap) ∨ (¬ (cB ≤ u ∧ u < cB + (kap - 1)) ∧
          ¬ (tL ≤ u ∧ u < tL + kap) ∧ ¬ (zB ≤ u ∧ u < zB + kap)) := by omega
    rcases hcase with hu | hu | hu | hu
    · seg_read [hg2, hg1]
      exact (hC' u (by omega) (by omega)).symm
    · seg_read []
    · seg_read [hg2]
    · seg_read []
  have r3pad : ∀ k < kap, g3 (zB + k) = P.testBit k := fun k hk ↦ by
    have tZ := lay.tZ
    have zR := lay.zR
    seg_read [hg3, hg2]
  have r3ctl : g3 (cB + w - 1) = h := by
    have tC := lay.tC
    have cR := lay.cR
    have zC := lay.zC
    seg_read [hg3, hg2, hg1]
  have conv4 : wr (fun k ↦ zB + k)
      (fun k ↦ xor (g3 (zB + k)) (g3 (cB + w - 1) && K.testBit k)) kap g3 = g4 := by
    rw [wr_seg]
    have tZ := lay.tZ
    have zR := lay.zR
    have zC := lay.zC
    funext u
    by_cases hu : zB ≤ u ∧ u < zB + kap
    · rw [seg_in hu.1 hu.2, r3pad (u - zB) (by omega), r3ctl, bP, Bool.xor_self]
      seg_read [hg4, hg1]
      exact (hZ' u hu.1 hu.2).symm
    · have hu' : u < zB ∨ zB + kap ≤ u := by omega
      rw [seg_out hu', hg3, hg4, hg2]
      simp only [seg, hu, ite_false]
  -- the comparison
  have hr5 : Rails (tri (sA + w - del) (tL + t + w - del) (cB + w - del)) del del dim := by
    have sT := lay.sT
    have sC := lay.sC
    have tC := lay.tC
    exact rails_tri dim (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hrc5 : RecsOff (tri (sA + w - del) (tL + t + w - del) (cB + w - del)) del del
      (cb + w + kap - 2) (del + 1) dim := by
    have sR := lay.sR
    have tR := lay.tR
    have cR := lay.cR
    exact recsOff_tri dim (by omega) (by omega) (by omega) (by omega)
  have hw5 : g4 = lab3 (wA (tri (sA + w - del) (tL + t + w - del) (cB + w - del)))
      (wB (tri (sA + w - del) (tL + t + w - del) (cB + w - del)))
      (wC (tri (sA + w - del) (tL + t + w - del) (cB + w - del))) del del g4
      (X >>> (w - del)).testBit (V2 >>> (t + w - del)).testBit
      (update (fun _ ↦ false) (del - 1) h) :=
    lab3_of_reads
      (fun i hi ↦ by
        have sT := lay.sT
        have sC := lay.sC
        have sR := lay.sR
        rw [wA_tri, Nat.testBit_shiftRight]
        seg_read [hg4, hg1]
        rw [show sA + w - del + i = sA + (w - del + i) by omega]
        exact hX _ (by omega))
      (fun i hi ↦ by
        have tC := lay.tC
        have tR := lay.tR
        rw [wB_tri, Nat.testBit_shiftRight, bV2]
        by_cases hq : t + w - del + i < kap
        · rw [ite_eq_left hq]
          seg_read [hg4]
          congr 1
          omega
        · rw [ite_eq_right hq, bV1, ite_eq_left ⟨by omega, by omega⟩]
          seg_read [hg4, hg1]
          congr 1
          omega)
      (fun j hj ↦ by
        have tC := lay.tC
        have cR := lay.cR
        rw [wC_tri]
        by_cases hjd : j = del - 1
        · subst hjd
          rw [update_eq, show cB + w - del + (del - 1) = cB + w - 1 by omega]
          seg_read [hg4, hg1]
        · rw [update_neq _ _ _ _ hjd]
          seg_read [hg4, hg1]
          rw [show cB + w - del + j = cB + (w - del + j) by omega]
          exact hC _ (by omega))
  have hclr5 : ∀ k < del + 1, g4 (cb + w + kap - 2 + k) = false := fun k hk ↦ by
    have tR := lay.tR
    have cR := lay.cR
    seg_read [hg4, hg1]
    rw [show cb + w + kap - 2 + k = cb + (w + kap - 2 + k) by omega]
    exact hR _ (by omega)
  have conv5 : lab3 (wA (tri (sA + w - del) (tL + t + w - del) (cB + w - del)))
      (wB (tri (sA + w - del) (tL + t + w - del) (cB + w - del)))
      (wC (tri (sA + w - del) (tL + t + w - del) (cB + w - del))) del del
      (wr (fun k ↦ cb + w + kap - 2 + 1 + k)
        (fun k ↦ tape (pos + 2 * (w - 1) + 2 * (kap - 1) + 3 + 2 * k)) del
        (update g4 (cb + w + kap - 2) (tape (pos + 2 * (w - 1) + 2 * (kap - 1)))))
      (X >>> (w - del)).testBit (V2 >>> (t + w - del)).testBit (fun _ ↦ false) =
      seg cb (w + kap + del - 1) (wrapRec w kap (fun j ↦ tape (pos + j)))
        (seg tL (t + w) V2.testBit g) := by
    rw [lab3_seg (fun i _ ↦ wA_tri _ _ _ i) (fun i _ ↦ wB_tri _ _ _ i)
      (fun j _ ↦ wC_tri _ _ _ j), wr_seg, ← seg_one]
    funext u
    by_cases hrec : cb ≤ u ∧ u < cb + (w + kap + del - 1)
    · -- the records
      have sR := lay.sR
      have tR := lay.tR
      have cR := lay.cR
      have hcase : u < cb + (w - 1) ∨ (cb + (w - 1) ≤ u ∧ u < cb + w + kap - 2) ∨
          u = cb + w + kap - 2 ∨ cb + w + kap - 1 ≤ u := by omega
      rcases hcase with hu | hu | hu | hu <;>
        seg_read [hg4, hg1, wrapRec, ite_eq_left, ite_eq_right] <;> congr 1 <;> omega
    · by_cases htg : tL ≤ u ∧ u < tL + (t + w)
      · -- the target
        have sT := lay.sT
        have tC := lay.tC
        have hcase : tL + t + w - del ≤ u ∨ (u < tL + t + w - del ∧ u < tL + kap) ∨
            (u < tL + t + w - del ∧ tL + kap ≤ u ∧ tL + t ≤ u) ∨
            (u < tL + t + w - del ∧ tL + kap ≤ u ∧ u < tL + t) := by omega
        rcases hcase with hu | hu | hu | hu
        · seg_read []
          rw [Nat.testBit_shiftRight]
          congr 1
          omega
        · seg_read [hg4]
          rw [bV2, ite_eq_left (by omega)]
        · seg_read [hg4, hg1]
          rw [bV2, ite_eq_right (by omega), bV1, ite_eq_left ⟨by omega, by omega⟩]
          congr 1
          omega
        · seg_read [hg4, hg1]
          rw [bV2, ite_eq_right (by omega), bV1, ite_eq_right (by omega)]
          exact hT' u htg.1 htg.2
      · by_cases had : sA ≤ u ∧ u < sA + w
        · -- the addend
          have sT := lay.sT
          have sC := lay.sC
          by_cases hu : sA + w - del ≤ u
          · seg_read []
            rw [Nat.testBit_shiftRight, hX' u had.1 had.2]
            congr 1
            omega
          · seg_read [hg4, hg1]
        · by_cases hca : cB ≤ u ∧ u < cB + w
          · -- the carries
            have sC := lay.sC
            have tC := lay.tC
            by_cases hu : cB + w - del ≤ u
            · seg_read []
              exact (hC' u hca.1 hca.2).symm
            · seg_read [hg4, hg1]
          · seg_read [hg4, hg1]
  -- the run, statement by statement
  refine WRun.Is.congr
    (L := (∀ k < w - 1, tape (pos + 2 * k + 1) = tape (pos + 2 * k)) ∧
      (∀ k < kap - 1, tape (pos + 2 * (w - 1) + 2 * k + 1) = tape (pos + 2 * (w - 1) + 2 * k)) ∧
      tape (pos + 2 * (w - 1) + 2 * (kap - 1) + 1) = tape (pos + 2 * (w - 1) + 2 * (kap - 1)) ∧
      tape (pos + 2 * (w - 1) + 2 * (kap - 1) + 2) = tape (pos + 2 * (w - 1) + 2 * (kap - 1)) ∧
      ∀ k < del, tape (pos + 2 * (w - 1) + 2 * (kap - 1) + 3 + 2 * k + 1) =
        tape (pos + 2 * (w - 1) + 2 * (kap - 1) + 3 + 2 * k))
    (c := (Real.sqrt 2 / 2 : ℂ) ^ (w - 1) * ((Real.sqrt 2 / 2 : ℂ) ^ (kap - 1) *
      ((Real.sqrt 2 / 2 : ℂ) ^ (del + 1) *
        sgn (tape (pos + 2 * (w - 1) + 2 * (kap - 1)) &&
          xor h (carryAtB (X >>> (w - del)) (cmplN del (V2 >>> (t + w - del))) del)))))
    (f := seg cb (w + kap + del - 1) (wrapRec w kap (fun j ↦ tape (pos + j)))
      (seg tL (t + w) V2.testBit g))
    (n := 2 * (w - 1) + (2 * (kap - 1) + (2 * del + 3))) ?_ Iff.rfl (fun _ ↦ ?_) (fun _ ↦ ?_)
    (by omega)
  · rw [exec_seq]
    refine WRun.Is.bind ((addCarry_run ae dim tape hr1 hw2 cb hrc1 X (T >>> t) g d _
      (fun u ↦ u) _ _ ?_ ?_ ⟨c, g, none, pos⟩ rfl hw1 (fun k hk ↦ hR k (by omega))).congr
      Iff.rfl (fun _ ↦ rfl) (fun _ ↦ conv1) rfl) (fun _ ↦ ?_)
    · simp [nexpr_eval]
    · funext z
      simp [nexpr_eval, tri, idxVar]
    rw [exec_seq]
    refine WRun.Is.after_word ((cxConst_run ae dim tape (d + 3) _ (fun u ↦ u) _ _ (cB + w - 1)
      zB 1 kap K ?_ (fun u ↦ u) ?_ (cB + w - 1) rfl (fun k ↦ zB + k) ?_ ?_ ?_ ?_ ?_
      ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (w - 1), g1, none, pos + 2 * (w - 1)⟩ rfl).trans
      (congrArg (fun G ↦ WRun.st (WState.setWord
        ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (w - 1), g1, none, pos + 2 * (w - 1)⟩ G)) conv2)) ?_
    · simp [nexpr_eval]
    · exact funext fun u ↦ (idxVar_eval ae u _).symm
    · intro k _
      show zB + 1 * k = zB + k
      rw [Nat.one_mul]
    · exact fun i j _ _ e ↦ Nat.add_left_cancel e
    · intro k hk
      show zB + k < dim
      omega
    · omega
    · intro k hk
      have zC := lay.zC
      show cB + w - 1 ≠ zB + k
      omega
    rw [exec_seq]
    refine WRun.Is.bind ((addNoCarry_run ae dim tape hr3 hkap (cb + w - 1) hrc3 P V1 g2 (d + 1) _
      (fun u ↦ u) _ _ ?_ ?_ ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (w - 1), g2, none, pos + 2 * (w - 1)⟩
      rfl hw3 hclr3).congr Iff.rfl (fun _ ↦ rfl) (fun _ ↦ conv3) rfl) (fun _ ↦ ?_)
    · simp [nexpr_eval]
    · funext z
      simp [nexpr_eval, tri, idxVar]
    rw [exec_seq]
    refine WRun.Is.after_word ((cxConst_run ae dim tape (d + 3) _ (fun u ↦ u) _ _ (cB + w - 1)
      zB 1 kap K ?_ (fun u ↦ u) ?_ (cB + w - 1) rfl (fun k ↦ zB + k) ?_ ?_ ?_ ?_ ?_
      ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (w - 1) * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1), g3, none,
        pos + 2 * (w - 1) + 2 * (kap - 1)⟩ rfl).trans
      (congrArg (fun G ↦ WRun.st (WState.setWord
        ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (w - 1) * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1), g3, none,
          pos + 2 * (w - 1) + 2 * (kap - 1)⟩ G)) conv4)) ?_
    · simp [nexpr_eval]
    · exact funext fun u ↦ (idxVar_eval ae u _).symm
    · intro k _
      show zB + 1 * k = zB + k
      rw [Nat.one_mul]
    · exact fun i j _ _ e ↦ Nat.add_left_cancel e
    · intro k hk
      show zB + k < dim
      omega
    · omega
    · intro k hk
      have zC := lay.zC
      show cB + w - 1 ≠ zB + k
      omega
    refine (mbuLT_run ae dim tape hr5 hdel (cb + w + kap - 2) hrc5 (X >>> (w - del))
      (V2 >>> (t + w - del)) (cmplN del (V2 >>> (t + w - del))) (fun i hi ↦ testBit_cmplN hi) h
      g4 d _ (fun u ↦ u) _ _ ?_ ?_
      ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (w - 1) * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1), g4, none,
        pos + 2 * (w - 1) + 2 * (kap - 1)⟩ rfl hw5 hclr5).congr Iff.rfl (fun _ ↦ rfl)
      (fun _ ↦ conv5) rfl
    · simp [nexpr_eval]
    · funext z
      simp [nexpr_eval, tri, idxVar]
  · show _ = (Real.sqrt 2 / 2 : ℂ) ^ (w + kap + del - 1) *
      sgn (tape (pos + 2 * (w + kap - 2)) && xor (wrapCarry w t X T) (wrapCmp w kap del t K X T))
    rw [hcar, hcmp, show pos + 2 * (w + kap - 2) = pos + 2 * (w - 1) + 2 * (kap - 1) by omega,
      ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add,
      show w - 1 + (kap - 1) + (del + 1) = w + kap + del - 1 by omega]
  · show _ = seg cb (w + kap + del - 1) (wrapRec w kap (fun j ↦ tape (pos + j)))
      (seg tL (t + w) (wrapVal w kap t K X T).testBit g)
    rw [hval]

/-! ## The modular addition on registers -/

/-- **The registers of a modular gadget on the device**: the first operand `[aB, aB + n)`, the
second `[bB, bB + n)`, the carries `[cB, cB + n)` and `r` records from `cb`, pairwise
disjoint. -/
structure ModLay (n r aB bB cB cb dim : Nat) : Prop where
  aLt : aB + n ≤ dim
  bLt : bB + n ≤ dim
  cLt : cB + n ≤ dim
  rLt : cb + r ≤ dim
  ab : aB + n ≤ bB ∨ bB + n ≤ aB
  ac : aB + n ≤ cB ∨ cB + n ≤ aB
  ar : aB + n ≤ cb ∨ cb + r ≤ aB
  bc : bB + n ≤ cB ∨ cB + n ≤ bB
  br : bB + n ≤ cb ∨ cb + r ≤ bB
  cr : cB + n ≤ cb ∨ cb + r ≤ cB

/-- The modular addition's registers are a wrap addition's, the pad among the carries. -/
theorem ModLay.wrap {n kap del aB bB cB cb dim : Nat}
    (L : ModLay n (n + kap + del - 1) aB bB cB cb dim) (hk : 2 * kap + 1 ≤ n) :
    WrapLay n kap del 0 aB bB cB (cB + kap) cb dim :=
  { aLt := L.aLt
    tLt := by have := L.bLt; omega
    cLt := L.cLt
    zLt := by have := L.cLt; omega
    rLt := L.rLt
    sT := by have := L.ab; omega
    sC := L.ac
    sZ := by have := L.ac; omega
    sR := L.ar
    tC := by have := L.bc; omega
    tZ := by have := L.bc; omega
    tR := by have := L.br; omega
    cR := L.cr
    zR := by have := L.cr; omega
    zC := Or.inr (Or.inr ⟨by omega, by omega⟩) }

/-- **`iqModAddAt(n, kap, del, K, cb, aB, bB, cB)` on words**, called on the caller's wires:
the wrap addition on the whole register, the pad on the carries `[cB + kap, cB + 2·kap)`.
The second operand `T` on `[bB, bB + n)` becomes `wrapVal n kap 0 K X T`: the sum's `n` low
bits, and `K` added into its `kap` low bits when the sum carried out. -/
theorem modAddAt_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n kap del K cb aB bB cB : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, kap, del, K, cb, aB, bB, cB])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hkap : 2 ≤ kap) (hk : 2 * kap + 1 ≤ n)
    (hdel : 2 ≤ del) (hdw : del ≤ n) (lay : ModLay n (n + kap + del - 1) aB bB cB cb dim)
    (X T : Nat) (s : WState) (hs : s.pend = none)
    (hX : ∀ i < n, s.word (aB + i) = X.testBit i) (hT : ∀ i < n, s.word (bB + i) = T.testBit i)
    (hC : ∀ j < n, s.word (cB + j) = false)
    (hR : ∀ k < n + kap + del - 1, s.word (cb + k) = false) :
    (exec iqGadgets ae dim true tape (d + 7) (.call "iqModAddAt" args (.gen x)) env W s).Is s
      (wrapLive n kap del tape s.pos)
      ((Real.sqrt 2 / 2 : ℂ) ^ (n + kap + del - 1) *
        sgn (tape (s.pos + 2 * (n + kap - 2)) &&
          xor (wrapCarry n 0 X T) (wrapCmp n kap del 0 K X T)))
      (seg cb (n + kap + del - 1) (wrapRec n kap (fun j ↦ tape (s.pos + j)))
        (seg bB n (wrapVal n kap 0 K X T).testBit s.word))
      (2 * (n + kap + del) - 1) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqModAddAt" = some d0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (d + 6) env W s hd0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  refine WRun.Is.of_eq rfl ((wrapAdd_run ae dim tape d _ (fun u ↦ u) _ _ n kap del K aB 0 bB cB
    (cB + kap) cb ?_ ?_ hkap (by omega) hdel hdw (lay.wrap hk) X T s hs hX ?_ hC ?_ hR).congr
    Iff.rfl (fun _ ↦ rfl) (fun _ ↦ ?_) rfl)
  · simp [nexpr_eval]
  · exact fun u ↦ idxVar_eval ae u _
  · rw [Nat.zero_add]
    exact hT
  · intro k hk'
    rw [Nat.add_assoc]
    exact hC _ (by omega)
  · rw [Nat.zero_add]

#verify_clean rails_tri
#verify_clean recsOff_tri
#verify_clean xLoop_run
#verify_clean xorConst_run
#verify_clean cxConst_run
#verify_clean wrapAdd_run
#verify_clean modAddAt_run

end FormalRV.Audit.IonQ.Compilation.Run
