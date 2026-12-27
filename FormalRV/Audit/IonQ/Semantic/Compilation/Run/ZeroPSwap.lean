import FormalRV.Audit.IonQ.Semantic.Compilation.Run.HalveMod

/-!
# The swap of zero and the modulus, on words

`iqZeroPSwap(n, tau, K, ctl, bB, cB, cb)` XORs the constant `2^n − K` into a register of `n`
wires when a control wire is set and the register's top `tau` bits all equal its low bit: it
exchanges the two representatives `0` and `2^n − K` of zero and leaves the other values of a
reduced register alone.  The top bits are compared with the low bit in place, an AND ladder
from the control gathers the condition, the constant is XORed under the ladder's last wire, and
the ladder is released by measurement.

* `xcxLoop_run`, `cxxTop_run`, `xcxTop_run`: the comparison of the top bits with the low bit,
  written as a segment, in either order of the two gates.
* `andRel_run`: one release of an AND wire that holds the AND of its operands: a run of one
  release with no sign.
* `zeroPSwap_run`: a run of `tau` releases.  When the top `tau` bits of `2^n − K` equal its
  low bit (`modulus_top_eq_low`: an odd `K ≤ 2^(n − tau)`), the XOR keeps the ladder's
  condition and every release finds the AND of its operands.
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

/-! ## The top bits compared with the low bit -/

/-- **A loop of `X(q); CX(a, q)`**: every target becomes the complement of its XOR with the
control wire.  The loop of `ModAdd.cxxLoop_run` with its two gates in the other order. -/
theorem xcxLoop_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (v : String) (top a q q' : GExpr)
    (n : Nat) (hn : top.eval env ae = n) (c : Nat)
    (ha : ∀ k < n, W (a.eval ((v, 0 + k) :: env) ae) = c) (T : Nat → Nat)
    (hT : ∀ k < n, W (q.eval ((v, 0 + k) :: env) ae) = T k)
    (hT' : ∀ k < n, W (q'.eval ((v, 0 + k) :: env) ae) = T k)
    (hinj : ∀ i j, i < n → j < n → T i = T j → i = j) (hlt : ∀ k < n, T k < dim) (hc : c < dim)
    (hcT : ∀ k < n, T k ≠ c) (s : WState) (hs : s.pend = none) :
    exec iqGadgets ae dim true tape (d + 1) (.forRange v (.lit 0) top (.seq (.X q') (.CX a q)))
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
  have hx : ∀ u w : Bool, xor (!u) w = !xor u w := by decide
  refine (exec_seq_st _ _ _ _ _ _ _ _ _ _ _
    (s₁ := ⟨c', update (wr T b k s.word) (T k) (!s.word (T k)), none, pos'⟩) ?_).trans ?_
  · rw [exec_X iqGadgets ae dim true tape d _ W rfl _ (by rw [hT' k hk]; exact hlt k hk),
      hT' k hk]
    show WRun.st ⟨c', update (wr T b k s.word) (T k) (!wr T b k s.word (T k)), none, pos'⟩ = _
    rw [hGt]
  rw [exec_CX iqGadgets ae dim true tape d _ W rfl _ _ (by rw [ha k hk]; exact hc)
    (by rw [hT k hk]; exact hlt k hk) (by rw [ha k hk, hT k hk]; exact (hcT k hk).symm),
    hT k hk, ha k hk]
  show WRun.st ⟨c', update (update (wr T b k s.word) (T k) (!s.word (T k))) (T k)
    (xor (update (wr T b k s.word) (T k) (!s.word (T k)) (T k))
      (update (wr T b k s.word) (T k) (!s.word (T k)) c)), none, pos'⟩ = _
  rw [update_eq, update_neq _ _ _ _ (hcT k hk).symm, hGc, update_idem]
  exact congrArg (fun g ↦ WRun.st (⟨c', g, none, pos'⟩ : WState))
    (wr_step k ((hx _ _).trans hbk.symm))

/-- Writes down from the wire `top − 1` are a segment. -/
theorem wr_rev_seg (top : Nat) (φ : Nat → Bool) (f : Word) :
    ∀ m, m ≤ top → wr (fun k ↦ top - 1 - k) (fun k ↦ φ (top - 1 - k)) m f =
      seg (top - m) m (fun j ↦ φ (top - m + j)) f
  | 0, _ => seg_zero.symm
  | m + 1, h => by
      show update (wr (fun k ↦ top - 1 - k) (fun k ↦ φ (top - 1 - k)) m f) (top - 1 - m)
        (φ (top - 1 - m)) = _
      rw [wr_rev_seg top φ f m (by omega), show top - 1 - m = top - m - 1 by omega,
        show top - (m + 1) = top - m - 1 by omega]
      exact seg_grow_down (by omega)

/-- **The top `tau` bits compared with the low bit**, the `CX` first: each of the wires
`bB + n − 1 − i`, `i < tau`, becomes whether it equals the wire `bB`. -/
theorem cxxTop_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (v : String) (top a q q' : GExpr)
    (n tau bB : Nat) (hn : top.eval env ae = tau)
    (ha : ∀ k < tau, W (a.eval ((v, 0 + k) :: env) ae) = bB)
    (hT : ∀ k < tau, W (q.eval ((v, 0 + k) :: env) ae) = bB + n - 1 - k)
    (hT' : ∀ k < tau, W (q'.eval ((v, 0 + k) :: env) ae) = bB + n - 1 - k)
    (htn : tau + 1 ≤ n) (hb : bB + n ≤ dim) (s : WState) (hs : s.pend = none) :
    exec iqGadgets ae dim true tape (d + 1) (.forRange v (.lit 0) top (.seq (.CX a q) (.X q')))
        env W s =
      .st (s.setWord (seg (bB + n - tau) tau
        (fun j ↦ !(xor (s.word (bB + n - tau + j)) (s.word bB))) s.word)) :=
  (cxxLoop_run ae dim tape d env W v top a q q' tau hn bB ha (fun k ↦ bB + n - 1 - k) hT hT'
    (fun i j hi hj e ↦ by
      have e' : bB + n - 1 - i = bB + n - 1 - j := e
      omega)
    (fun k hk ↦ by show bB + n - 1 - k < dim; omega) (by omega)
    (fun k hk ↦ by show bB + n - 1 - k ≠ bB; omega) s hs).trans
    (congrArg (fun G ↦ WRun.st (s.setWord G))
      (wr_rev_seg (bB + n) (fun u ↦ !(xor (s.word u) (s.word bB))) s.word tau (by omega)))

/-- **The top `tau` bits compared with the low bit**, the `X` first. -/
theorem xcxTop_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (v : String) (top a q q' : GExpr)
    (n tau bB : Nat) (hn : top.eval env ae = tau)
    (ha : ∀ k < tau, W (a.eval ((v, 0 + k) :: env) ae) = bB)
    (hT : ∀ k < tau, W (q.eval ((v, 0 + k) :: env) ae) = bB + n - 1 - k)
    (hT' : ∀ k < tau, W (q'.eval ((v, 0 + k) :: env) ae) = bB + n - 1 - k)
    (htn : tau + 1 ≤ n) (hb : bB + n ≤ dim) (s : WState) (hs : s.pend = none) :
    exec iqGadgets ae dim true tape (d + 1) (.forRange v (.lit 0) top (.seq (.X q') (.CX a q)))
        env W s =
      .st (s.setWord (seg (bB + n - tau) tau
        (fun j ↦ !(xor (s.word (bB + n - tau + j)) (s.word bB))) s.word)) :=
  (xcxLoop_run ae dim tape d env W v top a q q' tau hn bB ha (fun k ↦ bB + n - 1 - k) hT hT'
    (fun i j hi hj e ↦ by
      have e' : bB + n - 1 - i = bB + n - 1 - j := e
      omega)
    (fun k hk ↦ by show bB + n - 1 - k < dim; omega) (by omega)
    (fun k hk ↦ by show bB + n - 1 - k ≠ bB; omega) s hs).trans
    (congrArg (fun G ↦ WRun.st (s.setWord G))
      (wr_rev_seg (bB + n) (fun u ↦ !(xor (s.word u) (s.word bB))) s.word tau (by omega)))

/-! ## One release -/

theorem relSum_one : ∀ k, relSum (fun _ ↦ 1) k = k
  | 0 => rfl
  | k + 1 => by
      show relSum (fun _ ↦ 1) k + 1 = k + 1
      rw [relSum_one k]

/-- **`iqAndRelease(r) @ pick3(a, b, t)` on words**, on the caller's wires: the wire `t`, which
holds the AND of the wires `a` and `b`, is cleared into the record `r`.  A run of one release;
no sign is left. -/
theorem andRel_run (d : Nat) (env : VarEnv) (args : List GExpr) (x : GExpr) (r a b t : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [r])
    (hx : ∀ z, x.eval ((idxVar, z) :: env) ae = pick3 a b t z) (ha : a < dim) (hb : b < dim)
    (ht : t < dim) (hr : r < dim) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (har : a ≠ r)
    (hbr : b ≠ r) (htr : t ≠ r) (s : WState) (hs : s.pend = none) (hrec : s.word r = false)
    (hsign : s.word t = (s.word a && s.word b)) :
    Rel tape (exec iqGadgets ae dim true tape (d + 2) (.call "iqAndRelease" args (.gen x)) env
      (fun u ↦ u) s) s 1 (update (update s.word t false) r (tape s.pos)) := by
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
  have hv2 : V' 2 = t := by
    rw [hV']
    show x.eval _ ae = _
    rw [hx, pick3_two]
  have cell := andRelease_run ae dim tape d env (fun u ↦ u) args x r hargs V' hV'
    (by rw [hv0]; exact ha) (by rw [hv1]; exact hb) (by rw [hv2]; exact ht)
    (by rw [hv0, hv1]; exact hab) (by rw [hv0, hv2]; exact hat) (by rw [hv1, hv2]; exact hbt)
    hr (by rw [hv0]; exact har) (by rw [hv1]; exact hbr) (by rw [hv2]; exact htr) s hs hrec
  rw [hv0, hv1, hv2] at cell
  unfold Rel relLive
  refine cell.congr ⟨fun h k hk ↦ ?_, fun h ↦ h 0 Nat.one_pos⟩ (fun _ ↦ ?_) (fun _ ↦ rfl) rfl
  · obtain rfl : k = 0 := by omega
    exact h
  · rw [hsign, Bool.xor_self, Bool.and_false]
    simp [sgn]

/-! ## The swap -/

/-- **The register after `iqZeroPSwap`**: XORed with `2^n − K` when the control is set and the
top `tau` bits all equal the low bit. -/
def zswapVal (n tau K : Nat) (z : Bool) (T : Nat) : Nat :=
  T ^^^ (if (z && topAll n tau T) = true then 2 ^ n - K else 0)

set_option maxHeartbeats 4000000 in
/-- **`iqZeroPSwap(n, tau, K, ctl, bB, cB, cb)` on words**, called on the caller's wires.  The
register `T` on `[bB, bB + n)` becomes `zswapVal n tau K z T`, `z` the control wire; the `tau`
ladder wires are clear before and after and the `tau` records hold the outcomes of the ladder's
release.  When the top `tau` bits of `2^n − K` equal its low bit, the XOR keeps the ladder's
condition, every release finds the AND of its operands, and the run is one of `tau` releases:
no sign. -/
theorem zeroPSwap_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n tau K ctl bB cB cb : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, tau, K, ctl, bB, cB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (htau : 2 ≤ tau) (htn : tau + 1 ≤ n)
    (hz : ctl < dim) (hb : bB + n ≤ dim) (hc : cB + tau ≤ dim) (hr : cb + tau ≤ dim)
    (hzb : ctl < bB ∨ bB + n ≤ ctl) (hzc : ctl < cB ∨ cB + tau ≤ ctl)
    (hzr : ctl < cb ∨ cb + tau ≤ ctl) (hbc : bB + n ≤ cB ∨ cB + tau ≤ bB)
    (hbr : bB + n ≤ cb ∨ cb + tau ≤ bB) (hcr : cB + tau ≤ cb ∨ cb + tau ≤ cB)
    (hP : ∀ j, n - tau ≤ j → j < n → (2 ^ n - K).testBit j = (2 ^ n - K).testBit 0) (T : Nat)
    (s : WState) (hs : s.pend = none) (hT : ∀ i < n, s.word (bB + i) = T.testBit i)
    (hC : ∀ j < tau, s.word (cB + j) = false) (hR : ∀ k < tau, s.word (cb + k) = false) :
    Rel tape (exec iqGadgets ae dim true tape (d + 3) (.call "iqZeroPSwap" args (.gen x)) env W
        s) s tau
      (seg cb tau (relOut tape s.pos)
        (seg bB n (zswapVal n tau K (s.word ctl) T).testBit s.word)) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqZeroPSwap" = some d0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (d + 2) env W s hd0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  simp only at hT hC hR
  have hTu : ∀ u, bB ≤ u → u < bB + n → g u = T.testBit (u - bB) := fun u h1 h2 ↦ by
    have := hT (u - bB) (by omega)
    rwa [show bB + (u - bB) = u by omega] at this
  have hC' : ∀ u, cB ≤ u → u < cB + tau → g u = false := fun u h1 h2 ↦ by
    have := hC (u - cB) (by omega)
    rwa [show cB + (u - cB) = u by omega] at this
  -- the values
  obtain ⟨z, hzv⟩ : ∃ z : Bool, z = g ctl := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Nat → Bool, E = fun m ↦ !(xor (T.testBit m) (T.testBit 0)) := ⟨_, rfl⟩
  have hEu : ∀ m, E m = !(xor (T.testBit m) (T.testBit 0)) := fun m ↦ by rw [hE]
  obtain ⟨φL, hφL⟩ : ∃ φL : Nat → Bool, φL = fun j ↦ (z && ladd E n (j + 1)) := ⟨_, rfl⟩
  have hφu : ∀ j, φL j = (z && ladd E n (j + 1)) := fun j ↦ by rw [hφL]
  have hφ0 : φL 0 = (z && E (n - 1)) := by
    rw [hφu]
    show (z && (true && E (n - 1))) = _
    rw [Bool.true_and]
  have hφstep : ∀ j, φL (j + 1) = (φL j && E (n - 1 - (j + 1))) := fun j ↦ by
    rw [hφu, hφu]
    show (z && (ladd E n (j + 1) && E (n - 1 - (j + 1)))) = _
    rw [Bool.and_assoc]
  obtain ⟨A, hA⟩ : ∃ A : Bool, A = (z && ladd E n tau) := ⟨_, rfl⟩
  obtain ⟨T', hT'v⟩ : ∃ T' : Nat, T' = T ^^^ (if A = true then 2 ^ n - K else 0) := ⟨_, rfl⟩
  have hzs : zswapVal n tau K (g ctl) T = T' := by
    rw [hT'v, hA, hzv, hE]
    rfl
  have bv' : ∀ k, T'.testBit k = xor (T.testBit k) (A && (2 ^ n - K).testBit k) := fun k ↦ by
    rw [hT'v, Nat.testBit_xor]
    cases A <;> simp
  obtain ⟨E', hE'⟩ : ∃ E' : Nat → Bool, E' = fun m ↦ !(xor (T'.testBit m) (T'.testBit 0)) :=
    ⟨_, rfl⟩
  have hE'u : ∀ m, E' m = !(xor (T'.testBit m) (T'.testBit 0)) := fun m ↦ by rw [hE']
  have hEE : ∀ m, n - tau ≤ m → m < n → E' m = E m := fun m h1 h2 ↦ by
    rw [hE'u, hEu, bv' m, bv' 0, hP m h1 h2, xor_cancel_right]
  have hsg : ∀ m, m + 1 < tau → φL (tau - 1 - m) = (φL (tau - 2 - m) && E' (n - tau + m)) :=
    fun m hm ↦ by
      have h := hφstep (tau - 2 - m)
      rw [show tau - 2 - m + 1 = tau - 1 - m by omega,
        show n - 1 - (tau - 1 - m) = n - tau + m by omega] at h
      rw [h, hEE _ (by omega) (by omega)]
  have hsl : φL 0 = (z && E' (n - 1)) := by rw [hφ0, hEE _ (by omega) (by omega)]
  -- the words between the gates
  obtain ⟨g1, hg1⟩ : ∃ g1 : Word, g1 = seg (bB + n - tau) tau (fun j ↦ E (n - tau + j)) g :=
    ⟨_, rfl⟩
  obtain ⟨g3, hg3⟩ : ∃ g3 : Word, g3 = seg cB tau φL g1 := ⟨_, rfl⟩
  obtain ⟨g4, hg4⟩ : ∃ g4 : Word, g4 = seg cB tau φL g := ⟨_, rfl⟩
  obtain ⟨g5, hg5⟩ : ∃ g5 : Word, g5 = seg bB n T'.testBit g4 := ⟨_, rfl⟩
  obtain ⟨g6, hg6⟩ : ∃ g6 : Word, g6 = seg (bB + n - tau) tau (fun j ↦ E' (n - tau + j)) g5 :=
    ⟨_, rfl⟩
  obtain ⟨stg, hstg⟩ : ∃ stg : Nat → Word, stg = fun m ↦ seg cb m (relOut tape pos)
      (seg (cB + tau - m) m (fun _ ↦ false) g6) := ⟨_, rfl⟩
  have hstgu : ∀ m, stg m = seg cb m (relOut tape pos)
      (seg (cB + tau - m) m (fun _ ↦ false) g6) := fun m ↦ by rw [hstg]
  have hstg0 : stg 0 = g6 := by rw [hstgu, seg_zero, seg_zero]
  -- the top bits compared
  have conv1 : seg (bB + n - tau) tau (fun j ↦ !(xor (g (bB + n - tau + j)) (g bB))) g = g1 := by
    rw [hg1]
    exact seg_congr fun j hj ↦ by
      rw [show bB + n - tau + j = bB + (n - tau + j) by omega, hT _ (by omega),
        show g bB = T.testBit 0 from hT 0 (by omega), hEu]
  have r1top : ∀ m, n - tau ≤ m → m < n → g1 (bB + m) = E m := fun m h1 h2 ↦ by
    seg_read [hg1]
    congr 1
    omega
  have r1c : ∀ j < tau, g1 (cB + j) = false := fun j hj ↦ by
    seg_read [hg1]
    exact hC j hj
  have r1z : g1 ctl = z := by
    seg_read [hg1]
    exact hzv.symm
  -- the ladder's first wire
  have conv2 : update g1 cB (xor (g1 cB) (g1 ctl && g1 (bB + n - 1))) = seg cB 1 φL g1 := by
    rw [show g1 cB = false from r1c 0 (by omega), r1z,
      show g1 (bB + n - 1) = E (n - 1) from by
        rw [show bB + n - 1 = bB + (n - 1) by omega]
        exact r1top _ (by omega) (by omega),
      Bool.false_xor, ← hφ0]
    funext u
    simp only [seg, update]
    split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)
  -- the ladder
  have rd1 : ∀ k, k < tau - 1 → seg cB (k + 1) φL g1 (cB + (1 + k)) = false := fun k hk ↦ by
    seg_read []
    exact r1c _ (by omega)
  have rd2 : ∀ k, k < tau - 1 → seg cB (k + 1) φL g1 (cB + k) = φL k := fun k hk ↦ by
    seg_read []
  have rd3 : ∀ k, k < tau - 1 →
      seg cB (k + 1) φL g1 (bB + n - 1 - (1 + k)) = E (n - 1 - (k + 1)) := fun k hk ↦ by
    seg_read []
    rw [show bB + n - 1 - (1 + k) = bB + (n - 1 - (k + 1)) by omega]
    exact r1top _ (by omega) (by omega)
  have hgrow : ∀ k, k < tau - 1 → update (seg cB (k + 1) φL g1) (cB + (1 + k))
      (xor false (φL k && E (n - 1 - (k + 1)))) = seg cB (k + 1 + 1) φL g1 := fun k hk ↦ by
    rw [Bool.false_xor, ← hφstep k, show cB + (1 + k) = cB + (k + 1) by omega]
    exact seg_grow_up
  have conv3 : seg cB (tau - 1 + 1) φL g1 = g3 := by
    rw [hg3, show tau - 1 + 1 = tau by omega]
  have r3top : ∀ u, bB + n - tau ≤ u → u < bB + n → g3 u = E (u - bB) := fun u h1 h2 ↦ by
    seg_read [hg3, hg1]
    congr 1
    omega
  have r3low0 : g3 (bB + 0) = T.testBit 0 := by
    seg_read [hg3, hg1]
    exact hT 0 (by omega)
  have r3low : g3 bB = T.testBit 0 := r3low0
  -- the top bits restored
  have conv4 : seg (bB + n - tau) tau (fun j ↦ !(xor (g3 (bB + n - tau + j)) (g3 bB))) g3 =
      g4 := by
    funext u
    by_cases hu : bB + n - tau ≤ u ∧ u < bB + n
    · rw [seg_in hu.1 (by omega), show bB + n - tau + (u - (bB + n - tau)) = u by omega,
        r3top u hu.1 hu.2, r3low, hEu, eqLow_inv, hg4, seg_out (by omega),
        hTu u (by omega) hu.2]
    · have hu' : u < bB + n - tau ∨ bB + n - tau + tau ≤ u := by omega
      have hu2 : ¬ (bB + n - tau ≤ u ∧ u < bB + n - tau + tau) := by omega
      rw [seg_out hu', hg3, hg4, hg1]
      simp only [seg, hu2, ite_false]
  have r4reg : ∀ k < n, g4 (bB + k) = T.testBit k := fun k hk ↦ by
    seg_read [hg4]
    exact hT k hk
  have r4ctl : g4 (cB + tau - 1) = A := by
    rw [show cB + tau - 1 = cB + (tau - 1) by omega, hg4, seg_in (by omega) (by omega),
      Nat.add_sub_cancel_left, hφu, show tau - 1 + 1 = tau by omega]
    exact hA.symm
  -- the modulus under the ladder's condition
  have conv5 : wr (fun k ↦ bB + k)
      (fun k ↦ xor (g4 (bB + k)) (g4 (cB + tau - 1) && (2 ^ n - K).testBit k)) n g4 = g5 := by
    rw [wr_seg, hg5]
    exact seg_congr fun k hk ↦ by
      rw [r4reg k hk, r4ctl, bv']
  have r5 : ∀ i < n, g5 (bB + i) = T'.testBit i := fun i hi ↦ by seg_read [hg5]
  have r5low : g5 bB = T'.testBit 0 := r5 0 (by omega)
  have conv6 : seg (bB + n - tau) tau (fun j ↦ !(xor (g5 (bB + n - tau + j)) (g5 bB))) g5 =
      stg 0 := by
    rw [hstg0, hg6]
    exact seg_congr fun j hj ↦ by
      rw [show bB + n - tau + j = bB + (n - tau + j) by omega, r5 _ (by omega), r5low, hE'u]
  -- the ladder released
  have r6lad : ∀ j < tau, g6 (cB + j) = φL j := fun j hj ↦ by seg_read [hg6, hg5, hg4]
  have r6top : ∀ m, n - tau ≤ m → m < n → g6 (bB + m) = E' m := fun m h1 h2 ↦ by
    seg_read [hg6]
    congr 1
    omega
  have r6ctl : g6 ctl = z := by
    seg_read [hg6, hg5, hg4]
    exact hzv.symm
  have r6rec : ∀ k < tau, g6 (cb + k) = false := fun k hk ↦ by
    seg_read [hg6, hg5, hg4]
    exact hR k hk
  have hst : ∀ (m u : Nat), (u < cb ∨ cb + m ≤ u) → (u < cB + tau - m ∨ cB + tau ≤ u) →
      m ≤ tau → stg m u = g6 u := fun m u h1 h2 hm ↦ by
    rw [hstgu, seg_out h1, seg_out (by omega)]
  have hrecM : ∀ m, m < tau → stg m (cb + m) = false := fun m hm ↦ by
    rw [hst m (cb + m) (by omega) (by omega) (by omega)]
    exact r6rec m hm
  have hsignM : ∀ m, m + 1 < tau → stg m (cB + tau - 1 - m) =
      (stg m (cB + tau - 2 - m) && stg m (bB + n - tau + m)) := fun m hm ↦ by
    rw [hst m (cB + tau - 1 - m) (by omega) (by omega) (by omega),
      hst m (cB + tau - 2 - m) (by omega) (by omega) (by omega),
      hst m (bB + n - tau + m) (by omega) (by omega) (by omega),
      show cB + tau - 1 - m = cB + (tau - 1 - m) by omega, r6lad _ (by omega),
      show cB + tau - 2 - m = cB + (tau - 2 - m) by omega, r6lad _ (by omega),
      show bB + n - tau + m = bB + (n - tau + m) by omega, r6top _ (by omega) (by omega)]
    exact hsg m hm
  have hstep : ∀ m, m < tau → update (update (stg m) (cB + tau - 1 - m) false) (cb + m)
      (tape (pos + 2 * m)) = stg (m + 1) := fun m hm ↦ by
    rw [hstgu, hstgu]
    funext u
    simp only [seg, update, relOut]
    split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)
  have hrecL : stg (1 + (tau - 2)) (cb + tau - 1) = false := by
    rw [show 1 + (tau - 2) = tau - 1 by omega, show cb + tau - 1 = cb + (tau - 1) by omega]
    exact hrecM _ (by omega)
  have hsignL : stg (1 + (tau - 2)) cB =
      (stg (1 + (tau - 2)) ctl && stg (1 + (tau - 2)) (bB + n - 1)) := by
    rw [show 1 + (tau - 2) = tau - 1 by omega,
      hst (tau - 1) cB (by omega) (by omega) (by omega),
      hst (tau - 1) ctl (by omega) (by omega) (by omega),
      hst (tau - 1) (bB + n - 1) (by omega) (by omega) (by omega),
      show g6 cB = φL 0 from r6lad 0 (by omega), r6ctl,
      show bB + n - 1 = bB + (n - 1) by omega, r6top _ (by omega) (by omega)]
    exact hsl
  have convL : update (update (stg (1 + (tau - 2))) cB false) (cb + tau - 1)
      (tape (pos + 2 * 1 + 2 * (tau - 2))) = stg tau := by
    have h := hstep (tau - 1) (by omega)
    rw [show cB + tau - 1 - (tau - 1) = cB by omega,
      show cb + (tau - 1) = cb + tau - 1 by omega,
      show pos + 2 * (tau - 1) = pos + 2 * 1 + 2 * (tau - 2) by omega,
      show tau - 1 + 1 = tau by omega] at h
    rw [show 1 + (tau - 2) = tau - 1 by omega]
    exact h
  -- the top bits restored
  have r7top : ∀ u, bB + n - tau ≤ u → u < bB + n → stg tau u = E' (u - bB) :=
    fun u h1 h2 ↦ by
      rw [hstgu]
      seg_read [hg6]
      congr 1
      omega
  have r7low0 : stg tau (bB + 0) = T'.testBit 0 := by
    rw [hstgu]
    seg_read [hg6, hg5]
  have r7low : stg tau bB = T'.testBit 0 := r7low0
  have conv8 : seg (bB + n - tau) tau (fun j ↦ !(xor (stg tau (bB + n - tau + j)) (stg tau bB)))
      (stg tau) = seg cb tau (relOut tape pos) (seg bB n T'.testBit g) := by
    funext u
    by_cases hu : bB + n - tau ≤ u ∧ u < bB + n
    · rw [seg_in hu.1 (by omega), show bB + n - tau + (u - (bB + n - tau)) = u by omega,
        r7top u hu.1 hu.2, r7low, hE'u, eqLow_inv]
      seg_read []
    · have hu' : u < bB + n - tau ∨ bB + n - tau + tau ≤ u := by omega
      rw [seg_out hu', hstgu]
      have hcase : (cb ≤ u ∧ u < cb + tau) ∨ (cB ≤ u ∧ u < cB + tau) ∨
          (bB ≤ u ∧ u < bB + n - tau) ∨ (¬ (cb ≤ u ∧ u < cb + tau) ∧
            ¬ (cB ≤ u ∧ u < cB + tau) ∧ ¬ (bB ≤ u ∧ u < bB + n)) := by omega
      rcases hcase with hw | hw | hw | hw
      · seg_read []
      · seg_read []
        exact (hC' u hw.1 hw.2).symm
      · seg_read [hg6, hg5]
      · seg_read [hg6, hg5, hg4]
  -- the run
  refine Rel.cast tape (r := 1 + (tau - 2 + 1))
    (f := seg cb tau (relOut tape pos) (seg bB n T'.testBit g)) ?_ (by omega) (by
      show _ = seg cb tau (relOut tape pos) (seg bB n (zswapVal n tau K (g ctl) T).testBit g)
      rw [hzs])
  rw [exec_seq]
  refine Rel.after_word tape ((cxxTop_run ae dim tape (d + 1) _ (fun u ↦ u) _ _ _ _ _ n tau bB
    ?_ ?_ ?_ ?_ htn hb ⟨c, g, none, pos⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨c, g, none, pos⟩ G)) conv1)) ?_
  · ev
  · intro k hk
    ev
  · intro k hk
    ev
  · intro k hk
    ev
  rw [exec_seq]
  refine Rel.after_word tape ((ccx_run ae dim tape (d + 1) _ (fun u ↦ u) _ _ _ ctl (bB + n - 1)
    cB ?_ ?_ ?_ hz (by omega) (by omega) (by omega) (by omega) (by omega) ⟨c, g1, none, pos⟩
    rfl).trans (congrArg (fun G ↦ WRun.st (WState.setWord ⟨c, g1, none, pos⟩ G)) conv2)) ?_
  · ev
  · ev
  · ev
  rw [exec_seq]
  refine Rel.after_word tape ((forRange_word iqGadgets ae dim true tape (d + 1) _ (fun u ↦ u)
    ⟨c, seg cB 1 φL g1, none, pos⟩ _ _ _ _ (tau - 1) 1 rfl ?_ (fun k ↦ seg cB (k + 1) φL g1)
    (fun k hk s' hs' hw' ↦ ?_) rfl rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨c, seg cB 1 φL g1, none, pos⟩ G)) conv3)) ?_
  · ev
  · obtain ⟨c', f', p', pos'⟩ := s'
    cases hs'
    simp only at hw'
    subst hw'
    refine (ccx_run ae dim tape (d + 1) _ (fun u ↦ u) _ _ _ (cB + k) (bB + n - 1 - (1 + k))
      (cB + (1 + k)) ?_ ?_ ?_ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      _ rfl).trans ?_
    · ev
    · ev
    · ev
    show WRun.st ⟨c', update (seg cB (k + 1) φL g1) (cB + (1 + k))
      (xor (seg cB (k + 1) φL g1 (cB + (1 + k)))
        (seg cB (k + 1) φL g1 (cB + k) && seg cB (k + 1) φL g1 (bB + n - 1 - (1 + k)))), none,
      pos'⟩ = _
    rw [rd1 k hk, rd2 k hk, rd3 k hk]
    exact congrArg (fun G ↦ WRun.st (⟨c', G, none, pos'⟩ : WState)) (hgrow k hk)
  rw [exec_seq]
  refine Rel.after_word tape ((xcxTop_run ae dim tape (d + 1) _ (fun u ↦ u) _ _ _ _ _ n tau bB
    ?_ ?_ ?_ ?_ htn hb ⟨c, g3, none, pos⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨c, g3, none, pos⟩ G)) conv4)) ?_
  · ev
  · intro k hk
    ev
  · intro k hk
    ev
  · intro k hk
    ev
  rw [exec_seq]
  refine Rel.after_word tape ((cxConst_run ae dim tape d _ (fun u ↦ u) _ _ (cB + tau - 1) bB 1
    n (2 ^ n - K) ?_ (fun u ↦ u) (funext fun u ↦ (idxVar_eval ae u _).symm) (cB + tau - 1) rfl
    (fun k ↦ bB + k) (fun k _ ↦ by show bB + 1 * k = bB + k; rw [Nat.one_mul])
    (fun i j _ _ e ↦ Nat.add_left_cancel e) (fun k hk ↦ by show bB + k < dim; omega)
    (by omega) (fun k hk ↦ by show cB + tau - 1 ≠ bB + k; omega) ⟨c, g4, none, pos⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨c, g4, none, pos⟩ G)) conv5)) ?_
  · simp [nexpr_eval]
  rw [exec_seq]
  refine Rel.after_word tape ((cxxTop_run ae dim tape (d + 1) _ (fun u ↦ u) _ _ _ _ _ n tau bB
    ?_ ?_ ?_ ?_ htn hb ⟨c, g5, none, pos⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨c, g5, none, pos⟩ G)) conv6)) ?_
  · ev
  · intro k hk
    ev
  · intro k hk
    ev
  · intro k hk
    ev
  rw [exec_seq]
  refine Rel.bind tape (Rel.word tape (andRel_run ae dim tape d _ _ _ cb (cB + tau - 2)
    (bB + n - tau) (cB + tau - 1) ?_ ?_ (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) ⟨c, stg 0, none, pos⟩ rfl
    (hrecM 0 (by omega)) (hsignM 0 (by omega))) (hstep 0 (by omega))) ?_
  · ev
  · intro z'
    simp [nexpr_eval, pick3, idxVar]
  rw [exec_seq]
  refine Rel.bind tape (Rel.cast tape (Rel.forRange tape iqGadgets ae dim true (d + 1) _
    (fun u ↦ u) _ _ _ _ (tau - 2) 1 rfl ?_ (fun _ ↦ 1) (fun k ↦ stg (1 + k)) (pos + 2 * 1)
    (fun k hk s' hs' hw' hp' ↦ ?_) _ rfl rfl rfl) (relSum_one _) rfl) ?_
  · ev
  · obtain ⟨c', f', p', pos'⟩ := s'
    cases hs'
    simp only at hw' hp'
    subst hw'
    have hpk : pos' = pos + 2 * (1 + k) := by
      rw [hp', chainPos_eq, relSum_one]
      omega
    subst hpk
    refine Rel.word tape (andRel_run ae dim tape d _ _ _ (cb + (1 + k))
      (cB + tau - 2 - (1 + k)) (bB + n - tau + (1 + k)) (cB + tau - 1 - (1 + k)) ?_ ?_
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) ⟨c', stg (1 + k), none, pos + 2 * (1 + k)⟩ rfl
      (hrecM (1 + k) (by omega)) (hsignM (1 + k) (by omega))) (hstep (1 + k) (by omega))
    · ev
    · intro z'
      simp [nexpr_eval, pick3, idxVar]
  rw [exec_seq]
  refine Rel.then_word tape (Rel.word tape (andRel_run ae dim tape d _ _ _ (cb + tau - 1) ctl
    (bB + n - 1) cB ?_ ?_ hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) ⟨_, stg (1 + (tau - 2)), none, _⟩ rfl hrecL hsignL) convL)
    ((xcxTop_run ae dim tape (d + 1) _ (fun u ↦ u) _ _ _ _ _ n tau bB ?_ ?_ ?_ ?_ htn hb
      ⟨_, stg tau, none, _⟩ rfl).trans
      (congrArg (fun G ↦ WRun.st (WState.setWord ⟨_, stg tau, none, _⟩ G)) conv8))
  · ev
  · intro z'
    simp [nexpr_eval, pick3, idxVar]
  · ev
  · intro k hk
    ev
  · intro k hk
    ev
  · intro k hk
    ev

#verify_clean xcxLoop_run
#verify_clean wr_rev_seg
#verify_clean cxxTop_run
#verify_clean xcxTop_run
#verify_clean andRel_run
#verify_clean zeroPSwap_run

end FormalRV.Audit.IonQ.Compilation.Run
