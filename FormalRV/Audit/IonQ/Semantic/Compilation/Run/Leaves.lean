import FormalRV.Audit.IonQ.Semantic.Bindings.Source
import FormalRV.Descent.Passes.Ground.GroundRun

/-!
# The runs of `IonQ.prog`'s gadgets on words: the measuring leaves

The premise left of the point addition (`Exact/Contracts.IqAdd`) is about the run of the authored
source on basis words by the reference interpreter (`GroundExec.exec`).  This folder describes
the runs of the gadgets, callees before callers, in the calculus of
`Descent/Passes/Ground/GroundRun` (`WRun.Is`).  A description holds for every wire function, so a
caller that places the gadget by a map uses it as it is.

* `andRelease_run`: `iqAndRelease(cb)`, the AND on the gadget's third wire released by
  measurement.  The run is live when the tag is the outcome `o`; the wire is left clear, the
  record holds `o`, and the coefficient is `(√2/2)·(−1)^(o ∧ (wire ⊕ a·b))`: `√2/2` when the wire
  holds the AND of the other two.
* `xClear_run`: `iqXClear(n, base, cb)`, a register measured in the `X` basis.  The run is live
  when every tag is its outcome; the register is left clear, the records hold the outcomes, and
  the coefficient is `(√2/2)^n` with the sign of the outcomes' inner product with the register's
  value, which the point addition's phase lookup repairs.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation.Run

open FormalRV.Framework FormalRV.Shor.Program.GateLang
open FormalRV.Descent.Passes.GroundExec
open FormalRV.QParamSpec.Hoare (Word)
open FormalRV.Audit.IonQ.Semantic.Bindings (iqGadgets)

variable (ae : ArrEnv) (dim : Nat) (tape : Nat → Bool)

/-- **`iqAndRelease(cb)` on words**, under any placement: the wire function `V` of the callee is
the caller's after the call's map. -/
theorem andRelease_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (cb : Nat) (hargs : args.map (fun e ↦ e.eval env ae) = [cb]) (V : Nat → Nat)
    (hV : V = fun w ↦ W (x.eval ((idxVar, w) :: env) ae))
    (h0 : V 0 < dim) (h1 : V 1 < dim) (h2 : V 2 < dim) (h01 : V 0 ≠ V 1) (h02 : V 0 ≠ V 2)
    (h12 : V 1 ≠ V 2) (hcb : cb < dim) (hc0 : V 0 ≠ cb) (hc1 : V 1 ≠ cb) (hc2 : V 2 ≠ cb)
    (s : WState) (hs : s.pend = none) (hrec : s.word cb = false) :
    (exec iqGadgets ae dim true tape (d + 2) (.call "iqAndRelease" args (.gen x)) env W s).Is s
      (tape (s.pos + 1) = tape s.pos)
      ((Real.sqrt 2 / 2 : ℂ) *
        sgn (tape s.pos && xor (s.word (V 2)) (s.word (V 0) && s.word (V 1))))
      (update (update s.word (V 2) false) cb (tape s.pos)) 2 := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqAndRelease" = some d0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (d + 1) env W s hd0 (by decide) args x (Or.inl rfl),
    ← hV]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  have hk : (GExpr.var "cb").eval (List.zip ["cb"] [cb] ++ env) ae = cb := by
    simp [nexpr_eval]
  have key := exec_release iqGadgets ae dim true tape d (List.zip ["cb"] [cb] ++ env) V hs
    (.lit 2) (.var "cb") (.ctrl (.lit 0) (.Rz (.lit 1) (.lit 0))) h2 (by rw [hk]; exact hcb)
    (by rw [hk]; exact hc2) (by rw [hk]; exact hrec) (fun f ↦ sgn (f (V 0) && f (V 1)))
    (fun s' hs' ↦ exec_CZ iqGadgets ae dim true tape d _ V hs' (.lit 0) (.lit 1) (.lit 0) rfl
      h0 h1 h01)
  rw [hk] at key
  refine key.congr Iff.rfl (fun _ ↦ ?_) (fun _ ↦ rfl) rfl
  show (Real.sqrt 2 / 2 : ℂ) * sgn (tape s.pos && s.word (V 2)) *
      (if tape s.pos = true then
        sgn (update (update s.word (V 2) true) cb true (V 0) &&
          update (update s.word (V 2) true) cb true (V 1)) else 1) = _
  rw [update_neq _ _ _ _ hc0, update_neq _ _ _ _ h02, update_neq _ _ _ _ hc1,
    update_neq _ _ _ _ h12, mul_assoc]
  congr 1
  cases tape s.pos <;> simp [sgn_mul]

/-! ## A register measured in the `X` basis -/

/-- The word after `m` wires of a register are measured: wire `i` clear, record `i` the outcome
`o i`. -/
def clearWord (V : Nat → Nat) (base cb : Nat) (o : Nat → Bool) (f : Word) : Nat → Word
  | 0 => f
  | m + 1 => update (update (clearWord V base cb o f m) (V (base + m)) false) (cb + m) (o m)

/-- The sign `m` measured wires leave: the outcomes' inner product with the register's value. -/
def clearSign (V : Nat → Nat) (base : Nat) (o : Nat → Bool) (f : Word) : Nat → Bool
  | 0 => false
  | m + 1 => xor (clearSign V base o f m) (o m && f (V (base + m)))

/-- Off the measured wires and their records the word is as before. -/
theorem clearWord_off (V : Nat → Nat) (base cb : Nat) (o : Nat → Bool) (f : Word) :
    ∀ (m w : Nat), (∀ i < m, w ≠ V (base + i)) → (∀ j < m, w ≠ cb + j) →
      clearWord V base cb o f m w = f w
  | 0, _, _, _ => rfl
  | m + 1, w, h1, h2 => by
      rw [clearWord, update_neq _ _ _ _ (h2 m (Nat.lt_succ_self m)),
        update_neq _ _ _ _ (h1 m (Nat.lt_succ_self m))]
      exact clearWord_off V base cb o f m w (fun i hi ↦ h1 i (by omega)) (fun j hj ↦ h2 j (by omega))

/-- **`iqXClear(n, base, cb)` on words**, under any placement.  The run is live when every tag is
its outcome; wire `i` of the register is left clear and record `i` holds outcome `i`, read at
position `2·i` from the run's start; the coefficient is `(√2/2)^n` with the sign of the outcomes'
inner product with the register's value. -/
theorem xClear_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n base cb : Nat) (hargs : args.map (fun e ↦ e.eval env ae) = [n, base, cb]) (V : Nat → Nat)
    (hV : V = fun w ↦ W (x.eval ((idxVar, w) :: env) ae))
    (hreg : ∀ i < n, V (base + i) < dim) (hrecs : cb + n ≤ dim)
    (hinj : ∀ i j, i < n → j < n → V (base + i) = V (base + j) → i = j)
    (hdisj : ∀ i j, i < n → j < n → V (base + i) ≠ cb + j)
    (s : WState) (hs : s.pend = none) (hclr : ∀ j < n, s.word (cb + j) = false) :
    (exec iqGadgets ae dim true tape (d + 2) (.call "iqXClear" args (.gen x)) env W s).Is s
      (∀ i < n, tape (s.pos + 2 * i + 1) = tape (s.pos + 2 * i))
      ((Real.sqrt 2 / 2 : ℂ) ^ n *
        sgn (clearSign V base (fun i ↦ tape (s.pos + 2 * i)) s.word n))
      (clearWord V base cb (fun i ↦ tape (s.pos + 2 * i)) s.word n) (2 * n) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqXClear" = some d0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (d + 1) env W s hd0 (by decide) args x (Or.inl rfl),
    ← hV]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  rw [exec_forRange]
  have hn : (GExpr.var "n").eval (List.zip ["n", "base", "cb"] [n, base, cb] ++ env) ae -
      (GExpr.lit 0).eval (List.zip ["n", "base", "cb"] [n, base, cb] ++ env) ae = n := by
    simp [nexpr_eval]
  rw [hn]
  -- the loop, cell by cell
  have loop : ∀ m ≤ n, (runList (List.range m) (fun k ↦ exec iqGadgets ae dim true tape (d + 1)
      (.seq (.H (.add (.var "base") (.var "i")))
        (.seq (.measure (.add (.var "base") (.var "i")) (.add (.var "cb") (.var "i")))
          (.cif (.add (.var "cb") (.var "i")) (.X (.add (.var "base") (.var "i"))))))
      (("i", (GExpr.lit 0).eval (List.zip ["n", "base", "cb"] [n, base, cb] ++ env) ae + k) ::
        (List.zip ["n", "base", "cb"] [n, base, cb] ++ env)) V) s).Is s
      (∀ i < m, tape (s.pos + 2 * i + 1) = tape (s.pos + 2 * i))
      ((Real.sqrt 2 / 2 : ℂ) ^ m *
        sgn (clearSign V base (fun i ↦ tape (s.pos + 2 * i)) s.word m))
      (clearWord V base cb (fun i ↦ tape (s.pos + 2 * i)) s.word m) (2 * m) := by
    intro m
    induction m with
    | zero =>
        intro _
        exact (WRun.Is.st hs).congr (by simp) (fun _ ↦ by simp [clearSign]) (fun _ ↦ rfl) rfl
    | succ m ih =>
        intro hm
        rw [List.range_succ, runList_append]
        have hq : (GExpr.add (.var "base") (.var "i")).eval
            (("i", (GExpr.lit 0).eval (List.zip ["n", "base", "cb"] [n, base, cb] ++ env) ae +
              m) :: (List.zip ["n", "base", "cb"] [n, base, cb] ++ env)) ae = base + m := by
          simp [nexpr_eval]
        have hk : (GExpr.add (.var "cb") (.var "i")).eval
            (("i", (GExpr.lit 0).eval (List.zip ["n", "base", "cb"] [n, base, cb] ++ env) ae +
              m) :: (List.zip ["n", "base", "cb"] [n, base, cb] ++ env)) ae = cb + m := by
          simp [nexpr_eval]
        have key := exec_clear iqGadgets ae dim true tape d _ V
          (s := ⟨s.coef * ((Real.sqrt 2 / 2 : ℂ) ^ m *
              sgn (clearSign V base (fun i ↦ tape (s.pos + 2 * i)) s.word m)),
            clearWord V base cb (fun i ↦ tape (s.pos + 2 * i)) s.word m, none, s.pos + 2 * m⟩)
          rfl (.add (.var "base") (.var "i")) (.add (.var "cb") (.var "i"))
          (by rw [hq]; exact hreg m (by omega)) (by rw [hk]; omega)
          (by rw [hq, hk]; exact hdisj m m (by omega) (by omega))
          (by
            rw [hk]
            show clearWord V base cb _ s.word m (cb + m) = false
            rw [clearWord_off V base cb _ s.word m (cb + m)
              (fun i hi ↦ (hdisj i m (by omega) (by omega)).symm) (fun j hj ↦ by omega)]
            exact hclr m (by omega))
        rw [hq, hk] at key
        refine ((ih (by omega)).bind fun _ ↦ (by rw [runList_singleton]; exact key)).congr
          ?_ ?_ ?_ (by omega)
        · constructor
          · rintro ⟨h1, h2⟩ i hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
            · exact h1 i hi
            · exact h2
          · intro h
            exact ⟨fun i hi ↦ h i (by omega), h m (Nat.lt_succ_self m)⟩
        · intro _
          show _ * ((Real.sqrt 2 / 2 : ℂ) *
              sgn (tape (s.pos + 2 * m) &&
                clearWord V base cb (fun i ↦ tape (s.pos + 2 * i)) s.word m (V (base + m)))) = _
          rw [clearWord_off V base cb _ s.word m (V (base + m))
            (fun i hi h ↦ absurd (hinj m i (by omega) (by omega) h) (by omega))
            (fun j hj ↦ hdisj m j (by omega) (by omega))]
          simp only [clearSign, ← sgn_mul, pow_succ]
          ring
        · intro _
          rfl
  exact loop n le_rfl

#verify_clean andRelease_run
#verify_clean clearWord_off
#verify_clean xClear_run

end FormalRV.Audit.IonQ.Compilation.Run
