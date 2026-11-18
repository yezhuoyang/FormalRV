import FormalRV.Audit.IonQ.Semantic.Compilation.Run.Compare
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.Release

/-!
# The comparison of the binary GCD, on words

`iqCmpAnd(d, cb)` compares two registers of `d` wires and XORs the comparison, under a flag
wire, into a second flag wire: the target register is complemented, the forward sweep leaves the
carry out of the sum on the top carry wire, a `CCX` from the first flag and that carry flips the
second flag, the sweep is undone by measurement (`Compare.cmpReverse_run`) and the target is
complemented back.

* `cmpAnd_run`: under any placement, a run of `d` releases.  The registers and the carries are
  left as they were, the wire `3·d + 1` is XORed by the wire `3·d` and the carry out of
  `X + Yc`, `Yc` any number whose `d` low bits are the complement of the target's, and the
  records hold the outcomes.
-/

set_option autoImplicit false

namespace FormalRV.Audit.IonQ.Compilation.Run

open FormalRV.Framework FormalRV.Shor.Program.GateLang
open FormalRV.Descent.Passes.GroundExec
open FormalRV.QParamSpec.Hoare (Word)
open FormalRV.Audit.IonQ.Semantic.Bindings (iqGadgets)
open FormalRV.Audit.Shared.MeasAdder
open FormalRV.QParamSpec.BasisCarryTree (carryAtB carryAtB_zero)

variable (ae : ArrEnv) (dim : Nat) (tape : Nat → Bool)

set_option maxHeartbeats 4000000 in
/-- **`iqCmpAnd(d, cb)` on words**, under any placement.  From the registers `X` and `Y` on the
rails, the carries and the `d` records clear, it leaves the registers and the carries as they
were, the flag wire `3·d + 1` XORed by the flag wire `3·d` and the carry out of `X + Yc`, and
the comparator's outcomes in the records.  A run of `d` releases. -/
theorem cmpAnd_run {V : Nat → Nat} {d : Nat} (hr : Rails V d d dim) (hd : 2 ≤ d) (cb : Nat)
    (hrc : RecsOff V d d cb d dim) (X Y Yc : Nat)
    (hYc : ∀ i < d, Yc.testBit i = !Y.testBit i) (f : Word) (dp : Nat) (env : VarEnv)
    (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (hargs : args.map (fun e ↦ e.eval env ae) = [d, cb])
    (hV : V = fun w ↦ W (x.eval ((idxVar, w) :: env) ae)) (hz : V (3 * d) < dim)
    (hm : V (3 * d + 1) < dim) (hzm : V (3 * d) ≠ V (3 * d + 1))
    (hza : ∀ i < d, V (3 * d) ≠ wA V i) (hzb : ∀ i < d, V (3 * d) ≠ wB V i)
    (hzc : ∀ j < d, V (3 * d) ≠ wC V j) (hma : ∀ i < d, V (3 * d + 1) ≠ wA V i)
    (hmb : ∀ i < d, V (3 * d + 1) ≠ wB V i) (hmc : ∀ j < d, V (3 * d + 1) ≠ wC V j)
    (hmr : ∀ k < d, V (3 * d + 1) ≠ cb + k) (s : WState) (hs : s.pend = none)
    (hw : s.word = lab3 (wA V) (wB V) (wC V) d d f X.testBit Y.testBit (fun _ ↦ false))
    (hclr : ∀ k < d, f (cb + k) = false) :
    Rel tape (exec iqGadgets ae dim true tape (dp + 5) (.call "iqCmpAnd" args (.gen x)) env W s)
      s d
      (lab3 (wA V) (wB V) (wC V) d d
        (wr (fun k ↦ cb + k) (relOut tape s.pos) d
          (update f (V (3 * d + 1))
            (xor (f (V (3 * d + 1))) (f (V (3 * d)) && carryAtB X Yc d))))
        X.testBit Y.testBit (fun _ ↦ false)) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqCmpAnd" = some d0 := ⟨_, rfl⟩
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
  have hd1 : d - 1 < d := by omega
  have ed : (GExpr.var "d").eval (List.zip ["d", "cb"] [d, cb] ++ env) ae = d := by
    simp [nexpr_eval]
  have e1 : [GExpr.var "d"].map
      (fun e ↦ e.eval (List.zip ["d", "cb"] [d, cb] ++ env) ae) = [d] := by
    simp [nexpr_eval]
  have e2 : [GExpr.var "d", GExpr.var "cb"].map
      (fun e ↦ e.eval (List.zip ["d", "cb"] [d, cb] ++ env) ae) = [d, cb] := by
    simp [nexpr_eval]
  have ez : (GExpr.mul (.lit 3) (.var "d")).eval (List.zip ["d", "cb"] [d, cb] ++ env) ae =
      3 * d := by
    simp [nexpr_eval]
  have ec : (GExpr.sub (.mul (.lit 3) (.var "d")) (.lit 1)).eval
      (List.zip ["d", "cb"] [d, cb] ++ env) ae = 3 * (d - 1) + 2 := by
    simp [nexpr_eval]
    omega
  have em : (GExpr.add (.mul (.lit 3) (.var "d")) (.lit 1)).eval
      (List.zip ["d", "cb"] [d, cb] ++ env) ae = 3 * d + 1 := by
    simp [nexpr_eval]
  generalize List.zip ["d", "cb"] [d, cb] ++ env = E at ed e1 e2 ez ec em ⊢
  obtain ⟨F1, hF1⟩ : ∃ F1 : Word, F1 = update f (V (3 * d + 1))
      (xor (f (V (3 * d + 1))) (f (V (3 * d)) && carryAtB X Yc d)) := ⟨_, rfl⟩
  have hF1clr : ∀ k < d, F1 (cb + k) = false := fun k hk ↦ by
    rw [hF1, update_neq _ _ _ _ (hmr k hk).symm]
    exact hclr k hk
  -- the target complemented, and the forward sweep
  have hw2 : lab3 (wA V) (wB V) (wC V) d d f X.testBit (notTo Y.testBit d) (fun _ ↦ false) =
      fwd3 (wA V) (wB V) (wC V) d d X Yc f 1 1 0 := by
    unfold fwd3
    rw [sA_one, sA_zero, sB_one, sB_zero, sC_zero]
    exact lab3_congr (fun _ _ ↦ rfl) (notTo_cmpl hYc) (fun _ _ ↦ rfl)
  -- the flags' `CCX`
  have rz : fwd3 (wA V) (wB V) (wC V) d d X Yc f d d d (V (3 * d)) = f (V (3 * d)) := by
    unfold fwd3
    rw [lab3_off hza hzb hzc]
  have rm : fwd3 (wA V) (wB V) (wC V) d d X Yc f d d d (V (3 * d + 1)) = f (V (3 * d + 1)) := by
    unfold fwd3
    rw [lab3_off hma hmb hmc]
  have rc : fwd3 (wA V) (wB V) (wC V) d d X Yc f d d d (V (3 * (d - 1) + 2)) =
      carryAtB X Yc d := by
    show fwd3 (wA V) (wB V) (wC V) d d X Yc f d d d (wC V (d - 1)) = _
    unfold fwd3
    rw [lab3_c hr.sep hd1, sC_lt hd1, Nat.sub_add_cancel (by omega)]
  have hccx : exec iqGadgets ae dim true tape (dp + 4)
      (.CCX (.mul (.lit 3) (.var "d")) (.sub (.mul (.lit 3) (.var "d")) (.lit 1))
        (.add (.mul (.lit 3) (.var "d")) (.lit 1))) E V
      ⟨c, fwd3 (wA V) (wB V) (wC V) d d X Yc f d d d, none, pos⟩ =
      .st (WState.setWord ⟨c, fwd3 (wA V) (wB V) (wC V) d d X Yc f d d d, none, pos⟩
        (fwd3 (wA V) (wB V) (wC V) d d X Yc F1 d d d)) := by
    rw [exec_CCX iqGadgets ae dim true tape (dp + 3) E V rfl _ _ _ (by rw [ez]; exact hz)
      (by rw [ec]; exact hr.cLt (d - 1) hd1) (by rw [em]; exact hm)
      (by rw [ez, ec]; exact hzc (d - 1) hd1) (by rw [ez, em]; exact hzm)
      (by rw [ec, em]; exact (hmc (d - 1) hd1).symm), ez, ec, em]
    refine congrArg (fun G ↦ WRun.st (WState.setWord
      ⟨c, fwd3 (wA V) (wB V) (wC V) d d X Yc f d d d, none, pos⟩ G)) ?_
    show update (fwd3 (wA V) (wB V) (wC V) d d X Yc f d d d) (V (3 * d + 1))
      (xor (fwd3 (wA V) (wB V) (wC V) d d X Yc f d d d (V (3 * d + 1)))
        (fwd3 (wA V) (wB V) (wC V) d d X Yc f d d d (V (3 * d)) &&
          fwd3 (wA V) (wB V) (wC V) d d X Yc f d d d (V (3 * (d - 1) + 2)))) = _
    rw [rz, rm, rc, hF1]
    unfold fwd3
    exact upd3_off hma hmb hmc _
  -- the sweep undone and the target complemented back
  have hrev := cmpReverse_run ae dim tape hr hd cb hrc X Yc F1 (dp + 1) E V
    [.var "d", .var "cb"] (.var "#i") e2
    (funext fun w ↦ (congrArg V (idxVar_eval ae w E)).symm)
    ⟨c, fwd3 (wA V) (wB V) (wC V) d d X Yc F1 d d d, none, pos⟩ rfl rfl hF1clr
  have hnot2 := notB_run ae dim tape hr
    (wr (fun k ↦ cb + k) (fun k ↦ tape (pos + 2 * k)) d F1)
    (sA X Yc 1) (sB X Yc 1) (sC X Yc 0) (dp + 3) E ed
    ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ d,
      fwd3 (wA V) (wB V) (wC V) d d X Yc
        (wr (fun k ↦ cb + k) (fun k ↦ tape (pos + 2 * k)) d F1) 1 1 0, none, pos + 2 * d⟩
    rfl rfl
  unfold Rel
  rw [exec_seq]
  refine WRun.Is.after_word (notB_run ae dim tape hr f X.testBit Y.testBit (fun _ ↦ false)
    (dp + 3) E ed
    ⟨c, lab3 (wA V) (wB V) (wC V) d d f X.testBit Y.testBit (fun _ ↦ false), none, pos⟩
    rfl rfl) ?_
  rw [exec_seq]
  refine WRun.Is.after_word (forward_run ae dim tape hr hd le_rfl X Yc f dp E [.var "d"] e1
    (WState.setWord
      ⟨c, lab3 (wA V) (wB V) (wC V) d d f X.testBit Y.testBit (fun _ ↦ false), none, pos⟩
      (lab3 (wA V) (wB V) (wC V) d d f X.testBit (notTo Y.testBit d) (fun _ ↦ false)))
    rfl hw2) ?_
  rw [exec_seq]
  refine WRun.Is.after_word hccx ?_
  rw [exec_seq]
  refine (hrev.then_word hnot2).congr Iff.rfl (fun _ ↦ rfl) (fun _ ↦ ?_) rfl
  subst hF1
  exact lab3_congr (fun i _ ↦ by rw [sA_one, sA_zero])
    (fun i hi ↦ by rw [sB_one, sB_zero]; exact notTo_cmpl' hYc i hi)
    (fun j _ ↦ by rw [sC_zero])

#verify_clean cmpAnd_run

end FormalRV.Audit.IonQ.Compilation.Run
