import FormalRV.Audit.IonQ.Semantic.Compilation.Run.Leaves
import FormalRV.Audit.Semantic.Shared.Arithmetic.MeasuredAdder.WireLabels

/-!
# The run of the measured adder on words

`gidneyAddNoCarry(n, cb)` is Gidney's measured ripple-carry adder with no carry out: the addend
on the wires `3·i`, the target on `3·i + 1`, the carries on `3·i + 2` of its own space, its
`n − 1` records from `cb`.  A caller places it by a map; the wire function `V` is the caller's
after the map.

* `first_cell`, `interior_cell`, `fwdProp_run`: the forward sweep.  A cell changes the word as
  the label calculus says (`cxA`, `ccxA`); the sweep takes the stage labels of
  `Shared/Arithmetic/MeasuredAdder/WireLabels` (`fwd3`) from the operands to the carries.
* `cascade_run`: the addend into the target.
* `revFix_run`: the reverse correction `X(b); CZ(a, b); X(b)` and the carry's flip, a sign
  `(−1)^(a ∧ ¬b)`.  `revInt_cell`, `revFirst_cell`: a reverse cell, its carry released by
  measurement (`GroundRun.exec_releaseBy`).
* `addNoCarry_run`: **the adder**.  From the addend `X` and the target `Y` on the rails, carries
  and records clear, the run is live when every release's tag is its outcome; it leaves the
  addend, the sum `X + Y` on the target's `n` wires, the carries clear, the outcomes in the
  records, and the coefficient `(√2/2)^(n − 1)`: at each release the carry holds `a ∧ ¬b`
  (`Labels.rev_release`), so the correction's sign cancels the measurement's.
* `localAdd_run`: `iqLocalAdd`, the adder placed by the map `triPad`.  The call's map is composed
  into the adder's wire function and the adder's description is used as it is.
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
open FormalRV.QParamSpec.BasisCarryTree (carryAtB)

variable (ae : ArrEnv) (dim : Nat) (tape : Nat → Bool)

/-- The addend's wire `i` under the wire function `V`. -/
abbrev wA (V : Nat → Nat) (i : Nat) : Nat := V (3 * i)

/-- The target's wire `i`. -/
abbrev wB (V : Nat → Nat) (i : Nat) : Nat := V (3 * i + 1)

/-- The carry's wire `i`. -/
abbrev wC (V : Nat → Nat) (i : Nat) : Nat := V (3 * i + 2)

/-- The three rails of an adder on `n` bits are on the device, on distinct wires. -/
structure Rails (V : Nat → Nat) (n dim : Nat) : Prop where
  sep : Sep3 (wA V) (wB V) (wC V) n
  aLt : ∀ i < n, wA V i < dim
  bLt : ∀ i < n, wB V i < dim
  cLt : ∀ j < n - 1, wC V j < dim

/-- Evaluate a straight-line body: the interpreter's steps, the expressions and the formals'
lookups, with the wires' facts given. -/
macro "run_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp only [exec, execC, nexpr_eval,
  nexpr_env, List.zip, List.zipWith, List.cons_append, List.nil_append, List.find?,
  beq_self_eq_true, Option.map_some, Option.getD_some, WRun.bind_st, WState.setWord, ne_eq,
  not_false_eq_true, and_self, if_true, $ts,*])

/-! ## The forward sweep -/

/-- The first forward cell. -/
theorem first_cell {V : Nat → Nat} {n : Nat} (hr : Rails V n dim) (hn : 2 ≤ n) (d : Nat)
    (env : VarEnv) (s : WState) (hs : s.pend = none) :
    exec iqGadgets ae dim true tape (d + 2) (.call "gidneyFirst" [] MapExpr.idM) env V s =
      .st (s.setWord (cxA (wC V 0) (wB V 1) (cxA (wC V 0) (wA V 1)
        (ccxA (wA V 0) (wB V 0) (wC V 0) s.word)))) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "gidneyFirst" = some d0 := ⟨_, rfl⟩
  rw [exec_call_id iqGadgets ae dim true tape (d + 1) env V s hd0 (by decide)]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  have a0 : V 0 < dim := hr.aLt 0 (by omega)
  have b0 : V 1 < dim := hr.bLt 0 (by omega)
  have c0 : V 2 < dim := hr.cLt 0 (by omega)
  have a1 : V 3 < dim := hr.aLt 1 (by omega)
  have b1 : V 4 < dim := hr.bLt 1 (by omega)
  have hab : V 0 ≠ V 1 := hr.sep.ab 0 0 (by omega) (by omega)
  have hac : V 0 ≠ V 2 := hr.sep.ac 0 0 (by omega) (by omega)
  have hbc : V 1 ≠ V 2 := hr.sep.bc 0 0 (by omega) (by omega)
  have hca : V 2 ≠ V 3 := (hr.sep.ac 1 0 (by omega) (by omega)).symm
  have hcb : V 2 ≠ V 4 := (hr.sep.bc 1 0 (by omega) (by omega)).symm
  obtain ⟨c, f, p, pos⟩ := s
  cases hs
  run_simp [a0, b0, c0, a1, b1, hab, hac, hbc, hca, hcb]
  rfl

/-- An interior forward cell, at bit `i ≥ 1`. -/
theorem interior_cell {V : Nat → Nat} {n : Nat} (hr : Rails V n dim) (i : Nat) (hi : 1 ≤ i)
    (hin : i + 1 < n) (d : Nat) (env : VarEnv) (args : List GExpr)
    (hargs : args.map (fun e ↦ e.eval env ae) = [i]) (s : WState) (hs : s.pend = none) :
    exec iqGadgets ae dim true tape (d + 2) (.call "gidneyInterior" args MapExpr.idM) env V s =
      .st (s.setWord (cxA (wC V i) (wB V (i + 1)) (cxA (wC V i) (wA V (i + 1))
        (cxA (wC V (i - 1)) (wC V i) (ccxA (wA V i) (wB V i) (wC V i) s.word))))) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "gidneyInterior" = some d0 := ⟨_, rfl⟩
  rw [exec_call_id iqGadgets ae dim true tape (d + 1) env V s hd0 (by decide)]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  have ai : V (3 * i) < dim := hr.aLt i (by omega)
  have bi : V (3 * i + 1) < dim := hr.bLt i (by omega)
  have ci : V (3 * i + 2) < dim := hr.cLt i (by omega)
  have cp : V (3 * (i - 1) + 2) < dim := hr.cLt (i - 1) (by omega)
  have an : V (3 * (i + 1)) < dim := hr.aLt (i + 1) (by omega)
  have bn : V (3 * (i + 1) + 1) < dim := hr.bLt (i + 1) (by omega)
  have hab : V (3 * i) ≠ V (3 * i + 1) := hr.sep.ab i i (by omega) (by omega)
  have hac : V (3 * i) ≠ V (3 * i + 2) := hr.sep.ac i i (by omega) (by omega)
  have hbc : V (3 * i + 1) ≠ V (3 * i + 2) := hr.sep.bc i i (by omega) (by omega)
  have hcc : V (3 * (i - 1) + 2) ≠ V (3 * i + 2) := fun e ↦
    absurd (hr.sep.injC (i - 1) i (by omega) (by omega) e) (by omega)
  have hca : V (3 * i + 2) ≠ V (3 * (i + 1)) := (hr.sep.ac (i + 1) i (by omega) (by omega)).symm
  have hcb : V (3 * i + 2) ≠ V (3 * (i + 1) + 1) :=
    (hr.sep.bc (i + 1) i (by omega) (by omega)).symm
  obtain ⟨c, f, p, pos⟩ := s
  cases hs
  run_simp [hargs, ai, bi, ci, cp, an, bn, hab, hac, hbc, hcc, hca, hcb]
  rfl

/-- **The forward sweep**: from the addend `X` and the target `Y` on the rails, carries clear,
to the carries of `X + Y`, each spread into the next bit. -/
theorem fwdProp_run {V : Nat → Nat} {n : Nat} (hr : Rails V n dim) (hn : 2 ≤ n) (X Y : Nat)
    (f : Word) (d : Nat) (env : VarEnv) (args : List GExpr)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n - 1]) (s : WState) (hs : s.pend = none)
    (hw : s.word = fwd3 (wA V) (wB V) (wC V) n X Y f 1 1 0) :
    exec iqGadgets ae dim true tape (d + 3) (.call "gidneyForwardProp" args MapExpr.idM) env V s =
      .st (s.setWord (fwd3 (wA V) (wB V) (wC V) n X Y f n n (n - 1))) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "gidneyForwardProp" = some d0 := ⟨_, rfl⟩
  rw [exec_call_id iqGadgets ae dim true tape (d + 2) env V s hd0 (by decide)]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  rw [exec_forRange]
  simp only [hargs]
  have hrange : (GExpr.var "nSeg").eval (List.zip ["nSeg"] [n - 1] ++ env) ae -
      (GExpr.lit 0).eval (List.zip ["nSeg"] [n - 1] ++ env) ae = n - 1 := by
    simp [nexpr_eval]
  rw [hrange]
  have key := runList_word (s := s)
    (e := fun k ↦ exec iqGadgets ae dim true tape (d + 1 + 1)
      (.ite (.nonzero (.var "i")) (.call "gidneyInterior" [.var "i"] MapExpr.idM)
        (.call "gidneyFirst" [] MapExpr.idM))
      (("i", (GExpr.lit 0).eval (List.zip ["nSeg"] [n - 1] ++ env) ae + k) ::
        (List.zip ["nSeg"] [n - 1] ++ env)) V)
    (g := fun k ↦ fwd3 (wA V) (wB V) (wC V) n X Y f (k + 1) (k + 1) k) (n - 1)
    (fun k hk s' hs' hw' ↦ by
      beta_reduce at hw' ⊢
      rw [exec_ite]
      by_cases hk0 : k = 0
      · subst hk0
        rw [if_neg (by simp [GPred.eval, nexpr_eval]), first_cell ae dim tape hr hn d _ s' hs',
          hw']
        exact congrArg (fun g ↦ WRun.st (s'.setWord g)) (first3 f hr.sep hn)
      · rw [if_pos (by simp [GPred.eval, nexpr_eval, hk0]),
          interior_cell ae dim tape hr k (by omega) (by omega) d _ _ (by simp [nexpr_eval]) s'
            hs', hw']
        exact congrArg (fun g ↦ WRun.st (s'.setWord g)) (int3 f hr.sep (by omega) (by omega)))
    hs hw
  refine key.trans ?_
  show WRun.st (s.setWord (fwd3 (wA V) (wB V) (wC V) n X Y f (n - 1 + 1) (n - 1 + 1) (n - 1))) = _
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]

/-! ## The cascade -/

/-- **The cascade**: the addend into the target, bit by bit. -/
theorem cascade_run {V : Nat → Nat} {n : Nat} (hr : Rails V n dim) (f a b c : Word) (d : Nat)
    (env : VarEnv) (args : List GExpr) (hargs : args.map (fun e ↦ e.eval env ae) = [n])
    (s : WState) (hs : s.pend = none) (hw : s.word = lab3 (wA V) (wB V) (wC V) n f a b c) :
    exec iqGadgets ae dim true tape (d + 2) (.call "finalCxCascade" args MapExpr.idM) env V s =
      .st (s.setWord (lab3 (wA V) (wB V) (wC V) n f a (casB a b n) c)) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "finalCxCascade" = some d0 := ⟨_, rfl⟩
  rw [exec_call_id iqGadgets ae dim true tape (d + 1) env V s hd0 (by decide)]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  rw [exec_forRange]
  simp only [hargs]
  have hrange : (GExpr.var "n").eval (List.zip ["n"] [n] ++ env) ae -
      (GExpr.lit 0).eval (List.zip ["n"] [n] ++ env) ae = n := by
    simp [nexpr_eval]
  rw [hrange]
  refine (runList_word (s := s)
    (e := fun k ↦ exec iqGadgets ae dim true tape (d + 1)
      (.CX (.mul (.lit 3) (.var "i")) (.add (.mul (.lit 3) (.var "i")) (.lit 1)))
      (("i", (GExpr.lit 0).eval (List.zip ["n"] [n] ++ env) ae + k) ::
        (List.zip ["n"] [n] ++ env)) V)
    (g := fun m ↦ lab3 (wA V) (wB V) (wC V) n f a (casB a b m) c) n
    (fun k hk s' hs' hw' ↦ ?_) hs (by
      show _ = lab3 (wA V) (wB V) (wC V) n f a (casB a b 0) c
      rw [hw, casB_zero])).trans rfl
  beta_reduce at hw' ⊢
  have e1 : (GExpr.mul (.lit 3) (.var "i")).eval
      (("i", (GExpr.lit 0).eval (List.zip ["n"] [n] ++ env) ae + k) ::
        (List.zip ["n"] [n] ++ env)) ae = 3 * k := by
    simp [nexpr_eval]
  have e2 : (GExpr.add (.mul (.lit 3) (.var "i")) (.lit 1)).eval
      (("i", (GExpr.lit 0).eval (List.zip ["n"] [n] ++ env) ae + k) ::
        (List.zip ["n"] [n] ++ env)) ae = 3 * k + 1 := by
    simp [nexpr_eval]
  rw [exec_CX iqGadgets ae dim true tape d _ V hs' _ _ (by rw [e1]; exact hr.aLt k hk)
    (by rw [e2]; exact hr.bLt k hk) (by rw [e1, e2]; exact hr.sep.ab k k hk hk), e1, e2, hw']
  exact congrArg (fun g ↦ WRun.st (s'.setWord g)) (cas3 f hr.sep hk a b c)

/-! ## The reverse sweep -/

/-- The reverse sweep's correction: `X(b); CZ(a, b); X(b)`, then the carry's flip.  It multiplies
the coefficient by the sign of `a ∧ ¬b` and flips the carry. -/
theorem revFix_run (gs : GadgetEnv) (pl : Bool) (d : Nat) (env : VarEnv) (V : Nat → Nat)
    (a b c k0 : GExpr) (hk0 : k0.eval env ae = 0) (ha : V (a.eval env ae) < dim)
    (hb : V (b.eval env ae) < dim) (hc : V (c.eval env ae) < dim)
    (hab : V (a.eval env ae) ≠ V (b.eval env ae)) (s' : WState) (hs' : s'.pend = none) :
    exec gs ae dim pl tape (d + 1)
        (.seq (.X b) (.seq (.ctrl a (.Rz b k0)) (.seq (.X b) (.X c)))) env V s' =
      .st ⟨s'.coef * sgn (s'.word (V (a.eval env ae)) && !s'.word (V (b.eval env ae))),
        update s'.word (V (c.eval env ae)) (!s'.word (V (c.eval env ae))), none, s'.pos⟩ := by
  obtain ⟨c', f', p', n'⟩ := s'
  cases hs'
  rw [exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (exec_X gs ae dim pl tape d env V
      (s := ⟨c', f', none, n'⟩) rfl b hb),
    exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (exec_CZ gs ae dim pl tape d env V
      (s := WState.setWord ⟨c', f', none, n'⟩ _) rfl a b k0 hk0 ha hb hab),
    exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (exec_X gs ae dim pl tape d env V
      (s := WState.scale (WState.setWord ⟨c', f', none, n'⟩ _) _) rfl b hb),
    exec_X gs ae dim pl tape d env V
      (s := WState.setWord (WState.scale (WState.setWord ⟨c', f', none, n'⟩ _) _) _) rfl c hc]
  simp only [WState.setWord, WState.scale, update_eq, update_neq _ _ _ _ hab, update_idem,
    Bool.not_not, update_self]

/-- **An interior reverse cell**, at bit `i ≥ 1`, its record the wire `r`: three `CNOT`s, then
the carry released by measurement.  `G` is the word after the `CNOT`s. -/
theorem revInt_cell {V : Nat → Nat} {n : Nat} (hr : Rails V n dim) (i : Nat) (hi : 1 ≤ i)
    (hin : i + 2 ≤ n) (r : Nat) (hrl : r < dim) (hra : ∀ j < n, wA V j ≠ r)
    (hrb : ∀ j < n, wB V j ≠ r) (hrc : ∀ j < n - 1, wC V j ≠ r) (d : Nat) (env : VarEnv)
    (args : List GExpr) (hargs : args.map (fun e ↦ e.eval env ae) = [i, r]) (s : WState)
    (hs : s.pend = none) (hrec : s.word r = false) (G : Word)
    (hG : G = cxA (wC V (i - 1)) (wC V i) (cxA (wC V i) (wA V (i + 1))
      (cxA (wC V i) (wB V (i + 1)) s.word))) :
    (exec iqGadgets ae dim true tape (d + 2)
        (.call "gidneyMeasInteriorRev" args MapExpr.idM) env V s).Is s
      (tape (s.pos + 1) = tape s.pos)
      ((Real.sqrt 2 / 2 : ℂ) *
        sgn (tape s.pos && xor (G (wC V i)) (G (wA V i) && !G (wB V i))))
      (update (update G (wC V i) false) r (tape s.pos)) 2 := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "gidneyMeasInteriorRev" = some d0 :=
    ⟨_, rfl⟩
  rw [exec_call_id iqGadgets ae dim true tape (d + 1) env V s hd0 (by decide)]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  have ai : wA V i < dim := hr.aLt i (by omega)
  have bi : wB V i < dim := hr.bLt i (by omega)
  have ci : wC V i < dim := hr.cLt i (by omega)
  have cp : wC V (i - 1) < dim := hr.cLt (i - 1) (by omega)
  have an : wA V (i + 1) < dim := hr.aLt (i + 1) (by omega)
  have bn : wB V (i + 1) < dim := hr.bLt (i + 1) (by omega)
  have hab : wA V i ≠ wB V i := hr.sep.ab i i (by omega) (by omega)
  have hac : wA V i ≠ wC V i := hr.sep.ac i i (by omega) (by omega)
  have hbc : wB V i ≠ wC V i := hr.sep.bc i i (by omega) (by omega)
  have hcc : wC V (i - 1) ≠ wC V i := fun e ↦
    absurd (hr.sep.injC (i - 1) i (by omega) (by omega) e) (by omega)
  have hca : wC V i ≠ wA V (i + 1) := (hr.sep.ac (i + 1) i (by omega) (by omega)).symm
  have hcb : wC V i ≠ wB V (i + 1) := (hr.sep.bc (i + 1) i (by omega) (by omega)).symm
  -- the expressions of the cell, at the bound formals
  have e_c : (GExpr.add (.mul (.lit 3) (.var "i")) (.lit 2)).eval
      (List.zip ["i", "cb"] [i, r] ++ env) ae = 3 * i + 2 := by simp [nexpr_eval]
  have e_b1 : (GExpr.add (.mul (.lit 3) (.add (.var "i") (.lit 1))) (.lit 1)).eval
      (List.zip ["i", "cb"] [i, r] ++ env) ae = 3 * (i + 1) + 1 := by simp [nexpr_eval]
  have e_a1 : (GExpr.mul (.lit 3) (.add (.var "i") (.lit 1))).eval
      (List.zip ["i", "cb"] [i, r] ++ env) ae = 3 * (i + 1) := by simp [nexpr_eval]
  have e_cp : (GExpr.add (.mul (.lit 3) (.sub (.var "i") (.lit 1))) (.lit 2)).eval
      (List.zip ["i", "cb"] [i, r] ++ env) ae = 3 * (i - 1) + 2 := by simp [nexpr_eval]
  have e_b : (GExpr.add (.mul (.lit 3) (.var "i")) (.lit 1)).eval
      (List.zip ["i", "cb"] [i, r] ++ env) ae = 3 * i + 1 := by simp [nexpr_eval]
  have e_a : (GExpr.mul (.lit 3) (.var "i")).eval
      (List.zip ["i", "cb"] [i, r] ++ env) ae = 3 * i := by simp [nexpr_eval]
  have e_r : (GExpr.var "cb").eval (List.zip ["i", "cb"] [i, r] ++ env) ae = r := by
    simp [nexpr_eval]
  obtain ⟨c, f, p, pos⟩ := s
  cases hs
  simp only at hrec hG
  subst hG
  -- the three `CNOT`s
  rw [exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (exec_CX iqGadgets ae dim true tape d _ V
      (s := ⟨c, f, none, pos⟩) rfl (.add (.mul (.lit 3) (.var "i")) (.lit 2))
      (.add (.mul (.lit 3) (.add (.var "i") (.lit 1))) (.lit 1)) (by rw [e_c]; exact ci)
      (by rw [e_b1]; exact bn) (by rw [e_c, e_b1]; exact hcb)),
    exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (exec_CX iqGadgets ae dim true tape d _ V
      (s := WState.setWord ⟨c, f, none, pos⟩ _) rfl (.add (.mul (.lit 3) (.var "i")) (.lit 2))
      (.mul (.lit 3) (.add (.var "i") (.lit 1))) (by rw [e_c]; exact ci)
      (by rw [e_a1]; exact an) (by rw [e_c, e_a1]; exact hca)),
    exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (exec_CX iqGadgets ae dim true tape d _ V
      (s := WState.setWord (WState.setWord ⟨c, f, none, pos⟩ _) _) rfl
      (.add (.mul (.lit 3) (.sub (.var "i") (.lit 1))) (.lit 2))
      (.add (.mul (.lit 3) (.var "i")) (.lit 2)) (by rw [e_cp]; exact cp)
      (by rw [e_c]; exact ci) (by rw [e_cp, e_c]; exact hcc))]
  rw [e_c, e_b1, e_a1, e_cp]
  show (exec iqGadgets ae dim true tape (d + 1) _ _ V
    ⟨c, cxA (wC V (i - 1)) (wC V i) (cxA (wC V i) (wA V (i + 1))
      (cxA (wC V i) (wB V (i + 1)) f)), none, pos⟩).Is _ _ _ _ _
  generalize hG : cxA (wC V (i - 1)) (wC V i) (cxA (wC V i) (wA V (i + 1))
    (cxA (wC V i) (wB V (i + 1)) f)) = G
  have hGr : G r = false := by
    rw [← hG]
    unfold cxA
    rw [update_neq _ _ _ _ (Ne.symm (hrc i (by omega))),
      update_neq _ _ _ _ (Ne.symm (hra (i + 1) (by omega))),
      update_neq _ _ _ _ (Ne.symm (hrb (i + 1) (by omega)))]
    exact hrec
  -- the release
  have key := exec_releaseBy iqGadgets ae dim true tape d (List.zip ["i", "cb"] [i, r] ++ env) V
    (s := ⟨c, G, none, pos⟩) rfl (.add (.mul (.lit 3) (.var "i")) (.lit 2)) (.var "cb")
    (.seq (.X (.add (.mul (.lit 3) (.var "i")) (.lit 1)))
      (.seq (.ctrl (.mul (.lit 3) (.var "i")) (.Rz (.add (.mul (.lit 3) (.var "i")) (.lit 1))
        (.lit 0)))
        (.seq (.X (.add (.mul (.lit 3) (.var "i")) (.lit 1)))
          (.X (.add (.mul (.lit 3) (.var "i")) (.lit 2))))))
    (by rw [e_c]; exact ci) (by rw [e_r]; exact hrl)
    (by rw [e_c, e_r]; exact hrc i (by omega)) (by rw [e_r]; exact hGr)
    (fun w ↦ sgn (w (wA V i) && !w (wB V i)))
    (fun s' hs' ↦ by
      have h := revFix_run ae dim tape iqGadgets true d (List.zip ["i", "cb"] [i, r] ++ env) V
        (.mul (.lit 3) (.var "i")) (.add (.mul (.lit 3) (.var "i")) (.lit 1))
        (.add (.mul (.lit 3) (.var "i")) (.lit 2)) (.lit 0) rfl (by rw [e_a]; exact ai)
        (by rw [e_b]; exact bi) (by rw [e_c]; exact ci) (by rw [e_a, e_b]; exact hab) s' hs'
      rw [e_a, e_b, e_c] at h
      exact h)
  rw [e_c, e_r] at key
  refine (key.rebase (s' := ⟨c, f, none, pos⟩) rfl rfl).congr Iff.rfl (fun _ ↦ ?_) (fun _ ↦ rfl)
    rfl
  show (Real.sqrt 2 / 2 : ℂ) * sgn (tape pos && G (wC V i)) *
      (if tape pos = true then
        sgn (update (update G (wC V i) true) r true (wA V i) &&
          !update (update G (wC V i) true) r true (wB V i)) else 1) = _
  rw [update_neq _ _ _ _ (hra i (by omega)), update_neq _ _ _ _ hac,
    update_neq _ _ _ _ (hrb i (by omega)), update_neq _ _ _ _ hbc, mul_assoc]
  congr 1
  cases tape pos <;> simp [sgn_mul]

/-- **The first reverse cell**, at bit `0`, its record the wire `r`: two `CNOT`s, then the
carry released by measurement.  `G` is the word after the `CNOT`s. -/
theorem revFirst_cell {V : Nat → Nat} {n : Nat} (hr : Rails V n dim) (hn : 2 ≤ n) (r : Nat)
    (hrl : r < dim) (hra : ∀ j < n, wA V j ≠ r) (hrb : ∀ j < n, wB V j ≠ r)
    (hrc : ∀ j < n - 1, wC V j ≠ r) (d : Nat) (env : VarEnv) (args : List GExpr)
    (hargs : args.map (fun e ↦ e.eval env ae) = [r]) (s : WState) (hs : s.pend = none)
    (hrec : s.word r = false) (G : Word)
    (hG : G = cxA (wC V 0) (wA V 1) (cxA (wC V 0) (wB V 1) s.word)) :
    (exec iqGadgets ae dim true tape (d + 2)
        (.call "gidneyMeasFirstRev" args MapExpr.idM) env V s).Is s
      (tape (s.pos + 1) = tape s.pos)
      ((Real.sqrt 2 / 2 : ℂ) *
        sgn (tape s.pos && xor (G (wC V 0)) (G (wA V 0) && !G (wB V 0))))
      (update (update G (wC V 0) false) r (tape s.pos)) 2 := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "gidneyMeasFirstRev" = some d0 := ⟨_, rfl⟩
  rw [exec_call_id iqGadgets ae dim true tape (d + 1) env V s hd0 (by decide)]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  have a0 : wA V 0 < dim := hr.aLt 0 (by omega)
  have b0 : wB V 0 < dim := hr.bLt 0 (by omega)
  have c0 : wC V 0 < dim := hr.cLt 0 (by omega)
  have a1 : wA V 1 < dim := hr.aLt 1 (by omega)
  have b1 : wB V 1 < dim := hr.bLt 1 (by omega)
  have hab : wA V 0 ≠ wB V 0 := hr.sep.ab 0 0 (by omega) (by omega)
  have hac : wA V 0 ≠ wC V 0 := hr.sep.ac 0 0 (by omega) (by omega)
  have hbc : wB V 0 ≠ wC V 0 := hr.sep.bc 0 0 (by omega) (by omega)
  have hca : wC V 0 ≠ wA V 1 := (hr.sep.ac 1 0 (by omega) (by omega)).symm
  have hcb : wC V 0 ≠ wB V 1 := (hr.sep.bc 1 0 (by omega) (by omega)).symm
  have e_r : (GExpr.var "cb").eval (List.zip ["cb"] [r] ++ env) ae = r := by
    simp [nexpr_eval]
  obtain ⟨c, f, p, pos⟩ := s
  cases hs
  simp only at hrec hG
  subst hG
  -- the two `CNOT`s
  rw [exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (exec_CX iqGadgets ae dim true tape d _ V
      (s := ⟨c, f, none, pos⟩) rfl (.lit 2) (.lit 4) c0 b1 hcb),
    exec_seq_st _ _ _ _ _ _ _ _ _ _ _ (exec_CX iqGadgets ae dim true tape d _ V
      (s := WState.setWord ⟨c, f, none, pos⟩ _) rfl (.lit 2) (.lit 3) c0 a1 hca)]
  show (exec iqGadgets ae dim true tape (d + 1) _ _ V
    ⟨c, cxA (wC V 0) (wA V 1) (cxA (wC V 0) (wB V 1) f), none, pos⟩).Is _ _ _ _ _
  generalize hG : cxA (wC V 0) (wA V 1) (cxA (wC V 0) (wB V 1) f) = G
  have hGr : G r = false := by
    rw [← hG]
    unfold cxA
    rw [update_neq _ _ _ _ (Ne.symm (hra 1 (by omega))),
      update_neq _ _ _ _ (Ne.symm (hrb 1 (by omega)))]
    exact hrec
  -- the release
  have key := exec_releaseBy iqGadgets ae dim true tape d (List.zip ["cb"] [r] ++ env) V
    (s := ⟨c, G, none, pos⟩) rfl (.lit 2) (.var "cb")
    (.seq (.X (.lit 1)) (.seq (.ctrl (.lit 0) (.Rz (.lit 1) (.lit 0)))
      (.seq (.X (.lit 1)) (.X (.lit 2)))))
    c0 (by rw [e_r]; exact hrl) (by rw [e_r]; exact hrc 0 (by omega)) (by rw [e_r]; exact hGr)
    (fun w ↦ sgn (w (wA V 0) && !w (wB V 0)))
    (fun s' hs' ↦ revFix_run ae dim tape iqGadgets true d (List.zip ["cb"] [r] ++ env) V
      (.lit 0) (.lit 1) (.lit 2) (.lit 0) rfl a0 b0 c0 hab s' hs')
  rw [e_r] at key
  refine (key.rebase (s' := ⟨c, f, none, pos⟩) rfl rfl).congr Iff.rfl (fun _ ↦ ?_) (fun _ ↦ rfl)
    rfl
  show (Real.sqrt 2 / 2 : ℂ) * sgn (tape pos && G (wC V 0)) *
      (if tape pos = true then
        sgn (update (update G (wC V 0) true) r true (wA V 0) &&
          !update (update G (wC V 0) true) r true (wB V 0)) else 1) = _
  rw [update_neq _ _ _ _ (hra 0 (by omega)), update_neq _ _ _ _ hac,
    update_neq _ _ _ _ (hrb 0 (by omega)), update_neq _ _ _ _ hbc, mul_assoc]
  congr 1
  cases tape pos <;> simp [sgn_mul]

/-! ## The adder -/

/-- The records of an adder on `n` bits: `n − 1` wires from `cb`, on the device, off the
rails. -/
structure AddRecs (V : Nat → Nat) (n cb dim : Nat) : Prop where
  lt : cb + (n - 1) ≤ dim
  a : ∀ j < n, ∀ k < n - 1, wA V j ≠ cb + k
  b : ∀ j < n, ∀ k < n - 1, wB V j ≠ cb + k
  c : ∀ j < n - 1, ∀ k < n - 1, wC V j ≠ cb + k

set_option maxHeartbeats 1000000 in
/-- **`gidneyAddNoCarry(n, cb)` on words**, under any placement.  From a word with the addend
`X` and the target `Y` on the rails, the carries and the records clear, the run is live when
every release's tag is its outcome; it leaves the addend, the sum `X + Y` on the target's `n`
wires, the carries clear and the outcomes in the records, with the coefficient `(√2/2)^(n − 1)`:
every release's sign is cancelled by its correction. -/
theorem addNoCarry_run {V : Nat → Nat} {n : Nat} (hr : Rails V n dim) (hn : 2 ≤ n) (cb : Nat)
    (hrc : AddRecs V n cb dim) (X Y : Nat) (f : Word) (d : Nat) (env : VarEnv) (W : Nat → Nat)
    (args : List GExpr) (x : GExpr) (hargs : args.map (fun e ↦ e.eval env ae) = [n, cb])
    (hV : V = fun w ↦ W (x.eval ((idxVar, w) :: env) ae)) (s : WState) (hs : s.pend = none)
    (hw : s.word = lab3 (wA V) (wB V) (wC V) n f X.testBit Y.testBit (fun _ ↦ false))
    (hclr : ∀ k < n - 1, f (cb + k) = false) :
    (exec iqGadgets ae dim true tape (d + 4) (.call "gidneyAddNoCarry" args (.gen x)) env W s).Is
      s (∀ k < n - 1, tape (s.pos + 2 * k + 1) = tape (s.pos + 2 * k))
      ((Real.sqrt 2 / 2 : ℂ) ^ (n - 1))
      (lab3 (wA V) (wB V) (wC V) n
        (wr (fun k ↦ cb + k) (fun k ↦ tape (s.pos + 2 * k)) (n - 1) f)
        X.testBit (X + Y).testBit (fun _ ↦ false))
      (2 * (n - 1)) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "gidneyAddNoCarry" = some d0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (d + 3) env W s hd0 (by decide) args x (Or.inl rfl),
    ← hV]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  obtain ⟨c, f0, p, pos⟩ := s
  cases hs
  simp only at hw
  subst hw
  -- the forward sweep
  have e1 : [GExpr.sub (.var "n") (.lit 1)].map
      (fun e ↦ e.eval (List.zip ["n", "cb"] [n, cb] ++ env) ae) = [n - 1] := by
    simp [nexpr_eval]
  have hfwd := fwdProp_run ae dim tape hr hn X Y f d (List.zip ["n", "cb"] [n, cb] ++ env)
    [.sub (.var "n") (.lit 1)] e1
    ⟨c, lab3 (wA V) (wB V) (wC V) n f X.testBit Y.testBit (fun _ ↦ false), none, pos⟩ rfl (by
      show _ = fwd3 (wA V) (wB V) (wC V) n X Y f 1 1 0
      unfold fwd3
      rw [sA_one, sA_zero, sB_one, sB_zero, sC_zero])
  refine WRun.Is.of_eq (exec_seq_st _ _ _ _ _ _ _ _ _ _ _ hfwd) ?_
  -- the cascade
  have e2 : [GExpr.var "n"].map
      (fun e ↦ e.eval (List.zip ["n", "cb"] [n, cb] ++ env) ae) = [n] := by
    simp [nexpr_eval]
  have hcas := cascade_run ae dim tape hr f (sA X Y n) (sB X Y n) (sC X Y (n - 1)) (d + 1)
    (List.zip ["n", "cb"] [n, cb] ++ env) [.var "n"] e2
    (WState.setWord
      ⟨c, lab3 (wA V) (wB V) (wC V) n f X.testBit Y.testBit (fun _ ↦ false), none, pos⟩
      (fwd3 (wA V) (wB V) (wC V) n X Y f n n (n - 1))) rfl rfl
  refine WRun.Is.of_eq (exec_seq_st _ _ _ _ _ _ _ _ _ _ _ hcas) ?_
  rw [casEnd3]
  -- the reverse sweep
  rw [exec_forRange]
  have hrange : (GExpr.sub (.var "n") (.lit 1)).eval (List.zip ["n", "cb"] [n, cb] ++ env) ae -
      (GExpr.lit 0).eval (List.zip ["n", "cb"] [n, cb] ++ env) ae = n - 1 := by
    simp [nexpr_eval]
  rw [hrange]
  have key := runList_releases tape
    (s := ⟨c, rev3 (wA V) (wB V) (wC V) n X Y f n (n - 1), none, pos⟩)
    (e := fun k ↦ exec iqGadgets ae dim true tape (d + 2 + 1)
      (.ite (.nonzero (.sub (.sub (.var "n") (.lit 2)) (.var "k")))
        (.call "gidneyMeasInteriorRev"
          [.sub (.sub (.var "n") (.lit 2)) (.var "k"), .add (.var "cb") (.var "k")] MapExpr.idM)
        (.call "gidneyMeasFirstRev" [.add (.var "cb") (.var "k")] MapExpr.idM))
      (("k", (GExpr.lit 0).eval (List.zip ["n", "cb"] [n, cb] ++ env) ae + k) ::
        (List.zip ["n", "cb"] [n, cb] ++ env)) V)
    rfl (fun _ ↦ (Real.sqrt 2 / 2 : ℂ)) (fun k ↦ (Real.sqrt 2 / 2 : ℂ) ^ k)
    (fun k ↦ lab3 (wA V) (wB V) (wC V) n
      (wr (fun j ↦ cb + j) (fun j ↦ tape (pos + 2 * j)) k f)
      (sA X Y (n - k)) (uB X Y (n - k)) (sC X Y (n - 1 - k)))
    (pow_zero _) rfl (n - 1) (fun k _ ↦ pow_succ _ _) (fun k hk ↦ ?_)
  · have key2 := key.rebase
      (s' := ⟨c, lab3 (wA V) (wB V) (wC V) n f X.testBit Y.testBit (fun _ ↦ false), none, pos⟩)
      rfl rfl
    have hword : lab3 (wA V) (wB V) (wC V) n
        (wr (fun j ↦ cb + j) (fun j ↦ tape (pos + 2 * j)) (n - 1) f)
        (sA X Y (n - (n - 1))) (uB X Y (n - (n - 1))) (sC X Y (n - 1 - (n - 1))) =
        lab3 (wA V) (wB V) (wC V) n
          (wr (fun j ↦ cb + j) (fun j ↦ tape (pos + 2 * j)) (n - 1) f)
          X.testBit (X + Y).testBit (fun _ ↦ false) := by
      rw [show n - (n - 1) = 1 by omega, Nat.sub_self, sA_one, sA_zero, uB_one, uB_zero,
        sC_zero]
    exact WRun.Is.of_eq rfl (key2.congr Iff.rfl (fun _ ↦ rfl) (fun _ ↦ hword) rfl)
  · -- one reverse cell: bit `i = n − 2 − k`, record `cb + k`
    have hrl : cb + k < dim := by have := hrc.lt; omega
    have hrecK : lab3 (wA V) (wB V) (wC V) n
        (wr (fun j ↦ cb + j) (fun j ↦ tape (pos + 2 * j)) k f)
        (sA X Y (n - k)) (uB X Y (n - k)) (sC X Y (n - 1 - k)) (cb + k) = false := by
      rw [lab3_off (fun j hj ↦ (hrc.a j hj k hk).symm) (fun j hj ↦ (hrc.b j hj k hk).symm)
        (fun j hj ↦ (hrc.c j hj k hk).symm), wr_off k (fun j hj ↦ by omega)]
      exact hclr k hk
    beta_reduce
    rw [exec_ite]
    by_cases hi0 : n - 2 - k = 0
    · -- the first cell
      rw [if_neg (by simp [GPred.eval, nexpr_eval, hi0])]
      have cell := revFirst_cell ae dim tape hr hn (cb + k) hrl (fun j hj ↦ hrc.a j hj k hk)
        (fun j hj ↦ hrc.b j hj k hk) (fun j hj ↦ hrc.c j hj k hk) (d + 1)
        (("k", (GExpr.lit 0).eval (List.zip ["n", "cb"] [n, cb] ++ env) ae + k) ::
          (List.zip ["n", "cb"] [n, cb] ++ env)) [.add (.var "cb") (.var "k")]
        (by simp [nexpr_eval])
        ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ k, lab3 (wA V) (wB V) (wC V) n
          (wr (fun j ↦ cb + j) (fun j ↦ tape (pos + 2 * j)) k f)
          (sA X Y (n - k)) (uB X Y (n - k)) (sC X Y (n - 1 - k)), none, pos + 2 * k⟩ rfl hrecK _
        rfl
      have hG : cxA (wC V 0) (wA V 1) (cxA (wC V 0) (wB V 1) (lab3 (wA V) (wB V) (wC V) n
          (wr (fun j ↦ cb + j) (fun j ↦ tape (pos + 2 * j)) k f)
          (sA X Y (n - k)) (uB X Y (n - k)) (sC X Y (n - 1 - k)))) =
          lab3 (wA V) (wB V) (wC V) n (wr (fun j ↦ cb + j) (fun j ↦ tape (pos + 2 * j)) k f)
            (sA X Y 1) (uB X Y 1) (sC X Y 1) := by
        rw [show n - k = 1 + 1 by omega, show n - 1 - k = 1 by omega]
        exact revFirstPre3 _ hr.sep hn
      simp only [hG] at cell
      refine cell.congr Iff.rfl (fun _ ↦ ?_) (fun _ ↦ ?_) rfl
      · rw [lab3_c hr.sep (by omega), lab3_a hr.sep (by omega), lab3_b hr.sep (by omega),
          sC_lt Nat.zero_lt_one, rev_release0 (X := X) (Y := Y) Nat.zero_lt_one]
        simp
      · rw [upd3_c hr.sep (by omega), upd3_off (fun j hj ↦ (hrc.a j hj k hk).symm)
          (fun j hj ↦ (hrc.b j hj k hk).symm) (fun j hj ↦ (hrc.c j hj k hk).symm), sC_drop]
        show _ = lab3 (wA V) (wB V) (wC V) n _ (sA X Y (n - (k + 1))) (uB X Y (n - (k + 1)))
          (sC X Y (n - 1 - (k + 1)))
        rw [show n - (k + 1) = 1 by omega, show n - 1 - (k + 1) = 0 by omega]
        rfl
    · -- an interior cell
      rw [if_pos (by simp [GPred.eval, nexpr_eval, hi0])]
      have cell := revInt_cell ae dim tape hr (n - 2 - k) (by omega) (by omega) (cb + k) hrl
        (fun j hj ↦ hrc.a j hj k hk) (fun j hj ↦ hrc.b j hj k hk) (fun j hj ↦ hrc.c j hj k hk)
        (d + 1)
        (("k", (GExpr.lit 0).eval (List.zip ["n", "cb"] [n, cb] ++ env) ae + k) ::
          (List.zip ["n", "cb"] [n, cb] ++ env))
        [.sub (.sub (.var "n") (.lit 2)) (.var "k"), .add (.var "cb") (.var "k")]
        (by simp [nexpr_eval])
        ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ k, lab3 (wA V) (wB V) (wC V) n
          (wr (fun j ↦ cb + j) (fun j ↦ tape (pos + 2 * j)) k f)
          (sA X Y (n - k)) (uB X Y (n - k)) (sC X Y (n - 1 - k)), none, pos + 2 * k⟩ rfl hrecK _
        rfl
      have hG : cxA (wC V (n - 2 - k - 1)) (wC V (n - 2 - k))
          (cxA (wC V (n - 2 - k)) (wA V (n - 2 - k + 1)) (cxA (wC V (n - 2 - k))
            (wB V (n - 2 - k + 1)) (lab3 (wA V) (wB V) (wC V) n
              (wr (fun j ↦ cb + j) (fun j ↦ tape (pos + 2 * j)) k f)
              (sA X Y (n - k)) (uB X Y (n - k)) (sC X Y (n - 1 - k))))) =
          lab3 (wA V) (wB V) (wC V) n (wr (fun j ↦ cb + j) (fun j ↦ tape (pos + 2 * j)) k f)
            (sA X Y (n - 2 - k + 1)) (uB X Y (n - 2 - k + 1))
            (update (sC X Y (n - 2 - k + 1)) (n - 2 - k)
              (xor (carryAtB X Y (n - 2 - k + 1)) (carryAtB X Y (n - 2 - k)))) := by
        rw [show n - k = n - 2 - k + 1 + 1 by omega, show n - 1 - k = n - 2 - k + 1 by omega]
        exact revIntPre3 _ hr.sep (by omega) (by omega)
      simp only [hG] at cell
      refine cell.congr Iff.rfl (fun _ ↦ ?_) (fun _ ↦ ?_) rfl
      · rw [lab3_c hr.sep (by omega), lab3_a hr.sep (by omega), lab3_b hr.sep (by omega),
          update_eq, rev_release (X := X) (Y := Y) (Nat.lt_succ_self (n - 2 - k))]
        simp
      · rw [upd3_c hr.sep (by omega), upd3_off (fun j hj ↦ (hrc.a j hj k hk).symm)
          (fun j hj ↦ (hrc.b j hj k hk).symm) (fun j hj ↦ (hrc.c j hj k hk).symm), update_idem,
          sC_drop]
        show _ = lab3 (wA V) (wB V) (wC V) n _ (sA X Y (n - (k + 1))) (uB X Y (n - (k + 1)))
          (sC X Y (n - 1 - (k + 1)))
        rw [show n - (k + 1) = n - 2 - k + 1 by omega, show n - 1 - (k + 1) = n - 2 - k by omega]
        rfl

/-! ## A placed adder: `iqLocalAdd` -/

/-- The placement `triPad(sA, w, zB, tW, cB)` of `IonQ.prog`: the addend's first `w` wires from
`sA`, its other wires a pad from `zB`, the target from `tW`, the carries from `cB`. -/
def triPad (w sA tW cB zB : Nat) (z : Nat) : Nat :=
  (1 - z % 3) * (if z / 3 < w then sA + z / 3 else zB + (z / 3 - w)) + z % 3 % 2 * (tW + z / 3) +
    z % 3 / 2 * (cB + z / 3)

theorem triPad_a (w sA tW cB zB i : Nat) :
    triPad w sA tW cB zB (3 * i) = if i < w then sA + i else zB + (i - w) := by
  simp [triPad]

theorem triPad_b (w sA tW cB zB i : Nat) : triPad w sA tW cB zB (3 * i + 1) = tW + i := by
  have h1 : (3 * i + 1) % 3 = 1 := by omega
  have h2 : (3 * i + 1) / 3 = i := by omega
  simp [triPad, h1, h2]

theorem triPad_c (w sA tW cB zB i : Nat) : triPad w sA tW cB zB (3 * i + 2) = cB + i := by
  have h1 : (3 * i + 2) % 3 = 2 := by omega
  have h2 : (3 * i + 2) / 3 = i := by omega
  simp [triPad, h1, h2]

/-- **`iqLocalAdd(w, rr, sA, tW, cB, zB, cb)` on words**: the measured adder on `w + rr` bits
placed by `triPad`.  `U` is the gadget's own wire function; the adder's is `U` after the
placement, and its description is the adder's (`addNoCarry_run`), used as it is. -/
theorem localAdd_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (w rr sA tW cB zB cb : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [w, rr, sA, tW, cB, zB, cb]) (U : Nat → Nat)
    (hU : U = fun z ↦ W (x.eval ((idxVar, z) :: env) ae)) (V : Nat → Nat)
    (hV : V = fun z ↦ U (triPad w sA tW cB zB z)) (hr : Rails V (w + rr) dim)
    (hn : 2 ≤ w + rr) (hrc : AddRecs V (w + rr) cb dim) (X Y : Nat) (f : Word) (s : WState)
    (hs : s.pend = none)
    (hw : s.word = lab3 (wA V) (wB V) (wC V) (w + rr) f X.testBit Y.testBit (fun _ ↦ false))
    (hclr : ∀ k < w + rr - 1, f (cb + k) = false) :
    (exec iqGadgets ae dim true tape (d + 5) (.call "iqLocalAdd" args (.gen x)) env W s).Is s
      (∀ k < w + rr - 1, tape (s.pos + 2 * k + 1) = tape (s.pos + 2 * k))
      ((Real.sqrt 2 / 2 : ℂ) ^ (w + rr - 1))
      (lab3 (wA V) (wB V) (wC V) (w + rr)
        (wr (fun k ↦ cb + k) (fun k ↦ tape (s.pos + 2 * k)) (w + rr - 1) f)
        X.testBit (X + Y).testBit (fun _ ↦ false))
      (2 * (w + rr - 1)) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqLocalAdd" = some d0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (d + 4) env W s hd0 (by decide) args x (Or.inl rfl),
    ← hU]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  refine addNoCarry_run ae dim tape hr hn cb hrc X Y f d _ U _ _ (by simp [nexpr_eval]) ?_ s hs hw
    hclr
  rw [hV]
  funext z
  simp [nexpr_eval, triPad, idxVar]

#verify_clean first_cell
#verify_clean interior_cell
#verify_clean revInt_cell
#verify_clean revFirst_cell
#verify_clean addNoCarry_run
#verify_clean localAdd_run
#verify_clean fwdProp_run
#verify_clean cascade_run
#verify_clean revFix_run

end FormalRV.Audit.IonQ.Compilation.Run
