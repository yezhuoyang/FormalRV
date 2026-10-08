import FormalRV.QParamPPM.ScopedCalls

/-!
# Resource use of the exact PPM instruction fragment

Counts come from the actual instructions. An execution selects one parameter branch
and may skip outcome-conditioned bodies. The reservation traverses both branches and
all conditional bodies. Loops evaluate their body at each actual binder value; there
is no uniform-pitch assumption or evaluation of unbound parameters in this counter.
`supported` excludes every instruction whose resource meaning is not handled here.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ResourceUsage

open FormalRV.QParamPPM FormalRV.Shor.Program.GateLang

structure Cost where
  meas : Nat := 0
  frame : Nat := 0
  magicT : Nat := 0
  deriving Repr, DecidableEq

def Cost.add (a b : Cost) : Cost := ⟨a.meas + b.meas, a.frame + b.frame, a.magicT + b.magicT⟩
def Cost.LE (a b : Cost) : Prop := a.meas ≤ b.meas ∧ a.frame ≤ b.frame ∧ a.magicT ≤ b.magicT
def Cost.sum : List Cost → Cost
  | [] => {}
  | c :: cs => c.add (sum cs)

theorem Cost.le_refl (a : Cost) : a.LE a := ⟨le_rfl, le_rfl, le_rfl⟩
theorem Cost.zero_le (a : Cost) : ({} : Cost).LE a := by simp [LE]
theorem Cost.add_le {a b c d : Cost} (ha : a.LE c) (hb : b.LE d) : (a.add b).LE (c.add d) :=
  ⟨Nat.add_le_add ha.1 hb.1, Nat.add_le_add ha.2.1 hb.2.1,
    Nat.add_le_add ha.2.2 hb.2.2⟩
theorem Cost.le_add_left {a b c : Cost} (h : a.LE b) : a.LE (b.add c) := by
  exact ⟨h.1.trans (Nat.le_add_right _ _), h.2.1.trans (Nat.le_add_right _ _),
    h.2.2.trans (Nat.le_add_right _ _)⟩
theorem Cost.le_add_right {a b c : Cost} (h : a.LE c) : a.LE (b.add c) := by
  exact ⟨h.1.trans (Nat.le_add_left _ _), h.2.1.trans (Nat.le_add_left _ _),
    h.2.2.trans (Nat.le_add_left _ _)⟩

theorem Cost.sum_map_le {α : Type} (xs : List α) (f g : α → Cost)
    (h : ∀ x ∈ xs, (f x).LE (g x)) : (sum (xs.map f)).LE (sum (xs.map g)) := by
  induction xs with
  | nil => exact le_refl _
  | cons x xs ih =>
      exact add_le (h x (by simp)) (ih (fun x hx => h x (by simp [hx])))

@[simp] theorem Cost.sum_replicate (n : Nat) (c : Cost) :
    sum (List.replicate n c) = ⟨n * c.meas, n * c.frame, n * c.magicT⟩ := by
  induction n with
  | zero => simp [Cost.sum]
  | succ n ih =>
      simp only [List.replicate_succ, Cost.sum, ih, Cost.add, Nat.succ_mul]
      congr 1 <;> omega

@[simp] theorem Cost.sum_map_const {α : Type} (xs : List α) (c : Cost) :
    sum (xs.map (fun _ => c)) =
      ⟨xs.length * c.meas, xs.length * c.frame, xs.length * c.magicT⟩ := by simp

def supported : QParamPPMAST → Bool
  | .nop | .meas _ _ | .measP _ _ | .frameP _ | .parityC _ _ _ _ _ => true
  | .prepMagic sp _ => sp != .cczState
  -- ★ refused as `|CCZ>` is: `magicT` counts `|T>` states only, and this fragment has no CCZ column
  | .prepAutoCcz _ => false
  | .app a b | .ite _ a b => supported a && supported b
  | .cond _ b | .embed _ b | .forRange _ _ _ b | .forRangeH _ _ _ b |
      .forRangeDown _ _ b => supported b
  | .condNot _ b => supported b
  | .gate _ | .rot _ | .frameC _ | .ppmRot .. | .call .. => false

/-- `choose` assigns an outcome to each syntactic execution occurrence. Prefixes
distinguish sequence positions and loop trips even when source record handles repeat. -/
def costAt (reserve : Bool) (choose : List Nat → Bool) (env : VarEnv) (ae : ArrEnv) :
    QParamPPMAST → Cost
  | .meas _ _ | .measP _ _ => ⟨1, 0, 0⟩
  | .frameP _ => ⟨0, 1, 0⟩
  | .prepMagic sp _ => ⟨0, 0, if sp == .tState then 1 else 0⟩
  -- ★ as `prepMagic .cczState`: no `|T>` is consumed (and `supported` refuses it)
  | .prepAutoCcz _ => {}
  | .app a b => (costAt reserve (fun p => choose (0 :: p)) env ae a).add
      (costAt reserve (fun p => choose (1 :: p)) env ae b)
  | .cond _ b => if reserve || choose [] then
      costAt reserve (fun p => choose (0 :: p)) env ae b else {}
  -- ★ a negated guard fires on the opposite outcome; the reservation still charges its body
  | .condNot _ b => if reserve || !choose [] then
      costAt reserve (fun p => choose (0 :: p)) env ae b else {}
  | .embed _ b => costAt reserve choose env ae b
  | .ite p a b =>
      if reserve then (costAt reserve (fun p => choose (0 :: p)) env ae a).add
        (costAt reserve (fun p => choose (1 :: p)) env ae b)
      else if p.eval env ae then costAt reserve (fun p => choose (0 :: p)) env ae a
      else costAt reserve (fun p => choose (1 :: p)) env ae b
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      Cost.sum ((List.range (hi.eval env ae - lo.eval env ae)).map fun k =>
        costAt reserve (fun p => choose (k :: p)) ((v, lo.eval env ae + k) :: env) ae b)
  | .forRangeDown v hi b =>
      Cost.sum ((List.range (hi.eval env ae)).reverse.map fun k =>
        costAt reserve (fun p => choose (k :: p)) ((v, k) :: env) ae b)
  | .nop | .gate _ | .rot _ | .frameC _ | .ppmRot .. | .call .. | .parityC .. => {}

def reserved (env : VarEnv) (ae : ArrEnv) (p : QParamPPMAST) : Cost :=
  costAt true (fun _ => false) env ae p

theorem costAt_reserved_independent (p : QParamPPMAST) (env : VarEnv) (ae : ArrEnv)
    (a b : List Nat → Bool) : costAt true a env ae p = costAt true b env ae p := by
  induction p generalizing env a b with
  | app x y ihx ihy => exact congrArg₂ Cost.add (ihx env _ _) (ihy env _ _)
  | cond c p ih => simpa only [costAt, Bool.true_or, ite_true] using ih env _ _
  | condNot c p ih => simpa only [costAt, Bool.true_or, ite_true] using ih env _ _
  | embed off p ih => exact ih env a b
  | ite c x y ihx ihy => exact congrArg₂ Cost.add (ihx env _ _) (ihy env _ _)
  | forRange v lo hi p ih | forRangeH v lo hi p ih =>
      simp only [costAt]
      congr 1
      apply List.map_congr_left
      intro k hk
      exact ih _ _ _
  | forRangeDown v hi p ih =>
      simp only [costAt]
      congr 1
      apply List.map_congr_left
      intro k hk
      exact ih _ _ _
  | _ => rfl

/-- Every possible execution spends at most the reserved resource count. -/
theorem execution_le_reserved (p : QParamPPMAST) (env : VarEnv) (ae : ArrEnv)
    (choose : List Nat → Bool) : (costAt false choose env ae p).LE (reserved env ae p) := by
  unfold reserved
  suffices h : (costAt false choose env ae p).LE (costAt true choose env ae p) by
    simpa only [costAt_reserved_independent p env ae choose (fun _ => false)] using h
  induction p generalizing env choose with
  | app a b iha ihb => exact Cost.add_le (iha _ _) (ihb _ _)
  | cond c p ih =>
      simp only [costAt, Bool.false_or, Bool.true_or, ite_true]
      split
      · exact ih _ _
      · exact Cost.zero_le _
  | condNot c p ih =>
      simp only [costAt, Bool.false_or, Bool.true_or, ite_true]
      split
      · exact ih _ _
      · exact Cost.zero_le _
  | embed off p ih => exact ih _ _
  | ite c a b iha ihb =>
      simp only [costAt, Bool.false_eq_true, ite_false, ite_true]
      split
      · exact Cost.le_add_left (iha _ _)
      · exact Cost.le_add_right (ihb _ _)
  | forRange v lo hi p ih | forRangeH v lo hi p ih =>
      exact Cost.sum_map_le _ _ _ (fun k _ => ih _ _)
  | forRangeDown v hi p ih => exact Cost.sum_map_le _ _ _ (fun k _ => ih _ _)
  | _ => exact Cost.le_refl _

#verify_clean costAt_reserved_independent
#verify_clean execution_le_reserved

end FormalRV.QParamSpecPPM.ResourceUsage
