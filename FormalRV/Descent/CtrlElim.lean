import FormalRV.Descent.CtrlElim.OneLayer

/-!
# Control elimination for `Circ` through one reused ancilla

This module turns `ctrl c body` into a control-free `Circ` program so that `Circ.rots?` and
`Circ.toPPM?` apply to it. A controlled Toffoli is mediated by one ancilla that is uncomputed inside
its own three-gate block (`ctrlAnc1`, `applyNat_ctrlAnc1`), so a single scratch wire serves a whole
body, loops included. `Circ.ctrlOne` eliminates one control layer by rules on the AST (`R_CtrlX`
through `R_CtrlForRangeDown`), and the whole-program pass `Circ.elimCtrl` is proved correct by
`elimCtrl_applyNat`: on every state whose scratch wire starts clean it acts as the source and
restores the ancilla. `qpe_elim_applyNat` checks the pass on a concrete QPE skeleton, and refusal
lemmas such as `ctrlOne_embed_eq_none` and `elimCtrl_embed_eq_none` record the constructors the pass
refuses.

`Circ.rots?` returns `none` on every `ctrl`, and `Gate.ctrlBy` has no image for a `CCX` because the
`Gate` IR has no three-control gate, so a `ctrl` over a Toffoli lowers through neither route
without this pass.

## Ancilla discipline

`ctrlAnc` (`PPMCompile`) controls each Toffoli through a fresh ancilla and threads a counter, which
a `forRange` cannot express as a static `GExpr`. Here the ancilla is uncomputed inside the same
block,

    ctrl c (CCX a b t)  =  CCX c a anc ; CCX anc b t ; CCX c a anc

so it is 0 again before the next Toffoli and one ancilla serves the whole body for any trip count.
The cost is one ancilla per control-nesting depth, not per Toffoli, and the ancilla is a plain
`GExpr` parameter of `Circ.ctrlOne`. The gate-level facts `avoids`, `applyNat_avoids` and
`applyNat_above` and the bridge `applyNat_eq_toGate` are reused, so no loop-fold argument is
repeated.

## §0. Why `embed` is refused

`Circ.applyNat env (.embed o b)` runs `b` on the shifted state `fun j => f (j + d)`. A control wire
`c` outside the embedded window has relative index `c - d`, and ℕ subtraction truncates, so every
control below the window would alias onto wire 0 of the body. No local rewrite is correct: embeds
have to be pushed down to the leaves first, and `ctrlOne` returns `none` on an `embed`
(`ctrlOne_embed_eq_none`, §8).

## Layout

§1 `ctrlAnc1` and `applyNat_ctrlAnc1`; §2 `Circ.ctrlOne`, one control layer as rules on the AST; §3
one named lemma per translation rule, each with a local obligation (`R_CtrlSeq` assumes its two
parts are already correctly controlled), assembled per constructor in `ctrlOne_toGate`; §4
`ctrlOne_applyNat`; §5 the frame lemma `applyNat_above_toGate`; §6 the whole-program pass
`Circ.elimCtrl`; §7 its correctness rule by rule; §8 the refusals; §9 the axiom gates. Numeric
`#guard`s precede the proofs in §1, §2 and §6.

`CtrlElim.OneLayer` holds the first part of this development.
-/

namespace FormalRV.Descent.CtrlElim

open FormalRV.Descent
open FormalRV.PauliRotation
open FormalRV.QParam.GateLang
open FormalRV.Core (Gate update update_apply)
open FormalRV.Arithmetic
open FormalRV.Resource (width)

/-! ## §6. The whole-program pass.

`elimCtrl` walks the program and rewrites `ctrl` nodes only; everything else is congruence.
The depth counter `d` is the control-nesting depth, and `sup d` is the scratch wire for that
depth — the ancilla-supply discipline of the module docstring, made a parameter.

**The supply must decrease**: `ctrl` is eliminated bottom-up, so by the time the outer layer
is controlled its body already writes `sup (d+1)`, and `sup d` must sit above that.  A correct
supply for a program of maximum nesting depth `D` is `sup d = lit (W + D - d)` with `W` the
program width.  For `shorProgram`, `D = 1`: only `sup 0` is ever used and any wire above the
program suffices.

`embed`, `cif` and `inv` are passed through unchanged when their body is already control-free,
and refused otherwise — for `embed` that is §0's index-underflow, for `cif`/`inv` it is that
`Circ.applyNat` has no meaning for them at all, so "controlled" would be unverifiable. -/
def Circ.elimCtrl (sup : Nat → GExpr) : Nat → Circ → Option Circ
  | d, .ctrl cw b =>
      match Circ.elimCtrl sup (d + 1) b with
      | some b' => Circ.ctrlOne (sup d) cw b'
      | none    => none
  | d, .seq x y =>
      match Circ.elimCtrl sup d x, Circ.elimCtrl sup d y with
      | some x', some y' => some (.seq x' y')
      | _, _ => none
  | d, .ite pr x y =>
      match Circ.elimCtrl sup d x, Circ.elimCtrl sup d y with
      | some x', some y' => some (.ite pr x' y')
      | _, _ => none
  | d, .forRange v lo hi b  => (Circ.elimCtrl sup d b).map (Circ.forRange v lo hi)
  | d, .forRangeH v lo hi b => (Circ.elimCtrl sup d b).map (Circ.forRangeH v lo hi)
  | d, .forRangeDown v hi b => (Circ.elimCtrl sup d b).map (Circ.forRangeDown v hi)
  | _, .embed o b => if b.ctrlFree then some (.embed o b) else none
  | _, .cif c b   => if b.ctrlFree then some (.cif c b) else none
  | _, .cifPar v n c q b => if b.ctrlFree then some (.cifPar v n c q b) else none
  | _, c => some c

/-! ### §6a. Numeric validation of the pass, on `shorProgram`'s exact shape. -/

/-- The QPE skeleton: a `prim`, a `forRange` whose body is `ctrl (var "j") <Toffoli chain>`,
then two more `prim`s.  Wires 0..3 are the work register, wire 4 is the QPE control (`j` is
bound to it by the trivial loop `4 ..< 5`), wire 5 is the single shared ancilla. -/
-- This is a one-iteration shape (`forRange "j" 4 5`) over two Toffolis, with no `embed` and no
-- arithmetic.  It reproduces exactly one structural feature of `shorProgram` -- the control wire
-- is the loop binder -- and nothing else.  It is not the frozen program, and `shorProgram` itself
-- is refused by this pass (its `ctrl` wraps an `embed`; see §0).
def qpeShape : Circ :=
  .seq (.seq (.prim "npar_H" [.lit 1])
             (.forRange "j" (.lit 4) (.lit 5)
                (.ctrl (.var "j")
                   (.seq (.CCX (.lit 0) (.lit 1) (.lit 2)) (.CCX (.lit 1) (.lit 2) (.lit 3))))))
       (.prim "QFTinv" [.lit 1])

def qpeElim : Circ := (Circ.elimCtrl (fun _ => .lit 5) 0 qpeShape).getD .skip

#guard (Circ.elimCtrl (fun _ => .lit 5) 0 qpeShape).isSome = true
#guard qpeElim.ctrlFree = true
#guard qpeShape.ctrlFree = false
-- the pass is semantics-preserving on every input assignment, ancilla included
#guard (List.range 32).all (fun n =>
  let f : Nat → Bool := fun i => n.testBit i
  (List.range 6).all (fun i =>
    Circ.applyNat [] qpeElim f i == Circ.applyNat [] qpeShape f i))
-- and the shared ancilla is returned to 0
#guard (List.range 32).all (fun n => Circ.applyNat [] qpeElim (fun i => n.testBit i) 5 == false)
-- Nested control: two layers, ancillas 6 (outer) then 5 (inner) — the supply decreases
def nested2 : Circ :=
  .ctrl (.lit 4) (.ctrl (.lit 3) (.CCX (.lit 0) (.lit 1) (.lit 2)))
def nested2Elim : Circ := (Circ.elimCtrl (fun d => .lit (6 - d)) 0 nested2).getD .skip
#guard (Circ.elimCtrl (fun d => .lit (6 - d)) 0 nested2).isSome = true
#guard nested2Elim.ctrlFree = true
-- (`range 32` = bits 0..4: the two ancillas 5,6 start at zero, which is their precondition)
#guard (List.range 32).all (fun n =>
  let f : Nat → Bool := fun i => n.testBit i
  (List.range 7).all (fun i =>
    Circ.applyNat [] nested2Elim f i == Circ.applyNat [] nested2 f i))
#guard (List.range 32).all (fun n =>
  let f : Nat → Bool := fun i => n.testBit i
  Circ.applyNat [] nested2Elim f 5 == false && Circ.applyNat [] nested2Elim f 6 == false)
-- and the refusals really are refusals
#guard Circ.elimCtrl (fun _ => .lit 5) 0 (.ctrl (.lit 4) (.embed (.lit 1) (.X (.lit 0)))) = none
#guard Circ.elimCtrl (fun _ => .lit 5) 0 (.embed (.lit 1) (.ctrl (.lit 0) (.X (.lit 1)))) = none

/-! ### §6b. Unfolding equations (definitional; named so `rw` can use them). -/

theorem elimCtrl_ctrl_eq (sup : Nat → GExpr) (d : Nat) (cw : GExpr) (b : Circ) :
    Circ.elimCtrl sup d (.ctrl cw b)
      = match Circ.elimCtrl sup (d + 1) b with
        | some b' => Circ.ctrlOne (sup d) cw b'
        | none    => none := rfl

theorem elimCtrl_seq_eq (sup : Nat → GExpr) (d : Nat) (x y : Circ) :
    Circ.elimCtrl sup d (.seq x y)
      = match Circ.elimCtrl sup d x, Circ.elimCtrl sup d y with
        | some x', some y' => some (Circ.seq x' y')
        | _, _ => none := rfl

theorem elimCtrl_ite_eq (sup : Nat → GExpr) (d : Nat) (pr : GPred) (x y : Circ) :
    Circ.elimCtrl sup d (.ite pr x y)
      = match Circ.elimCtrl sup d x, Circ.elimCtrl sup d y with
        | some x', some y' => some (Circ.ite pr x' y')
        | _, _ => none := rfl

/-- Control-free programs are left alone by the pass — the fact that makes the depth-1
fragment (`shorProgram`'s) reduce to a single application of §4. -/
theorem elimCtrl_id_of_ctrlFree (sup : Nat → GExpr) :
    ∀ (c : Circ) (d : Nat), c.ctrlFree = true → Circ.elimCtrl sup d c = some c := by
  intro c
  induction c with
  | skip => intro _ _; rfl
  | X q => intro _ _; rfl
  | CX a b => intro _ _; rfl
  | CCX a b t => intro _ _; rfl
  | H q => intro _ _; rfl
  | Rz q k => intro _ _; rfl
  | measure q c => intro _ _; rfl
  | prim n a => intro _ _; rfl
  | call n a => intro _ _; rfl
  | ctrl cw b _ => intro _ h; simp [Circ.ctrlFree] at h
  | cif c b _ => intro d h; rw [show Circ.elimCtrl sup d (.cif c b)
        = (if b.ctrlFree then some (Circ.cif c b) else none) from rfl,
        ite_eq_left (show b.ctrlFree = true from h)]
  | cifPar v n c q b _ => intro d h; rw [show Circ.elimCtrl sup d (.cifPar v n c q b)
        = (if b.ctrlFree then some (Circ.cifPar v n c q b) else none) from rfl,
        ite_eq_left (show b.ctrlFree = true from h)]
  | embed o b _ => intro d h; rw [show Circ.elimCtrl sup d (.embed o b)
        = (if b.ctrlFree then some (Circ.embed o b) else none) from rfl,
        ite_eq_left (show b.ctrlFree = true from h)]
  | seq x y ihx ihy =>
      intro d h; simp only [Circ.ctrlFree, Bool.and_eq_true] at h
      rw [elimCtrl_seq_eq, ihx d h.1, ihy d h.2]
  | ite pr x y ihx ihy =>
      intro d h; simp only [Circ.ctrlFree, Bool.and_eq_true] at h
      rw [elimCtrl_ite_eq, ihx d h.1, ihy d h.2]
  | forRange v lo hi b ih =>
      intro d h
      show (Circ.elimCtrl sup d b).map _ = _
      rw [ih d h]; rfl
  | forRangeH v lo hi b ih =>
      intro d h
      show (Circ.elimCtrl sup d b).map _ = _
      rw [ih d h]; rfl
  | forRangeDown v hi b ih =>
      intro d h
      show (Circ.elimCtrl sup d b).map _ = _
      rw [ih d h]; rfl

/-- **The pass produces a control-free program.**  This is the theorem that unblocks
`Circ.rots?` / `Circ.toPPM?` on `shorProgram`'s QPE loop body. -/
theorem elimCtrl_ctrlFree (sup : Nat → GExpr) :
    ∀ (c : Circ) (d : Nat) (p : Circ), Circ.elimCtrl sup d c = some p → p.ctrlFree = true := by
  intro c
  induction c with
  | skip => intro _ p h; cases Option.some.inj h; rfl
  | X q => intro _ p h; cases Option.some.inj h; rfl
  | CX a b => intro _ p h; cases Option.some.inj h; rfl
  | CCX a b t => intro _ p h; cases Option.some.inj h; rfl
  | H q => intro _ p h; cases Option.some.inj h; rfl
  | Rz q k => intro _ p h; cases Option.some.inj h; rfl
  | measure q c => intro _ p h; cases Option.some.inj h; rfl
  | prim n a => intro _ p h; cases Option.some.inj h; rfl
  | call n a => intro _ p h; cases Option.some.inj h; rfl
  | cif c b _ =>
      intro d p h
      by_cases hb : b.ctrlFree = true
      · rw [show Circ.elimCtrl sup d (.cif c b) = (if b.ctrlFree then some (Circ.cif c b) else none)
              from rfl, ite_eq_left hb] at h
        cases Option.some.inj h; exact hb
      · rw [show Circ.elimCtrl sup d (.cif c b) = (if b.ctrlFree then some (Circ.cif c b) else none)
              from rfl, ite_eq_right hb] at h
        exact absurd h (by simp)
  | cifPar v n c q b _ =>
      intro d p h
      by_cases hb : b.ctrlFree = true
      · rw [show Circ.elimCtrl sup d (.cifPar v n c q b)
              = (if b.ctrlFree then some (Circ.cifPar v n c q b) else none) from rfl,
              ite_eq_left hb] at h
        cases Option.some.inj h; exact hb
      · rw [show Circ.elimCtrl sup d (.cifPar v n c q b)
              = (if b.ctrlFree then some (Circ.cifPar v n c q b) else none) from rfl,
              ite_eq_right hb] at h
        exact absurd h (by simp)
  | embed o b _ =>
      intro d p h
      by_cases hb : b.ctrlFree = true
      · rw [show Circ.elimCtrl sup d (.embed o b) =
          (if b.ctrlFree then some (Circ.embed o b) else none) from rfl, ite_eq_left hb] at h
        cases Option.some.inj h; exact hb
      · rw [show Circ.elimCtrl sup d (.embed o b) =
          (if b.ctrlFree then some (Circ.embed o b) else none) from rfl, ite_eq_right hb] at h
        exact absurd h (by simp)
  | ctrl cw b ih =>
      intro d p h
      rw [elimCtrl_ctrl_eq] at h
      cases hb : Circ.elimCtrl sup (d + 1) b with
      | none => rw [hb] at h; simp at h
      | some b' => rw [hb] at h; exact ctrlOne_ctrlFree (sup d) cw b' p h
  | seq x y ihx ihy =>
      intro d p h
      rw [elimCtrl_seq_eq] at h
      cases hx : Circ.elimCtrl sup d x with
      | none => rw [hx] at h; simp at h
      | some x' =>
        cases hy : Circ.elimCtrl sup d y with
        | none => rw [hx, hy] at h; simp at h
        | some y' =>
          rw [hx, hy] at h; cases Option.some.inj h
          simp [Circ.ctrlFree, ihx d x' hx, ihy d y' hy]
  | ite pr x y ihx ihy =>
      intro d p h
      rw [elimCtrl_ite_eq] at h
      cases hx : Circ.elimCtrl sup d x with
      | none => rw [hx] at h; simp at h
      | some x' =>
        cases hy : Circ.elimCtrl sup d y with
        | none => rw [hx, hy] at h; simp at h
        | some y' =>
          rw [hx, hy] at h; cases Option.some.inj h
          simp [Circ.ctrlFree, ihx d x' hx, ihy d y' hy]
  | forRange v lo hi b ih =>
      intro d p h
      cases hb : Circ.elimCtrl sup d b with
      | none => rw [show Circ.elimCtrl sup d (.forRange v lo hi b)
                      = (Circ.elimCtrl sup d b).map (Circ.forRange v lo hi) from rfl, hb] at h
                simp at h
      | some b' =>
        rw [show Circ.elimCtrl sup d (.forRange v lo hi b)
              = (Circ.elimCtrl sup d b).map (Circ.forRange v lo hi) from rfl, hb] at h
        cases Option.some.inj h; exact ih d b' hb
  | forRangeH v lo hi b ih =>
      intro d p h
      cases hb : Circ.elimCtrl sup d b with
      | none => rw [show Circ.elimCtrl sup d (.forRangeH v lo hi b)
                      = (Circ.elimCtrl sup d b).map (Circ.forRangeH v lo hi) from rfl, hb] at h
                simp at h
      | some b' =>
        rw [show Circ.elimCtrl sup d (.forRangeH v lo hi b)
              = (Circ.elimCtrl sup d b).map (Circ.forRangeH v lo hi) from rfl, hb] at h
        cases Option.some.inj h; exact ih d b' hb
  | forRangeDown v hi b ih =>
      intro d p h
      cases hb : Circ.elimCtrl sup d b with
      | none => rw [show Circ.elimCtrl sup d (.forRangeDown v hi b)
                      = (Circ.elimCtrl sup d b).map (Circ.forRangeDown v hi) from rfl, hb] at h
                simp at h
      | some b' =>
        rw [show Circ.elimCtrl sup d (.forRangeDown v hi b)
              = (Circ.elimCtrl sup d b).map (Circ.forRangeDown v hi) from rfl, hb] at h
        cases Option.some.inj h; exact ih d b' hb

/-! ## §7. Whole-pass correctness, rule by rule.

`ElimSound anc env c p` is the correctness obligation in the form the pass can carry: the
transformed program agrees with the source **on states where the scratch wire is clean**.  That side
condition is unavoidable and it is not bookkeeping — it is the physical precondition of
ancilla-mediated control, and it is what §5's frame lemma re-establishes between the two halves of a
`seq` and between two iterations of a loop.

`ElimOK` is the per-node side condition, defined by one clause per constructor so that each
rule below reads exactly its own clause and nothing else.  The loop clauses are bounded by
the trip count (`k < hi - lo`): an unbounded `∀ k` would demand the control wire be fresh at
iterations that never run, and would make the theorem inapplicable to `shorProgram`, whose QPE
control is the loop variable.  §7d discharges the whole bundle on a concrete instance, so this
is a satisfiable hypothesis set and not a vacuous one. -/

/-- The per-rule correctness obligation. -/
def ElimSound (anc : Nat) (env : VarEnv) (c p : Circ) : Prop :=
  ∀ f : Nat → Bool, (∀ i, anc ≤ i → f i = false) → Circ.applyNat env p f = Circ.applyNat env c f

/-- The per-node side condition.  All of it is discharged at `ctrl` nodes; every other clause
merely passes it down, plus the width bound §5 needs to keep the scratch wire clean across a
composition. -/
def ElimOK (sup : Nat → GExpr) (anc : Nat) : VarEnv → Circ → Prop
  | env, .ctrl cw b =>
      b.ctrlFree = true ∧ b.basisDefined = true ∧ b.classicalFree = true
        ∧ GIndep cw (Circ.loopVars b) ∧ GIndep (sup 0) (Circ.loopVars b)
        ∧ (sup 0).eval env = anc ∧ cw.eval env < anc
        ∧ width (Circ.toGate env b) ≤ anc
        ∧ avoids (cw.eval env) (Circ.toGate env b) = true
        ∧ opsOK (Circ.toGate env b) = true
  | env, .seq x y =>
      width (Circ.toGate env x) ≤ anc ∧ ElimOK sup anc env x ∧ ElimOK sup anc env y
  | env, .ite _ x y => ElimOK sup anc env x ∧ ElimOK sup anc env y
  | env, .forRange v lo hi b =>
      ∀ k, k < hi.eval env - lo.eval env →
        width (Circ.toGate ((v, lo.eval env + k) :: env) b) ≤ anc
          ∧ ElimOK sup anc ((v, lo.eval env + k) :: env) b
  | env, .forRangeH v lo hi b =>
      ∀ k, k < hi.eval env - lo.eval env →
        width (Circ.toGate ((v, lo.eval env + k) :: env) b) ≤ anc
          ∧ ElimOK sup anc ((v, lo.eval env + k) :: env) b
  | env, .forRangeDown v hi b =>
      ∀ k, k < hi.eval env →
        width (Circ.toGate ((v, k) :: env) b) ≤ anc
          ∧ ElimOK sup anc ((v, k) :: env) b
  | _, _ => True

theorem ElimOK_ctrl (sup : Nat → GExpr) (anc : Nat) (env : VarEnv) (cw : GExpr) (b : Circ) :
    ElimOK sup anc env (.ctrl cw b)
      = (b.ctrlFree = true ∧ b.basisDefined = true ∧ b.classicalFree = true
        ∧ GIndep cw (Circ.loopVars b) ∧ GIndep (sup 0) (Circ.loopVars b)
        ∧ (sup 0).eval env = anc ∧ cw.eval env < anc
        ∧ width (Circ.toGate env b) ≤ anc
        ∧ avoids (cw.eval env) (Circ.toGate env b) = true
        ∧ opsOK (Circ.toGate env b) = true) := rfl

theorem ElimOK_seq (sup : Nat → GExpr) (anc : Nat) (env : VarEnv) (x y : Circ) :
    ElimOK sup anc env (.seq x y)
      = (width (Circ.toGate env x) ≤ anc ∧ ElimOK sup anc env x ∧ ElimOK sup anc env y) := rfl

theorem ElimOK_ite (sup : Nat → GExpr) (anc : Nat) (env : VarEnv) (pr : GPred) (x y : Circ) :
    ElimOK sup anc env (.ite pr x y)
      = (ElimOK sup anc env x ∧ ElimOK sup anc env y) := rfl

/-! ### §7a. The fold congruence — the loop rules' only ingredient beyond the `seq` rule. -/

theorem foldl_congr_clean (anc : Nat) (A A' : Nat → (Nat → Bool) → (Nat → Bool)) :
    ∀ (ks : List Nat) (f : Nat → Bool),
      (∀ k ∈ ks, ∀ g : Nat → Bool, (∀ i, anc ≤ i → g i = false) → A' k g = A k g) →
      (∀ k ∈ ks, ∀ g : Nat → Bool, (∀ i, anc ≤ i → g i = false) →
          ∀ i, anc ≤ i → A k g i = false) →
      (∀ i, anc ≤ i → f i = false) →
        ks.foldl (fun s k => A' k s) f = ks.foldl (fun s k => A k s) f := by
  intro ks
  induction ks with
  | nil => intro f _ _ _; rfl
  | cons k ks ih =>
      intro f hAA hpres hf
      show ks.foldl (fun s k => A' k s) (A' k f) = ks.foldl (fun s k => A k s) (A k f)
      rw [hAA k (List.mem_cons_self ..) f hf]
      exact ih (A k f)
        (fun j hj => hAA j (List.mem_cons_of_mem _ hj))
        (fun j hj => hpres j (List.mem_cons_of_mem _ hj))
        (hpres k (List.mem_cons_self ..) f hf)

/-! ### §7b. The rules. -/

/-- `R_Leaf` — every constructor the pass leaves alone is sound for free: `skip`, `X`, `CX`,
`CCX`, `H`, `Rz`, `measure`, `prim`, `call`, and `cif`/`embed`/`inv` with a control-free body.
There is no obligation because there is no rewrite. -/
theorem R_Leaf (anc : Nat) (env : VarEnv) (c : Circ) : ElimSound anc env c c :=
  fun _ _ => rfl

/-- `R_Ctrl` — the only rule that does anything, and it is §4 applied once.  Local obligation:
the body is already control-free (the depth-1 fragment) and satisfies the freshness conditions
of its own `ElimOK` clause. -/
theorem R_Ctrl (sup : Nat → GExpr) (anc : Nat) (env : VarEnv) (cw : GExpr) {b p : Circ}
    (hOK : ElimOK sup anc env (.ctrl cw b))
    (h : Circ.ctrlOne (sup 0) cw b = some p) :
    ElimSound anc env (.ctrl cw b) p := by
  rw [ElimOK_ctrl] at hOK
  obtain ⟨hctf, hbd, hcf, hIc, hIa, hsup, hlt, hw, hav, hops⟩ := hOK
  intro f hf
  refine ctrlOne_applyNat (sup 0) cw b p h env hIc hIa hbd hcf hctf f ?_ ?_ hav hops ?_
  · rw [hsup]; exact hlt
  · rw [hsup]; exact hw
  · rw [hsup]; exact hf anc (Nat.le_refl _)

/-- `R_Seq` — local obligation: both halves are already sound, and the first half fits below
the scratch wire.  That second clause is exactly what re-establishes the cleanliness
precondition for the second half — via §5's frame lemma, not by inspecting the program. -/
theorem R_Seq (anc : Nat) (env : VarEnv) {x y x' y' : Circ}
    (hwx : width (Circ.toGate env x) ≤ anc)
    (ihx : ElimSound anc env x x') (ihy : ElimSound anc env y y') :
    ElimSound anc env (.seq x y) (.seq x' y') := by
  intro f hf
  show Circ.applyNat env y' (Circ.applyNat env x' f) = Circ.applyNat env y (Circ.applyNat env x f)
  rw [ihx f hf]
  refine ihy (Circ.applyNat env x f) ?_
  intro i hi
  rw [applyNat_above_toGate x env f i (Nat.le_trans hwx hi)]
  exact hf i hi

/-- `R_Ite` — parameter-level branching: pick a branch, use its rule. -/
theorem R_Ite (anc : Nat) (env : VarEnv) (pr : GPred) {x y x' y' : Circ}
    (ihx : ElimSound anc env x x') (ihy : ElimSound anc env y y') :
    ElimSound anc env (.ite pr x y) (.ite pr x' y') := by
  intro f hf
  show (if pr.eval env then Circ.applyNat env x' f else Circ.applyNat env y' f)
      = (if pr.eval env then Circ.applyNat env x f else Circ.applyNat env y f)
  by_cases hp : pr.eval env = true
  · rw [ite_eq_left hp, ite_eq_left hp]; exact ihx f hf
  · rw [ite_eq_right hp, ite_eq_right hp]; exact ihy f hf

/-- `R_ForRange` — local obligation: the body is sound at every executed iteration's
environment and fits below the scratch wire there.  The scratch wire is the same for all
iterations (the module's whole point); §5's frame lemma carries its cleanliness from one
iteration to the next, which is why no per-iteration ancilla is needed. -/
theorem R_ForRange (anc : Nat) (env : VarEnv) (v : String) (lo hi : GExpr) {b b' : Circ}
    (hw : ∀ k, k < hi.eval env - lo.eval env →
            width (Circ.toGate ((v, lo.eval env + k) :: env) b) ≤ anc)
    (ih : ∀ k, k < hi.eval env - lo.eval env →
            ElimSound anc ((v, lo.eval env + k) :: env) b b') :
    ElimSound anc env (.forRange v lo hi b) (.forRange v lo hi b') := by
  intro f hf
  show (List.range (hi.eval env - lo.eval env)).foldl
        (fun acc k => Circ.applyNat ((v, lo.eval env + k) :: env) b' acc) f = _
  exact foldl_congr_clean anc
    (fun k s => Circ.applyNat ((v, lo.eval env + k) :: env) b s)
    (fun k s => Circ.applyNat ((v, lo.eval env + k) :: env) b' s)
    _ f
    (fun k hk g hg => ih k (List.mem_range.mp hk) g hg)
    (fun k hk g hg i hi2 => by
      show Circ.applyNat ((v, lo.eval env + k) :: env) b g i = false
      rw [applyNat_above_toGate b _ g i (Nat.le_trans (hw k (List.mem_range.mp hk)) hi2)]
      exact hg i hi2)
    hf

/-- `R_ForRangeH` — same rule; `Circ.applyNat` uses the same left fold for this loop form. -/
theorem R_ForRangeH (anc : Nat) (env : VarEnv) (v : String) (lo hi : GExpr) {b b' : Circ}
    (hw : ∀ k, k < hi.eval env - lo.eval env →
            width (Circ.toGate ((v, lo.eval env + k) :: env) b) ≤ anc)
    (ih : ∀ k, k < hi.eval env - lo.eval env →
            ElimSound anc ((v, lo.eval env + k) :: env) b b') :
    ElimSound anc env (.forRangeH v lo hi b) (.forRangeH v lo hi b') := by
  intro f hf
  show (List.range (hi.eval env - lo.eval env)).foldl
        (fun acc k => Circ.applyNat ((v, lo.eval env + k) :: env) b' acc) f = _
  exact foldl_congr_clean anc
    (fun k s => Circ.applyNat ((v, lo.eval env + k) :: env) b s)
    (fun k s => Circ.applyNat ((v, lo.eval env + k) :: env) b' s)
    _ f
    (fun k hk g hg => ih k (List.mem_range.mp hk) g hg)
    (fun k hk g hg i hi2 => by
      show Circ.applyNat ((v, lo.eval env + k) :: env) b g i = false
      rw [applyNat_above_toGate b _ g i (Nat.le_trans (hw k (List.mem_range.mp hk)) hi2)]
      exact hg i hi2)
    hf

/-- `R_ForRangeDown` — the descending loop form. -/
theorem R_ForRangeDown (anc : Nat) (env : VarEnv) (v : String) (hi : GExpr) {b b' : Circ}
    (hw : ∀ k, k < hi.eval env → width (Circ.toGate ((v, k) :: env) b) ≤ anc)
    (ih : ∀ k, k < hi.eval env → ElimSound anc ((v, k) :: env) b b') :
    ElimSound anc env (.forRangeDown v hi b) (.forRangeDown v hi b') := by
  intro f hf
  show ((List.range (hi.eval env)).reverse).foldl
        (fun acc k => Circ.applyNat ((v, k) :: env) b' acc) f = _
  exact foldl_congr_clean anc
    (fun k s => Circ.applyNat ((v, k) :: env) b s)
    (fun k s => Circ.applyNat ((v, k) :: env) b' s)
    _ f
    (fun k hk g hg => ih k (List.mem_range.mp (List.mem_reverse.mp hk)) g hg)
    (fun k hk g hg i hi2 => by
      show Circ.applyNat ((v, k) :: env) b g i = false
      rw [applyNat_above_toGate b _ g i
            (Nat.le_trans (hw k (List.mem_range.mp (List.mem_reverse.mp hk))) hi2)]
      exact hg i hi2)
    hf

/-! ### §7c. Assembly — one rule application per constructor. -/

/-- **The whole-pass correctness theorem.**  On the depth-1 fragment (every `ctrl` body is
itself control-free — `shorProgram`'s shape after inlining), the eliminated program has
exactly the source's action on every state whose scratch wire starts clean.

Note what is not hypothesised: that the ancilla is restored.  The right-hand side is the
source, which never mentions it, so the equation asserts restoration rather than assuming it. -/
theorem elimCtrl_applyNat (sup : Nat → GExpr) (anc : Nat) :
    ∀ (c p : Circ), Circ.elimCtrl sup 0 c = some p →
      ∀ env : VarEnv, ElimOK sup anc env c → ElimSound anc env c p := by
  intro c
  induction c with
  | skip => intro p h env _; cases Option.some.inj h; exact R_Leaf anc env _
  | X q => intro p h env _; cases Option.some.inj h; exact R_Leaf anc env _
  | CX a b => intro p h env _; cases Option.some.inj h; exact R_Leaf anc env _
  | CCX a b t => intro p h env _; cases Option.some.inj h; exact R_Leaf anc env _
  | H q => intro p h env _; cases Option.some.inj h; exact R_Leaf anc env _
  | Rz q k => intro p h env _; cases Option.some.inj h; exact R_Leaf anc env _
  | measure q c => intro p h env _; cases Option.some.inj h; exact R_Leaf anc env _
  | prim n a => intro p h env _; cases Option.some.inj h; exact R_Leaf anc env _
  | call n a => intro p h env _; cases Option.some.inj h; exact R_Leaf anc env _
  | cif c b _ =>
      intro p h env _
      by_cases hb : b.ctrlFree = true
      · rw [show Circ.elimCtrl sup 0 (.cif c b)
              = (if b.ctrlFree then some (Circ.cif c b) else none) from rfl, ite_eq_left hb] at h
        cases Option.some.inj h; exact R_Leaf anc env _
      · rw [show Circ.elimCtrl sup 0 (.cif c b)
              = (if b.ctrlFree then some (Circ.cif c b) else none) from rfl, ite_eq_right hb] at h
        exact absurd h (by simp)
  | cifPar v n c q b _ =>
      intro p h env _
      by_cases hb : b.ctrlFree = true
      · rw [show Circ.elimCtrl sup 0 (.cifPar v n c q b)
              = (if b.ctrlFree then some (Circ.cifPar v n c q b) else none) from rfl,
              ite_eq_left hb] at h
        cases Option.some.inj h; exact R_Leaf anc env _
      · rw [show Circ.elimCtrl sup 0 (.cifPar v n c q b)
              = (if b.ctrlFree then some (Circ.cifPar v n c q b) else none) from rfl,
              ite_eq_right hb] at h
        exact absurd h (by simp)
  | embed o b _ =>
      intro p h env _
      by_cases hb : b.ctrlFree = true
      · rw [show Circ.elimCtrl sup 0 (.embed o b)
              = (if b.ctrlFree then some (Circ.embed o b) else none) from rfl, ite_eq_left hb] at h
        cases Option.some.inj h; exact R_Leaf anc env _
      · rw [show Circ.elimCtrl sup 0 (.embed o b)
              = (if b.ctrlFree then some (Circ.embed o b) else none) from rfl, ite_eq_right hb] at h
        exact absurd h (by simp)
  | ctrl cw b _ =>
      intro p h env hOK
      have hctf : b.ctrlFree = true := (by rw [ElimOK_ctrl] at hOK; exact hOK.1)
      rw [elimCtrl_ctrl_eq, elimCtrl_id_of_ctrlFree sup b 1 hctf] at h
      exact R_Ctrl sup anc env cw hOK h
  | seq x y ihx ihy =>
      intro p h env hOK
      rw [ElimOK_seq] at hOK
      rw [elimCtrl_seq_eq] at h
      cases hx : Circ.elimCtrl sup 0 x with
      | none => rw [hx] at h; simp at h
      | some x' =>
        cases hy : Circ.elimCtrl sup 0 y with
        | none => rw [hx, hy] at h; simp at h
        | some y' =>
          rw [hx, hy] at h; cases Option.some.inj h
          exact R_Seq anc env hOK.1 (ihx x' hx env hOK.2.1) (ihy y' hy env hOK.2.2)
  | ite pr x y ihx ihy =>
      intro p h env hOK
      rw [ElimOK_ite] at hOK
      rw [elimCtrl_ite_eq] at h
      cases hx : Circ.elimCtrl sup 0 x with
      | none => rw [hx] at h; simp at h
      | some x' =>
        cases hy : Circ.elimCtrl sup 0 y with
        | none => rw [hx, hy] at h; simp at h
        | some y' =>
          rw [hx, hy] at h; cases Option.some.inj h
          exact R_Ite anc env pr (ihx x' hx env hOK.1) (ihy y' hy env hOK.2)
  | forRange v lo hi b ih =>
      intro p h env hOK
      cases hb : Circ.elimCtrl sup 0 b with
      | none => rw [show Circ.elimCtrl sup 0 (.forRange v lo hi b)
                      = (Circ.elimCtrl sup 0 b).map (Circ.forRange v lo hi) from rfl, hb] at h
                simp at h
      | some b' =>
        rw [show Circ.elimCtrl sup 0 (.forRange v lo hi b)
              = (Circ.elimCtrl sup 0 b).map (Circ.forRange v lo hi) from rfl, hb] at h
        cases Option.some.inj h
        exact R_ForRange anc env v lo hi (fun k hk => (hOK k hk).1)
          (fun k hk => ih b' hb _ (hOK k hk).2)
  | forRangeH v lo hi b ih =>
      intro p h env hOK
      cases hb : Circ.elimCtrl sup 0 b with
      | none => rw [show Circ.elimCtrl sup 0 (.forRangeH v lo hi b)
                      = (Circ.elimCtrl sup 0 b).map (Circ.forRangeH v lo hi) from rfl, hb] at h
                simp at h
      | some b' =>
        rw [show Circ.elimCtrl sup 0 (.forRangeH v lo hi b)
              = (Circ.elimCtrl sup 0 b).map (Circ.forRangeH v lo hi) from rfl, hb] at h
        cases Option.some.inj h
        exact R_ForRangeH anc env v lo hi (fun k hk => (hOK k hk).1)
          (fun k hk => ih b' hb _ (hOK k hk).2)
  | forRangeDown v hi b ih =>
      intro p h env hOK
      cases hb : Circ.elimCtrl sup 0 b with
      | none => rw [show Circ.elimCtrl sup 0 (.forRangeDown v hi b)
                      = (Circ.elimCtrl sup 0 b).map (Circ.forRangeDown v hi) from rfl, hb] at h
                simp at h
      | some b' =>
        rw [show Circ.elimCtrl sup 0 (.forRangeDown v hi b)
              = (Circ.elimCtrl sup 0 b).map (Circ.forRangeDown v hi) from rfl, hb] at h
        cases Option.some.inj h
        exact R_ForRangeDown anc env v hi (fun k hk => (hOK k hk).1)
          (fun k hk => ih b' hb _ (hOK k hk).2)

/-! ### §7d. Non-vacuity: the hypothesis bundle discharged on a concrete program.

`#verify_clean` cannot see vacuity, and a `ctrl`-elimination theorem whose side conditions were
jointly unsatisfiable would gate green.  So the whole of `ElimOK` is discharged here on
`qpeShape` (§6a) — the QPE skeleton with the control wire bound by the loop, which is the
configuration that would have failed had the loop clauses been left unbounded. -/

theorem qpeShape_ElimOK : ElimOK (fun _ => .lit 5) 5 [] qpeShape := by
  refine ⟨by decide, ⟨by decide, trivial, ?_⟩, trivial⟩
  intro k hk
  have hk0 : k = 0 := Nat.lt_one_iff.mp hk
  subst hk0
  exact ⟨by decide,
    by decide, by decide, by decide,
    GIndep_nil _, GIndep_nil _, rfl, by decide, by decide, by decide, by decide⟩

/-- **The pass, proved correct on a concrete QPE skeleton.**  Same statement as the `#guard`s
in §6a, but as a `Prop` over all states with a clean scratch wire, and kernel-checked. -/
theorem qpe_elim_applyNat (f : Nat → Bool) (hf : ∀ i, 5 ≤ i → f i = false) :
    Circ.applyNat [] qpeElim f = Circ.applyNat [] qpeShape f :=
  elimCtrl_applyNat (fun _ => .lit 5) 5 qpeShape qpeElim rfl [] qpeShape_ElimOK f hf

/-! ## §8. The refusals, proved.

Each of these is an obstruction, not an omission: there is no correct local rewrite, so the
pass returns `none` and says so in a theorem rather than in a comment. -/

/-- `embed` under a control is refused.  See §0: the control lives in the outer frame and the
body in the shifted one, and `Nat` subtraction truncates, so a control below the window would
alias onto wire `0` of the body.  The shift must first be pushed into the body. -/
theorem ctrlOne_embed_eq_none (anc cw o : GExpr) (b : Circ) :
    Circ.ctrlOne anc cw (.embed o b) = none := rfl

/-- Controlling a `ctrl` is refused by `ctrlOne` — nesting is `elimCtrl`'s job (it eliminates
bottom-up, so `ctrlOne` only ever sees control-free bodies). -/
theorem ctrlOne_ctrl_eq_none (anc cw cw' : GExpr) (b : Circ) :
    Circ.ctrlOne anc cw (.ctrl cw' b) = none := rfl

/-- `H` and `Rz` are refused: a controlled phase is not a controlled permutation, and
`Circ.applyNat` — the only semantics this module can verify against — cannot see it at all.
Emitting anything here would be an unverifiable claim. -/
theorem ctrlOne_H_eq_none (anc cw q : GExpr) : Circ.ctrlOne anc cw (.H q) = none := rfl
theorem ctrlOne_Rz_eq_none (anc cw q k : GExpr) : Circ.ctrlOne anc cw (.Rz q k) = none := rfl

/-- `measure`/`cif` are refused: there is no classical register in `Circ.applyNat`. -/
theorem ctrlOne_measure_eq_none (anc cw q c : GExpr) :
    Circ.ctrlOne anc cw (.measure q c) = none := rfl
theorem ctrlOne_cif_eq_none (anc cw c : GExpr) (b : Circ) :
    Circ.ctrlOne anc cw (.cif c b) = none := rfl

/-- `prim`/`call`/`inv` are refused: no bit-value meaning until inlined/instantiated.  A
`call` must be removed by `Circ.expand` before this pass runs. -/
theorem ctrlOne_prim_eq_none (anc cw : GExpr) (n : String) (args : List GExpr) :
    Circ.ctrlOne anc cw (.prim n args) = none := rfl
theorem ctrlOne_call_eq_none (anc cw : GExpr) (n : String) (args : List GExpr) :
    Circ.ctrlOne anc cw (.call n args MapExpr.idM) = none := rfl
/-- The whole-program pass refuses an `embed` whose body still holds a control. -/
theorem elimCtrl_embed_eq_none (sup : Nat → GExpr) (d : Nat) (o : GExpr) (b : Circ)
    (h : b.ctrlFree = false) : Circ.elimCtrl sup d (.embed o b) = none := by
  rw [show Circ.elimCtrl sup d (.embed o b)
        = (if b.ctrlFree then some (Circ.embed o b) else none) from rfl,
     ite_eq_right (by rw [h]; exact Bool.false_ne_true)]

/-! ## §9. Axiom-cleanliness gates. -/

#verify_clean FormalRV.Descent.CtrlElim.ctrlAnc1_seq
#verify_clean FormalRV.Descent.CtrlElim.ctrlAnc1_I
#verify_clean FormalRV.Descent.CtrlElim.applyNat_ctrlAnc1
#verify_clean FormalRV.Descent.CtrlElim.GIndep.mono
#verify_clean FormalRV.Descent.CtrlElim.GIndep_nil
#verify_clean FormalRV.Descent.CtrlElim.GIndep_lit
#verify_clean FormalRV.Descent.CtrlElim.GIndep_cons
#verify_clean FormalRV.Descent.CtrlElim.GIndep_appL
#verify_clean FormalRV.Descent.CtrlElim.GIndep_appR
#verify_clean FormalRV.Descent.CtrlElim.GIndep_head
#verify_clean FormalRV.Descent.CtrlElim.ctrlAnc1_foldl
#verify_clean FormalRV.Descent.CtrlElim.ctrlAnc1_foldr
#verify_clean FormalRV.Descent.CtrlElim.R_CtrlSkip
#verify_clean FormalRV.Descent.CtrlElim.R_CtrlX
#verify_clean FormalRV.Descent.CtrlElim.R_CtrlCX
#verify_clean FormalRV.Descent.CtrlElim.R_CtrlCCX
#verify_clean FormalRV.Descent.CtrlElim.R_CtrlSeq
#verify_clean FormalRV.Descent.CtrlElim.R_CtrlIte
#verify_clean FormalRV.Descent.CtrlElim.R_CtrlForRange
#verify_clean FormalRV.Descent.CtrlElim.R_CtrlForRangeH
#verify_clean FormalRV.Descent.CtrlElim.R_CtrlForRangeDown
#verify_clean FormalRV.Descent.CtrlElim.ctrlOne_seq_eq
#verify_clean FormalRV.Descent.CtrlElim.ctrlOne_ite_eq
#verify_clean FormalRV.Descent.CtrlElim.ctrlOne_toGate
#verify_clean FormalRV.Descent.CtrlElim.ctrlOne_wf
#verify_clean FormalRV.Descent.CtrlElim.ctrlOne_ctrlFree
#verify_clean FormalRV.Descent.CtrlElim.ctrlOne_applyNat
#verify_clean FormalRV.Descent.CtrlElim.ctrlOne_applyNat_ite
#verify_clean FormalRV.Descent.CtrlElim.width_gateShift_le
#verify_clean FormalRV.Descent.CtrlElim.width_foldl_mono
#verify_clean FormalRV.Descent.CtrlElim.foldl_above_foldl
#verify_clean FormalRV.Descent.CtrlElim.foldl_above_foldr
#verify_clean FormalRV.Descent.CtrlElim.applyNat_above_toGate
#verify_clean FormalRV.Descent.CtrlElim.elimCtrl_ctrl_eq
#verify_clean FormalRV.Descent.CtrlElim.elimCtrl_seq_eq
#verify_clean FormalRV.Descent.CtrlElim.elimCtrl_ite_eq
#verify_clean FormalRV.Descent.CtrlElim.elimCtrl_id_of_ctrlFree
#verify_clean FormalRV.Descent.CtrlElim.elimCtrl_ctrlFree
#verify_clean FormalRV.Descent.CtrlElim.ElimOK_ctrl
#verify_clean FormalRV.Descent.CtrlElim.ElimOK_seq
#verify_clean FormalRV.Descent.CtrlElim.ElimOK_ite
#verify_clean FormalRV.Descent.CtrlElim.foldl_congr_clean
#verify_clean FormalRV.Descent.CtrlElim.R_Leaf
#verify_clean FormalRV.Descent.CtrlElim.R_Ctrl
#verify_clean FormalRV.Descent.CtrlElim.R_Seq
#verify_clean FormalRV.Descent.CtrlElim.R_Ite
#verify_clean FormalRV.Descent.CtrlElim.R_ForRange
#verify_clean FormalRV.Descent.CtrlElim.R_ForRangeH
#verify_clean FormalRV.Descent.CtrlElim.R_ForRangeDown
#verify_clean FormalRV.Descent.CtrlElim.elimCtrl_applyNat
#verify_clean FormalRV.Descent.CtrlElim.qpeShape_ElimOK
#verify_clean FormalRV.Descent.CtrlElim.qpe_elim_applyNat
#verify_clean FormalRV.Descent.CtrlElim.ctrlOne_embed_eq_none
#verify_clean FormalRV.Descent.CtrlElim.ctrlOne_ctrl_eq_none
#verify_clean FormalRV.Descent.CtrlElim.ctrlOne_H_eq_none
#verify_clean FormalRV.Descent.CtrlElim.ctrlOne_Rz_eq_none
#verify_clean FormalRV.Descent.CtrlElim.ctrlOne_measure_eq_none
#verify_clean FormalRV.Descent.CtrlElim.ctrlOne_cif_eq_none
#verify_clean FormalRV.Descent.CtrlElim.ctrlOne_prim_eq_none
#verify_clean FormalRV.Descent.CtrlElim.ctrlOne_call_eq_none
#verify_clean FormalRV.Descent.CtrlElim.elimCtrl_embed_eq_none

end FormalRV.Descent.CtrlElim
