/-
  FormalRV.Lang.Ex4_CtrlInvEmbed — **EXERCISE 4: `ctrl`, `inv`, `embed`.**

  Three constructors, three recorded defects. This module VERIFIES or REFUTES each one, with the
  Layer-1 / Layer-2 split kept strict:

    * LAYER 1 (elaboration) is `FormalRV.Lang.Elab.elabAt` — `Circ → Circ`, nothing quantum.
      Every rule below that mentions `elabAt` is an equation between `Circ`s.
    * LAYER 2 (state action) is NOT re-invented here. Where a target-level fact is needed this
      module uses a semantics the repo ALREADY ships — `Circ.toGate` / `Circ.toGate?` (the `Gate`
      IR), `Circ.toBaseCom` (the `BaseCom` IR), `Circ.runAt`, `Circ.applyNat`. **No new
      `Circ → anything-quantum` function is defined anywhere in this file**; that is the category
      error the design directive forbids, and the reason the repo has sixteen interpretations.

  Everything is stated at ABSTRACT circuits and ABSTRACT index expressions. The only closed terms
  are the four NEGATIVE CONTROLS (§B.4, §A.6, §C.2) — a refutation is allowed to exhibit one
  witness, and each is marked as such.

  ## VERDICTS (details at each section)

  | # | recorded claim | verdict |
  |---|---|---|
  | a1 | `Circ.toGate` drops the control (`GateLang.lean:296`) | **CONFIRMED** — §A.1 |
  | a2 | is `toGate?` correct? | **keeps the control and REFUSES what it cannot express — but
          has no wire-disjointness check, so it emits non-reversible gates** — §A.2, §A.3, §A.5 |
  | a3 | is `toBaseCom`'s `.ctrl` arm correct? | **offsets right; the phase arm is ONE NODE
          DEEP** — §A.4 |
  | a4 | (new) control/body wire disjointness | **NOT CHECKED ANYWHERE — new defect** — §A.5 |
  | a5 | (new) `ctrl` distributes over a loop | **only if the control avoids the binder** — §A.6 |
  | b1 | the `inv` BODY is dropped | **REFUTED at Layer 1** — §B.1 |
  | b2 | …but the GADGET is dropped by an env filter | **CONFIRMED, and proved** — §B.2 |
  | b3 | (new) `inv g ⨾ g` elaborates its two copies at DIFFERENT FUEL | **new defect** — §B.3, §B.4 |
  | b4 | `inv g ⨾ g` acts as the identity | **TRUE under saturation + disjointness — and now
          stated on the CANONICAL path, not on `applyNat`**: `Lang.ExF.inv_then_forward_is_identity`.
          §B.6's `applyNat` column was DELETED 2026-08-13; see §B.6 for the pointer |
  | c1 | `embed o1 (embed o2 b) = embed (o1+o2) b` | **FALSE at Layer 1** — §C.1, §C.2 |
  | c2 | the `.embed` slot convention splits three rails | **CONFIRMED, all three proved** — §C.3 |
  | c3 | which convention is CORRECT? | **shift BOTH; `runAt` is the wrong one** — §C.4-§C.6 |
-/
import FormalRV.Lang.Elab
import FormalRV.Shor.Program.GateLangLower
import FormalRV.Verifier.ProofGate

-- An auto-bound implicit in a THEOREM STATEMENT silently turns a mistyped name into a fresh
-- universal variable, and the theorem then says nothing about the object it appears to name.
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Lang.Ex4

open FormalRV.Shor.Program.GateLang
open FormalRV.Lang
open FormalRV.Framework

/-! # §A. `ctrl`

## A.0 — What `ctrl` means at Layer 1

Elaboration KEEPS the control node and literalises its index (`Elab.elab_ctrl`). So the control is
never lost during elaboration; every loss recorded below happens in a Layer-2 interpreter. -/

/-- **Layer 1 keeps the control.** `ctrl c (X t)` elaborates to a `ctrl` node over an `X` node,
    with both indices literalised. Abstract `c`, `t`, abstract fuel. -/
theorem elab_ctrl_X (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv) (c t : GExpr) :
    elabAt genv aenv (f + 2) env (.ctrl c (.X t))
      = .ctrl (.lit (c.eval env aenv)) (.X (.lit (t.eval env aenv))) := rfl

/-- **THE LANGUAGE DOES NOT NORMALISE `ctrl c (X t)` INTO `CX c t`.** They are distinct `Circ`
    terms and elaboration keeps them distinct — the `ctrl` spelling survives into the elaborated
    form. Only a Layer-2 interpreter identifies them (§A.2). -/
theorem elab_ctrl_X_ne_CX (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (c t : GExpr) :
    elabAt genv aenv (f + 2) env (.ctrl c (.X t)) ≠ elabAt genv aenv (f + 1) env (.CX c t) := by
  rw [elab_ctrl_X, elab_CX]
  intro h
  exact Circ.noConfusion h

/-! ## A.1 — CONFIRMED: `Circ.toGate` DROPS THE CONTROL

`GateLang.lean:296` reads `| .ctrl _ b => b.toGate env`. The control expression is not merely
mis-translated — it is not READ. The statement below is the strongest form: `toGate` of a
controlled block is EQUAL to `toGate` of the bare block, at an abstract control and an abstract
body, so no instantiation can rescue it. -/

/-- **THE DEFECT, PARAMETRICALLY.** `Circ.toGate` of a controlled block is `Circ.toGate` of the
    body. Abstract control `c`, abstract body `b`, abstract environment. -/
theorem toGate_ctrl_drops_control (env : VarEnv) (c : GExpr) (b : Circ) :
    Circ.toGate env (.ctrl c b) = Circ.toGate env b := rfl

/-- **THE CONTROL IS NOT EVEN READ.** Two different controls give the same `Gate`. -/
theorem toGate_ctrl_control_is_irrelevant (env : VarEnv) (c c' : GExpr) (b : Circ) :
    Circ.toGate env (.ctrl c b) = Circ.toGate env (.ctrl c' b) := rfl

/-- **MINIMAL REPRODUCTION.** A controlled `X` becomes an UNCONTROLLED `X`. Abstract control and
    abstract target: this is not a witness, it is the general case. -/
theorem toGate_ctrl_X_is_a_bare_X (env : VarEnv) (c t : GExpr) :
    Circ.toGate env (.ctrl c (.X t)) = FormalRV.Framework.Gate.X (t.eval env) := rfl

/-- **THE TWO `Gate` RAILS CONTRADICT EACH OTHER ON `ctrl`** — parametrically, with no witness.
    `toGate` says "bare X", `toGate?` says "CNOT", and `Gate.X _` and `Gate.CX _ _` are different
    constructors, so the disagreement holds at EVERY control and EVERY target. -/
theorem toGate_disagrees_with_toGate?_on_ctrl (env : VarEnv) (aenv : ArrEnv) (c t : GExpr) :
    some (Circ.toGate env (.ctrl c (.X t))) ≠ Circ.toGate? env aenv (.ctrl c (.X t)) := by
  intro h
  rw [toGate_ctrl_X_is_a_bare_X] at h
  have h' : FormalRV.Framework.Gate.X (t.eval env)
      = FormalRV.Framework.Gate.CX (c.eval env aenv) (t.eval env aenv) := by
    injection h
  exact FormalRV.Framework.Gate.noConfusion h'

/-! ## A.2 — `toGate?` IS SOUND ON `ctrl`: it produces the CNOT, and it REFUSES rather than drops -/

/-- **THE CNOT.** The sound rail turns `ctrl c (X t)` into `Gate.CX c t`. Abstract `c`, `t`. -/
theorem toGate?_ctrl_X_is_CNOT (env : VarEnv) (aenv : ArrEnv) (c t : GExpr) :
    Circ.toGate? env aenv (.ctrl c (.X t))
      = some (FormalRV.Framework.Gate.CX (c.eval env aenv) (t.eval env aenv)) := rfl

/-- …and it agrees with the `CX` spelling of the same circuit. So the two Layer-1 forms that
    §`elab_ctrl_X_ne_CX` keeps DISTINCT are identified — correctly — at Layer 2. That is exactly
    the two-layer discipline: a normalisation that is false as syntax is true as action. -/
theorem toGate?_ctrl_X_eq_CX (env : VarEnv) (aenv : ArrEnv) (c t : GExpr) :
    Circ.toGate? env aenv (.ctrl c (.X t)) = Circ.toGate? env aenv (.CX c t) := rfl

/-- Controlling a `CX` raises it to a Toffoli — the control is PRESERVED, not dropped. -/
theorem toGate?_ctrl_CX_is_Toffoli (env : VarEnv) (aenv : ArrEnv) (c a b : GExpr) :
    Circ.toGate? env aenv (.ctrl c (.CX a b))
      = some (FormalRV.Framework.Gate.CCX (c.eval env aenv) (a.eval env aenv)
          (b.eval env aenv)) := rfl

/-- **REFUSAL, NOT DROP.** A third control is not expressible in `Gate`, so `toGate?` returns
    `none` — where `toGate` silently returns the UNCONTROLLED Toffoli. -/
theorem toGate?_ctrl_CCX_refuses (env : VarEnv) (aenv : ArrEnv) (c a b d : GExpr) :
    Circ.toGate? env aenv (.ctrl c (.CCX a b d)) = none := rfl

theorem toGate_ctrl_CCX_silently_uncontrols (env : VarEnv) (c a b d : GExpr) :
    Circ.toGate env (.ctrl c (.CCX a b d))
      = FormalRV.Framework.Gate.CCX (a.eval env) (b.eval env) (d.eval env) := rfl

/-- **`Gate.ctrlBy` DISTRIBUTES OVER `seq`** — the Layer-2 counterpart of the Layer-1 `ctrlSeq`
    law of §A.6. ⚠ It is correct only when the control wire is not WRITTEN by the body; nothing
    checks that (§A.5). -/
theorem toGate?_ctrl_seq_distributes (env : VarEnv) (aenv : ArrEnv) (q a b : GExpr) :
    Circ.toGate? env aenv (.ctrl q (.seq (.X a) (.X b)))
      = some (FormalRV.Framework.Gate.seq
          (FormalRV.Framework.Gate.CX (q.eval env aenv) (a.eval env aenv))
          (FormalRV.Framework.Gate.CX (q.eval env aenv) (b.eval env aenv))) := rfl

/-! ## A.3 — …but `toGate?` is INCOMPLETE on `ctrl`: the quantum leaves are all refused -/

/-- A controlled phase is outside the `Gate` IR, so `toGate?` refuses it. Sound, but it means the
    `Gate` rail cannot see `Circ.CZ` / `Circ.cphase` at all — both are `.ctrl _ (.Rz _ _)`. -/
theorem toGate?_ctrl_Rz_refuses (env : VarEnv) (aenv : ArrEnv) (c t k : GExpr) :
    Circ.toGate? env aenv (.ctrl c (.Rz t k)) = none := rfl

theorem toGate?_ctrl_H_refuses (env : VarEnv) (aenv : ArrEnv) (c t : GExpr) :
    Circ.toGate? env aenv (.ctrl c (.H t)) = none := rfl

/-! ## A.4 — `toBaseCom`'s `.ctrl` arms

`GateLangLower.lean` has TWO `.ctrl` arms: a special one for a body that is EXACTLY `.Rz`
(the controlled-phase decomposition, `:101-110`), and a general one that routes the body through
`toGate?` and re-shifts (`:112-118`).

The general arm's offset handling is CORRECT: `Gate.ctrlBy` is applied at LOCAL indices and
`gateShift off` is applied afterwards to the whole controlled gate, so the control lands at
`off + q` exactly like the body. (Contrast `runAt`, §C.3, which does not manage to be consistent
about `off` across its own arms.)

The DEFECT is that the special arm is **one node deep**: it matches the body syntactically against
`.Rz`, so anything between the control and the phase — another control, an `embed`, a `seq`, even a
`skip` — falls through to the general arm, which routes through `toGate?`, which refuses `.Rz`. -/

/-! ### ⚠ THE FOUR THEOREMS THAT USED TO LIVE HERE WERE REFUTED BY THE REPAIR

Until 2026-08-13 this section proved four `rfl` facts:

    toBaseCom (.ctrl q (.ctrl r (.Rz t k)))     = none      -- `…_ctrl_ctrl_Rz_refuses`
    toBaseCom (.ctrl q (.embed o (.Rz t k)))    = none      -- `…_ctrl_embed_Rz_refuses`
    toBaseCom (.ctrl q (.seq (.Rz t k) (.Rz t' k'))) = none -- `…_ctrl_seq_Rz_refuses`
    toBaseCom (.ctrl q (.X t))                  = some (CX …)  -- `…_ctrl_X_lowers`

**All four are now FALSE**, and the reason is a genuine improvement: the `.ctrl` rewire
(`GateLangLower.lean:114-139`) replaced the old `toGate?`/`Gate.ctrlBy` route — which refused
every body outside `{I, X, CX}` — with `Com.control?`, which lowers the body RECURSIVELY and then
controls it per `embedU` leaf. The three "one node deep" refusals were symptoms of the retired
route, so they went away with it; and the fourth's right-hand side is wrong because a controlled
`X` is now the ABC-decomposed term `control c (BaseUCom.X t)`, not `Gate.CX`.

⚠ They are RESTATED, not deleted. A defect theorem whose defect is fixed still has a job: it
records the shape that used to fail, so a regression is visible. What replaces each is the
POSITIVE fact under the hypothesis the new arm actually needs — the control off the body's
support — which is precisely a `W` line, not an implementation detail. -/

/-- **THE GENERAL `.ctrl` ARM, AS IT NOW IS.** At an abstract body that is not syntactically an
    `.Rz` (the controlled-phase arm precedes it), lowering a control is: lower the BODY, then
    `Com.control?` the result at the offset control wire. ∀ `aenv`, `dim`, `env`, `off`, `q`, `b`. -/
theorem toBaseCom_ctrl_arm (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (q : GExpr) (b : Circ) (hnotRz : ∀ t k : GExpr, b ≠ Circ.Rz t k) :
    Circ.toBaseCom aenv dim (.ctrl q b) env off
      = match b.toBaseCom aenv dim env off with
        | some bc => Com.control? (off + q.eval env aenv) bc
        | none    => none := by
  cases b <;> first
    | rfl
    | exact absurd rfl (hnotRz _ _)

/-- **★ REPLACES `…_ctrl_ctrl_Rz_refuses`.**  A DOUBLY-CONTROLLED PHASE NOW LOWERS — provided the
    outer control is off the inner term's support, which is the `W` clause the arm's own guard
    (`Com.control?_embedU_of_not_mem`) demands. The old theorem said this was `none`. -/
theorem toBaseCom_ctrl_ctrl_Rz_lowers (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (q r t k : GExpr) {inner : BaseCom dim}
    (hi : Circ.toBaseCom aenv dim (.ctrl r (.Rz t k)) env off = some inner) :
    Circ.toBaseCom aenv dim (.ctrl q (.ctrl r (.Rz t k))) env off
      = Com.control? (off + q.eval env aenv) inner := by
  rw [toBaseCom_ctrl_arm aenv dim env off q _ (by intro _ _ h; exact Circ.noConfusion h), hi]

/-- **★ REPLACES `…_ctrl_embed_Rz_refuses`.**  An `embed` between the control and the phase is no
    longer a refusal: the `embed` is consumed into the offset and the phase lowers under it. -/
theorem toBaseCom_ctrl_embed_Rz_lowers (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (q o t k : GExpr) :
    Circ.toBaseCom aenv dim (.ctrl q (.embed o (.Rz t k))) env off
      = Com.control? (off + q.eval env aenv)
          (Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (k.eval env aenv)))
            (off + o.eval env aenv + t.eval env aenv))) := rfl

/-- **★ REPLACES `…_ctrl_seq_Rz_refuses`.**  A controlled QFT rung carrying two rotations lowers:
    `useq` maps through `Com.control?` leafwise. -/
theorem toBaseCom_ctrl_seq_Rz_lowers (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (q t k t' k' : GExpr) :
    Circ.toBaseCom aenv dim (.ctrl q (.seq (.Rz t k) (.Rz t' k'))) env off
      = Com.control? (off + q.eval env aenv)
          (Com.useq
            (Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (k.eval env aenv)))
              (off + t.eval env aenv)))
            (Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (k'.eval env aenv)))
              (off + t'.eval env aenv)))) := rfl

/-- **★ REPLACES `…_ctrl_X_lowers`.**  A controlled `X` still lowers, but NOT to `Gate.CX`: the
    emitted term is `Com.control?` of the `X` leaf, i.e. the ABC decomposition. ⚠ The old
    right-hand side is what made the previous version false, and the difference is not cosmetic —
    it costs a `c_equiv` obligation per CNOT for any downstream proof that wanted the `Gate` form. -/
theorem toBaseCom_ctrl_X_lowers (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (q t : GExpr) :
    Circ.toBaseCom aenv dim (.ctrl q (.X t)) env off
      = Com.control? (off + q.eval env aenv)
          (Com.embedU (BaseUCom.X (off + t.eval env aenv))) := rfl

/-- **★★★ THE UNRECORDED SOUNDNESS GAIN, NOW RECORDED.**  `ctrl q (X q)` — the self-controlled
    CNOT that §A.5 below exhibits as a NON-REVERSIBLE object on the `toGate?` route — is REFUSED
    by the canonical lowering, because `Com.control?`'s per-leaf guard `c ∉ u.support` fails
    exactly there. ∀ `aenv`, `dim`, `env`, `off`, `q`.

    ⚠ This closes the `CX q q` defect ON THE CANONICAL PATH and nothing in the tree said so. It is
    also the positive content of the four restatements above: the arm did not become permissive,
    it became correct — it accepts more bodies AND rejects the one that was never a circuit. -/
theorem toBaseCom_ctrl_on_own_wire_is_refused (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (off : Nat) (q : GExpr) :
    Circ.toBaseCom aenv dim (.ctrl q (.X q)) env off = none := by
  rw [toBaseCom_ctrl_X_lowers]
  exact Com.control?_embedU_of_mem _ _ (by simp [Framework.BaseUCom.X])

/-! ## A.5 — NEW DEFECT: NOTHING CHECKS THAT A CONTROL IS DISJOINT FROM ITS BODY

`ctrl q b` with `q` among the wires of `b` is not a circuit: a gate cannot be conditioned on a
qubit it acts on. Every path in the language accepts it.

`toGate?` — the SOUND rail — turns `ctrl q (X q)` into `Gate.CX q q`, a "CNOT" whose control is
its own target. That is not a permutation of basis states, so the emitted object is not
reversible, let alone unitary. -/

/-- **THE SOUND RAIL EMITS A SELF-CONTROLLED CNOT.** Abstract `q`. -/
theorem toGate?_ctrl_on_own_wire (env : VarEnv) (aenv : ArrEnv) (q : GExpr) :
    Circ.toGate? env aenv (.ctrl q (.X q))
      = some (FormalRV.Framework.Gate.CX (q.eval env aenv) (q.eval env aenv)) := rfl

/-- **AND IT IS NOT REVERSIBLE.** Two distinct basis states are sent to the SAME state by
    `ctrl n (X n)`, on the repo's own `Circ.applyNat`. Abstract wire `n`; the two states are
    forced (they must differ exactly at `n`), so this is a refutation, not a sample. -/
theorem ctrl_on_own_wire_is_not_injective (env : VarEnv) (n : Nat) :
    Circ.applyNat env (.ctrl (.lit n) (.X (.lit n))) (fun _ => false)
      = Circ.applyNat env (.ctrl (.lit n) (.X (.lit n))) (fun i => if i = n then true else false)
    ∧ (fun _ => false) ≠ (fun i : Nat => if i = n then true else false) := by
  refine ⟨?_, ?_⟩
  · funext i
    by_cases hi : i = n <;>
      simp [Circ.applyNat, setBit, GExpr.eval, hi]
  · intro h
    have := congrFun h n
    simp at this

/-- Every shipped guard ACCEPTS the ill-formed program. Abstract `q`: none of them looks at the
    relationship between the control and the body at all. -/
theorem every_guard_accepts_ctrl_on_own_wire (q : GExpr) :
    Circ.basisDefined (.ctrl q (.X q)) = true
    ∧ Circ.reverseOk (.ctrl q (.X q)) = true
    ∧ Circ.classicalOK (.ctrl q (.X q)) = true
    ∧ Circ.comReady (.ctrl q (.X q)) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem cost_accepts_ctrl_on_own_wire (env : VarEnv) (aenv : ArrEnv) (q : GExpr) :
    Circ.costDefined env aenv (.ctrl q (.X q)) = true := rfl

/-- **THE MISSING SIDE CONDITION, STATED.** At every `ctrl`, the control wire must not be a wire
    of the body. Intended for the ELABORATED (ground) form, where indices are literals and the
    environment is irrelevant; `Circ.wires` is the repo's own footprint function. -/
def CtrlDisjoint (env : VarEnv) (aenv : ArrEnv) : Circ → Prop
  | .ctrl q b => (q.eval env aenv) ∉ b.wires env aenv ∧ CtrlDisjoint env aenv b
  | .cif _ b | .embed _ b | .inv b => CtrlDisjoint env aenv b
  | .ite _ a b | .seq a b => CtrlDisjoint env aenv a ∧ CtrlDisjoint env aenv b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => CtrlDisjoint env aenv b
  | _ => True

/-- The new predicate REJECTS the program every shipped guard accepts. -/
theorem ctrlDisjoint_rejects_own_wire (env : VarEnv) (aenv : ArrEnv) (n : Nat) :
    ¬ CtrlDisjoint env aenv (.ctrl (.lit n) (.X (.lit n))) := by
  intro h
  exact h.1 (by simp [Circ.wires, GExpr.eval])

/-- …and ACCEPTS the well-formed one, so it is not simply refusing everything. -/
theorem ctrlDisjoint_accepts_disjoint (env : VarEnv) (aenv : ArrEnv) (a b : Nat) (h : a ≠ b) :
    CtrlDisjoint env aenv (.ctrl (.lit a) (.X (.lit b))) := by
  refine ⟨?_, trivial⟩
  simp [Circ.wires, GExpr.eval, h]

/-! ## A.6 — CONTROLLING A LOOP

Layer 1 gives the two shapes; whether they act the same is a Layer-2 question. The Layer-1 content
is the DISTRIBUTION LAW for the syntactic operation that pushes a control through a `seq` chain,
plus the SIDE CONDITION that everyone forgets. -/

/-- Push a control through a `seq` chain, controlling each leaf. Purely syntactic: `Circ → Circ`. -/
def ctrlSeq (c : GExpr) : Circ → Circ
  | .skip    => .skip
  | .seq a b => .seq (ctrlSeq c a) (ctrlSeq c b)
  | x        => .ctrl c x

/-- **THE DISTRIBUTION LAW.** Pushing a control through an ascending unrolling is the same as
    controlling each cell. Abstract cell family `g`, abstract trip count `n`, abstract control. -/
theorem ctrlSeq_unrollAsc (c : GExpr) (g : Nat → Circ) (n : Nat) :
    ctrlSeq c (unrollAsc g n) = unrollAsc (fun k => ctrlSeq c (g k)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [unrollAsc_succ, unrollAsc_succ, ← ih]
      rfl

/-- **CONTROL OUTSIDE THE LOOP** — one `ctrl` node over the whole unrolled chain. -/
theorem elab_ctrl_forRange (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (c : GExpr) (v : String) (lo hi : GExpr) (b : Circ) :
    elabAt genv aenv (f + 2) env (.ctrl c (.forRange v lo hi b))
      = .ctrl (.lit (c.eval env aenv))
          (unrollAsc (fun k => elabAt genv aenv f ((v, lo.eval env aenv + k) :: env) b)
            (hi.eval env aenv - lo.eval env aenv)) := rfl

/-- **CONTROL INSIDE THE LOOP** — one `ctrl` node per cell, and ⚠ **the control index is evaluated
    in the EXTENDED environment**, the one that binds the loop variable. -/
theorem elab_forRange_ctrl (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (c : GExpr) (v : String) (lo hi : GExpr) (b : Circ) :
    elabAt genv aenv (f + 2) env (.forRange v lo hi (.ctrl c b))
      = unrollAsc
          (fun k => .ctrl (.lit (c.eval ((v, lo.eval env aenv + k) :: env) aenv))
            (elabAt genv aenv f ((v, lo.eval env aenv + k) :: env) b))
          (hi.eval env aenv - lo.eval env aenv) := rfl

/-- **THE DISTRIBUTION THEOREM, WITH ITS SIDE CONDITION.** Under `hc` — the control index does not
    read the loop binder — controlling the loop and controlling each cell produce the SAME cells,
    related by `ctrlSeq`. Abstract body, abstract bounds, abstract fuel, abstract trip count. -/
theorem ctrl_distributes_over_forRange (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat)
    (env : VarEnv) (c : GExpr) (v : String) (lo hi : GExpr) (b : Circ)
    (hc : ∀ x : Nat, c.eval ((v, x) :: env) aenv = c.eval env aenv)
    (hb : ∀ k : Nat, ctrlSeq (.lit (c.eval env aenv))
            (elabAt genv aenv f ((v, lo.eval env aenv + k) :: env) b)
          = .ctrl (.lit (c.eval env aenv))
              (elabAt genv aenv f ((v, lo.eval env aenv + k) :: env) b)) :
    elabAt genv aenv (f + 2) env (.forRange v lo hi (.ctrl c b))
      = ctrlSeq (.lit (c.eval env aenv))
          (unrollAsc (fun k => elabAt genv aenv f ((v, lo.eval env aenv + k) :: env) b)
            (hi.eval env aenv - lo.eval env aenv)) := by
  rw [elab_forRange_ctrl, ctrlSeq_unrollAsc]
  refine congrArg (fun g => unrollAsc g (hi.eval env aenv - lo.eval env aenv)) ?_
  funext k
  rw [hb k, hc (lo.eval env aenv + k)]

/-- **NON-VACUITY of `ctrl_distributes_over_forRange`.** Both hypotheses are jointly satisfiable —
    at a binder-free control and any atomic body — so the theorem above is not a statement about
    an empty class. Abstract fuel, abstract environment, abstract control value. -/
theorem ctrl_distrib_hypotheses_are_satisfiable (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat)
    (env : VarEnv) (v : String) (lo t : GExpr) (n : Nat) :
    (∀ x : Nat, (GExpr.lit n).eval ((v, x) :: env) aenv = (GExpr.lit n).eval env aenv)
    ∧ (∀ k : Nat, ctrlSeq (.lit n) (elabAt genv aenv f ((v, lo.eval env aenv + k) :: env) (.X t))
        = .ctrl (.lit n) (elabAt genv aenv f ((v, lo.eval env aenv + k) :: env) (.X t))) := by
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  cases f <;> rfl

/-- **NEGATIVE CONTROL — the side condition `hc` IS NECESSARY, and nothing in the language checks
    it.** With the control index equal to the loop variable, moving the control into the loop body
    changes the circuit: the two cells get controls `0` and `1` instead of one shared control.
    Closed and small on purpose — this is a refutation. -/
theorem ctrl_does_not_distribute_when_it_reads_the_binder :
    elabAt [] [] 2 [] (.forRange "v" (.lit 0) (.lit 2) (.ctrl (.var "v") (.X (.lit 9))))
      ≠ ctrlSeq (.lit 0)
          (unrollAsc (fun _ => Circ.X (.lit 9)) 2) := by
  intro h
  have h' : ((Circ.skip ⨾ Circ.ctrl (.lit 0) (Circ.X (.lit 9)))
              ⨾ Circ.ctrl (.lit 1) (Circ.X (.lit 9)))
          = ((Circ.skip ⨾ Circ.ctrl (.lit 0) (Circ.X (.lit 9)))
              ⨾ Circ.ctrl (.lit 0) (Circ.X (.lit 9))) := h
  injection h' with _ h2
  injection h2 with h3 _
  exact absurd h3 (by intro hh; exact GExpr.noConfusion hh (fun hn => Nat.noConfusion hn))

/-! # §B. `inv`

## B.1 — REFUTED: elaboration does NOT drop the `inv` body

The recorded claim is "the `inv` BODY IS DROPPED somewhere in the gadget environment". At Layer 1
it is false, and provably so: `Circ.instantiate`'s `.inv` arm elaborates the body FIRST and
reverses the RESULT, so the body is fully present in the elaborated circuit. -/

/-- The body survives, reversed. Abstract body, abstract fuel (`Elab.elab_inv`, restated here so
    this section is self-contained). -/
theorem elab_inv_keeps_the_body (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (b : Circ) :
    elabAt genv aenv (f + 1) env (.inv b) = Circ.reverse (elabAt genv aenv f env b) := rfl

/-- **AND NO `.inv` NODE SURVIVES ELABORATION** — for a call-free program elaborated at enough
    fuel. `isGround` has `| .inv _ => false`, so `Elab.ground_of_elab` already says it. This is the
    fact the env filter of §B.2 fails to use. -/
theorem no_inv_survives_elaboration (genv : GadgetEnv) (aenv : ArrEnv) (c : Circ)
    (hc : c.hasCall = false) (n : Nat) (hn : depth c ≤ n) (env : VarEnv) :
    isGround (elabAt genv aenv n env c) = true :=
  ground_of_elab genv aenv c hc n hn env

/-! ## B.2 — CONFIRMED: the GADGET is dropped by an ENVIRONMENT FILTER, and the call then never
    resolves

The real mechanism, reproduced here without importing the Shor/Audit column: an environment is
FILTERED by a lower-readiness predicate applied to the UN-elaborated gadget body, and that
predicate refuses `.inv`. A gadget whose body is `inv (...)` is therefore removed from the
environment BEFORE elaboration ever runs — and `Elab.elab_call_unknown` says an unknown gadget
elaborates to ITSELF, silently. The program then folds and never unfolds. -/

/-- The lower-readiness predicate, in the shape the repo's bridge uses: `.inv` is refused. -/
def invFreeBody : Circ → Bool
  | .inv _ => false
  | .cif _ b | .ctrl _ b | .embed _ b => invFreeBody b
  | .ite _ a b | .seq a b => invFreeBody a && invFreeBody b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => invFreeBody b
  | _ => true

/-- The environment filter built from it. -/
def envFilter (genv : GadgetEnv) : GadgetEnv := genv.filter (fun d => invFreeBody d.body)

/-- **THE GADGET IS GONE.** A gadget whose body is an `inv` is not in the filtered environment,
    and — given that its name is unique in the environment, which `GadgetEnv.wellFormed` programs
    satisfy — the filtered environment has NO gadget of that name at all. -/
theorem invBody_gadget_is_dropped (genv : GadgetEnv) (d : GadgetDef) (b : Circ)
    (hmem : d ∈ genv) (hbody : d.body = .inv b)
    (huniq : ∀ e ∈ genv, e.name = d.name → e = d) :
    (envFilter genv).find d.name = none := by
  cases h : (envFilter genv).find d.name with
  | none => rfl
  | some e =>
      exfalso
      have hfind := List.find?_some h
      have hmem' : e ∈ envFilter genv := List.mem_of_find?_eq_some h
      have hmemg : e ∈ genv := List.mem_of_mem_filter hmem'
      have hpred : invFreeBody e.body = true := by
        have := List.of_mem_filter hmem'
        simpa using this
      have hname : e.name = d.name := by simpa using hfind
      have : e = d := huniq e hmemg hname
      subst this
      rw [hbody] at hpred
      exact Bool.noConfusion hpred

/-- **AND THE CALL NEVER RESOLVES.** At EVERY fuel, elaborating a call to the dropped gadget in
    the filtered environment returns the call unchanged. "At every fuel" is the tell that this is
    not an under-fuelling problem. -/
theorem dropped_gadget_call_never_resolves (genv : GadgetEnv) (d : GadgetDef) (b : Circ)
    (hmem : d ∈ genv) (hbody : d.body = .inv b)
    (huniq : ∀ e ∈ genv, e.name = d.name → e = d)
    (aenv : ArrEnv) (env : VarEnv) (args : List GExpr) :
    ∀ n : Nat, elabAt (envFilter genv) aenv n env (.call d.name args MapExpr.idM) = .call d.name args MapExpr.idM := by
  intro n
  cases n with
  | zero => rfl
  | succ n =>
      exact elab_call_unknown (envFilter genv) aenv n env
        (invBody_gadget_is_dropped genv d b hmem hbody huniq) args MapExpr.idM

/-- …so the elaborated program is NOT ground, at every fuel — the only detector there is. -/
theorem dropped_gadget_call_is_never_ground (genv : GadgetEnv) (d : GadgetDef) (b : Circ)
    (hmem : d ∈ genv) (hbody : d.body = .inv b)
    (huniq : ∀ e ∈ genv, e.name = d.name → e = d)
    (aenv : ArrEnv) (env : VarEnv) (args : List GExpr) :
    ∀ n : Nat, isGround (elabAt (envFilter genv) aenv n env (.call d.name args MapExpr.idM)) = false := by
  intro n
  rw [dropped_gadget_call_never_resolves genv d b hmem hbody huniq aenv env args n]
  rfl

/-- **NON-VACUITY of `invBody_gadget_is_dropped`.** A concrete environment satisfying all three
    hypotheses — this is the `runwayFoldOut` shape: a gadget whose body is the inverse of another
    gadget. -/
def envWit : GadgetEnv :=
  [{ name := "foldOut", params := [], body := .inv (.call "foldIn" [] MapExpr.idM) }]

theorem envWit_hypotheses_hold :
    ∃ d : GadgetDef, d ∈ envWit ∧ d.body = .inv (.call "foldIn" [] MapExpr.idM)
      ∧ (∀ e ∈ envWit, e.name = d.name → e = d) := by
  refine ⟨{ name := "foldOut", params := [], body := .inv (.call "foldIn" [] MapExpr.idM) }, ?_, rfl, ?_⟩
  · simp [envWit]
  · intro e he _
    simpa [envWit] using he

/-- …and the filter really does empty the environment on it. -/
theorem envWit_is_emptied_by_the_filter : envFilter envWit = [] := rfl

/-! ### The repair

The filter is asking the wrong question. `.inv` is ELIMINATED BY elaboration (§B.1), so a filter
that tests `invFreeBody` on the SYNTACTIC body rejects gadgets that lower perfectly well. The
correct test is `isGround` on the ELABORATED body, and `Elab.ground_of_elab` proves it always
succeeds on the call-free fragment — including bodies that are `inv (...)`. -/

/-- **THE REPAIR, PROVED.** A gadget body that the shipped filter REJECTS is nevertheless ground
    after elaboration, whenever it is call-free and given enough fuel. So the filter is strictly
    over-restrictive; the correct predicate accepts it. -/
theorem inv_body_is_lower_ready_after_elaboration (genv : GadgetEnv) (aenv : ArrEnv) (b : Circ)
    (hb : b.hasCall = false) (n : Nat) (hn : depth (.inv b) ≤ n) (env : VarEnv) :
    invFreeBody (.inv b) = false ∧ isGround (elabAt genv aenv n env (.inv b)) = true := by
  refine ⟨rfl, ?_⟩
  exact ground_of_elab genv aenv (.inv b) (by simpa [Circ.hasCall] using hb) n hn env

/-! ## B.3 — NEW DEFECT: `inv g ⨾ g` ELABORATES ITS TWO COPIES AT DIFFERENT FUEL

`inv g ⨾ g` is the language's only "the same circuit twice" idiom, and it is the one place where
two occurrences of a term are REQUIRED to elaborate to the same circuit. They do not sit at the
same depth: the left copy is one `.inv` node deeper than the right one, and `instantiate` spends
one fuel level per syntactic level. -/

/-- **THE FUEL ASYMMETRY, PARAMETRICALLY.** The left copy is elaborated at fuel `m`, the right at
    fuel `m + 1`. Abstract `g`, abstract `m`. -/
theorem elab_inv_seq_fuel_split (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv) (g : Circ)
    (m : Nat) :
    elabAt genv aenv (m + 2) env (.seq (.inv g) g)
      = (Circ.reverse (elabAt genv aenv m env g) ⨾ elabAt genv aenv (m + 1) env g) := rfl

/-- **THE REPAIR.** Under fuel SATURATION (`Elab.elab_saturates`) the two copies coincide and the
    elaborated form is `reverse G ⨾ G` for one single `G`. Abstract `g`, abstract `m`. -/
theorem elab_inv_seq_saturated (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv) (g : Circ)
    (hg : g.hasCall = false) (m : Nat) (hm : depth g ≤ m) :
    elabAt genv aenv (m + 2) env (.seq (.inv g) g)
      = (Circ.reverse (elabAt genv aenv m env g) ⨾ elabAt genv aenv m env g) := by
  rw [elab_inv_seq_fuel_split,
    elab_saturates genv aenv g hg m (m + 1) hm (Nat.le_succ m) env]

/-! ## B.4 — NEGATIVE CONTROL: the saturation hypothesis is NECESSARY

One trip of one loop, at the fuel where the split bites. The forward copy acts on wire `3`; the
inverse copy still carries the un-substituted binder `v`, which evaluates to `0` in the empty
environment. So the "inverse" undoes a gate on a DIFFERENT WIRE — and elaboration reports nothing,
because under-fuelling is silent (`Elab.elab_fuel_zero`). Closed and minimal on purpose. -/

/-- The witness: one ascending trip, body on the binder, base index `3`. `depth = 2`. -/
def gWit : Circ := .forRange "v" (.lit 3) (.lit 4) (.X (.var "v"))

theorem gWit_depth : depth gWit = 2 := rfl
theorem gWit_hasCall : gWit.hasCall = false := rfl

/-- At fuel 1 the loop unrolls but the leaf is NOT literalised. -/
theorem gWit_elab_one : elabAt [] [] 1 [] gWit = (Circ.skip ⨾ Circ.X (.var "v")) := rfl

/-- At fuel 2 it is. -/
theorem gWit_elab_two : elabAt [] [] 2 [] gWit = (Circ.skip ⨾ Circ.X (.lit 3)) := rfl

/-- **THE TWO COPIES DIFFER.** -/
theorem gWit_fuel_cliff : elabAt [] [] 1 [] gWit ≠ elabAt [] [] 2 [] gWit := by
  rw [gWit_elab_one, gWit_elab_two]
  intro h
  injection h with _ h2
  injection h2 with h3
  exact GExpr.noConfusion h3

/-- **THE CONSEQUENCE.** At total fuel 3 the elaborated `inv gWit ⨾ gWit` is a reversed copy that
    touches wire `0` followed by a forward copy that touches wire `3`. Nothing cancels. -/
theorem gWit_inv_seq_at_fuel_three :
    elabAt [] [] 3 [] (.seq (.inv gWit) gWit)
      = ((Circ.X (.var "v") ⨾ Circ.skip) ⨾ (Circ.skip ⨾ Circ.X (.lit 3))) := rfl

/-- …and the surviving `.var "v"` is not harmless: an unbound variable evaluates to `0`
    (`GExpr.eval`'s `getD 0`). So the "inverse" half acts on WIRE 0 and the forward half on
    WIRE 3, and every Layer-2 interpreter silently agrees with that. -/
theorem gWit_unbound_binder_reads_wire_zero :
    (GExpr.var "v").eval [] [] = 0 ∧ (GExpr.lit 3).eval [] [] = 3 := ⟨rfl, rfl⟩

/-! ## B.5 — `Circ.reverse` is involutive exactly on the GROUND fragment

The `.inv b => b` arm of `reverse` and the three loop arms (which apply `substE` to the mirrored
binder) both break involutivity. `isGround` excludes all four, and on what is left `reverse` is an
involution — which is the syntactic half of "`inv g ⨾ g` is the identity". -/

theorem reverse_involutive_on_ground :
    ∀ c : Circ, isGround c = true → Circ.reverse (Circ.reverse c) = c := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ | prim _ _ => intro _; rfl
  | call _ _ => intro h; simp [isGround] at h
  | cif c b ih =>
      intro h
      simp only [isGround, Bool.and_eq_true] at h
      simp only [Circ.reverse, ih h.2]
  | ctrl q b ih =>
      intro h
      simp only [isGround, Bool.and_eq_true] at h
      simp only [Circ.reverse, ih h.2]
  | embed o b ih =>
      intro h
      simp only [isGround, Bool.and_eq_true] at h
      simp only [Circ.reverse, ih h.2]
  | ite _ _ _ _ _ => intro h; simp [isGround] at h
  | seq a b iha ihb =>
      intro h
      simp only [isGround, Bool.and_eq_true] at h
      simp only [Circ.reverse, iha h.1, ihb h.2]
  | forRange _ _ _ _ _ => intro h; simp [isGround] at h
  | forRangeH _ _ _ _ _ => intro h; simp [isGround] at h
  | forRangeDown _ _ _ _ => intro h; simp [isGround] at h
  | inv _ _ => intro h; simp [isGround] at h

/-! ## B.6 — "`inv g ⨾ g` acts as the identity" — MOVED TO THE CANONICAL PATH

⚠ DELETED 2026-08-13.  This section stated the Layer-2 half of exercise (b) on
`Circ.applyNat` — the repo's LEGACY basis-state rail (`SEMANTICS_ALLOWLIST.txt`: "reversible-
only; predates H/Rz/measure").  It defined `RevCancels`, its five closure/leaf rules
(`revCancels_skip/_X/_CX/_CCX/_seq`), the negative control `not_revCancels_CX_self`, and
`Ex4.inv_then_forward_is_identity`.

It is REPLACED, on the canonical path, by

    FormalRV.Lang.ExF.inv_then_forward_is_identity   (Lang/ExF_CallInvPrim.lean:358)

which proves the same statement through `elabAt ⨟ Circ.toBaseCom ⨟ c_eval` at a `dim`-indexed
`BaseCom`, i.e. on a rail that does NOT erase `H`/`Rz`/`measure`/`cif` — the erasure that made
the `applyNat` version unable to say anything about a non-reversible `g`.  Ex4 was the suite's
last section carrying a spec obligation on a legacy rail; with §B.6 gone the whole `Lang` suite
states its Layer-2 obligations on one semantics.

⚠ NOTE what is NOT deleted, and why the distinction is the point:

  * `Circ.applyNat` itself stays (census 2026-08-13: 79 files) — retiring it is a migration.
  * §A.5 above still SPEAKS `applyNat`, and that is fine: it REFUTES (it exhibits a program on
    which the rail misbehaves). A refutation on a legacy rail is evidence about that rail; a
    SPEC OBLIGATION on a legacy rail is a second answer to "what does this program mean". Only
    the second kind was retired here.
  * §A.1 above likewise stays: `Circ.toGate` is still live (174 code uses in 19 files), so its
    refutation column must outlive this one.

The removed text is salvaged verbatim at
`.autoresearch/ge2021/salvage/lang-canonical-tier1/Ex4_B6_applyNat_inv_column.lean.DELETED`. -/

/-! # §C. `embed`

## C.1 — REFUTED: offset composition is NOT a Layer-1 identity

Elaboration literalises an `embed` offset and RECURSES; it does not fuse nested embeds and does
not push the offset into the leaves. So `embed o1 (embed o2 b)` and `embed (o1 + o2) b` elaborate
to structurally DIFFERENT circuits. -/

theorem elab_embed_nested (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (o1 o2 : GExpr) (b : Circ) :
    elabAt genv aenv (f + 2) env (.embed o1 (.embed o2 b))
      = .embed (.lit (o1.eval env aenv))
          (.embed (.lit (o2.eval env aenv)) (elabAt genv aenv f env b)) := rfl

theorem elab_embed_sum (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (o1 o2 : GExpr) (b : Circ) :
    elabAt genv aenv (f + 1) env (.embed (.add o1 o2) b)
      = .embed (.lit (o1.eval env aenv + o2.eval env aenv)) (elabAt genv aenv f env b) := rfl

/-! ## C.2 — the refutation, parametric (no witness needed) -/

/-- **`embed o1 (embed o2 b) ≠ embed (o1+o2) b` AT LAYER 1.** The only hypothesis is that the
    elaborated body is not itself an `embed` node — otherwise the claim would be about a
    degenerate coincidence rather than about the language. Abstract `o1`, `o2`, `b`, fuel. -/
theorem embed_offsets_do_not_fuse (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (o1 o2 : GExpr) (b : Circ)
    (hb : ∀ (o' : GExpr) (c' : Circ), elabAt genv aenv f env b ≠ .embed o' c') :
    elabAt genv aenv (f + 2) env (.embed o1 (.embed o2 b))
      ≠ elabAt genv aenv (f + 1) env (.embed (.add o1 o2) b) := by
  rw [elab_embed_nested, elab_embed_sum]
  intro h
  injection h with _ h2
  exact hb (.lit (o2.eval env aenv)) (elabAt genv aenv f env b) h2.symm

/-- **NON-VACUITY of `embed_offsets_do_not_fuse`.** Its hypothesis holds at every leaf, so the
    refutation covers the ordinary case, not a contrived one. -/
theorem embed_fusion_hypothesis_is_satisfiable (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat)
    (env : VarEnv) (t : GExpr) :
    ∀ (o' : GExpr) (c' : Circ), elabAt genv aenv f env (.X t) ≠ .embed o' c' := by
  intro o' c'
  cases f <;> exact fun h => Circ.noConfusion h

/-! ## C.3 — CONFIRMED: THE `.embed` SLOT CONVENTION SPLITS THE RAILS

Whether `embed o b` shifts the CLASSICAL address — the slot a `measure` writes and a `cif` reads —
is answered differently by three shipped interpreters. All three answers are proved below on the
SAME program: `embed d (cif c skip)`. -/

/-- **RAIL 1 — `Circ.runAt`: the slot is NOT shifted.** `off` never reaches the classical index.
    The condition read is slot `c`, whatever `d` and `off` are. -/
theorem runAt_embed_cif_slot_is_unshifted (env : VarEnv) (aenv : ArrEnv) (off d c : Nat)
    (b : Circ) (s : St) :
    Circ.runAt env aenv off (.embed (.lit d) (.cif (.lit c) b)) s
      = (if rd s.c c then Circ.runAt env aenv (off + d) b s else s) := rfl

/-- **RAIL 2 — `Circ.toBaseCom`: the slot IS shifted**, by the full accumulated offset. -/
theorem toBaseCom_embed_cif_slot_is_shifted (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (off d c : Nat) :
    Circ.toBaseCom aenv dim (.embed (.lit d) (.cif (.lit c) .skip)) env off
      = some (Com.meas (off + d + c) Com.cskip Com.cskip) := rfl

/-- **RAIL 3 — `Circ.wires`: the slot IS shifted.** The footprint function counts the `cif`
    condition as a wire and the `.embed` arm shifts the whole list. -/
theorem wires_embed_cif_slot_is_shifted (env : VarEnv) (aenv : ArrEnv) (d c : Nat) :
    Circ.wires env aenv (.embed (.lit d) (.cif (.lit c) .skip)) = [d + c] := rfl

/-- **THE CONTRADICTION, PARAMETRICALLY.** At any non-zero offset the executable rail names the
    conditional `c` while the lowering rail names it `d + c`: two different addresses for one
    program. Abstract `d`, `c`. -/
theorem the_two_rails_name_different_slots (d c : Nat) (hd : d ≠ 0) :
    c ≠ d + c := by omega

/-- **THE COLLISION — why `runAt`'s convention is not merely a different naming.** Two copies of
    the SAME gadget, embedded at two DIFFERENT offsets, read two different qubit wires and write
    the SAME classical slot. The second copy therefore destroys the first copy's outcome, and
    every later `cif` on that slot reads the wrong measurement. Abstract offsets, abstract slot,
    abstract state. -/
theorem runAt_embedded_copies_collide_on_one_slot (env : VarEnv) (aenv : ArrEnv)
    (off d1 d2 c : Nat) (s : St) :
    Circ.runAt env aenv off (.embed (.lit d1) (.measure (.lit c) (.lit c))) s
        = { s with c := wr s.c c (rd s.q (off + d1 + c)) }
    ∧ Circ.runAt env aenv off (.embed (.lit d2) (.measure (.lit c) (.lit c))) s
        = { s with c := wr s.c c (rd s.q (off + d2 + c)) } :=
  ⟨rfl, rfl⟩

/-! ## C.4 — WHICH CONVENTION IS CORRECT

The language's own guard decides it. `Circ.classicalOK` (`GateLang.lean:685`) requires every
`measure q c` to satisfy `q == c` — "the classical slot IS the wire it was measured from" — and
`GateLangLower`'s whole feed-forward story rests on that identification.

An `embed` that shifts the WIRE but not the SLOT therefore DESTROYS the invariant the guard
enforces: after embedding, the wire is `d + q` and the slot is still `q`. There is no choice left:
**`embed` must shift the classical slot too.** `toBaseCom` and `Circ.wires` are right; `Circ.runAt`
is the rail that is wrong. -/

/-- The canonical index shift: literal offsets fold, anything else gets an explicit `+`. -/
def shiftLit (d : Nat) : GExpr → GExpr
  | .lit n => .lit (d + n)
  | e      => .add (.lit d) e

theorem shiftLit_eval (d : Nat) (env : VarEnv) (aenv : ArrEnv) (e : GExpr) :
    (shiftLit d e).eval env aenv = d + e.eval env aenv := by
  cases e <;> rfl

theorem isLitE_shiftLit (d : Nat) (e : GExpr) (h : isLitE e = true) :
    isLitE (shiftLit d e) = true := by
  cases e <;> first | rfl | simp [isLitE] at h

theorem shiftLit_assoc (d1 d2 : Nat) (e : GExpr) (h : isLitE e = true) :
    shiftLit d1 (shiftLit d2 e) = shiftLit (d1 + d2) e := by
  cases e <;> simp [isLitE] at h ⊢
  simp [shiftLit, Nat.add_assoc]

/-- **THE CANONICAL FLAT FORM.** Push an offset into the leaves and DELETE the `embed` node.
    Qubit indices and CLASSICAL SLOTS both shift; an `Rz` phase index does NOT (it is not a wire).

    ⚠ `prim` is left UNSHIFTED and that is an OPEN DEFECT of the language, recorded as
    `flatAt_prim_is_unshifted` below: `prim n args` does not distinguish wire arguments from
    parameter arguments (`prim "QFTinv" [m]` passes a WIDTH), so no offset rule for it is
    derivable from the syntax. `call` is likewise untouched — its arguments are gadget parameters,
    not wires, and it must be inlined before flattening. -/
def flatAt : Nat → Circ → Circ
  | _, .skip                => .skip
  | d, .X q                 => .X (shiftLit d q)
  | d, .CX a b              => .CX (shiftLit d a) (shiftLit d b)
  | d, .CCX a b c           => .CCX (shiftLit d a) (shiftLit d b) (shiftLit d c)
  | d, .H q                 => .H (shiftLit d q)
  | d, .Rz q k              => .Rz (shiftLit d q) k
  | d, .measure q c         => .measure (shiftLit d q) (shiftLit d c)
  | _, .prim n args         => .prim n args
  | _, .call n args m       => .call n args m
  | d, .cif c b             => .cif (shiftLit d c) (flatAt d b)
  | d, .ctrl q b            => .ctrl (shiftLit d q) (flatAt d b)
  | d, .embed (.lit m) b    => flatAt (d + m) b
  | d, .embed o b           => .embed o (flatAt d b)
  | d, .ite p a b           => .ite p (flatAt d a) (flatAt d b)
  | d, .seq a b             => .seq (flatAt d a) (flatAt d b)
  | d, .forRange v lo hi b  => .forRange v lo hi (flatAt d b)
  | d, .forRangeH v lo hi b => .forRangeH v lo hi (flatAt d b)
  | d, .forRangeDown v hi b => .forRangeDown v hi (flatAt d b)
  | d, .inv b               => .inv (flatAt d b)

/-- No `embed` node anywhere. -/
def isFlat : Circ → Bool
  | .embed _ _           => false
  | .cif _ b | .ctrl _ b | .inv b => isFlat b
  | .ite _ a b | .seq a b => isFlat a && isFlat b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => isFlat b
  | _                    => true

theorem flatAt_prim_is_unshifted (d : Nat) (n : String) (args : List GExpr) :
    flatAt d (.prim n args) = .prim n args := rfl

/-! ## C.5 — THE OFFSET COMPOSITION LAW, in its correct form -/

/-- **THE COMPOSITION LAW.** On the elaborated (ground) fragment, flattening at `d1` after
    flattening at `d2` is flattening at `d1 + d2`. THIS is what "`embed o1 (embed o2 b)` =
    `embed (o1+o2) b`" actually means; §C.2 shows the naive syntactic form is false. Abstract
    circuit, abstract offsets. -/
theorem flatAt_comp : ∀ (c : Circ), isGround c = true → ∀ d1 d2 : Nat,
    flatAt d1 (flatAt d2 c) = flatAt (d1 + d2) c := by
  intro c
  induction c with
  | skip => intro _ _ _; rfl
  | X q => intro h d1 d2; simp only [flatAt, shiftLit_assoc d1 d2 q h]
  | CX a b =>
      intro h d1 d2
      simp only [isGround, Bool.and_eq_true] at h
      simp only [flatAt, shiftLit_assoc d1 d2 a h.1, shiftLit_assoc d1 d2 b h.2]
  | CCX a b c =>
      intro h d1 d2
      simp only [isGround, Bool.and_eq_true] at h
      simp only [flatAt, shiftLit_assoc d1 d2 a h.1.1, shiftLit_assoc d1 d2 b h.1.2,
        shiftLit_assoc d1 d2 c h.2]
  | H q => intro h d1 d2; simp only [flatAt, shiftLit_assoc d1 d2 q h]
  | Rz q k =>
      intro h d1 d2
      simp only [isGround, Bool.and_eq_true] at h
      simp only [flatAt, shiftLit_assoc d1 d2 q h.1]
  | measure q c =>
      intro h d1 d2
      simp only [isGround, Bool.and_eq_true] at h
      simp only [flatAt, shiftLit_assoc d1 d2 q h.1, shiftLit_assoc d1 d2 c h.2]
  | prim _ _ => intro _ _ _; rfl
  | call _ _ => intro h; simp [isGround] at h
  | cif c b ih =>
      intro h d1 d2
      simp only [isGround, Bool.and_eq_true] at h
      simp only [flatAt, shiftLit_assoc d1 d2 c h.1, ih h.2 d1 d2]
  | ctrl q b ih =>
      intro h d1 d2
      simp only [isGround, Bool.and_eq_true] at h
      simp only [flatAt, shiftLit_assoc d1 d2 q h.1, ih h.2 d1 d2]
  | embed o b ih =>
      intro h d1 d2
      simp only [isGround, Bool.and_eq_true] at h
      cases o with
      | lit m =>
          simp only [flatAt, ih h.2 d1 (d2 + m)]
          rw [Nat.add_assoc]
      | var _ => simp [isLitE] at h
      | add _ _ => simp [isLitE] at h
      | sub _ _ => simp [isLitE] at h
      | mul _ _ => simp [isLitE] at h
      | div _ _ => simp [isLitE] at h
      | pow _ _ => simp [isLitE] at h
      | mod _ _ => simp [isLitE] at h
      | idx _ _ => simp [isLitE] at h
  | ite _ _ _ _ _ => intro h; simp [isGround] at h
  | seq a b iha ihb =>
      intro h d1 d2
      simp only [isGround, Bool.and_eq_true] at h
      simp only [flatAt, iha h.1 d1 d2, ihb h.2 d1 d2]
  | forRange _ _ _ _ _ => intro h; simp [isGround] at h
  | forRangeH _ _ _ _ _ => intro h; simp [isGround] at h
  | forRangeDown _ _ _ _ => intro h; simp [isGround] at h
  | inv _ _ => intro h; simp [isGround] at h

/-- **FLATTENING REACHES THE FLAT FORM.** On a ground circuit no `embed` node survives. -/
theorem isFlat_flatAt : ∀ (c : Circ), isGround c = true → ∀ d : Nat,
    isFlat (flatAt d c) = true := by
  intro c
  induction c with
  | skip | X _ | H _ => intro _ _; rfl
  | CX _ _ | CCX _ _ _ | Rz _ _ | measure _ _ | prim _ _ => intro _ _; rfl
  | call _ _ => intro h; simp [isGround] at h
  | cif c b ih =>
      intro h d
      simp only [isGround, Bool.and_eq_true] at h
      simpa [flatAt, isFlat] using ih h.2 d
  | ctrl q b ih =>
      intro h d
      simp only [isGround, Bool.and_eq_true] at h
      simpa [flatAt, isFlat] using ih h.2 d
  | embed o b ih =>
      intro h d
      simp only [isGround, Bool.and_eq_true] at h
      cases o with
      | lit m => simpa [flatAt] using ih h.2 (d + m)
      | var _ => simp [isLitE] at h
      | add _ _ => simp [isLitE] at h
      | sub _ _ => simp [isLitE] at h
      | mul _ _ => simp [isLitE] at h
      | div _ _ => simp [isLitE] at h
      | pow _ _ => simp [isLitE] at h
      | mod _ _ => simp [isLitE] at h
      | idx _ _ => simp [isLitE] at h
  | ite _ _ _ _ _ => intro h; simp [isGround] at h
  | seq a b iha ihb =>
      intro h d
      simp only [isGround, Bool.and_eq_true] at h
      simp only [flatAt, isFlat, Bool.and_eq_true]
      exact ⟨iha h.1 d, ihb h.2 d⟩
  | forRange _ _ _ _ _ => intro h; simp [isGround] at h
  | forRangeH _ _ _ _ _ => intro h; simp [isGround] at h
  | forRangeDown _ _ _ _ => intro h; simp [isGround] at h
  | inv _ _ => intro h; simp [isGround] at h

/-- …and it stays GROUND, so the flat form is a refinement of the elaborated form, not a
    departure from it. -/
theorem isGround_flatAt : ∀ (c : Circ), isGround c = true → ∀ d : Nat,
    isGround (flatAt d c) = true := by
  intro c
  induction c with
  | skip => intro _ _; rfl
  | X q => intro h d; exact isLitE_shiftLit d q h
  | CX a b =>
      intro h d
      simp only [isGround, Bool.and_eq_true] at h
      simp only [flatAt, isGround, Bool.and_eq_true]
      exact ⟨isLitE_shiftLit d a h.1, isLitE_shiftLit d b h.2⟩
  | CCX a b c =>
      intro h d
      simp only [isGround, Bool.and_eq_true] at h
      simp only [flatAt, isGround, Bool.and_eq_true]
      exact ⟨⟨isLitE_shiftLit d a h.1.1, isLitE_shiftLit d b h.1.2⟩, isLitE_shiftLit d c h.2⟩
  | H q => intro h d; exact isLitE_shiftLit d q h
  | Rz q k =>
      intro h d
      simp only [isGround, Bool.and_eq_true] at h
      simp only [flatAt, isGround, Bool.and_eq_true]
      exact ⟨isLitE_shiftLit d q h.1, h.2⟩
  | measure q c =>
      intro h d
      simp only [isGround, Bool.and_eq_true] at h
      simp only [flatAt, isGround, Bool.and_eq_true]
      exact ⟨isLitE_shiftLit d q h.1, isLitE_shiftLit d c h.2⟩
  | prim _ _ => intro h _; exact h
  | call _ _ => intro h; simp [isGround] at h
  | cif c b ih =>
      intro h d
      simp only [isGround, Bool.and_eq_true] at h
      simp only [flatAt, isGround, Bool.and_eq_true]
      exact ⟨isLitE_shiftLit d c h.1, ih h.2 d⟩
  | ctrl q b ih =>
      intro h d
      simp only [isGround, Bool.and_eq_true] at h
      simp only [flatAt, isGround, Bool.and_eq_true]
      exact ⟨isLitE_shiftLit d q h.1, ih h.2 d⟩
  | embed o b ih =>
      intro h d
      simp only [isGround, Bool.and_eq_true] at h
      cases o with
      | lit m => simpa [flatAt] using ih h.2 (d + m)
      | var _ => simp [isLitE] at h
      | add _ _ => simp [isLitE] at h
      | sub _ _ => simp [isLitE] at h
      | mul _ _ => simp [isLitE] at h
      | div _ _ => simp [isLitE] at h
      | pow _ _ => simp [isLitE] at h
      | mod _ _ => simp [isLitE] at h
      | idx _ _ => simp [isLitE] at h
  | ite _ _ _ _ _ => intro h; simp [isGround] at h
  | seq a b iha ihb =>
      intro h d
      simp only [isGround, Bool.and_eq_true] at h
      simp only [flatAt, isGround, Bool.and_eq_true]
      exact ⟨iha h.1 d, ihb h.2 d⟩
  | forRange _ _ _ _ _ => intro h; simp [isGround] at h
  | forRangeH _ _ _ _ _ => intro h; simp [isGround] at h
  | forRangeDown _ _ _ _ => intro h; simp [isGround] at h
  | inv _ _ => intro h; simp [isGround] at h

/-! ## C.6 — THE DECIDING ARGUMENT: only the both-shift convention preserves `classicalOK` -/

/-- **THE CORRECT CONVENTION PRESERVES THE GUARD.** Unconditionally — no groundness needed. -/
theorem classicalOK_flatAt : ∀ (c : Circ), Circ.classicalOK c = true → ∀ d : Nat,
    Circ.classicalOK (flatAt d c) = true := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ => intro _ _; rfl
  | measure q c =>
      intro h d
      simp only [Circ.classicalOK, beq_iff_eq] at h
      simp only [flatAt, Circ.classicalOK, beq_iff_eq]
      rw [h]
  | prim _ _ => intro h; simp [Circ.classicalOK] at h
  | call _ _ => intro h; simp [Circ.classicalOK] at h
  | cif _ b ih => intro h d; exact ih h d
  | ctrl _ b ih => intro h d; exact ih h d
  | embed o b ih =>
      intro h d
      cases o with
      | lit m => exact ih h (d + m)
      | var _ => exact ih h d
      | add _ _ => exact ih h d
      | sub _ _ => exact ih h d
      | mul _ _ => exact ih h d
      | div _ _ => exact ih h d
      | pow _ _ => exact ih h d
      | mod _ _ => exact ih h d
      | idx _ _ => exact ih h d
  | ite _ a b iha ihb =>
      intro h d
      simp only [Circ.classicalOK, Bool.and_eq_true] at h
      simp only [flatAt, Circ.classicalOK, Bool.and_eq_true]
      exact ⟨iha h.1 d, ihb h.2 d⟩
  | seq a b iha ihb =>
      intro h d
      simp only [Circ.classicalOK, Bool.and_eq_true] at h
      simp only [flatAt, Circ.classicalOK, Bool.and_eq_true]
      exact ⟨iha h.1 d, ihb h.2 d⟩
  | forRange _ _ _ _ ih => intro h d; exact ih h d
  | forRangeH _ _ _ _ ih => intro h d; exact ih h d
  | forRangeDown _ _ _ ih => intro h d; exact ih h d
  | inv _ ih => intro h d; exact ih h d

/-- The `runAt` convention at the one constructor where the two differ: the qubit index is shifted
    and the classical slot is left alone. -/
def measureShiftWireOnly (d : Nat) (q c : GExpr) : Circ := .measure (shiftLit d q) c

/-- **THE `runAt` CONVENTION BREAKS THE GUARD.** A `measure q q` — the only form `classicalOK`
    admits — stops being one after a wire-only embed shift, at every non-zero offset and every
    wire. Abstract `d`, `n`. -/
theorem wire_only_shift_breaks_classicalOK (d n : Nat) (hd : d ≠ 0) :
    Circ.classicalOK (measureShiftWireOnly d (.lit n) (.lit n)) = false := by
  simp only [measureShiftWireOnly, shiftLit, Circ.classicalOK, beq_eq_false_iff_ne, ne_eq]
  intro h
  injection h with h'
  omega

/-- …while the both-shift convention keeps it. The pair is the whole argument. -/
theorem both_shift_keeps_classicalOK (d n : Nat) :
    Circ.classicalOK (flatAt d (.measure (.lit n) (.lit n))) = true := by
  simp [flatAt, shiftLit, Circ.classicalOK]

end FormalRV.Lang.Ex4

/-! ## Verifier gate -/

#verify_clean FormalRV.Lang.Ex4.elab_ctrl_X
#verify_clean FormalRV.Lang.Ex4.elab_ctrl_X_ne_CX
#verify_clean FormalRV.Lang.Ex4.toGate_ctrl_drops_control
#verify_clean FormalRV.Lang.Ex4.toGate_ctrl_control_is_irrelevant
#verify_clean FormalRV.Lang.Ex4.toGate_ctrl_X_is_a_bare_X
#verify_clean FormalRV.Lang.Ex4.toGate_disagrees_with_toGate?_on_ctrl
#verify_clean FormalRV.Lang.Ex4.toGate?_ctrl_X_is_CNOT
#verify_clean FormalRV.Lang.Ex4.toGate?_ctrl_X_eq_CX
#verify_clean FormalRV.Lang.Ex4.toGate?_ctrl_CX_is_Toffoli
#verify_clean FormalRV.Lang.Ex4.toGate?_ctrl_CCX_refuses
#verify_clean FormalRV.Lang.Ex4.toGate_ctrl_CCX_silently_uncontrols
#verify_clean FormalRV.Lang.Ex4.toGate?_ctrl_seq_distributes
#verify_clean FormalRV.Lang.Ex4.toGate?_ctrl_Rz_refuses
#verify_clean FormalRV.Lang.Ex4.toGate?_ctrl_H_refuses
#verify_clean FormalRV.Lang.Ex4.toBaseCom_ctrl_arm
#verify_clean FormalRV.Lang.Ex4.toBaseCom_ctrl_ctrl_Rz_lowers
#verify_clean FormalRV.Lang.Ex4.toBaseCom_ctrl_embed_Rz_lowers
#verify_clean FormalRV.Lang.Ex4.toBaseCom_ctrl_seq_Rz_lowers
#verify_clean FormalRV.Lang.Ex4.toBaseCom_ctrl_X_lowers
#verify_clean FormalRV.Lang.Ex4.toBaseCom_ctrl_on_own_wire_is_refused
#verify_clean FormalRV.Lang.Ex4.toGate?_ctrl_on_own_wire
#verify_clean FormalRV.Lang.Ex4.ctrl_on_own_wire_is_not_injective
#verify_clean FormalRV.Lang.Ex4.every_guard_accepts_ctrl_on_own_wire
#verify_clean FormalRV.Lang.Ex4.cost_accepts_ctrl_on_own_wire
#verify_clean FormalRV.Lang.Ex4.ctrlDisjoint_rejects_own_wire
#verify_clean FormalRV.Lang.Ex4.ctrlDisjoint_accepts_disjoint
#verify_clean FormalRV.Lang.Ex4.ctrlSeq_unrollAsc
#verify_clean FormalRV.Lang.Ex4.elab_ctrl_forRange
#verify_clean FormalRV.Lang.Ex4.elab_forRange_ctrl
#verify_clean FormalRV.Lang.Ex4.ctrl_distributes_over_forRange
#verify_clean FormalRV.Lang.Ex4.ctrl_distrib_hypotheses_are_satisfiable
#verify_clean FormalRV.Lang.Ex4.ctrl_does_not_distribute_when_it_reads_the_binder
#verify_clean FormalRV.Lang.Ex4.elab_inv_keeps_the_body
#verify_clean FormalRV.Lang.Ex4.no_inv_survives_elaboration
#verify_clean FormalRV.Lang.Ex4.invBody_gadget_is_dropped
#verify_clean FormalRV.Lang.Ex4.dropped_gadget_call_never_resolves
#verify_clean FormalRV.Lang.Ex4.dropped_gadget_call_is_never_ground
#verify_clean FormalRV.Lang.Ex4.envWit_hypotheses_hold
#verify_clean FormalRV.Lang.Ex4.envWit_is_emptied_by_the_filter
#verify_clean FormalRV.Lang.Ex4.inv_body_is_lower_ready_after_elaboration
#verify_clean FormalRV.Lang.Ex4.elab_inv_seq_fuel_split
#verify_clean FormalRV.Lang.Ex4.elab_inv_seq_saturated
#verify_clean FormalRV.Lang.Ex4.gWit_depth
#verify_clean FormalRV.Lang.Ex4.gWit_hasCall
#verify_clean FormalRV.Lang.Ex4.gWit_elab_one
#verify_clean FormalRV.Lang.Ex4.gWit_elab_two
#verify_clean FormalRV.Lang.Ex4.gWit_fuel_cliff
#verify_clean FormalRV.Lang.Ex4.gWit_inv_seq_at_fuel_three
#verify_clean FormalRV.Lang.Ex4.gWit_unbound_binder_reads_wire_zero
#verify_clean FormalRV.Lang.Ex4.reverse_involutive_on_ground
#verify_clean FormalRV.Lang.Ex4.elab_embed_nested
#verify_clean FormalRV.Lang.Ex4.elab_embed_sum
#verify_clean FormalRV.Lang.Ex4.embed_offsets_do_not_fuse
#verify_clean FormalRV.Lang.Ex4.embed_fusion_hypothesis_is_satisfiable
#verify_clean FormalRV.Lang.Ex4.runAt_embed_cif_slot_is_unshifted
#verify_clean FormalRV.Lang.Ex4.toBaseCom_embed_cif_slot_is_shifted
#verify_clean FormalRV.Lang.Ex4.wires_embed_cif_slot_is_shifted
#verify_clean FormalRV.Lang.Ex4.the_two_rails_name_different_slots
#verify_clean FormalRV.Lang.Ex4.runAt_embedded_copies_collide_on_one_slot
#verify_clean FormalRV.Lang.Ex4.shiftLit_eval
#verify_clean FormalRV.Lang.Ex4.isLitE_shiftLit
#verify_clean FormalRV.Lang.Ex4.shiftLit_assoc
#verify_clean FormalRV.Lang.Ex4.flatAt_prim_is_unshifted
#verify_clean FormalRV.Lang.Ex4.flatAt_comp
#verify_clean FormalRV.Lang.Ex4.isFlat_flatAt
#verify_clean FormalRV.Lang.Ex4.isGround_flatAt
#verify_clean FormalRV.Lang.Ex4.classicalOK_flatAt
#verify_clean FormalRV.Lang.Ex4.wire_only_shift_breaks_classicalOK
#verify_clean FormalRV.Lang.Ex4.both_shift_keeps_classicalOK
