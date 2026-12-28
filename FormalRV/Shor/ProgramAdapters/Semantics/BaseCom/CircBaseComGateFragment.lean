import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComBridge
import FormalRV.Core.DensitySem
import FormalRV.Verifier.ProofGate

/-!
# Gate-fragment collapse: straight-line reversible `Circ` on the density rail

The density-side weld targets have their arithmetic as one `Com.embedU (Gate.toUCom dim …)`, while
`Circ.toBaseCom` emits a `Com.useq` chain of per-gate `embedU`s, so the two can only be related as
channels. This module proves that for the straight-line reversible fragment `straightLine` (`skip`,
`X`, `CX`, `CCX`, `seq`, `ite` and the three loop forms) every circuit translates to a `Gate`
(`straightLine_translates`) and lowers (`straightLine_lowers`), and its lowering is `c_equiv` to the
single `embedU` of that `Gate` (`toBaseCom_c_equiv_embedU_toGate`, `straightLine_collapses`). The
supporting lemmas are the identity leaf `cskip_c_equiv_embedU_ID`, the `seq` split
`toGate_seq_split`, the loop folds `toGate_forRange_foldl`, `toGate_forRangeDown_foldl`,
`toGate_forRangeH_foldr`, and the collapses `foldl_collapse_free`, `foldr_collapse_free`. With it a
`Gate`-level fact about GE2021's arithmetic becomes a `BaseCom`-level fact by rewriting;
`collapse_fires_on_a_loop` checks it on a loop, and `straightLine_still_excludes` shows that
`embed`, `H`, `ctrl` and `call` are outside the fragment.

## Why it matters

The modular arithmetic of GE2021 is proved on the `Gate` and `Circ.denote` rails, neither of which
can see a phase; this collapse is what makes those facts reachable from a density-rail claim. All
three loop forms are on the shipped GE2021 path: the carry-runway adder under `gRunwayAdd` is built
from `cuccaroMajChain` (a `forRangeH`) and `cuccaroUmaChainRev` (a `forRangeDown`), and
`powerProductRelease` is a `forRangeDown` (`straightLine_accepts_all_three_loops`).

## What is left out

- `H`, `Rz`, `measure`, `cif`, `prim`, `call`: `toGate?` is `none` on them, so the hypothesis
  `toGate? = some g` excludes them by the statement, not by the fragment.
- `embed`: not done, though cheap, since `gateShift_gateShift` (`QParam/GateLang.lean`) supplies
  the composition of shifts.
- `ctrl`: `toBaseCom`'s `.ctrl _ (.Rz _ _)` arm fires before its general one while `toGate?` is
  `none` there, so the two disagree on that body. The only `ctrl` in the GE2021 closure is
  `ctrl _ (Circ.Z _)`, which is exactly that case.

## The match-auxiliary trap

Every `match` compiles to its own auxiliary constant, so two syntactically identical matches in
different declarations do not unify (the mismatch shows as two sides differing only in
bound-variable names). Inline matches, abstracting over the step function, and local fold facts all
fail on it. What works is eliminating the match on both sides first:
`CircBaseComBridge.toBaseCom_forRange_foldl` on the density side and `toGate_forRange_foldl` on the
`Gate` side, after which the collapse is a short induction. On this language a cross-rail loop proof
should start by converting both loop arms to match-free folds.

## Hypotheses on `dim`

`hd : 0 < dim` is needed only for `skip`: `Gate.I` translates to `BaseUCom.ID 0`, whose `uc_eval` is
the identity only when the padded wire is in range (`uc_eval_ID_eq_one`); it enters only in
`cskip_c_equiv_embedU_ID`. It is not enough for content: the collapse holds at every `dim`, but
`uc_eval` pads out-of-range wires, so below the gadget's top wire both sides degenerate. The
condition that the real `dim` is large enough is `Gate.WellTyped dim g`
(`Arithmetic/GateToUCom.lean`), the same side condition `uc_eval_toUCom_acts_on_basis` needs, so one
obligation serves both.
-/

namespace FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Arithmetic (Gate.toUCom)

set_option autoImplicit false

/-! ## §0. One fold pattern at three types

`Descent.foldl_some_bridge` (at `List Rot` with `++`), `toGate_forRange_foldl` (at `Gate` with
`Gate.seq`) and `CircBaseComBridge.toBaseCom_forRange_foldl` (at `BaseCom` with `Com.useq`) are
three instantiations of one Option-fold collapse.  A common lemma has to be abstracted over the step
function, like `foldl_pair_some` below, because a version written with the match inline does not
unify across declarations (see the match-auxiliary note in the module docstring). -/

/-! ## §1. The fragment -/

/-- The straight-line reversible fragment: the four `Gate` leaves plus the two structural
constructors whose `toBaseCom` and `toGate?` arms agree without an auxiliary lemma.

Decidable by construction, so a caller discharges it with `rfl`/`decide` on a concrete program. -/
def straightLine : Circ → Bool
  | .skip          => true
  | .X _           => true
  | .CX _ _        => true
  | .CCX _ _ _     => true
  | .seq a b       => straightLine a && straightLine b
  | .ite _ a b     => straightLine a && straightLine b
  | .forRange _ _ _ b => straightLine b
  | .forRangeH _ _ _ b => straightLine b
  | .forRangeDown _ _ b => straightLine b
  | _              => false

/-! ## §2. The one missing leaf identity

`Com.cskip` and `Com.embedU (BaseUCom.ID 0)` are different terms that denote the same channel.  The
repo has `c_equiv_useq_embedU_ID_l`/`_r` (`Core/DensitySem.lean:148`, `:158`) for `ID` inside a
`useq`, but not the bare identification — this is it. -/

/-- `cskip` and the embedded identity are the same channel, when the padded wire is in range. -/
theorem cskip_c_equiv_embedU_ID {dim : Nat} (q : Nat) (hq : q < dim) :
    BaseCom.c_equiv (Com.cskip : BaseCom dim) (Com.embedU (BaseUCom.ID q)) := by
  funext ρ
  show ρ = uc_eval (BaseUCom.ID q) * ρ * (uc_eval (BaseUCom.ID q)).conjTranspose
  rw [uc_eval_ID_eq_one hq, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-! ## §2b. The `seq` split, factored once

Both inductions below need "if `seq a b` translates then each half does", and the case analysis on
the two `Option`s is the only fiddly part of either.  Doing it once here keeps both proofs
readable. -/

/-- If a `seq` translates to a `Gate`, both halves do, and the result is their `Gate.seq`. -/
theorem toGate_seq_split (env : VarEnv) (aenv : ArrEnv) (a b : Circ) (g : Gate)
    (h : (Circ.seq a b).toGate? env aenv = some g) :
    ∃ ga gb, a.toGate? env aenv = some ga ∧ b.toGate? env aenv = some gb
      ∧ g = Gate.seq ga gb := by
  have h' : (match a.toGate? env aenv, b.toGate? env aenv with
             | some x, some y => some (Gate.seq x y) | _, _ => none) = some g := h
  match hga : a.toGate? env aenv, hgb : b.toGate? env aenv with
  | some ga, some gb =>
      rw [hga, hgb] at h'
      -- `match h : e with` generalizes the goal over `e`, so in this branch the goal's
      -- `a.toGate? env aenv` is literally `some ga` and the two equations are `rfl`.  Passing `hga`
      -- here is a type error, which is how this was found.
      exact ⟨ga, gb, rfl, rfl, (Option.some.inj h').symm⟩
  | some _, none => rw [hga, hgb] at h'; exact absurd h' (by simp)
  | none, _ => rw [hga] at h'; exact absurd h' (by simp)

/-! ## §2b'. The two generic fold lemmas

`toBaseCom`'s loop arm (`FormalRV/Shor/Program/GateLangLower.lean`) and `toGate?`'s
(`FormalRV/QParam/GateLang/GuardsAndSemantics.lean`) are the same accumulate fold over the same
range, seeded at `some Com.cskip` and `some Gate.I`.  So the loop case of everything below is one
induction over `List.foldl`, done twice generically here rather than inline three times. -/

/-! **Both lemmas abstract over the step function, and that is forced.**

A first draft wrote the step out as `fun acc k => match acc, cell k with | some x, some y => …`,
matching the two program arms character for character.  It did not typecheck at either call site:
**every `match` compiles to its own auxiliary constant**, so two syntactically identical matches in
different declarations are different terms and do not unify — the reported mismatch differed only in
bound-variable names, which is exactly how this shows up.

Taking `step` as a parameter sidesteps it entirely: at a call site `step` is unified with the
program's own lambda, and the per-step obligation is discharged there, where the real match is in
scope and `rw` applies to it. -/

/-- An accumulate fold of `some`s stays `some`. -/
theorem foldl_pair_some {β : Type} (step : Option β → Nat → Option β)
    (h : ∀ (a : β) (k : Nat), ∃ y, step (some a) k = some y) :
    ∀ (ks : List Nat) (a0 : β), ∃ z, ks.foldl step (some a0) = some z := by
  intro ks
  induction ks with
  | nil => intro a0; exact ⟨a0, rfl⟩
  | cons k ks ih =>
      intro a0
      obtain ⟨y, hy⟩ := h a0 k
      simp only [List.foldl_cons, hy]
      exact ih y

/-- **The `toGate?` loop fold — the `Option`-eliminating twin of
`CircBaseComBridge.toBaseCom_forRange_foldl`.**

This is the lemma that makes the loop case possible at all, and the reason is the match-auxiliary
trap noted above: as long as either side carries an inline `match`, nothing composes across
declarations.  `toBaseCom_forRange_foldl` already eliminates the match on the density side; this
does the same on the `Gate` side.  With both sides match-free the collapse is a three-line
induction.

`CircGateBridge.toGate_forRange_fixed` does not serve: it is about the total `Circ.toGate`, which
cannot express "the body translates", so it has no `Option` to eliminate. -/
theorem toGate_forRange_foldl (env : VarEnv) (aenv : ArrEnv)
    (v : String) (lo hi : GExpr) (b : Circ) (cell : Nat → Gate)
    (hbody : ∀ k, b.toGate? ((v, lo.eval env aenv + k) :: env) aenv = some (cell k)) :
    (Circ.forRange v lo hi b).toGate? env aenv
      = some ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
          (fun a k => Gate.seq a (cell k)) Gate.I) := by
  show (List.range _).foldl _ (some Gate.I) = _
  have step : ∀ (ks : List Nat) (g0 : Gate),
      ks.foldl (fun acc k =>
          match acc, b.toGate? ((v, lo.eval env aenv + k) :: env) aenv with
          | some g, some h => some (Gate.seq g h)
          | _, _ => none) (some g0)
        = some (ks.foldl (fun a k => Gate.seq a (cell k)) g0) := by
    intro ks
    induction ks with
    | nil => intro g0; rfl
    | cons k ks ih => intro g0; simp only [List.foldl_cons, hbody k]; exact ih _
  exact step _ _

/-- The `forRangeDown` twin: a `foldl` over the reversed range, binding `k` directly (no `lo`). -/
theorem toGate_forRangeDown_foldl (env : VarEnv) (aenv : ArrEnv)
    (v : String) (hi : GExpr) (b : Circ) (cell : Nat → Gate)
    (hbody : ∀ k, b.toGate? ((v, k) :: env) aenv = some (cell k)) :
    (Circ.forRangeDown v hi b).toGate? env aenv
      = some (((List.range (hi.eval env aenv)).reverse).foldl
          (fun a k => Gate.seq a (cell k)) Gate.I) := by
  show ((List.range _).reverse).foldl _ (some Gate.I) = _
  have step : ∀ (ks : List Nat) (g0 : Gate),
      ks.foldl (fun acc k =>
          match acc, b.toGate? ((v, k) :: env) aenv with
          | some g, some h => some (Gate.seq g h)
          | _, _ => none) (some g0)
        = some (ks.foldl (fun a k => Gate.seq a (cell k)) g0) := by
    intro ks
    induction ks with
    | nil => intro g0; rfl
    | cons k ks ih => intro g0; simp only [List.foldl_cons, hbody k]; exact ih _
  exact step _ _

/-- The `forRangeH` twin: a `foldr`, so the association is head-first (`cell₀ ; (cell₁ ; … )`). -/
theorem toGate_forRangeH_foldr (env : VarEnv) (aenv : ArrEnv)
    (v : String) (lo hi : GExpr) (b : Circ) (cell : Nat → Gate)
    (hbody : ∀ k, b.toGate? ((v, lo.eval env aenv + k) :: env) aenv = some (cell k)) :
    (Circ.forRangeH v lo hi b).toGate? env aenv
      = some ((List.range (hi.eval env aenv - lo.eval env aenv)).foldr
          (fun k a => Gate.seq (cell k) a) Gate.I) := by
  show (List.range _).foldr _ (some Gate.I) = _
  have step : ∀ (ks : List Nat),
      ks.foldr (fun k acc =>
          match b.toGate? ((v, lo.eval env aenv + k) :: env) aenv, acc with
          | some g, some h => some (Gate.seq g h)
          | _, _ => none) (some Gate.I)
        = some (ks.foldr (fun k a => Gate.seq (cell k) a) Gate.I) := by
    intro ks
    induction ks with
    | nil => rfl
    | cons k ks ih => simp only [List.foldr_cons, ih, hbody k]
  exact step _

/-! The two `toBaseCom` loop twins live in `CircBaseComBridge` §1c, beside their `forRange`
sibling, because `CircBaseComBridge.lowerReady_sound` consumes them as well.
Referenced below as `CircBaseComBridge.toBaseCom_forRange{Down_foldl,H_foldr}`. -/

/-! ## §2b'''. The two match-free collapses, shared by all three loop arms

Both sides are match-free at this point, so each is three lines and the two differ only in
association. -/

/-- Accumulate-shape collapse — `forRange` and `forRangeDown`. -/
theorem foldl_collapse_free (dim off : Nat) (cellC : Nat → BaseCom dim) (cellG : Nat → Gate)
    (hcell : ∀ k, BaseCom.c_equiv (cellC k)
      (Com.embedU (Gate.toUCom dim (gateShift off (cellG k))))) :
    ∀ (ks : List Nat) (c0 : BaseCom dim) (g0 : Gate),
      BaseCom.c_equiv c0 (Com.embedU (Gate.toUCom dim (gateShift off g0))) →
      BaseCom.c_equiv (ks.foldl (fun a k => Com.useq a (cellC k)) c0)
        (Com.embedU (Gate.toUCom dim
          (gateShift off (ks.foldl (fun a k => Gate.seq a (cellG k)) g0)))) := by
  intro ks
  induction ks with
  | nil => intro c0 g0 h0; exact h0
  | cons k ks ih =>
      intro c0 g0 h0
      simp only [List.foldl_cons]
      exact ih _ _ ((BaseCom.c_useq_congr _ _ _ _ h0 (hcell k)).trans
        (BaseCom.c_equiv_useq_embedU_embedU _ _))

/-- Head-first collapse — `forRangeH`.  The `useq` is built on the left of the recursion, so the
congruence takes the cell first and the recursive result second. -/
theorem foldr_collapse_free (dim off : Nat) (cellC : Nat → BaseCom dim) (cellG : Nat → Gate)
    (hcell : ∀ k, BaseCom.c_equiv (cellC k)
      (Com.embedU (Gate.toUCom dim (gateShift off (cellG k))))) :
    ∀ (ks : List Nat) (c0 : BaseCom dim) (g0 : Gate),
      BaseCom.c_equiv c0 (Com.embedU (Gate.toUCom dim (gateShift off g0))) →
      BaseCom.c_equiv (ks.foldr (fun k a => Com.useq (cellC k) a) c0)
        (Com.embedU (Gate.toUCom dim
          (gateShift off (ks.foldr (fun k a => Gate.seq (cellG k) a) g0)))) := by
  intro ks
  induction ks with
  | nil => intro c0 g0 h0; exact h0
  | cons k ks ih =>
      intro c0 g0 h0
      simp only [List.foldr_cons]
      exact (BaseCom.c_useq_congr _ _ _ _ (hcell k) (ih _ _ h0)).trans
        (BaseCom.c_equiv_useq_embedU_embedU _ _)

/-! ## §2b''. The fragment always translates

Needed by the loop case below: the per-`k` cells must be known `some`, and at a loop that cannot be
read off the whole fold's hypothesis without inverting the fold.  Getting it upward from the
fragment instead is both easier and stronger. -/

/-- **Every straight-line reversible `Circ` translates to a `Gate`.** -/
theorem straightLine_translates (aenv : ArrEnv) :
    ∀ (c : Circ), straightLine c = true → ∀ (env : VarEnv), ∃ g, c.toGate? env aenv = some g := by
  intro c
  induction c with
  | skip => intro _ env; exact ⟨Gate.I, rfl⟩
  | X q => intro _ env; exact ⟨Gate.X (q.eval env aenv), rfl⟩
  | CX a b => intro _ env; exact ⟨Gate.CX (a.eval env aenv) (b.eval env aenv), rfl⟩
  | CCX a b c =>
      intro _ env
      exact ⟨Gate.CCX (a.eval env aenv) (b.eval env aenv) (c.eval env aenv), rfl⟩
  | seq a b iha ihb =>
      intro hfrag env
      have hf : straightLine a = true ∧ straightLine b = true := by
        have := hfrag; simp only [straightLine, Bool.and_eq_true] at this; exact this
      obtain ⟨ga, hga⟩ := iha hf.1 env
      obtain ⟨gb, hgb⟩ := ihb hf.2 env
      refine ⟨Gate.seq ga gb, ?_⟩
      show (match a.toGate? env aenv, b.toGate? env aenv with
            | some x, some y => some (Gate.seq x y) | _, _ => none) = _
      rw [hga, hgb]
  | ite p a b iha ihb =>
      intro hfrag env
      have hf : straightLine a = true ∧ straightLine b = true := by
        have := hfrag; simp only [straightLine, Bool.and_eq_true] at this; exact this
      show ∃ g, (if p.eval env aenv then a.toGate? env aenv else b.toGate? env aenv) = some g
      by_cases hp : p.eval env aenv
      · rw [ite_eq_left hp]; exact iha hf.1 env
      · rw [ite_eq_right hp]; exact ihb hf.2 env
  | forRange v lo hi b ih =>
      intro hfrag env
      have hfb : straightLine b = true := by
        have := hfrag; simp only [straightLine] at this; exact this
      show ∃ g, (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => match acc, b.toGate? ((v, lo.eval env aenv + k) :: env) aenv with
          | some g, some h => some (Gate.seq g h) | _, _ => none) (some Gate.I) = some g
      refine foldl_pair_some _ (fun a k => ?_)
        (List.range (hi.eval env aenv - lo.eval env aenv)) Gate.I
      obtain ⟨gk, hgk⟩ := ih hfb ((v, lo.eval env aenv + k) :: env)
      exact ⟨Gate.seq a gk, by rw [hgk]⟩
  | forRangeH v lo hi b ih =>
      intro hfrag env
      have hfb : straightLine b = true := by
        have := hfrag; simp only [straightLine] at this; exact this
      have hs : ∀ k, (b.toGate? ((v, lo.eval env aenv + k) :: env) aenv).isSome = true := by
        intro k
        obtain ⟨gk, hgk⟩ := ih hfb ((v, lo.eval env aenv + k) :: env)
        rw [hgk]; rfl
      exact ⟨_, toGate_forRangeH_foldr env aenv v lo hi b
        (fun k => (b.toGate? ((v, lo.eval env aenv + k) :: env) aenv).get (hs k))
        (fun k => (Option.some_get (hs k)).symm)⟩
  | forRangeDown v hi b ih =>
      intro hfrag env
      have hfb : straightLine b = true := by
        have := hfrag; simp only [straightLine] at this; exact this
      have hs : ∀ k, (b.toGate? ((v, k) :: env) aenv).isSome = true := by
        intro k
        obtain ⟨gk, hgk⟩ := ih hfb ((v, k) :: env)
        rw [hgk]; rfl
      exact ⟨_, toGate_forRangeDown_foldl env aenv v hi b
        (fun k => (b.toGate? ((v, k) :: env) aenv).get (hs k))
        (fun k => (Option.some_get (hs k)).symm)⟩
  | H _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | Rz _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | measure _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | cif _ _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | cifPar _ _ _ _ _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | prim _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | call _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | ctrl _ _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | embed _ _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])

/-! ## §2c. The fragment lowers

Needed by §3's `seq` case — `toBaseCom_seq` wants the halves' terms, not just their equivalences —
and independently useful: it is the totality fact for the fragment, and it is the hypothesis
`CircBaseComBridge.comReady_not_sound` shows `comReady` cannot supply. -/

/-- **A straight-line reversible `Circ` that translates also lowers.** -/
theorem straightLine_lowers (dim : Nat) (aenv : ArrEnv) :
    ∀ (c : Circ), straightLine c = true → ∀ (env : VarEnv) (off : Nat) (g : Gate),
      c.toGate? env aenv = some g → (c.toBaseCom aenv dim env off).isSome = true := by
  intro c
  induction c with
  | skip => intro _ _ _ _ _; rfl
  | X _ => intro _ _ _ _ _; rfl
  | CX _ _ => intro _ _ _ _ _; rfl
  | CCX _ _ _ => intro _ _ _ _ _; rfl
  | seq a b iha ihb =>
      intro hfrag env off g hg
      have hf : straightLine a = true ∧ straightLine b = true := by
        have := hfrag; simp only [straightLine, Bool.and_eq_true] at this; exact this
      obtain ⟨ga, gb, hga, hgb, _⟩ := toGate_seq_split env aenv a b g hg
      exact CircBaseComBridge.toBaseCom_seq_isSome dim aenv env off a b
        (iha hf.1 env off ga hga) (ihb hf.2 env off gb hgb)
  | ite p a b iha ihb =>
      intro hfrag env off g hg
      have hf : straightLine a = true ∧ straightLine b = true := by
        have := hfrag; simp only [straightLine, Bool.and_eq_true] at this; exact this
      have hgi : (if p.eval env aenv then a.toGate? env aenv else b.toGate? env aenv)
          = some g := hg
      have hlow : (Circ.ite p a b).toBaseCom aenv dim env off
          = (if p.eval env aenv then a.toBaseCom aenv dim env off
             else b.toBaseCom aenv dim env off) := rfl
      rw [hlow]
      by_cases hp : p.eval env aenv
      · rw [ite_eq_left hp]; rw [ite_eq_left hp] at hgi; exact iha hf.1 env off g hgi
      · rw [ite_eq_right hp]; rw [ite_eq_right hp] at hgi; exact ihb hf.2 env off g hgi
  | forRange v lo hi b ih =>
      intro hfrag env off _ _
      have hfb : straightLine b = true := by
        have := hfrag; simp only [straightLine] at this; exact this
      refine CircBaseComBridge.toBaseCom_forRange_isSome_of_body dim aenv env off v lo hi b
        (fun k => ?_)
      obtain ⟨gk, hgk⟩ := straightLine_translates aenv b hfb ((v, lo.eval env aenv + k) :: env)
      exact ih hfb _ off gk hgk
  | forRangeH v lo hi b ih =>
      intro hfrag env off _ _
      have hfb : straightLine b = true := by
        have := hfrag; simp only [straightLine] at this; exact this
      have hs : ∀ k, (b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).isSome
          = true := by
        intro k
        obtain ⟨gk, hgk⟩ := straightLine_translates aenv b hfb ((v, lo.eval env aenv + k) :: env)
        exact ih hfb ((v, lo.eval env aenv + k) :: env) off gk hgk
      rw [CircBaseComBridge.toBaseCom_forRangeH_foldr dim aenv env off v lo hi b
        (fun k => (b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).get (hs k))
        (fun k => (Option.some_get (hs k)).symm)]
      rfl
  | forRangeDown v hi b ih =>
      intro hfrag env off _ _
      have hfb : straightLine b = true := by
        have := hfrag; simp only [straightLine] at this; exact this
      have hs : ∀ k, (b.toBaseCom aenv dim ((v, k) :: env) off).isSome = true := by
        intro k
        obtain ⟨gk, hgk⟩ := straightLine_translates aenv b hfb ((v, k) :: env)
        exact ih hfb ((v, k) :: env) off gk hgk
      rw [CircBaseComBridge.toBaseCom_forRangeDown_foldl dim aenv env off v hi b
        (fun k => (b.toBaseCom aenv dim ((v, k) :: env) off).get (hs k))
        (fun k => (Option.some_get (hs k)).symm)]
      rfl
  | H _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | Rz _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | measure _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | cif _ _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | cifPar _ _ _ _ _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | prim _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | call _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | ctrl _ _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | embed _ _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])

/-! ## §3. The collapse

For a straight-line reversible `Circ`, the density image of `toBaseCom` is channel-equal to the
density image of the `Gate` the same term translates to — shifted by the same `off`.

The four leaves are `c_equiv_refl`: `toBaseCom`'s emitted `BaseUCom` and
`Gate.toUCom dim (gateShift off ·)` are the same term at `X`/`CX`/`CCX` (compare
`Circ.toBaseCom` in `FormalRV/Shor/Program/GateLangLower.lean` with `gateShift` in
`FormalRV/QParam/GateLang/CircAndGadgets.lean` and `Gate.toUCom` in
`FormalRV/Core/GateToUComDef.lean`).  All the work is in `seq`, and it is one application of the
repo's own merge identity. -/

/-- **`toBaseCom` of a straight-line reversible `Circ` collapses to one `embedU`.**

⇒ Any `Gate`-level theorem about GE2021's modular arithmetic becomes a `BaseCom`-level one by
`rw`. -/
theorem toBaseCom_c_equiv_embedU_toGate (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) :
    ∀ (c : Circ), straightLine c = true → ∀ (env : VarEnv) (off : Nat) (g : Gate),
      c.toGate? env aenv = some g →
      BaseCom.c_equiv ((c.toBaseCom aenv dim env off).getD Com.cskip)
        (Com.embedU (Gate.toUCom dim (gateShift off g))) := by
  intro c
  induction c with
  | skip =>
      intro _ env off g hg
      have hgI : g = Gate.I := by
        have : some Gate.I = some g := hg
        exact (Option.some.inj this).symm
      subst hgI
      exact cskip_c_equiv_embedU_ID 0 hd
  | X q =>
      intro _ env off g hg
      have hgX : g = Gate.X (q.eval env aenv) := (Option.some.inj hg).symm
      subst hgX
      exact BaseCom.c_equiv_refl _
  | CX a b =>
      intro _ env off g hg
      have hgc : g = Gate.CX (a.eval env aenv) (b.eval env aenv) := (Option.some.inj hg).symm
      subst hgc
      exact BaseCom.c_equiv_refl _
  | CCX a b c =>
      intro _ env off g hg
      have hgc : g = Gate.CCX (a.eval env aenv) (b.eval env aenv) (c.eval env aenv) :=
        (Option.some.inj hg).symm
      subst hgc
      exact BaseCom.c_equiv_refl _
  | seq a b iha ihb =>
      intro hfrag env off g hg
      have hfa : straightLine a = true := by
        have := hfrag; simp only [straightLine, Bool.and_eq_true] at this; exact this.1
      have hfb : straightLine b = true := by
        have := hfrag; simp only [straightLine, Bool.and_eq_true] at this; exact this.2
      obtain ⟨ga, gb, hga, hgb, hgsplit⟩ := toGate_seq_split env aenv a b g hg
      subst hgsplit
      -- both halves lower, since each is in the fragment and translates (§2c)
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp
        (straightLine_lowers dim aenv a hfa env off ga hga)
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp
        (straightLine_lowers dim aenv b hfb env off gb hgb)
      rw [CircBaseComBridge.toBaseCom_seq dim aenv env off a b x y hx hy]
      have hax : BaseCom.c_equiv x (Com.embedU (Gate.toUCom dim (gateShift off ga))) := by
        have := iha hfa env off ga hga; rwa [hx] at this
      have hby : BaseCom.c_equiv y (Com.embedU (Gate.toUCom dim (gateShift off gb))) := by
        have := ihb hfb env off gb hgb; rwa [hy] at this
      -- the merge identity is the whole content: `useq (embedU u₁) (embedU u₂) ⩮ embedU (u₁ ; u₂)`
      exact (BaseCom.c_useq_congr _ _ _ _ hax hby).trans
        (BaseCom.c_equiv_useq_embedU_embedU _ _)
  | ite p a b iha ihb =>
      intro hfrag env off g hg
      have hfa : straightLine a = true := by
        have := hfrag; simp only [straightLine, Bool.and_eq_true] at this; exact this.1
      have hfb : straightLine b = true := by
        have := hfrag; simp only [straightLine, Bool.and_eq_true] at this; exact this.2
      by_cases hp : p.eval env aenv
      · have hga : a.toGate? env aenv = some g := by
          have : (if p.eval env aenv then a.toGate? env aenv else b.toGate? env aenv) = some g := hg
          rwa [ite_eq_left hp] at this
        have hlow : (Circ.ite p a b).toBaseCom aenv dim env off = a.toBaseCom aenv dim env off := by
          show (if p.eval env aenv then a.toBaseCom aenv dim env off
                else b.toBaseCom aenv dim env off) = _
          rw [ite_eq_left hp]
        rw [hlow]
        exact iha hfa env off g hga
      · have hgb : b.toGate? env aenv = some g := by
          have : (if p.eval env aenv then a.toGate? env aenv else b.toGate? env aenv) = some g := hg
          rwa [ite_eq_right hp] at this
        have hlow : (Circ.ite p a b).toBaseCom aenv dim env off = b.toBaseCom aenv dim env off := by
          show (if p.eval env aenv then a.toBaseCom aenv dim env off
                else b.toBaseCom aenv dim env off) = _
          rw [ite_eq_right hp]
        rw [hlow]
        exact ihb hfb env off g hgb
  | forRange v lo hi b ih =>
      intro hfrag env off g hg
      have hfb : straightLine b = true := by
        have := hfrag; simp only [straightLine] at this; exact this
      have hsG : ∀ k, (b.toGate? ((v, lo.eval env aenv + k) :: env) aenv).isSome = true := by
        intro k
        obtain ⟨gk, hgk⟩ := straightLine_translates aenv b hfb ((v, lo.eval env aenv + k) :: env)
        rw [hgk]; rfl
      have hsC : ∀ k, (b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).isSome
          = true := by
        intro k
        obtain ⟨gk, hgk⟩ := straightLine_translates aenv b hfb ((v, lo.eval env aenv + k) :: env)
        exact straightLine_lowers dim aenv b hfb ((v, lo.eval env aenv + k) :: env) off gk hgk
      have hbodyG := fun k => (Option.some_get (hsG k)).symm
      have hbodyC := fun k => (Option.some_get (hsC k)).symm
      have hcell : ∀ k, BaseCom.c_equiv
          ((b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).get (hsC k))
          (Com.embedU (Gate.toUCom dim (gateShift off
            ((b.toGate? ((v, lo.eval env aenv + k) :: env) aenv).get (hsG k))))) := by
        intro k
        have := ih hfb ((v, lo.eval env aenv + k) :: env) off _ (hbodyG k)
        rwa [hbodyC k] at this
      rw [CircBaseComBridge.toBaseCom_forRange_foldl dim aenv env off v lo hi b _ hbodyC]
      have hgg := Option.some.inj
        (hg.symm.trans (toGate_forRange_foldl env aenv v lo hi b _ hbodyG))
      subst hgg
      exact foldl_collapse_free dim off _ _ hcell _ Com.cskip Gate.I
        (cskip_c_equiv_embedU_ID 0 hd)
  | forRangeH v lo hi b ih =>
      intro hfrag env off g hg
      have hfb : straightLine b = true := by
        have := hfrag; simp only [straightLine] at this; exact this
      have hsG : ∀ k, (b.toGate? ((v, lo.eval env aenv + k) :: env) aenv).isSome = true := by
        intro k
        obtain ⟨gk, hgk⟩ := straightLine_translates aenv b hfb ((v, lo.eval env aenv + k) :: env)
        rw [hgk]; rfl
      have hsC : ∀ k, (b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).isSome
          = true := by
        intro k
        obtain ⟨gk, hgk⟩ := straightLine_translates aenv b hfb ((v, lo.eval env aenv + k) :: env)
        exact straightLine_lowers dim aenv b hfb ((v, lo.eval env aenv + k) :: env) off gk hgk
      have hbodyG := fun k => (Option.some_get (hsG k)).symm
      have hbodyC := fun k => (Option.some_get (hsC k)).symm
      have hcell : ∀ k, BaseCom.c_equiv
          ((b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).get (hsC k))
          (Com.embedU (Gate.toUCom dim (gateShift off
            ((b.toGate? ((v, lo.eval env aenv + k) :: env) aenv).get (hsG k))))) := by
        intro k
        have := ih hfb ((v, lo.eval env aenv + k) :: env) off _ (hbodyG k)
        rwa [hbodyC k] at this
      rw [CircBaseComBridge.toBaseCom_forRangeH_foldr dim aenv env off v lo hi b _ hbodyC]
      have hgg := Option.some.inj
        (hg.symm.trans (toGate_forRangeH_foldr env aenv v lo hi b _ hbodyG))
      subst hgg
      exact foldr_collapse_free dim off _ _ hcell _ Com.cskip Gate.I
        (cskip_c_equiv_embedU_ID 0 hd)
  | forRangeDown v hi b ih =>
      intro hfrag env off g hg
      have hfb : straightLine b = true := by
        have := hfrag; simp only [straightLine] at this; exact this
      have hsG : ∀ k, (b.toGate? ((v, k) :: env) aenv).isSome = true := by
        intro k
        obtain ⟨gk, hgk⟩ := straightLine_translates aenv b hfb ((v, k) :: env)
        rw [hgk]; rfl
      have hsC : ∀ k, (b.toBaseCom aenv dim ((v, k) :: env) off).isSome = true := by
        intro k
        obtain ⟨gk, hgk⟩ := straightLine_translates aenv b hfb ((v, k) :: env)
        exact straightLine_lowers dim aenv b hfb ((v, k) :: env) off gk hgk
      have hbodyG := fun k => (Option.some_get (hsG k)).symm
      have hbodyC := fun k => (Option.some_get (hsC k)).symm
      have hcell : ∀ k, BaseCom.c_equiv
          ((b.toBaseCom aenv dim ((v, k) :: env) off).get (hsC k))
          (Com.embedU (Gate.toUCom dim (gateShift off
            ((b.toGate? ((v, k) :: env) aenv).get (hsG k))))) := by
        intro k
        have := ih hfb ((v, k) :: env) off _ (hbodyG k)
        rwa [hbodyC k] at this
      rw [CircBaseComBridge.toBaseCom_forRangeDown_foldl dim aenv env off v hi b _ hbodyC]
      have hgg := Option.some.inj
        (hg.symm.trans (toGate_forRangeDown_foldl env aenv v hi b _ hbodyG))
      subst hgg
      exact foldl_collapse_free dim off _ _ hcell _ Com.cskip Gate.I
        (cskip_c_equiv_embedU_ID 0 hd)
  | H _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | Rz _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | measure _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | cif _ _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | cifPar _ _ _ _ _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | prim _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | call _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | ctrl _ _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | embed _ _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])

/-- **The usable form — no hypothesis but membership of the fragment.**

§3 takes `toGate? = some g` because that is what an inductive proof needs.  A caller has a program
and a `rfl`, not a `g`: §2b'' supplies the `g`, so packaging the two is what every consumer actually
wants and it removes the only awkward hypothesis.

⇒ For any `Circ` in the fragment: it translates, and its density image collapses to one embedded
`Gate`. `toGate_forRange_foldl` characterises that `Gate` explicitly when a consumer needs the term
rather than its existence. -/
theorem straightLine_collapses (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (c : Circ)
    (hfrag : straightLine c = true) (env : VarEnv) (off : Nat) :
    ∃ g, c.toGate? env aenv = some g
      ∧ BaseCom.c_equiv ((c.toBaseCom aenv dim env off).getD Com.cskip)
          (Com.embedU (Gate.toUCom dim (gateShift off g))) := by
  obtain ⟨g, hg⟩ := straightLine_translates aenv c hfrag env
  exact ⟨g, hg, toBaseCom_c_equiv_embedU_toGate dim hd aenv c hfrag env off g hg⟩

/-! ## §4. Non-vacuity, and the limit

A collapse lemma for a fragment nobody's program lies in proves nothing.  §4 shows that the
fragment is inhabited and that the theorem fires on an instance.  `straightLine` accepts `forRange`
(`straightLine_accepts_all_three_loops`), so the fragment covers looped straight-line gadgets such
as `gidneyFirst`, `gidneyInterior`, `gidneyLast` and `powerProduct` (the last a doubly-nested
`forRange`); the join to one of them is a `rfl` anchor to `gidneyGadgets` plus a `decide`. -/

/-- The fragment is inhabited by real straight-line reversible circuits. -/
theorem straightLine_is_inhabited :
    straightLine (Circ.seq (Circ.X (.lit 0)) (Circ.CX (.lit 0) (.lit 1))) = true := by decide

/-- …and the collapse fires on one: a two-gate cascade's lowering is channel-equal to the single
embedded `Gate.seq`.  This is the shape every arithmetic gadget's leaf level has. -/
theorem collapse_fires (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    BaseCom.c_equiv
      (((Circ.seq (Circ.X (.lit 0)) (Circ.CX (.lit 0) (.lit 1))).toBaseCom aenv dim env off).getD
        Com.cskip)
      (Com.embedU (Gate.toUCom dim (gateShift off (Gate.seq (Gate.X 0) (Gate.CX 0 1))))) :=
  toBaseCom_c_equiv_embedU_toGate dim hd aenv _ (by decide) env off _ rfl

/-- **The loop is now in the fragment** — the shape every GE2021 arithmetic gadget has.

The previous version of this theorem recorded the opposite (`… = false`) as the module's honest
limit. The `forRange` arm closed it. -/
theorem straightLine_accepts_a_loop :
    straightLine (Circ.forRange "i" (.lit 0) (.lit 3) (Circ.CX (.lit 0) (.var "i"))) = true := by
  decide

/-- …and the collapse fires on a loop: a ∀-parameter CX cascade's lowering is channel-equal to one
embedded `Gate`.  This is the first statement on the density rail in this repo that is neither an
`isSome` nor at a numeral. -/
theorem collapse_fires_on_a_loop (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (env : VarEnv)
    (off : Nat) (hiE : GExpr) :
    ∃ g, (Circ.forRange "i" (.lit 0) hiE (Circ.CX (.lit 0) (.var "i"))).toGate? env aenv = some g
      ∧ BaseCom.c_equiv
          (((Circ.forRange "i" (.lit 0) hiE (Circ.CX (.lit 0) (.var "i"))).toBaseCom aenv dim env
            off).getD Com.cskip)
          (Com.embedU (Gate.toUCom dim (gateShift off g))) :=
  -- Going through `straightLine_collapses` derives the `toGate? = some g` witness rather than
  -- assuming it, which is what makes this a non-vacuity result.
  -- `rfl`, not `decide`: `straightLine` of a `forRange` never inspects the bound, so the free
  -- `hiE` is no obstacle — but `decide` needs a closed proposition and refuses.
  straightLine_collapses dim hd aenv _ rfl env off

/-- **The limit — and it is on the GE2021 path.**

`forRangeH`, `forRangeDown`, `embed`, `ctrl` and every non-reversible constructor remain out.  An
earlier version of this docstring said a survey had verified none of them was on Step 11's path;
**that was false for the two loop constructors** — see the module docstring.  `cuccaroMajChain` is a
`forRangeH` and `cuccaroUmaChainRev` a `forRangeDown`, both under `gRunwayAdd → cuccaroAdder`, and
`powerProductRelease` is a second `forRangeDown`.

So this theorem is not decoration: it is the machine-checked statement of exactly which shipped
gadgets the collapse cannot reach. -/
theorem straightLine_still_excludes :
    straightLine (Circ.embed (.lit 4) (Circ.X (.lit 0))) = false
    ∧ straightLine (Circ.H (.lit 0)) = false
    ∧ straightLine (Circ.ctrl (.lit 0) (Circ.X (.lit 1))) = false
    ∧ straightLine (Circ.call "g" [] MapExpr.idM) = false := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- **All three loop constructors are now in** — so the fragment reaches the shipped
carry-runway adder's two halves, `cuccaroMajChain` (a `forRangeH`) and `cuccaroUmaChainRev` (a
`forRangeDown`), and `powerProductRelease` (a second `forRangeDown`).

This replaces the earlier `straightLine_still_excludes` entries for the two, which recorded the gap
the module docstring describes. -/
theorem straightLine_accepts_all_three_loops :
    straightLine (Circ.forRange "i" (.lit 0) (.lit 3) (Circ.CX (.lit 0) (.var "i"))) = true
    ∧ straightLine (Circ.forRangeH "k" (.lit 0) (.var "n") (Circ.CX (.lit 0) (.var "k"))) = true
    ∧ straightLine (Circ.forRangeDown "k" (.var "n") (Circ.CX (.lit 0) (.var "k"))) = true := by
  refine ⟨by decide, rfl, rfl⟩

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine_is_inhabited
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.collapse_fires
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine_accepts_a_loop
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.collapse_fires_on_a_loop
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine_still_excludes
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.foldl_pair_some
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.toGate_forRange_foldl
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.toGate_forRangeDown_foldl
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.toGate_forRangeH_foldr
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.foldl_collapse_free
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.foldr_collapse_free
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine_accepts_all_three_loops
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine_translates
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.cskip_c_equiv_embedU_ID
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.toGate_seq_split
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.toBaseCom_c_equiv_embedU_toGate
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine_collapses

end FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment
