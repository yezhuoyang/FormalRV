import FormalRV.QParamSpec.QParam.QParamFromProg
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpec.QParam.QParamMeaning
-- `GroverMcz` for `c_eval_embedU_pure`.
import FormalRV.Examples.Grover.Mcz
-- `Corpus.Rail` for §9d's driver (`specTriple_of_range_row`) and the `valN_*` evaluators.
import FormalRV.QParamSpec.Basis.Rail
import FormalRV.Arithmetic.Correctness

/-!
# Source spec of `PauliLoop.prog` proved

This module reads the `program` spec row of `FormalRV/Examples/PauliLoop/PauliLoop.prog`
(`loopReq`), pins its binders, `assumes` and `ensures` against the parse by `rfl`, and proves the
source triple `loop_correct` for `for 0≤i<n: X(i)` at a symbolic trip count. The basis action of the
loop is computed by `flip_fold_apply_lt` and `flip_fold_apply_ge` (bits below `n` flip, the rest
stay) and matched to the `ensures` value with `testBit_xor_mask`.
`FormalRV.Examples.PauliLoop.PPMSpecSat` uses the triple to discharge the `.qppm` obligation.

In the pinned `Assertion` literals `⟨ket, none, []⟩`, `none` is the `err` field (no `within` bound,
so the claim is exact) and `[]` is the list of classical conjuncts (no record is named).
-/

namespace FormalRV.Examples.PauliLoop

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
-- `c_eval` lives in `Framework.BaseCom`; §5's `show` names it explicitly to expose
--   `c_eval (useq a b) = c_eval b ∘ c_eval a`, which is the whole content of the sequence step.
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParamSpec.BasisRail


qparmspec_def loopReq from "FormalRV/Examples/PauliLoop/PauliLoop.prog" for "program"


theorem loop_binders : loopReq.binders = [("v", some ((SExpr.lit 2).pow (.var "n")))] := rfl


theorem loop_assumes :
    loopReq.assumes
      = some ⟨.w (.ketE (SExpr.var "v") (Band.range Space.q (SExpr.lit 0) (SExpr.var "n"))), none,
      []⟩ := rfl


theorem loop_ensures :
    loopReq.ensures
      = some ⟨.w (.ketE ((SExpr.var "v").xor ((SExpr.lit 2).pow (.var "n") |>.sub (.lit 1)))
                        (Band.range Space.q (SExpr.lit 0) (SExpr.var "n"))), none, []⟩ := rfl


/-- **The fold leaves a wire at or above `N` alone** — trip `k` touches only wire `k`. -/
theorem flip_fold_apply_ge : ∀ (N : Nat) (f : BasisFn) (w : Nat), N ≤ w →
    ((List.range N).foldl (fun g k => update g k (!g k)) f) w = f w := by
  intro N
  induction N with
  | zero => intro f w _; rfl
  | succ M ih =>
      intro f w hw
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [update, ite_eq_right (by omega : ¬ (w = M))]
      exact ih f w (by omega)

/-- **And it flips every wire below `N`, exactly once.**  The `w = M` case is where
`flip_fold_apply_ge` is needed: the last trip flips the value the first `M` trips left there, and
they left it untouched precisely because `M ≤ M`. -/

theorem flip_fold_apply_lt : ∀ (N : Nat) (f : BasisFn) (w : Nat), w < N →
    ((List.range N).foldl (fun g k => update g k (!g k)) f) w = !(f w) := by
  intro N
  induction N with
  | zero => intro _ w hw; omega
  | succ M ih =>
      intro f w hw
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hwM : w = M
      · subst hwM
        -- `subst` renames `M` to `w`; the last trip flips what the first `w` trips left, and
        --   they left it alone by `flip_fold_apply_ge` at `w ≤ w`.
        simp [update, flip_fold_apply_ge w f w (le_refl w)]
      · simp only [update, ite_eq_right hwM]
        exact ih f w (by omega)


/-- **Bit `w` of `j ⊕ (2^N - 1)` is the flip of bit `w` of `j`, below `N`.**  The whole
arithmetic content of the row. -/
theorem testBit_xor_mask (N j w : Nat) (hw : w < N) :
    Nat.testBit (j ^^^ (2 ^ N - 1)) w = !(Nat.testBit j w) := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hw]
  cases Nat.testBit j w <;> rfl

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Arithmetic Matrix in
/-- **`PauliLoop`'s program satisfies its file's spec, at a symbolic trip count.**

Stated over the `Com`-level fold, exactly as `FormalRV.Examples.MeasAdder.finalCxCascade_correct`
is: that is the form `Circ.toBaseCom`'s `forRange` arm produces, and `Rail.toBaseCom_unrollAsc` is
what connects the two when a caller needs the `Circ` side. -/

-- `de` is explicit.  It was written `loopDefs` and `autoImplicit` silently bound it as a
--   Variable — the theorem was true (and stronger: the `ensures` cites no `define`, so no `DefEnv`
--   can change it) but the name read as a real table that did not exist.
theorem loop_correct (de : DefEnv) (F : Nat) (c : Ctx) (dim N : Nat)
    (hNc : c.lookupVar "n" = (N : ℂ)) (hdim : N ≤ dim) :
    specTriple loopReq de F c dim
      ((List.range N).foldl
        (fun acc k => Com.useq acc (Com.embedU (BaseUCom.X k))) Com.cskip) := by
  -- `n` is a program parameter, not a spec binder: it survives `withVar "v"` untouched.
  have hvn : ∀ (j : Nat), SExpr.evalF de F (c.withVar "v" (j : ℂ)) (SExpr.var "n")
      = ((N : Nat) : ℂ) :=
    fun j => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hNc)
  refine specTriple_of_range_row _ _ _ _ _ _ "v" _ _ _ N (fun j => j ^^^ (2 ^ N - 1))
    loop_binders loop_assumes loop_ensures (fun j => hvn j) (fun j => ?_) hdim (fun j => ?_)
  · -- the `ensures` value: `v ⊕ (2^n - 1)` at `v := j`
    refine valN_xor _ _ _ _ _ j (2 ^ N - 1)
      (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])) ?_
    exact valN_sub _ _ _ _ _ (2 ^ N) 1
      (valN_pow _ _ _ _ _ 2 N (evalF_lit_any _ _ _ _) (hvn j)) (evalF_lit_any _ _ _ _)
      (Nat.one_le_two_pow)
  · -- the channel: each trip flips its own wire; the fold flips every wire below `N`
    have hloop := c_eval_loop_basis (dim := dim)
      (fun k => Com.embedU (BaseUCom.X k))
      (fun k g => update g k (!g k))
      (List.range N)
      (fun k hk g => c_eval_x_basis dim k (by have := List.mem_range.mp hk; omega) g)
      (writeBits (List.range N) j (fun _ => false))
    refine hloop.trans (congrArg (pureOf dim) ?_)
    -- both sides agree wire by wire
    funext w
    by_cases hw : w < N
    · rw [flip_fold_apply_lt N _ w hw, writeBits_range, writeBits_range, ite_eq_left hw,
        ite_eq_left hw, testBit_xor_mask N j w hw]
    · rw [flip_fold_apply_ge N _ w (by omega), writeBits_range, writeBits_range,
          ite_eq_right hw, ite_eq_right hw]

end FormalRV.Examples.PauliLoop
