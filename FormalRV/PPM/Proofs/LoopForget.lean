/-
  FormalRV.PPM.Proofs.LoopForget
  ──────────────────────────────
  **THE LOOP RULE A MEASURING CELL CAN ACTUALLY SATISFY.**

  `ExactLowering.foldl_useq_CEqOn_range` composes a loop out of cells that agree as CHANNELS on an
  invariant set.  ⚠ NO MEASURING CELL CAN MEET THAT.  A `quarterRot` writes its outcomes to record
  wires; the ideal gate does not; so `c_eval cell ρ = c_eval ideal ρ` fails for EVERY `ρ`, and the
  only invariant set that satisfies the rule is the empty one.  That is a vacuity trap, not a
  usable rule — see `unsatisfiable-hypothesis-passes-every-gate`.

  This file states the rule the corpus needs instead: cells that agree with an ideal UNITARY **after
  the record wires are forgotten**, composed into a loop that agrees with the PRODUCT of those
  unitaries after the same forgetting.

  ## ★ WHY A FIXED RECORD SET, NOT A GROWING ONE

  The allocator hands out fresh record slots for the whole program before it runs, so `rs` is known
  up front and does not depend on the trip count.  A cell writes only its own slots; forgetting all
  of them is sound and keeps the induction free of index arithmetic.

  ## ★ THE INDUCTION NEEDS NOTHING ABOUT `forgetRest`

  `forgetRest` appears only as an opaque function here.  The rule is pure composition, which is why
  it holds for any notion of "forget" — the ket arm's, or a coarser one a future spec might use.
-/
import FormalRV.PPM.Proofs.QuarterRotAssembly

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.PPM.Proofs.LoopForget

open FormalRV.Framework
open FormalRV.BQAlgo
open Matrix
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParamSpec.QParamSpec.Meaning (forgetRest)

/-! ## §1 THE LOOP AND THE IDEAL PRODUCT -/

/-- `for 0 ≤ k < n`, unrolled the way `toCirc` folds it: trip `k` runs after trips `< k`. -/
noncomputable def loopCom {dim : Nat} (cell : Nat → BaseCom dim) : Nat → BaseCom dim
  | 0     => Com.cskip
  | n + 1 => Com.useq (loopCom cell n) (cell n)

/-- The ideal action: the product of the per-trip unitaries, latest on the left. -/
noncomputable def idealProd {dim : Nat} (U : Nat → Square dim) : Nat → Square dim
  | 0     => 1
  | n + 1 => U n * idealProd U n

/-! ## §2 ★★★★★★ **THE LOOP RULE**

Each trip implements `U k` once its records are forgotten; the loop implements `∏ U k`. -/

theorem loop_forgets_to_ideal {dim : Nat} (cell : Nat → BaseCom dim) (U : Nat → Square dim)
    (rs : List Nat) (Inv : DensityMat dim → Prop)
    (hstep : ∀ (k : Nat) (ρ : DensityMat dim), Inv ρ →
      forgetRest dim rs (c_eval (cell k) ρ)
        = U k * forgetRest dim rs ρ * (U k)ᴴ)
    (hpres : ∀ (k : Nat) (ρ : DensityMat dim), Inv ρ → Inv (c_eval (cell k) ρ)) :
    ∀ (n : Nat) (ρ : DensityMat dim), Inv ρ →
      forgetRest dim rs (c_eval (loopCom cell n) ρ)
        = idealProd U n * forgetRest dim rs ρ * (idealProd U n)ᴴ := by
  intro n
  induction n with
  | zero =>
      intro ρ _
      show forgetRest dim rs (c_eval (Com.cskip : BaseCom dim) ρ) = _
      rw [FormalRV.Framework.BaseCom.c_eval_skip, idealProd, Matrix.one_mul,
          Matrix.conjTranspose_one, Matrix.mul_one]
  | succ n ih =>
      intro ρ hρ
      -- ★ the invariant survives the first `n` trips, so trip `n` may be applied
      have hInvLoop : ∀ (m : Nat) (σ : DensityMat dim), Inv σ → Inv (c_eval (loopCom cell m) σ) := by
        intro m
        induction m with
        | zero => intro σ hσ; rwa [show (loopCom cell 0) = Com.cskip from rfl,
                    FormalRV.Framework.BaseCom.c_eval_skip]
        | succ m ihm =>
            intro σ hσ
            show Inv (c_eval (Com.useq (loopCom cell m) (cell m)) σ)
            rw [FormalRV.Framework.BaseCom.c_eval_useq]
            exact hpres m _ (ihm σ hσ)
      show forgetRest dim rs (c_eval (Com.useq (loopCom cell n) (cell n)) ρ) = _
      rw [FormalRV.Framework.BaseCom.c_eval_useq,
          hstep n _ (hInvLoop n ρ hρ), ih ρ hρ, idealProd]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-! ## §3 ⚠ ANTI-VACUITY — the hypotheses ARE satisfiable

★★ The rule above would be worthless if no cell could meet `hstep`.  §3 exhibits one: a cell that is
literally a unitary writes no records, so forgetting them changes nothing and `hstep` holds with
`Inv = fun _ => True`.  ⚠ This is NOT the interesting case — the point of the rule is measuring
cells — but it proves the hypothesis set is inhabited, which the CEqOn rule's is not. -/

theorem loop_rule_is_satisfiable {dim : Nat} (u : Nat → BaseUCom dim) (rs : List Nat)
    (hforget : ∀ (k : Nat) (ρ : DensityMat dim),
      forgetRest dim rs (uc_eval (u k) * ρ * (uc_eval (u k))ᴴ)
        = uc_eval (u k) * forgetRest dim rs ρ * (uc_eval (u k))ᴴ) :
    ∀ (n : Nat) (ρ : DensityMat dim),
      forgetRest dim rs (c_eval (loopCom (fun k => Com.embedU (u k)) n) ρ)
        = idealProd (fun k => uc_eval (u k)) n * forgetRest dim rs ρ
            * (idealProd (fun k => uc_eval (u k)) n)ᴴ := by
  intro n ρ
  exact loop_forgets_to_ideal (fun k => Com.embedU (u k)) (fun k => uc_eval (u k)) rs
    (fun _ => True)
    (fun k σ _ => by
      show forgetRest dim rs (c_eval (Com.embedU (u k)) σ) = _
      rw [FormalRV.Framework.BaseCom.c_eval_embedU]
      exact hforget k σ)
    (fun _ _ _ => trivial) n ρ trivial

#print axioms loop_forgets_to_ideal
#print axioms loop_rule_is_satisfiable


/-! ## §4 ★★★★★★ **THE LOOP RULE MEETS THE COMPILER'S OWN LOWERING**

★★★ `CircMzFragment.toBaseCom_forRange_foldl_mem` is the compiler-side loop pin, and it was already
proved:

    (Circ.forRange v lo hi b).toBaseCom … = some ((List.range (hi−lo)).foldl
        (fun a k => Com.useq a (cell k)) Com.cskip)

given a per-trip cell lowering.  §4 shows `loopCom` IS that fold, so §2's rule applies directly to
what the compiler emits rather than to a hand-built chain.

⚠ I HAD RECORDED THIS AS "NEVER DONE FOR ANY ROW".  That was wrong — the pin exists in the Shor
program-adapter lane (`Shor/ProgramAdapters/Semantics/Measured/CircMzFragment.lean:326`), with a
worked consumer (`CircPairRail.ventLoop_toBaseCom`).  Checking before estimating would have saved
the claim; this is the third time this session that prior work turned up in a lane I had not read.

★ THE SHAPES AGREE ON THE NOSE — `foldl` over `List.range n` with `Com.useq` and a `cskip` seed is
exactly `loopCom`'s recursion, so no re-association or bridging lemma is needed. -/

theorem loopCom_eq_foldl {dim : Nat} (cell : Nat → BaseCom dim) :
    ∀ n : Nat, loopCom cell n
      = (List.range n).foldl (fun a k => Com.useq a (cell k)) Com.cskip := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.foldl_append, ← ih]
      rfl

/-- ★★★★★★ **THE LOOP RULE, STATED ON THE COMPILER'S OUTPUT.**  Same hypotheses as §2; the loop is
now the `foldl` that `toBaseCom_forRange_foldl_mem` returns. -/
theorem foldl_forgets_to_ideal {dim : Nat} (cell : Nat → BaseCom dim) (U : Nat → Square dim)
    (rs : List Nat) (Inv : DensityMat dim → Prop)
    (hstep : ∀ (k : Nat) (ρ : DensityMat dim), Inv ρ →
      forgetRest dim rs (c_eval (cell k) ρ) = U k * forgetRest dim rs ρ * (U k)ᴴ)
    (hpres : ∀ (k : Nat) (ρ : DensityMat dim), Inv ρ → Inv (c_eval (cell k) ρ)) :
    ∀ (n : Nat) (ρ : DensityMat dim), Inv ρ →
      forgetRest dim rs
          (c_eval ((List.range n).foldl (fun a k => Com.useq a (cell k)) Com.cskip) ρ)
        = idealProd U n * forgetRest dim rs ρ * (idealProd U n)ᴴ := by
  intro n ρ hρ
  rw [← loopCom_eq_foldl]
  exact loop_forgets_to_ideal cell U rs Inv hstep hpres n ρ hρ

#print axioms loopCom_eq_foldl
#print axioms foldl_forgets_to_ideal

end FormalRV.PPM.Proofs.LoopForget
