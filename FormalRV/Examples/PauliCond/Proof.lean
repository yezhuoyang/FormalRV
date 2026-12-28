import FormalRV.QParamSpec.QParam.QParamFromProg
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpec.QParam.QParamMeaning
-- Basis-state semantics of the `andChain` and `mcz` gadgets.
import FormalRV.Examples.Grover.Mcz
-- `specTriple_of_range_row` and the `valN_*` evaluators.
import FormalRV.QParamSpec.Basis.Rail
import FormalRV.Arithmetic.Correctness

/-!
# Source spec of `PauliCond.prog` proved

This module reads the `program` spec row of `FormalRV/Examples/PauliCond/PauliCond.prog`
(`condReq`), pins its binders, `requires`, `assumes` and `ensures` against the parse by `rfl`, and
proves the source triple `cond_correct` for `for 0≤i<n: if bit(cst,i): X(i)`, where the `if` is
decided at elaboration. The basis action of the loop is computed by `condflip_lt` and `condflip_ge`,
`constLoad_row` proves the row for any spec block of this shape, and `cond_pre_is_satisfiable`
exhibits a witness. `FormalRV.Examples.PauliCond.PPMSpecSat` uses the triple to discharge the
`.qppm` obligation, and `FormalRV.Examples.PauliCall.Proof` reuses `constLoad_row` for the
gadget-call rung.

The `.qppm` obligation takes the source triple as a hypothesis at each admitted point
(`ppmSpecSat_of_denote_cEquiv`, `ppmSpecSat_of_resourceLocal`); proving it here means the obligation
rests on no assumed `.prog` spec. The `none` in each pinned `Assertion` is its `err` field: every
block is an exact claim, with no `within` bound.
-/

namespace FormalRV.Examples.PauliCond

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
-- `c_eval` lives in `Framework.BaseCom`; §5's `show` names it explicitly to expose
--   `c_eval (useq a b) = c_eval b ∘ c_eval a`, which is the whole content of the sequence step.
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParamSpec.BasisRail

qparmspec_def condReq from "FormalRV/Examples/PauliCond/PauliCond.prog" for "program"

theorem cond_binders : condReq.binders = [("v", some ((SExpr.lit 2).pow (.var "n")))] := rfl

theorem cond_requires :
    condReq.requires
      = SProp'.and (.cmp .lt (.lit 0) (.var "n"))
          (SProp'.and (.cmp .le (.var "n") (.var "dim"))
            (.cmp .lt (.var "cst") ((SExpr.lit 2).pow (.var "n")))) := rfl

theorem cond_assumes :
    condReq.assumes
      = some ⟨.w (.ketE (SExpr.var "v") (Band.range Space.q (SExpr.lit 0) (SExpr.var "n"))), none,
      []⟩ := rfl

theorem cond_ensures :
    condReq.ensures
      = some ⟨.w (.ketE ((SExpr.var "v").xor (SExpr.var "cst"))
                        (Band.range Space.q (SExpr.lit 0) (SExpr.var "n"))), none, []⟩ := rfl

/-- the per-trip basis action: flip wire `k` exactly when bit `k` of the constant is set. -/
abbrev condAct (CST : Nat) : Nat → BasisFn → BasisFn :=
  fun k g => if Nat.testBit CST k then update g k (!g k) else g

/-- **A wire at or above `N` is untouched** — trip `k` names only wire `k`, in either arm. -/
theorem condflip_ge (CST : Nat) : ∀ (N : Nat) (f : BasisFn) (w : Nat), N ≤ w →
    ((List.range N).foldl (fun g k => condAct CST k g) f) w = f w := by
  intro N
  induction N with
  | zero => intro f w _; rfl
  | succ M ih =>
      intro f w hw
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [condAct]
      by_cases hb : Nat.testBit CST M
      · rw [ite_eq_left hb]
        simp only [update, ite_eq_right (by omega : ¬ (w = M))]
        exact ih f w (by omega)
      · rw [ite_eq_right hb]
        exact ih f w (by omega)

/-- **And a wire below `N` is XOR'd with its own constant bit.**  The `w = M` case needs
`condflip_ge` at `w ≤ w`: the last trip acts on what the first `w` trips left there, and they left
it alone precisely because they only name wires below `w`. -/

theorem condflip_lt (CST : Nat) : ∀ (N : Nat) (f : BasisFn) (w : Nat), w < N →
    ((List.range N).foldl (fun g k => condAct CST k g) f) w
      = xor (f w) (Nat.testBit CST w) := by
  intro N
  induction N with
  | zero => intro _ w hw; omega
  | succ M ih =>
      intro f w hw
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [condAct]
      by_cases hwM : w = M
      · subst hwM
        by_cases hb : Nat.testBit CST w
        · rw [ite_eq_left hb]
          simp only [update]
          rw [condflip_ge CST w f w (le_refl w), hb]
          cases f w <;> rfl
        · rw [ite_eq_right hb]
          rw [condflip_ge CST w f w (le_refl w)]
          simp [hb]
      · by_cases hb : Nat.testBit CST M
        · rw [ite_eq_left hb]
          simp only [update, ite_eq_right hwM]
          exact ih f w (by omega)
        · rw [ite_eq_right hb]
          exact ih f w (by omega)

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Arithmetic Matrix in
open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Arithmetic Matrix in
/-- **The constant-load row, proved once — A caller cites it, it does not re-derive it.**

This is what a gadget spec is for.  `PauliCond`'s program, `PauliCall`'s `loadConst`
gadget and `94`'s program are three blocks about one semantic fact: a band-load that flips exactly
the wires whose bit is set in a constant.  Proving each separately re-derives the adder every time
somebody calls one — precisely what a contract exists to avoid.

The block is a parameter, and so are its three names: binder `xv`, width `wv`, constant `kv`.
A caller supplies its own names and its own two value facts and gets its own row.  That is a gadget
contract instantiated at a call site, in the only vocabulary this layer has — the block's
denotations.

The circuit is shared too, deliberately: `93`'s program is `94`'s gadget body, so the fold is
literally the same `Com`.  Were it not, this would be the wrong abstraction and the rows would have
to differ. -/

theorem constLoad_row (b : SpecBlock) (de : DefEnv) (F : Nat) (c : Ctx) (dim W K : Nat)
    (xv wv kv : String)
    (hB : b.binders = [(xv, some ((SExpr.lit 2).pow (.var wv)))])
    (hA : b.assumes = some ⟨.w (.ketE (.var xv) (.range .q (.lit 0) (.var wv))), none, []⟩)
    (hE : b.ensures
        = some ⟨.w (.ketE ((SExpr.var xv).xor (.var kv)) (.range .q (.lit 0) (.var wv))), none, []⟩)
    (hWv : ∀ j : Nat, SExpr.evalF de F (c.withVar xv (j : ℂ)) (SExpr.var wv) = ((W : Nat) : ℂ))
    (hKv : ∀ j : Nat, SExpr.evalF de F (c.withVar xv (j : ℂ)) (SExpr.var kv) = ((K : Nat) : ℂ))
    (hdim : W ≤ dim) :
    specTriple b de F c dim
      ((List.range W).foldl (fun acc i => Com.useq acc
        (if Nat.testBit K i then Com.embedU (BaseUCom.X i) else Com.cskip)) Com.cskip) := by
  have hxv : ∀ j : Nat, SExpr.evalF de F (c.withVar xv (j : ℂ)) (SExpr.var xv) = ((j : Nat) : ℂ) :=
    fun j => valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])
  refine specTriple_of_range_row _ _ _ _ _ _ xv _ _ _ W (fun j => Nat.xor j K)
    hB hA hE (fun j => hWv j) (fun j => ?_) hdim (fun j => ?_)
  · exact valN_xor _ _ _ _ _ j K (hxv j) (hKv j)
  · have hloop := c_eval_loop_basis (dim := dim)
      (fun i => if Nat.testBit K i then Com.embedU (BaseUCom.X i) else Com.cskip)
      (condAct K) (List.range W)
      (fun i hi g => by
        have hid : i < dim := by have := List.mem_range.mp hi; omega
        by_cases hb : Nat.testBit K i
        · simp only [ite_eq_left hb, condAct]; exact c_eval_x_basis dim i hid g
        · simp only [ite_eq_right hb, condAct]; exact c_eval_cskip_pure g)
      (writeBits (List.range W) j (fun _ => false))
    refine hloop.trans (congrArg (pureOf dim) ?_)
    funext w
    by_cases hw : w < W
    -- the `ensures` value arrives as a beta-redex `((fun j => j.xor K) j)`, so `rw` cannot match
    --   `Nat.testBit_xor` against it; `simp` beta-reduces first.
    · rw [condflip_lt K W _ w hw, writeBits_range, writeBits_range, ite_eq_left hw, ite_eq_left hw]
      exact (Nat.testBit_xor j K w).symm
    · rw [condflip_ge K W _ w (by omega), writeBits_range, writeBits_range, ite_eq_right hw,
        ite_eq_right hw]

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Arithmetic Matrix in
/-- **`PauliCond`'s program satisfies its file's spec**, at a symbolic trip count and a
symbolic constant — so neither the loop bound nor the conditional is instantiated away.

It is stated over the `Com`-level fold that the `forRange` arm of `Circ.toBaseCom` produces;
`Rail.toBaseCom_unrollAsc` connects the two. The `ensures` calls no `define`, so the row holds for
every `DefEnv`. -/

theorem cond_correct (de : DefEnv) (F : Nat) (c : Ctx) (dim N CST : Nat)
    (hNc : c.lookupVar "n" = (N : ℂ)) (hCc : c.lookupVar "cst" = (CST : ℂ))
    (hdim : N ≤ dim) :
    specTriple condReq de F c dim
      ((List.range N).foldl
        (fun acc k => Com.useq acc
          (if Nat.testBit CST k then Com.embedU (BaseUCom.X k) else Com.cskip)) Com.cskip) :=
  -- An instance of the general row for loading a constant.
  constLoad_row _ de F c dim N CST "v" "n" "cst"
    cond_binders cond_assumes cond_ensures
    (fun j => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hNc))
    (fun j => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hCc)) hdim
/-- **The precondition is satisfiable**, at `n = 2`, `cst = 2`: bit 0 is clear and bit 1 is set, so
both arms of the conditional occur. -/

theorem cond_pre_is_satisfiable (de : DefEnv) (fuel : Nat) :
    condReq.pre de fuel
      { vars := ("dim", ((2 : ℕ) : ℂ)) :: [("n", ((2 : ℕ) : ℂ)), ("cst", ((2 : ℕ) : ℂ))] } := by
  unfold SpecBlock.pre
  rw [cond_binders]
  intro jv hjv
  show SProp'.holds de fuel _ condReq.requires
  rw [cond_requires]
  -- The third conjunct `cst < 2^n` needs a `norm_num` chaser.  `simp` reduces it to
  --   `2 < ⌊(2^2).re⌋` — a ℂ-valued power projected back to ℤ — which it will not evaluate.
  --   `pauli`/`seq` never met this because their `requires` carries no `pow`.
  simp [SProp'.holds, SExpr.evalF, Ctx.withVar, Ctx.lookupVar, toI]
  norm_num

end FormalRV.Examples.PauliCond
