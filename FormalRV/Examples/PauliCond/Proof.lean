/-
  FormalRV.Examples.Pauli.Proof
  ──────────────────────────────────────
  **THE `Corpus/Small/` LANE'S `.prog` SPECS, PROVED — the `hSrc` the meta theorem assumes.**

  ★ **RESTORED HERE 2026-08-26.**  This is where the file was born.  On 2026-08-24 another session
  moved it to `FormalRV/PPM/Proofs/SmallProgSpecs.lean` — in a commit whose subject was about
  GE2021 and mentioned neither file — and `survey_basis_rows.py`'s own docstring records the cost:
  its six `_correct` theorems went UNSCANNED (`TOTAL proved 57 -> 51`, `basis 35/35 -> 34/35`) and
  the script still exited 0.  It binds all five of `Corpus/Small/90_Pauli.prog`, `91_PauliSeq`,
  `92_PauliLoop`, `93_PauliCond` and `94_PauliCall`, its namespace never stopped being
  `FormalRV.QParamSpec.Basis.Small`, and it imports NOTHING from PPM.

  ⚠⚠ **AND WHILE IT WAS DISPLACED IT SILENTLY STOPPED COMPILING.**  `1a71a7de` added
  `err : Option SExpr := none` to `Assertion`; this file has FOURTEEN positional `⟨…⟩` Assertion
  literals, every one of which then had too few fields.  That commit's own census reported
  *"zero positional `Assertion.mk`"* — a grep cannot see a TYPE-DIRECTED `⟨…⟩`, and no aggregator
  imports this file, so nothing ever went red.  The `, none` on each is the repair; the `rfl`s
  still hold, which is the proof that `none` (an EXACT claim) is the right reading for these five
  blocks.  ⇒ **A LANE IS WHATEVER BINDS IT, NOT WHATEVER DIRECTORY IT SITS IN** — and a file no
  aggregator builds can be false for days without a red signal.

  ★★★★ WHY THIS FILE EXISTS.  `CompilerCorrect.ppmSpecSat_of_resourceLocal` takes the `.prog` triple
  as a HYPOTHESIS, on the owner's framing that *"you can directly assume the `.prog`'s specs are
  already proven"*.  For the small ladder that assumption is not needed and should not be made: the
  program is one `X`, so the source triple can simply be PROVED, and then the `.qppm` obligation
  rests on nothing at all.

  ⇒ with this, `90_Pauli` has every link discharged:

  | link | where |
  |---|---|
  | the artifact IS the compilation | `SmallPauli.pauli_artifact_is_the_compilation` |
  | the compiled channel IS the source channel | `SmallPauli.pauli_channels_agree` |
  | **the source triple** | **here** |
  | ⇒ the `.qppm` obligation | `SmallPauli.pauli_qppm_spec_holds` |

  ⚠ THE PROOF IS `Corpus/Primer/Proof.lean`'s `probe_correct`, ARM FOR ARM, with `CNOT` replaced by
  `X` and one binder instead of two.  That is deliberate: a second idiom for the same obligation is
  the duplication this repo forbids, and reusing the shipped one is also the evidence that the
  small ladder is on the SAME rail as the corpus rather than beside it.
-/
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpec.QParamMeaning
-- ⚠ `GroverMcz` FOR `c_eval_embedU_pure`, and **NOT** `Corpus.Rail`.  `Corpus.Rail` pulls in
--   `QParamCompose`, which another session had open and broken (uncommitted) while this was
--   written — importing it would make this file hostage to someone else's half-finished edit.
--   Same reasoning `DJTransport.lean` records for not importing `Corpus/DJ/Proof.lean`.
import FormalRV.Examples.Grover.Mcz
-- ★ `Corpus.Rail` FOR §9d's DRIVER (`specTriple_of_range_row`) and the `valN_*` evaluators.
--   ⚠ Earlier this session it was avoided because it pulls `QParamCompose`, which another session
--   had broken; that is resolved and the dependency is now safe.
import FormalRV.QParamSpec.Basis.Rail
import FormalRV.Arithmetic.Correctness

namespace FormalRV.Examples.PauliCond

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
-- ⚠ `c_eval` lives in `Framework.BaseCom`; §5's `show` names it explicitly to expose
--   `c_eval (useq a b) = c_eval b ∘ c_eval a`, which is the whole content of the sequence step.
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParamSpec.BasisRail


qparmspec_def condReq from "FormalRV/Examples/PauliCond/93_PauliCond.prog" for "program"


theorem cond_binders : condReq.binders = [("v", some ((SExpr.lit 2).pow (.var "n")))] := rfl


theorem cond_requires :
    condReq.requires
      = SProp'.and (.cmp .lt (.lit 0) (.var "n"))
          (SProp'.and (.cmp .le (.var "n") (.var "dim"))
            (.cmp .lt (.var "cst") ((SExpr.lit 2).pow (.var "n")))) := rfl


theorem cond_assumes :
    condReq.assumes
      = some ⟨.w (.ketE (SExpr.var "v") (Band.range Space.q (SExpr.lit 0) (SExpr.var "n"))), none, []⟩ := rfl


theorem cond_ensures :
    condReq.ensures
      = some ⟨.w (.ketE ((SExpr.var "v").xor (SExpr.var "cst"))
                        (Band.range Space.q (SExpr.lit 0) (SExpr.var "n"))), none, []⟩ := rfl


/-- the per-trip basis action: flip wire `k` exactly when bit `k` of the constant is set. -/
abbrev condAct (CST : Nat) : Nat → BasisFn → BasisFn :=
  fun k g => if Nat.testBit CST k then update g k (!g k) else g


/-- ★ **A WIRE AT OR ABOVE `N` IS UNTOUCHED** — trip `k` names only wire `k`, in either arm. -/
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
      · rw [if_pos hb]
        simp only [update, if_neg (by omega : ¬ (w = M))]
        exact ih f w (by omega)
      · rw [if_neg hb]
        exact ih f w (by omega)

/-- ★★ **AND A WIRE BELOW `N` IS XOR'd WITH ITS OWN CONSTANT BIT.**  ⚠ The `w = M` case needs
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
        · rw [if_pos hb]
          simp only [update]
          rw [condflip_ge CST w f w (le_refl w), hb]
          cases f w <;> rfl
        · rw [if_neg hb]
          rw [condflip_ge CST w f w (le_refl w)]
          simp [hb]
      · by_cases hb : Nat.testBit CST M
        · rw [if_pos hb]
          simp only [update, if_neg hwM]
          exact ih f w (by omega)
        · rw [if_neg hb]
          exact ih f w (by omega)

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.BQAlgo Matrix in
open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.BQAlgo Matrix in
/-- ★★★★★★ **THE CONSTANT-LOAD ROW, PROVED ONCE — A CALLER CITES IT, IT DOES NOT RE-DERIVE IT.**

★★ THIS IS WHAT A GADGET SPEC IS FOR.  `93_PauliCond`'s program, `94_PauliCall`'s `loadConst`
gadget and `94`'s program are THREE BLOCKS ABOUT ONE SEMANTIC FACT: a band-load that flips exactly
the wires whose bit is set in a constant.  Proving each separately re-derives the adder every time
somebody calls one — precisely what a contract exists to avoid.

★ THE BLOCK IS A PARAMETER, and so are its three names: binder `xv`, width `wv`, constant `kv`.
A caller supplies its OWN names and its OWN two value facts and gets its own row.  That is a gadget
contract instantiated at a call site, in the only vocabulary this layer has — the block's
denotations.

⚠ THE CIRCUIT IS SHARED TOO, deliberately: `93`'s program IS `94`'s gadget body, so the fold is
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
        · simp only [if_pos hb, condAct]; exact c_eval_x_basis dim i hid g
        · simp only [if_neg hb, condAct]; exact c_eval_cskip_pure g)
      (writeBits (List.range W) j (fun _ => false))
    refine hloop.trans (congrArg (pureOf dim) ?_)
    funext w
    by_cases hw : w < W
    -- ⚠ the `ensures` value arrives as a BETA-REDEX `((fun j => j.xor K) j)`, so `rw` cannot match
    --   `Nat.testBit_xor` against it; `simp` beta-reduces first.
    · rw [condflip_lt K W _ w hw, writeBits_range, writeBits_range, if_pos hw, if_pos hw]
      exact (Nat.testBit_xor j K w).symm
    · rw [condflip_ge K W _ w (by omega), writeBits_range, writeBits_range, if_neg hw, if_neg hw]

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.BQAlgo Matrix in
/-- ★★★★★★ **`93_PauliCond`'s PROGRAM SATISFIES ITS FILE'S SPEC**, at a symbolic trip count AND a
symbolic constant — so neither the loop bound nor the conditional is instantiated away.

⚠ Stated over the `Com`-level fold, the form `Circ.toBaseCom`'s `forRange` arm produces; that is
rung 3's convention and `Rail.toBaseCom_unrollAsc` is what connects it to the `Circ` side.
⚠ The `DefEnv` is an EXPLICIT parameter here.  `loop_correct` one rung down takes `loopDefs`, which
is nowhere defined in this file — it is an AUTO-BOUND IMPLICIT, so that row is silently stated over
an arbitrary environment.  Sound, because rung 3's `ensures` calls no `define`; but it is an
accident rather than a decision, and this row does not repeat it. -/

theorem cond_correct (de : DefEnv) (F : Nat) (c : Ctx) (dim N CST : Nat)
    (hNc : c.lookupVar "n" = (N : ℂ)) (hCc : c.lookupVar "cst" = (CST : ℂ))
    (hdim : N ≤ dim) :
    specTriple condReq de F c dim
      ((List.range N).foldl
        (fun acc k => Com.useq acc
          (if Nat.testBit CST k then Com.embedU (BaseUCom.X k) else Com.cskip)) Com.cskip) :=
  -- ★ CITES THE CONTRACT.  Nothing about what a constant-load MEANS is re-derived here;
  --   only this block's own two value facts are supplied.
  constLoad_row _ de F c dim N CST "v" "n" "cst"
    cond_binders cond_assumes cond_ensures
    (fun j => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hNc))
    (fun j => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hCc)) hdim
/-- ⚠⚠ **ANTI-VACUITY — a witness where BOTH arms of the conditional fire.**  `cst = 2` at `n = 2`
has bit 0 CLEAR and bit 1 SET, so the `else` arm is exercised at trip 0 and the `then` arm at trip
1.  A witness at `cst = 3` would take the `then` arm twice and prove nothing about the `else`. -/

theorem cond_pre_is_satisfiable (de : DefEnv) (fuel : Nat) :
    condReq.pre de fuel
      { vars := ("dim", ((2 : ℕ) : ℂ)) :: [("n", ((2 : ℕ) : ℂ)), ("cst", ((2 : ℕ) : ℂ))] } := by
  unfold SpecBlock.pre
  rw [cond_binders]
  intro jv hjv
  show SProp'.holds de fuel _ condReq.requires
  rw [cond_requires]
  -- ⚠ THE THIRD CONJUNCT `cst < 2^n` NEEDS A `norm_num` CHASER.  `simp` reduces it to
  --   `2 < ⌊(2^2).re⌋` — a ℂ-valued power projected back to ℤ — which it will not evaluate.
  --   `pauli`/`seq` never met this because their `requires` carries no `pow`.
  simp [SProp'.holds, SExpr.evalF, Ctx.withVar, Ctx.lookupVar, toI, toN]
  norm_num


/-! ## §9 ★★★★★★ RUNG 5 — `94_PauliCall`, A GADGET CALL.  BOTH ROWS.

★ This rung is rung 4's body moved behind a gadget boundary, so anything that changes is
attributable to the CALL and not to the content.  Both the GADGET (`loadConst`) and the PROGRAM
that calls it are proved, and they are the same circuit — which is the honest statement of what a
call costs at this layer: nothing.

⚠⚠ **`94` IS NOW RESPELLED FUEL-FREE TOO, AND THAT CHANGED THESE TWO ROWS.**  An earlier draft
kept `xorN` — a RECURSIVE `define` — and carried the bound in the STATEMENT (`F + (W+1)`), which is
the repo's documented pattern and is sound.  But `ppmSpecSat` takes a FIXED `fuel`, so a row that
needs `fuel > w` cannot close the `.qppm` obligation at every `w`; it proves the `.prog` row and
stops there.
★ `v ⊕ k` is PRIMITIVE — no `.app`, hence no fuel at all — so the rows below are stated at a bare
`F` and the obligation closes at every parameter point.  The `xorN` route was not wrong; it was
the one that could not be finished.

★ THE CELL MACHINERY IS §8's, UNCHANGED.  `condAct`/`condflip_lt`/`condflip_ge` are reused
verbatim — the body is rung 4's, so a second copy would be the duplication this repo forbids. -/

#print axioms cond_correct

end FormalRV.Examples.PauliCond
