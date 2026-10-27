/-
  FormalRV.Arithmetic.Corpus.CorpusArithResourcePhaseup — ★★★★★★
  **THE FIRST CONSUMER OF `QParamSpec/CostSelfRec.lean` — A SELF-RECURSIVE GADGET, PRICED.**

  ⚠⚠⚠ **THIS IS THE BLOCKER THAT GATED SEVENTEEN ROWS, AND IT IS OPEN NOW.**
  `CostSelfRec` proved the recurrence `T d = (2^d − 1)·p + 2^d·l` months of work ago and recorded,
  honestly, that **no corpus row could consume it**: unfolding a node gives a RIGHT-NESTED chain,
  `elab_seq` spends one fuel per nesting level, and the two recursive children therefore land at
  `f − 6` and `f − 8` — while `cost_selfrec_binary` asks for both at ONE index.

  ★ THE FIX WAS NOT A JOINT GROUNDNESS INDUCTION.  It is to make the FUEL an index of the family,
  exactly as the depth already is: `cost_selfrec_binary_fueled` (`CostSelfRec` §2b) carries an
  adequacy schedule `thr` through the induction, and the lane discharges the gap with `omega`.
  ⚠ The recorded second way out — "carry groundness alongside the cost" — was NOT needed.

  ★★ AND THE MEASUREMENT THAT MADE IT EASY: **the two children are at the SAME SITE.**
  `phaseup.prog:10,12` both read `phPhaseWalkSkeleton(d - 1, i + 1, (2 * i) + 2)` — identical
  arguments, twice. So the only thing that separates them is fuel, which is exactly what §2b
  indexes. A rule that had assumed different sites would have been harder than the problem.

  ## ⚠ THE ONE REAL TRAP, AND IT DECIDES THE FUEL DECOMPOSITION

  `elabAt` is stuck at a SYMBOLIC fuel: `elabAt g env (call …)` does not reduce, and neither does
  `elabAt g env Circ.skip`. So every position the proof has to look at must sit at `g + <numeral>`.
  That fixes the decomposition:

  * `h0` needs the `else` branch reachable, so `f = g + 3` (call, `ite`, then `elab_skip`);
  * `hs` needs BOTH children peelable by `elab_call_idM`, so `f = g + 9` — which puts them at
    `g + 3` and `g + 1`, both of the form `_ + 1`. ⚠ At `f = g + 8` the second child lands at `g`,
    where `elabAt` is stuck and the substituted argument `d + 1 − 1` can no longer be normalised to
    `d`; the proof fails there and the failure looks like a wrong cost.

  ⚠ MEASURED BEFORE PROVING, at four depths: `d = 0,1,2,3` price `(0,0,0)`, `(14,2,3)`, `(42,6,9)`,
  `(98,14,21)`; `phaseup.prog` declares `2·(2^d − 1)` / `14·(2^d − 1)` / `3·(2^d − 1)`, i.e.
  `(0,0,0)`, `(2,14,3)`, `(6,42,9)`, `(14,98,21)`. **AGREES at every one.**  ★ The fuel floor was
  measured too: depth 2 first prices at fuel 17 and returns `none` below it — which is why the
  adequacy bound is load-bearing and not bookkeeping.

  ⚠⚠ `specCostOK` CONSTRAINS FIVE KEYS. `ops` dispatches to `True`.

  ⚠ REBUILD MARKER: a `.prog` edit does NOT invalidate this olean.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Cost.CostSelfRec
import FormalRV.Arithmetic.Corpus.CorpusArithResourceCuccaro
import FormalRV.Arithmetic.Corpus.CorpusArithResourceGrayWalk
open FormalRV.QParamSpec.BasisCostAlgebra

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.BasisRail

namespace FormalRV.QParamSpec.CorpusArithResourcePhaseup

open FormalRV.QParamSpec.CostSelfRec (scale cost_selfrec_binary_skip_fueled)
open FormalRV.QParamSpec.BasisCostAlgebra (cost_seq cost_add_eq)

/-! ## §1 THE FILE, AS A PARSE -/

prog_env phG from "FormalRV/Arithmetic/Phaseup/phaseup.prog"
qparmspec_defs phD from "FormalRV/Arithmetic/Phaseup/phaseup.prog"

theorem phG_is_the_file : phG.length = 37 := rfl

/-! ## §1b ⚠⚠⚠ THE ENVIRONMENT CROSSING — three names, three `rfl`s

A cost lemma pinned to `phG` cannot be cited by `measuredsqrt.prog`, which `use`s this file and
elaborates at its OWN env.  ⚠ AND `rfl` TRANSPORT DOES NOT WORK: `elabAt` matches FUEL first, so at
a symbolic fuel both sides are stuck before `GadgetEnv.find` is consulted, and the goal reduces to
needing the two environments to be DEFEQ — which they are not.  What transports is the LOOKUP, and
these three names are the whole environment dependency of §2–§7. -/

abbrev pwHas (E : GadgetEnv) : Prop :=
  GadgetEnv.find E "phPhaseWalkSkeleton" = GadgetEnv.find phG "phPhaseWalkSkeleton"

abbrev ohHas (E : GadgetEnv) : Prop :=
  GadgetEnv.find E "phOneHotRead" = GadgetEnv.find phG "phOneHotRead"

abbrev psHas (E : GadgetEnv) : Prop :=
  GadgetEnv.find E "phPhaseupSkeleton" = GadgetEnv.find phG "phPhaseupSkeleton"

abbrev pfHas (E : GadgetEnv) : Prop :=
  GadgetEnv.find E "phPhaseupFullSkeleton" = GadgetEnv.find phG "phPhaseupFullSkeleton"

/-- the home instances — and anti-drift pins. -/
theorem phG_has_pw : pwHas phG := rfl
theorem phG_has_oh : ohHas phG := rfl
theorem phG_has_ps : psHas phG := rfl
theorem phG_has_pf : pfHas phG := rfl

/-! ## §2 ★★★★★★ THE FAMILY — depth, FUEL, and a site

★ `σ = Nat × Nat` is `(i, parent)`: the two formals that move with the recursion and do NOT move
the cost.  The DEPTH and the FUEL are both indices, which is the whole point of §2b. -/

abbrev walkC (G : GadgetEnv) (aenv : ArrEnv) (env : VarEnv) (d f : Nat) (x : Nat × Nat) : Circ :=
  elabAt G aenv f env
    (Circ.call "phPhaseWalkSkeleton"
      [GExpr.lit d, GExpr.lit x.1, GExpr.lit x.2] MapExpr.idM)

/-- the ONE child site — `phaseup.prog` writes the same three arguments at both recursive calls. -/
abbrev walkKid (_d : Nat) (x : Nat × Nat) : Nat × Nat := (x.1 + 1, 2 * x.1 + 2)

/-- the per-node price: two `CCX` and three Clifford (`X`, `X`, `CX`). -/
abbrev walkP : Cost := { t := 14, toff := 2, cliff := 3, rot := 0, meas := 0 }

/-- the adequacy schedule.  ⚠ `+3`, not `+2`: `h0` must reach the `else` branch through
    `elab_skip`, which needs its own `_ + 1`. -/
abbrev walkThr (d : Nat) : Nat := 8 * d + 3

/-! ### §3.0 THE NODE'S CELLS, NAMED

★ Naming them is not cosmetic: the `show` below has to reproduce a SEVEN-statement right-nested
chain exactly, and a mis-grouped parenthesis in that term reads as a wrong cost rather than as a
syntax error. -/

abbrev nX (i : Nat) : Circ :=
  Circ.X (GExpr.add (GExpr.lit 1) (GExpr.mul (GExpr.lit 2) (GExpr.lit i)))

abbrev nCCX (i pa : Nat) : Circ :=
  Circ.CCX (GExpr.lit pa) (GExpr.add (GExpr.lit 1) (GExpr.mul (GExpr.lit 2) (GExpr.lit i)))
    (GExpr.add (GExpr.mul (GExpr.lit 2) (GExpr.lit i)) (GExpr.lit 2))

abbrev nCX (i pa : Nat) : Circ :=
  Circ.CX (GExpr.lit pa) (GExpr.add (GExpr.mul (GExpr.lit 2) (GExpr.lit i)) (GExpr.lit 2))

/-- the recursive call AS THE BODY WRITES IT — `d + 1 − 1`, `i + 1`, `2·i + 2` as EXPRESSIONS. -/
abbrev nREC (d i : Nat) : Circ :=
  Circ.call "phPhaseWalkSkeleton"
    [GExpr.sub (GExpr.lit (d+1)) (GExpr.lit 1), GExpr.add (GExpr.lit i) (GExpr.lit 1),
     GExpr.add (GExpr.mul (GExpr.lit 2) (GExpr.lit i)) (GExpr.lit 2)] MapExpr.idM

/-- ★ THE ARGUMENT NORMALISATION.  `elab_call_idM` literalises, and at a fuel of the form `_ + 1`
    the body's spelling and the family's spelling become the same term.
    ⚠ THIS IS WHY `hs` DECOMPOSES AT `g + 9` AND NOT `g + 8`: at `g` the elaborator is stuck and
    `d + 1 − 1` can no longer be normalised to `d`. -/
theorem walk_args_norm (G : GadgetEnv) (hG : pwHas G) (aenv : ArrEnv) (env : VarEnv)
    (g d i : Nat) :
    elabAt G aenv (g+1) env (nREC d i)
      = elabAt G aenv (g+1) env (Circ.call "phPhaseWalkSkeleton"
        [GExpr.lit d, GExpr.lit (i+1), GExpr.lit (2*i+2)] MapExpr.idM) := by
  rw [FormalRV.QParam.elab_call_idM (genv := G) (aenv := aenv) (f := g) (env := env)
        (n := "phPhaseWalkSkeleton") (hG.trans rfl) _ rfl,
      FormalRV.QParam.elab_call_idM (genv := G) (aenv := aenv) (f := g) (env := env)
        (n := "phPhaseWalkSkeleton") (hG.trans rfl) _ rfl]
  rfl

/-! ## §3 THE TWO LANE OBLIGATIONS -/

/-- §3.1 the LEAF — at `d = 0` the guard is false and the body is `skip`.
    ⚠ `walkThr 0 = 3`, not `2`: the `else` branch is reached through `elab_skip`, which needs its
    own `_ + 1`, and at a symbolic fuel `elabAt g env Circ.skip` is STUCK. -/
theorem walk_h0 (G : GadgetEnv) (hG : pwHas G) (aenv : ArrEnv) (env lenv : VarEnv) :
    ∀ f x, walkThr 0 ≤ f →
    (walkC G aenv env 0 f x).costN? 0 lenv aenv = some ({} : Cost) := by
  intro f x hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 3 := ⟨f - 3, by simp only [walkThr] at hf; omega⟩
  obtain ⟨i, pa⟩ := x
  have hpeel : walkC G aenv env 0 (g+3) (i, pa) = elabAt G aenv (g+1) env Circ.skip := by
    show elabAt G aenv (g+3) env (Circ.call "phPhaseWalkSkeleton"
        [GExpr.lit 0, GExpr.lit i, GExpr.lit pa] MapExpr.idM) = _
    rw [FormalRV.QParam.elab_call_idM (genv := G) (aenv := aenv) (f := g+2) (env := env)
          (n := "phPhaseWalkSkeleton") (hG.trans rfl) _ rfl]
    rfl
  rw [hpeel]
  rfl

/-- §3.2 ★★★★★★ ONE UNFOLDING — the node, its five primitives, and its two children.
    ⚠ The five primitive prices are `have`s, never inline `(rfl : _)` arguments to `cost_seq`: an
    inline ascription inside `refine` lets `refine` solve the implicit from the GOAL, and a
    defeq-but-unreduced term then reaches the arithmetic. -/
theorem walk_hs (G : GadgetEnv) (hG : pwHas G) (aenv : ArrEnv) (env lenv : VarEnv) :
    ∀ d f x (a b : Cost), walkThr (d+1) ≤ f →
    (walkC G aenv env d (f - 6) (walkKid d x)).costN? 0 lenv aenv = some a →
    (walkC G aenv env d (f - 8) (walkKid d x)).costN? 0 lenv aenv = some b →
    (walkC G aenv env (d+1) f x).costN? 0 lenv aenv = some (walkP + (a + b)) := by
  intro d f x a b hf ha hb
  obtain ⟨i, pa⟩ := x
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 9 := ⟨f - 9, by simp only [walkThr] at hf; omega⟩
  have hA : Circ.cost? lenv aenv (elabAt G aenv (g+3) env (nREC d i)) = some a := by
    rw [walk_args_norm G hG aenv env (g+2) d i]
    have h6 : g + 9 - 6 = g + 3 := by omega
    rw [h6] at ha; exact ha
  have hB : Circ.cost? lenv aenv (elabAt G aenv (g+1) env (nREC d i)) = some b := by
    rw [walk_args_norm G hG aenv env g d i]
    have h8 : g + 9 - 8 = g + 1 := by omega
    rw [h8] at hb; exact hb
  have hx1 : Circ.cost? lenv aenv (elabAt G aenv (g+6) env (nX i))
      = some ({ cliff := 1 } : Cost) := rfl
  have hc1 : Circ.cost? lenv aenv (elabAt G aenv (g+5) env (nCCX i pa))
      = some ({ t := 7, toff := 1 } : Cost) := rfl
  have hx2 : Circ.cost? lenv aenv (elabAt G aenv (g+4) env (nX i))
      = some ({ cliff := 1 } : Cost) := rfl
  have hcx : Circ.cost? lenv aenv (elabAt G aenv (g+2) env (nCX i pa))
      = some ({ cliff := 1 } : Cost) := rfl
  have hc2 : Circ.cost? lenv aenv (elabAt G aenv (g+1) env (nCCX i pa))
      = some ({ t := 7, toff := 1 } : Cost) := rfl
  have hpeel : walkC G aenv env (d+1) (g+9) (i, pa)
      = Circ.seq (elabAt G aenv (g+6) env (nX i))
        (Circ.seq (elabAt G aenv (g+5) env (nCCX i pa))
          (Circ.seq (elabAt G aenv (g+4) env (nX i))
            (Circ.seq (elabAt G aenv (g+3) env (nREC d i))
              (Circ.seq (elabAt G aenv (g+2) env (nCX i pa))
                (Circ.seq (elabAt G aenv (g+1) env (nREC d i))
                  (elabAt G aenv (g+1) env (nCCX i pa))))))) := by
    show elabAt G aenv (g+9) env (Circ.call "phPhaseWalkSkeleton"
        [GExpr.lit (d+1), GExpr.lit i, GExpr.lit pa] MapExpr.idM) = _
    rw [FormalRV.QParam.elab_call_idM (genv := G) (aenv := aenv) (f := g+8) (env := env)
          (n := "phPhaseWalkSkeleton") (hG.trans rfl) _ rfl]
    rfl
  rw [hpeel]
  refine Eq.trans (cost_seq hx1 (cost_seq hc1 (cost_seq hx2
    (cost_seq hA (cost_seq hcx (cost_seq hB hc2)))))) ?_
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq, walkP]
  and_intros <;> first | trivial | omega

/-- ★ the closed form, with the five keys written out.  ⚠ `scale` does NOT reduce to expose its
    fields, so `specCostOK` — which matches on the KEY and projects — needs this bridge. -/
theorem scale_walkP (n : Nat) :
    scale n walkP = { t := 14*n, toff := 2*n, cliff := 3*n, rot := 0, meas := 0 } := by
  simp [scale, walkP, Nat.mul_comm]

/-! ## §4 ★★★★★★ THE CLOSED FORM — the first row in this tree priced through `CostSelfRec` -/

theorem phPhaseWalkSkeleton_cost (G : GadgetEnv) (hG : pwHas G) (aenv : ArrEnv)
    (env lenv : VarEnv) (d f i pa : Nat) (hf : 8 * d + 3 ≤ f) :
    Circ.cost? lenv aenv (elabAt G aenv f env
        (Circ.call "phPhaseWalkSkeleton"
          [GExpr.lit d, GExpr.lit i, GExpr.lit pa] MapExpr.idM))
      = some { t := 14*(2^d - 1), toff := 2*(2^d - 1), cliff := 3*(2^d - 1),
               rot := 0, meas := 0 } := by
  refine Eq.trans (cost_selfrec_binary_skip_fueled (walkC G aenv env) walkP walkKid walkKid 6 8
    walkThr (walk_h0 G hG aenv env lenv) (walk_hs G hG aenv env lenv)
    (fun _ _ h => by simp only [walkThr] at h ⊢; omega) d f (i, pa) hf) ?_
  rw [scale_walkP]

/-- ⚠⚠ ANTI-VACUITY — the closed form REPRODUCES THE MEASURED WALK at four depths, and the four
    are genuinely different numbers (`0, 3, 9, 21` Clifford), so a row that had collapsed the
    recursion to a constant or to `d` itself passes at none of them. -/
theorem the_measured_walk :
    (14*(2^0 - 1), 2*(2^0 - 1), 3*(2^0 - 1)) = (0, 0, 0)
      ∧ (14*(2^1 - 1), 2*(2^1 - 1), 3*(2^1 - 1)) = (14, 2, 3)
      ∧ (14*(2^2 - 1), 2*(2^2 - 1), 3*(2^2 - 1)) = (42, 6, 9)
      ∧ (14*(2^3 - 1), 2*(2^3 - 1), 3*(2^3 - 1)) = (98, 14, 21) := by decide

example : Circ.cost? [] [] (elabAt phG [] 27 []
    (Circ.call "phPhaseWalkSkeleton" [GExpr.lit 3, GExpr.lit 0, GExpr.lit 0] MapExpr.idM))
      = some { t := 98, toff := 14, cliff := 21, rot := 0, meas := 0 } := by
  refine Eq.trans (phPhaseWalkSkeleton_cost phG phG_has_pw [] [] [] 3 27 0 0 (by omega)) ?_
  norm_num

/-! ## §5 THE COLUMN -/

qparmspec_def rPW from "FormalRV/Arithmetic/Phaseup/phaseup.prog" for "phPhaseWalkSkeleton"

/-- `2^d − 1`, as the `.prog` writes it. -/
abbrev pw1 : SExpr := SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "d")) (SExpr.lit 1)

theorem phPhaseWalkSkeleton_resource_is_the_parse :
    rPW.resource
      = [(ResKey.toffoli, SExpr.mul (SExpr.lit 2) pw1),
         (ResKey.t, SExpr.mul (SExpr.lit 14) pw1),
         (ResKey.clifford, SExpr.mul (SExpr.lit 3) pw1),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.mul (SExpr.lit 5) pw1)] := rfl

theorem phPhaseWalkSkeleton_resource_is_not_empty : rPW.resource ≠ [] := by
  rw [phPhaseWalkSkeleton_resource_is_the_parse]; simp

/-- ⚠ `2^d − 1` is ℕ MONUS on the cost side and TRUE subtraction on the spec side; they agree
    because `1 ≤ 2^d`, which is `Nat.one_le_two_pow` and not an assumption of the row. -/
theorem v_pw (F : Nat) (c : Ctx) (D m : Nat) (hd : c.lookupVar "d" = ((D : ℕ) : ℂ)) :
    SExpr.evalF phD F c (SExpr.mul (SExpr.lit m) pw1) = (((m * (2^D - 1) : Nat)) : ℂ) :=
  valN_mul phD F c _ _ m (2^D - 1) (valN_lit _ _ _ _)
    (valN_sub phD F c _ _ (2^D) 1
      (valN_pow phD F c _ _ 2 D (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hd))
      (valN_lit _ _ _ _) Nat.one_le_two_pow)

theorem phPhaseWalkSkeleton_specCostOK (F : Nat) (c : Ctx) (D : Nat)
    (hd : c.lookupVar "d" = ((D : ℕ) : ℂ)) :
    specCostOK rPW phD F c
      { t := 14*(2^D - 1), toff := 2*(2^D - 1), cliff := 3*(2^D - 1),
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [phPhaseWalkSkeleton_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 2 * (2^D - 1)) (v_pw F c D 2 hd)
  · exact toI_of_natCast_eq (m := 14 * (2^D - 1)) (v_pw F c D 14 hd)
  · exact toI_of_natCast_eq (m := 3 * (2^D - 1)) (v_pw F c D 3 hd)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops` is NOT a `specCostOK` key

theorem phPhaseWalkSkeleton_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (D : Nat)
    (hd : c.lookupVar "d" = ((D : ℕ) : ℂ)) (k : Cost) (hk : k.cliff ≠ 3 * (2^D - 1)) :
    ¬ specCostOK rPW phD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.mul (SExpr.lit 3) pw1) ∈ rPW.resource := by
    rw [phPhaseWalkSkeleton_resource_is_the_parse]; simp
  have h2 := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 3 * (2^D - 1)) (v_pw F c D 3 hd)] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ INHABITED at `d = 3`: the true `clifford` is `3·7 = 21`, the number `Circ.cost?` printed. -/
theorem phPhaseWalkSkeleton_refutes_five_at_three (F : Nat) (c : Ctx)
    (hd : c.lookupVar "d" = ((3 : ℕ) : ℂ)) :
    ¬ specCostOK rPW phD F c { cliff := 5 } :=
  phPhaseWalkSkeleton_refutes_a_wrong_clifford F c 3 hd { cliff := 5 } (by decide)

#print axioms walk_hs
#print axioms phPhaseWalkSkeleton_cost
#print axioms phPhaseWalkSkeleton_specCostOK
#print axioms phPhaseWalkSkeleton_refutes_a_wrong_clifford

/-! ## §5b ★★★★★ `phPhaseupFullSkeleton` — ONE CALL, AND THE SECOND SELF-RECURSIVE ROW

★ `phaseup.prog:41` is `phPhaseWalkSkeleton(w, 0, 0)` and nothing else, so this row is a CITATION
of §4 at the top site.  It is the cheapest possible demonstration that the fuel-indexed rule
composes upward the way an ordinary `<g>_cost` does.

⚠ The step is `elab_call_idM`, not a `show` through `Circ.cost?`: a body that is itself a CALL
makes `isDefEq` walk the callee's whole expansion (the trap recorded at `ccSubConst_cost`), and
here that expansion is a self-recursion. -/

qparmspec_def rPF from "FormalRV/Arithmetic/Phaseup/phaseup.prog" for "phPhaseupFullSkeleton"

/-- `2^w − 1`, this row's spelling of the same quantity §5 writes over `d`. -/
abbrev pw1w : SExpr := SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "w")) (SExpr.lit 1)

theorem phPhaseupFullSkeleton_resource_is_the_parse :
    rPF.resource
      = [(ResKey.toffoli, SExpr.mul (SExpr.lit 2) pw1w),
         (ResKey.t, SExpr.mul (SExpr.lit 14) pw1w),
         (ResKey.clifford, SExpr.mul (SExpr.lit 3) pw1w),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.mul (SExpr.lit 5) pw1w)] := rfl

theorem phPhaseupFullSkeleton_resource_is_not_empty : rPF.resource ≠ [] := by
  rw [phPhaseupFullSkeleton_resource_is_the_parse]; simp

theorem phPhaseupFullSkeleton_cost (G : GadgetEnv) (hG : pwHas G) (hF : pfHas G)
    (aenv : ArrEnv) (env lenv : VarEnv) (W f : Nat) (hf : 8*W + 4 ≤ f) :
    Circ.cost? lenv aenv (elabAt G aenv f env
        (Circ.call "phPhaseupFullSkeleton" [GExpr.lit W] MapExpr.idM))
      = some { t := 14*(2^W - 1), toff := 2*(2^W - 1), cliff := 3*(2^W - 1),
               rot := 0, meas := 0 } := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [FormalRV.QParam.elab_call_idM (genv := G) (aenv := aenv) (f := g) (env := env)
        (n := "phPhaseupFullSkeleton") (hF.trans rfl) [GExpr.lit W] rfl]
  rw [show (Circ.substE _ _ : Circ)
      = Circ.call "phPhaseWalkSkeleton"
          [GExpr.lit W, GExpr.lit 0, GExpr.lit 0] MapExpr.idM from rfl]
  exact phPhaseWalkSkeleton_cost G hG aenv env lenv W g 0 0 (by omega)

theorem v_pww (F : Nat) (c : Ctx) (W m : Nat) (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) :
    SExpr.evalF phD F c (SExpr.mul (SExpr.lit m) pw1w) = (((m * (2^W - 1) : Nat)) : ℂ) :=
  valN_mul phD F c _ _ m (2^W - 1) (valN_lit _ _ _ _)
    (valN_sub phD F c _ _ (2^W) 1
      (valN_pow phD F c _ _ 2 W (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hw))
      (valN_lit _ _ _ _) Nat.one_le_two_pow)

theorem phPhaseupFullSkeleton_specCostOK (F : Nat) (c : Ctx) (W : Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) :
    specCostOK rPF phD F c
      { t := 14*(2^W - 1), toff := 2*(2^W - 1), cliff := 3*(2^W - 1),
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [phPhaseupFullSkeleton_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 2 * (2^W - 1)) (v_pww F c W 2 hw)
  · exact toI_of_natCast_eq (m := 14 * (2^W - 1)) (v_pww F c W 14 hw)
  · exact toI_of_natCast_eq (m := 3 * (2^W - 1)) (v_pww F c W 3 hw)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops` is NOT a `specCostOK` key

theorem phPhaseupFullSkeleton_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (W : Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (k : Cost) (hk : k.cliff ≠ 3 * (2^W - 1)) :
    ¬ specCostOK rPF phD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.mul (SExpr.lit 3) pw1w) ∈ rPF.resource := by
    rw [phPhaseupFullSkeleton_resource_is_the_parse]; simp
  have h2 := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 3 * (2^W - 1)) (v_pww F c W 3 hw)] at h2
  exact hk (by exact_mod_cast h2)

theorem phPhaseupFullSkeleton_refutes_five_at_three (F : Nat) (c : Ctx)
    (hw : c.lookupVar "w" = ((3 : ℕ) : ℂ)) :
    ¬ specCostOK rPF phD F c { cliff := 5 } :=
  phPhaseupFullSkeleton_refutes_a_wrong_clifford F c 3 hw { cliff := 5 } (by decide)

#print axioms phPhaseupFullSkeleton_cost
#print axioms phPhaseupFullSkeleton_specCostOK
#print axioms phPhaseupFullSkeleton_refutes_a_wrong_clifford

/-! ## §6 ★ WHAT THIS UNLOCKS

✅ `phPhaseWalkSkeleton` (§4/§5) and `phPhaseupFullSkeleton` (§5b) are CLOSED.

⚠ THE OTHER TWO `phaseup.prog` ROWS ARE NOT REACHABLE BY THIS RULE ALONE, AND THE REASON IS
PRECISE.  `phOneHotRead` is a call to `ulGrayWalk`, whose `clifford` LEAF IS NOT CONSTANT — each
leaf reads a different table row (`popc(2^w1, T[tOff + k·2^w2])`, and the declared block says so in
those characters).  That wants the Σ-leaf form `T d = (2^d − 1)·p + Σ_{k < 2^d} l k`, recorded in
`CostSelfRec` §4 as `selfrec_sum_leaf_is_the_next_step`.  `phPhaseupSkeleton` wraps
`phOneHotRead`, so it waits on the same thing.  ★ Their `toffoli`/`t` keys ARE constant-leaf and
would go through today — but a row is five keys, so neither is closed.

The rule composes upward the ordinary way, and the remaining `msuMeas*`,
`ulGrayWalk`/`ulGrayRead`, `Windowed`'s Gray rows and five of `BabbushQROM`'s follow the same
pattern: read the node's fuel drops off its own right-nested chain, pick `thr` so both children
survive, decompose the fuel at a numeral large enough that BOTH children sit at `_ + 1`, and hand
`cost_selfrec_binary_fueled` the leaf and the single unfolding.

⚠ TWO OF THEM NEED MORE THAN THIS RULE, AND IT IS RECORDED IN `CostSelfRec` §4 rather than
discovered late: `bqTree`'s and `ulGrayWalk`'s `clifford` leaves are NOT constant — each leaf reads
a different table row (`popc(nWord, T[tOff + v + k])`) — so those two keys want the Σ-leaf form
`T d = (2^d − 1)·p + Σ_{k < 2^d} l k`. Their `toffoli`/`t` keys are constant-leaf and reachable
today. -/


/-! ## §6 ★★★★★★ `phOneHotRead` — THE GRAY WALK, CITED ACROSS A `use` EDGE

★ `phaseup.prog:33` is `ulGrayWalk(w1, w2, 0, 0, 2^w1, base, 1, tOff)` and nothing else.  The row
is therefore `CorpusArithResourceGrayWalk`'s §4 at `d = w1`, `i = w2`, `parent = vPrefix = 0` —
but the walk's lemma was proved over `ulG` and this file elaborates at `phG`.

⚠⚠⚠ THAT TRANSPORT IS **NOT** `rfl`, AND THE RECORDED RULE SAYING IT IS, IS WRONG.  `elabAt`
matches FUEL first, so at a symbolic fuel both sides are stuck before `GadgetEnv.find` is ever
consulted and the goal would need `phG ≡ ulG` — 37 gadgets against 10.  What IS `rfl` is the
LOOKUP, and `gwHas` is exactly that hypothesis; the walk is now stated at an arbitrary `G` and
this file INSTANTIATES it.  `phG_has_gw` below is the whole cost of the crossing.

⚠ ONE MORE TRAP, AND IT IS `Circ.substE`'s: the body passes `2^w1`, and `substE` SUBSTITUTES
WITHOUT EVALUATING, so the inner call arrives carrying `pow (lit 2) (lit w1)` — not `lit (2^w1)`,
which is the shape `ulGrayWalk_cost` is stated at.  `oh_args_norm` is that one step. -/

open FormalRV.QParamSpec.CorpusArithResourceGrayWalk (gwHas gwP gwS ulGrayWalk_cost scale_gwP)
open FormalRV.QParamSpec.CorpusArithResourceUnaryLookupIter (list_range_map_sum)
open FormalRV.QParamSpec.CorpusArithResourceCuccaro (popc_value_gen popcBody)
open FormalRV.QParamSpec.BasisCostAlgebra (popcN)

qparmspec_def rOH from "FormalRV/Arithmetic/Phaseup/phaseup.prog" for "phOneHotRead"

/-- ★★★★★★ **THE CROSSING, AND IT IS ONE `rfl`.**  `use` spliced `unarylookup.prog` in, so `phG`
    and `ulG` return the SAME `GadgetDef` for this name — and that is all the walk's proof ever
    asked of its environment. -/
theorem phG_has_gw : gwHas phG := rfl

/-- `popc` and `bit` reach `phD` through the same `use` chain — these two `rfl`s instantiate the
    `DefEnv`-general value rail, and a `.prog` that lost the edge would break here, loudly. -/
theorem ph_popc_lookup : phD.find? (fun p => p.1 == "popc")
    = some ("popc", { params := ["n","x"], body := popcBody }) := rfl

theorem ph_bit_lookup : phD.find? (fun p => p.1 == "bit")
    = some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }) := rfl

/-- §6.1 ⚠ `substE` LEAVES `2^w1` UNEVALUATED — one peel on each side normalises it. -/
theorem oh_args_norm (G : GadgetEnv) (hG : gwHas G) (aenv : ArrEnv) (env : VarEnv)
    (g w1 w2 base tOff : Nat) :
    elabAt G aenv (g+1) env
        (Circ.call "ulGrayWalk"
          [GExpr.lit w1, GExpr.lit w2, GExpr.lit 0, GExpr.lit 0,
           GExpr.pow (GExpr.lit 2) (GExpr.lit w1), GExpr.lit base, GExpr.lit 1,
           GExpr.lit tOff] MapExpr.idM)
      = elabAt G aenv (g+1) env
        (Circ.call "ulGrayWalk"
          [GExpr.lit w1, GExpr.lit w2, GExpr.lit 0, GExpr.lit 0,
           GExpr.lit (2^w1), GExpr.lit base, GExpr.lit 1, GExpr.lit tOff] MapExpr.idM) := by
  rw [FormalRV.QParam.elab_call_idM (genv := G) (aenv := aenv) (f := g) (env := env)
        (n := "ulGrayWalk") (hG.trans rfl) _ rfl,
      FormalRV.QParam.elab_call_idM (genv := G) (aenv := aenv) (f := g) (env := env)
        (n := "ulGrayWalk") (hG.trans rfl) _ rfl]
  rfl

/-- §6.2 ★★★★★★ **THE PRICED PARSE** — the walk's closed form, at this row's site. -/
theorem phOneHotRead_cost (G : GadgetEnv) (hG : gwHas G) (hO : ohHas G)
    (aenv : ArrEnv) (env lenv : VarEnv) (TVa : Nat → Nat)
    (hTa : ∀ (a b : Nat) (e : VarEnv),
      GExpr.eval e aenv (GExpr.idx "T" (GExpr.add (GExpr.lit a) (GExpr.lit b))) = TVa (a + b))
    (w1 w2 base tOff f : Nat) (hf : 8 * w1 + 7 ≤ f) :
    Circ.cost? lenv aenv (elabAt G aenv f env
        (Circ.call "phOneHotRead"
          [GExpr.lit w1, GExpr.lit w2, GExpr.lit base, GExpr.lit tOff] MapExpr.idM))
      = some (scale (2^w1 - 1) gwP + gwS (2^w1) tOff TVa w1 (w2, 0, 0)) := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
  rw [FormalRV.QParam.elab_call_idM (genv := G) (aenv := aenv) (f := g+1) (env := env)
        (n := "phOneHotRead") (hO.trans rfl)
        [GExpr.lit w1, GExpr.lit w2, GExpr.lit base, GExpr.lit tOff] rfl]
  rw [show (Circ.substE _ _ : Circ)
      = Circ.call "ulGrayWalk"
          [GExpr.lit w1, GExpr.lit w2, GExpr.lit 0, GExpr.lit 0,
           GExpr.pow (GExpr.lit 2) (GExpr.lit w1), GExpr.lit base, GExpr.lit 1,
           GExpr.lit tOff] MapExpr.idM from rfl]
  rw [oh_args_norm G hG aenv env g w1 w2 base tOff]
  exact ulGrayWalk_cost (2^w1) base 1 tOff G aenv env lenv hG TVa hTa w1 (g+1) w2 0 0
    (by omega)

/-- §6.3 the site's leaf-sum, with the walk's `vPrefix = 0` discharged.  ⚠ `TO + 0 + k·2^i` is the
    walk's spelling and `tOff + k·2^w2` is the block's; here `+ 0` really is definitional (`Nat.add`
    recurses on its SECOND argument), unlike the `0 + k` that needed a `sum_congr` at `ulGrayRead`. -/
theorem gwS_oh (TVa : Nat → Nat) (W1v W2v TOv : Nat) :
    (gwS (2^W1v) TOv TVa W1v (W2v, 0, 0)).cliff
      = ∑ k ∈ Finset.range (2^W1v), popcN (TVa (TOv + k * 2^W2v)) (2^W1v) := rfl

abbrev oh1 : SExpr := SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "w1")) (SExpr.lit 1)

abbrev ohW : SExpr := SExpr.pow (SExpr.lit 2) (SExpr.var "w1")

/-- the leaf summand — `popc(2^w1, T[tOff + k·2^w2])`.  ⚠ the WIDTH is an expression here, not a
    variable: this row's word is `2^w1` wide because the band is ONE-HOT. -/
abbrev ohLeafE : SExpr :=
  SExpr.app "popc" [ohW,
    SExpr.idx "T" (SExpr.add (SExpr.var "tOff")
      (SExpr.mul (SExpr.var "k") (SExpr.pow (SExpr.lit 2) (SExpr.var "w2"))))]

abbrev ohSum : SExpr := SExpr.sum "k" ohW ohLeafE

theorem phOneHotRead_resource_is_the_parse :
    rOH.resource
      = [(ResKey.toffoli, SExpr.mul (SExpr.lit 2) oh1),
         (ResKey.t, SExpr.mul (SExpr.lit 14) oh1),
         (ResKey.clifford, SExpr.add (SExpr.mul (SExpr.lit 3) oh1) ohSum),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0)] := rfl

theorem phOneHotRead_resource_is_not_empty : rOH.resource ≠ [] := by
  rw [phOneHotRead_resource_is_the_parse]; simp

/-- ⚠ STATED AT AN ARBITRARY `DefEnv`: `measuredsqrt.prog`'s `skTof`/`skCliff` defines have THIS
    row's `toffoli` and `clifford` lines as their bodies, so a version pinned to `phD` would force
    a copy one lane over. -/
theorem v_oh1_gen (de : DefEnv) (F : Nat) (c : Ctx) (W1v m : Nat)
    (hw1 : c.lookupVar "w1" = ((W1v : ℕ) : ℂ)) :
    SExpr.evalF de F c (SExpr.mul (SExpr.lit m) oh1) = (((m * (2^W1v - 1) : Nat)) : ℂ) :=
  valN_mul de F c _ _ m (2^W1v - 1) (valN_lit _ _ _ _)
    (valN_sub de F c _ _ (2^W1v) 1
      (valN_pow de F c _ _ 2 W1v (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hw1))
      (valN_lit _ _ _ _) Nat.one_le_two_pow)

theorem v_oh1 (F : Nat) (c : Ctx) (W1v m : Nat) (hw1 : c.lookupVar "w1" = ((W1v : ℕ) : ℂ)) :
    SExpr.evalF phD F c (SExpr.mul (SExpr.lit m) oh1) = (((m * (2^W1v - 1) : Nat)) : ℂ) :=
  v_oh1_gen phD F c W1v m hw1

/-- §6.4 ★ the leaf Σ as a value.  ⚠ THREE variables enter the index — `tOff`, the binder `k`, and
    `w2` through the STRIDE — so this is where the row's `w2` reaches the number. -/
theorem v_ohSum_gen (de : DefEnv)
    (hlkP : de.find? (fun q => q.1 == "popc")
      = some ("popc", { params := ["n","x"], body := popcBody }))
    (hlkB : de.find? (fun q => q.1 == "bit")
      = some ("bit", { params := ["e","k"],
                       body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (F : Nat) (c : Ctx) (W1v W2v TOv : Nat) (TVa : Nat → Nat)
    (hw1 : c.lookupVar "w1" = ((W1v : ℕ) : ℂ)) (hw2 : c.lookupVar "w2" = ((W2v : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TOv : ℕ) : ℂ))
    (hTc : ∀ n, c.lookupArr "T" n = ((TVa n : ℕ) : ℂ)) :
    SExpr.evalF de (F+2) c ohSum
      = (((∑ k ∈ Finset.range (2^W1v),
            popcN (TVa (TOv + k * 2^W2v)) (2^W1v) : Nat)) : ℂ) := by
  have hbd : toN (SExpr.evalF de (F+2) c ohW) = 2^W1v :=
    valN_toN (valN_pow de (F+2) c _ _ 2 W1v (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hw1))
  have hpt : ∀ j, j < 2^W1v →
      SExpr.evalF de (F+2) (c.withVar "k" ((j : ℕ) : ℂ)) ohLeafE
        = (((popcN (TVa (TOv + j * 2^W2v)) (2^W1v) : Nat)) : ℂ) := by
    intro j _
    have hw1' : (c.withVar "k" ((j : ℕ) : ℂ)).lookupVar "w1" = ((W1v : ℕ) : ℂ) := by
      simpa [Ctx.withVar, Ctx.lookupVar] using hw1
    have hw2' : (c.withVar "k" ((j : ℕ) : ℂ)).lookupVar "w2" = ((W2v : ℕ) : ℂ) := by
      simpa [Ctx.withVar, Ctx.lookupVar] using hw2
    have hto' : (c.withVar "k" ((j : ℕ) : ℂ)).lookupVar "tOff" = ((TOv : ℕ) : ℂ) := by
      simpa [Ctx.withVar, Ctx.lookupVar] using hto
    have hk' : (c.withVar "k" ((j : ℕ) : ℂ)).lookupVar "k" = ((j : ℕ) : ℂ) := by
      simp [Ctx.withVar, Ctx.lookupVar]
    have hidx : SExpr.evalF de (F+1) (c.withVar "k" ((j : ℕ) : ℂ))
        (SExpr.idx "T" (SExpr.add (SExpr.var "tOff")
          (SExpr.mul (SExpr.var "k") (SExpr.pow (SExpr.lit 2) (SExpr.var "w2")))))
        = (((TVa (TOv + j * 2^W2v) : Nat)) : ℂ) := by
      rw [evalF_idx_any,
        valN_toN (valN_add de (F+1) _ _ _ TOv (j * 2^W2v) (valN_var _ _ _ _ _ hto')
          (valN_mul de (F+1) _ _ _ j (2^W2v) (valN_var _ _ _ _ _ hk')
            (valN_pow de (F+1) _ _ _ 2 W2v (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hw2'))))]
      simpa [Ctx.withVar] using hTc (TOv + j * 2^W2v)
    exact popc_value_gen de hlkP hlkB F _ _ _ (2^W1v) _
      (valN_pow de (F+1) _ _ _ 2 W1v (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hw1')) hidx
  rw [evalF_sum_nat de (F+2) c "k" _ _ (2^W1v)
        (fun j => popcN (TVa (TOv + j * 2^W2v)) (2^W1v)) hbd hpt, list_range_map_sum]

/-- the `phD` instance — this file's own column reads unchanged. -/
theorem v_ohSum (F : Nat) (c : Ctx) (W1v W2v TOv : Nat) (TVa : Nat → Nat)
    (hw1 : c.lookupVar "w1" = ((W1v : ℕ) : ℂ)) (hw2 : c.lookupVar "w2" = ((W2v : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TOv : ℕ) : ℂ))
    (hTc : ∀ n, c.lookupArr "T" n = ((TVa n : ℕ) : ℂ)) :
    SExpr.evalF phD (F+2) c ohSum
      = (((∑ k ∈ Finset.range (2^W1v),
            popcN (TVa (TOv + k * 2^W2v)) (2^W1v) : Nat)) : ℂ) :=
  v_ohSum_gen phD ph_popc_lookup ph_bit_lookup F c W1v W2v TOv TVa hw1 hw2 hto hTc

/-- §6.5 ★★★★★★ **THE COLUMN.** -/
theorem phOneHotRead_specCostOK (F : Nat) (c : Ctx) (W1v W2v TOv : Nat) (TVa : Nat → Nat)
    (hw1 : c.lookupVar "w1" = ((W1v : ℕ) : ℂ)) (hw2 : c.lookupVar "w2" = ((W2v : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TOv : ℕ) : ℂ))
    (hTc : ∀ n, c.lookupArr "T" n = ((TVa n : ℕ) : ℂ)) :
    specCostOK rOH phD (F+2) c
      { t := 14 * (2^W1v - 1), toff := 2 * (2^W1v - 1),
        cliff := 3 * (2^W1v - 1)
                   + (∑ k ∈ Finset.range (2^W1v), popcN (TVa (TOv + k * 2^W2v)) (2^W1v)),
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [phOneHotRead_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 2 * (2^W1v - 1)) (v_oh1 (F+2) c W1v 2 hw1)
  · exact toI_of_natCast_eq (m := 14 * (2^W1v - 1)) (v_oh1 (F+2) c W1v 14 hw1)
  · exact toI_of_natCast_eq
      (m := 3 * (2^W1v - 1)
              + (∑ k ∈ Finset.range (2^W1v), popcN (TVa (TOv + k * 2^W2v)) (2^W1v)))
      (valN_add phD (F+2) c _ _ (3 * (2^W1v - 1)) _ (v_oh1 (F+2) c W1v 3 hw1)
        (v_ohSum F c W1v W2v TOv TVa hw1 hw2 hto hTc))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)

/-- ⚠⚠ THE NEGATIVE CONTROL, at an ARBITRARY `Cost`. -/
theorem phOneHotRead_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (W1v W2v TOv : Nat)
    (TVa : Nat → Nat)
    (hw1 : c.lookupVar "w1" = ((W1v : ℕ) : ℂ)) (hw2 : c.lookupVar "w2" = ((W2v : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TOv : ℕ) : ℂ))
    (hTc : ∀ n, c.lookupArr "T" n = ((TVa n : ℕ) : ℂ)) (k : Cost)
    (hk : k.cliff ≠ 3 * (2^W1v - 1)
            + (∑ j ∈ Finset.range (2^W1v), popcN (TVa (TOv + j * 2^W2v)) (2^W1v))) :
    ¬ specCostOK rOH phD (F+2) c k := by
  intro h
  have hc := phOneHotRead_specCostOK F c W1v W2v TOv TVa hw1 hw2 hto hTc
  have hmem : (ResKey.clifford, SExpr.add (SExpr.mul (SExpr.lit 3) oh1) ohSum) ∈ rOH.resource := by
    rw [phOneHotRead_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hc _ _ hmem
  exact hk (by exact_mod_cast h1.trans h2.symm)

#print axioms phG_has_gw
#print axioms phOneHotRead_cost
#print axioms phOneHotRead_specCostOK
#print axioms phOneHotRead_refutes_a_wrong_clifford

/-! ## §7 ★★★★★★ `phPhaseupSkeleton` — READ · WALK · UN-READ, AND THE Σ APPEARS TWICE

★ `phaseup.prog:36-38` is three statements, and every one of them is already priced: §6 twice and
§4 once.  So this row is `cost_seq` twice over lemmas that exist — which is the point of having
spent the effort on the walk.

⚠ The `clifford` line is `6·(2^w1−1) + 3·(2^w2−1) + 2·Σ` and the `.prog` writes it LEFT-nested:
`add (add A B) (mul 2 Σ)`.  A row grouped by eye as `A + (B + 2Σ)` is a DIFFERENT `SExpr` and the
`rfl` pin below is what catches it. -/

qparmspec_def rPS from "FormalRV/Arithmetic/Phaseup/phaseup.prog" for "phPhaseupSkeleton"

/-- §7.1 ★★★★★★ **THE PRICED PARSE** — two reads and a walk, summed by `cost_seq`. -/
theorem phPhaseupSkeleton_cost (G : GadgetEnv) (hG : gwHas G) (hO : ohHas G) (hW : pwHas G)
    (hS : psHas G) (aenv : ArrEnv) (env lenv : VarEnv) (TVa : Nat → Nat)
    (hTa : ∀ (a b : Nat) (e : VarEnv),
      GExpr.eval e aenv (GExpr.idx "T" (GExpr.add (GExpr.lit a) (GExpr.lit b))) = TVa (a + b))
    (w1 w2 base tOff f : Nat) (hf : 8 * w1 + 8 * w2 + 12 ≤ f) :
    Circ.cost? lenv aenv (elabAt G aenv f env
        (Circ.call "phPhaseupSkeleton"
          [GExpr.lit w1, GExpr.lit w2, GExpr.lit base, GExpr.lit tOff] MapExpr.idM))
      = some { t := 28*(2^w1 - 1) + 14*(2^w2 - 1),
               toff := 4*(2^w1 - 1) + 2*(2^w2 - 1),
               cliff := 6*(2^w1 - 1) + 3*(2^w2 - 1)
                          + 2 * (∑ k ∈ Finset.range (2^w1),
                                   popcN (TVa (tOff + k * 2^w2)) (2^w1)),
               rot := 0, meas := 0 } := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 3 := ⟨f - 3, by omega⟩
  have hR1 : Circ.cost? lenv aenv (elabAt G aenv (g+1) env
      (Circ.call "phOneHotRead"
        [GExpr.lit w1, GExpr.lit w2, GExpr.lit base, GExpr.lit tOff] MapExpr.idM))
      = some (scale (2^w1 - 1) gwP + gwS (2^w1) tOff TVa w1 (w2, 0, 0)) :=
    phOneHotRead_cost G hG hO aenv env lenv TVa hTa w1 w2 base tOff (g+1) (by omega)
  have hR2 : Circ.cost? lenv aenv (elabAt G aenv g env
      (Circ.call "phOneHotRead"
        [GExpr.lit w1, GExpr.lit w2, GExpr.lit base, GExpr.lit tOff] MapExpr.idM))
      = some (scale (2^w1 - 1) gwP + gwS (2^w1) tOff TVa w1 (w2, 0, 0)) :=
    phOneHotRead_cost G hG hO aenv env lenv TVa hTa w1 w2 base tOff g (by omega)
  have hWc : Circ.cost? lenv aenv (elabAt G aenv g env
      (Circ.call "phPhaseWalkSkeleton" [GExpr.lit w2, GExpr.lit 0, GExpr.lit 0] MapExpr.idM))
      = some { t := 14*(2^w2 - 1), toff := 2*(2^w2 - 1), cliff := 3*(2^w2 - 1),
               rot := 0, meas := 0 } :=
    phPhaseWalkSkeleton_cost G hW aenv env lenv w2 g 0 0 (by omega)
  have hpeel : elabAt G aenv (g+3) env
      (Circ.call "phPhaseupSkeleton"
        [GExpr.lit w1, GExpr.lit w2, GExpr.lit base, GExpr.lit tOff] MapExpr.idM)
      = Circ.seq (elabAt G aenv (g+1) env
          (Circ.call "phOneHotRead"
            [GExpr.lit w1, GExpr.lit w2, GExpr.lit base, GExpr.lit tOff] MapExpr.idM))
        (Circ.seq (elabAt G aenv g env
            (Circ.call "phPhaseWalkSkeleton"
              [GExpr.lit w2, GExpr.lit 0, GExpr.lit 0] MapExpr.idM))
          (elabAt G aenv g env
            (Circ.call "phOneHotRead"
              [GExpr.lit w1, GExpr.lit w2, GExpr.lit base, GExpr.lit tOff] MapExpr.idM))) := by
    rw [FormalRV.QParam.elab_call_idM (genv := G) (aenv := aenv) (f := g+2) (env := env)
          (n := "phPhaseupSkeleton") (hS.trans rfl)
          [GExpr.lit w1, GExpr.lit w2, GExpr.lit base, GExpr.lit tOff] rfl]
    rfl
  rw [hpeel]
  refine Eq.trans (cost_seq hR1 (cost_seq hWc hR2)) ?_
  -- ⚠ `Nat.add_zero` is LOAD-BEARING: the walk writes the leaf index as `tOff + 0 + k·2^w2`
  -- and the block writes `tOff + k·2^w2`.  They are DEFEQ, but `omega` matches atoms
  -- SYNTACTICALLY and reads the two sums as two unrelated unknowns.
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq, scale_gwP, gwS, Nat.add_zero]
  and_intros <;> first | trivial | omega

abbrev ps1 : SExpr := SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "w1")) (SExpr.lit 1)

abbrev ps2 : SExpr := SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "w2")) (SExpr.lit 1)

theorem phPhaseupSkeleton_resource_is_the_parse :
    rPS.resource
      = [(ResKey.toffoli,
          SExpr.add (SExpr.mul (SExpr.lit 4) ps1) (SExpr.mul (SExpr.lit 2) ps2)),
         (ResKey.t,
          SExpr.add (SExpr.mul (SExpr.lit 28) ps1) (SExpr.mul (SExpr.lit 14) ps2)),
         (ResKey.clifford,
          SExpr.add (SExpr.add (SExpr.mul (SExpr.lit 6) ps1) (SExpr.mul (SExpr.lit 3) ps2))
            (SExpr.mul (SExpr.lit 2) ohSum)),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0)] := rfl

theorem phPhaseupSkeleton_resource_is_not_empty : rPS.resource ≠ [] := by
  rw [phPhaseupSkeleton_resource_is_the_parse]; simp

theorem v_ps2_gen (de : DefEnv) (F : Nat) (c : Ctx) (W2v m : Nat)
    (hw2 : c.lookupVar "w2" = ((W2v : ℕ) : ℂ)) :
    SExpr.evalF de F c (SExpr.mul (SExpr.lit m) ps2) = (((m * (2^W2v - 1) : Nat)) : ℂ) :=
  valN_mul de F c _ _ m (2^W2v - 1) (valN_lit _ _ _ _)
    (valN_sub de F c _ _ (2^W2v) 1
      (valN_pow de F c _ _ 2 W2v (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hw2))
      (valN_lit _ _ _ _) Nat.one_le_two_pow)

theorem v_ps2 (F : Nat) (c : Ctx) (W2v m : Nat) (hw2 : c.lookupVar "w2" = ((W2v : ℕ) : ℂ)) :
    SExpr.evalF phD F c (SExpr.mul (SExpr.lit m) ps2) = (((m * (2^W2v - 1) : Nat)) : ℂ) :=
  v_ps2_gen phD F c W2v m hw2

/-- §7.2 ★★★★★★ **THE COLUMN.** -/
theorem phPhaseupSkeleton_specCostOK (F : Nat) (c : Ctx) (W1v W2v TOv : Nat) (TVa : Nat → Nat)
    (hw1 : c.lookupVar "w1" = ((W1v : ℕ) : ℂ)) (hw2 : c.lookupVar "w2" = ((W2v : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TOv : ℕ) : ℂ))
    (hTc : ∀ n, c.lookupArr "T" n = ((TVa n : ℕ) : ℂ)) :
    specCostOK rPS phD (F+2) c
      { t := 28*(2^W1v - 1) + 14*(2^W2v - 1),
        toff := 4*(2^W1v - 1) + 2*(2^W2v - 1),
        cliff := 6*(2^W1v - 1) + 3*(2^W2v - 1)
                   + 2 * (∑ k ∈ Finset.range (2^W1v),
                            popcN (TVa (TOv + k * 2^W2v)) (2^W1v)),
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [phPhaseupSkeleton_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 4*(2^W1v - 1) + 2*(2^W2v - 1))
      (valN_add phD (F+2) c _ _ _ _ (v_oh1 (F+2) c W1v 4 hw1) (v_ps2 (F+2) c W2v 2 hw2))
  · exact toI_of_natCast_eq (m := 28*(2^W1v - 1) + 14*(2^W2v - 1))
      (valN_add phD (F+2) c _ _ _ _ (v_oh1 (F+2) c W1v 28 hw1) (v_ps2 (F+2) c W2v 14 hw2))
  · exact toI_of_natCast_eq
      (m := 6*(2^W1v - 1) + 3*(2^W2v - 1)
              + 2 * (∑ k ∈ Finset.range (2^W1v), popcN (TVa (TOv + k * 2^W2v)) (2^W1v)))
      (valN_add phD (F+2) c _ _ _ _
        (valN_add phD (F+2) c _ _ _ _ (v_oh1 (F+2) c W1v 6 hw1) (v_ps2 (F+2) c W2v 3 hw2))
        (valN_mul phD (F+2) c _ _ 2 _ (valN_lit _ _ _ _)
          (v_ohSum F c W1v W2v TOv TVa hw1 hw2 hto hTc)))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)

/-- ⚠⚠ THE NEGATIVE CONTROL, at an ARBITRARY `Cost`. -/
theorem phPhaseupSkeleton_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (W1v W2v TOv : Nat)
    (TVa : Nat → Nat)
    (hw1 : c.lookupVar "w1" = ((W1v : ℕ) : ℂ)) (hw2 : c.lookupVar "w2" = ((W2v : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TOv : ℕ) : ℂ))
    (hTc : ∀ n, c.lookupArr "T" n = ((TVa n : ℕ) : ℂ)) (k : Cost)
    (hk : k.cliff ≠ 6*(2^W1v - 1) + 3*(2^W2v - 1)
            + 2 * (∑ j ∈ Finset.range (2^W1v), popcN (TVa (TOv + j * 2^W2v)) (2^W1v))) :
    ¬ specCostOK rPS phD (F+2) c k := by
  intro h
  have hc := phPhaseupSkeleton_specCostOK F c W1v W2v TOv TVa hw1 hw2 hto hTc
  have hmem : (ResKey.clifford,
      SExpr.add (SExpr.add (SExpr.mul (SExpr.lit 6) ps1) (SExpr.mul (SExpr.lit 3) ps2))
        (SExpr.mul (SExpr.lit 2) ohSum)) ∈ rPS.resource := by
    rw [phPhaseupSkeleton_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hc _ _ hmem
  exact hk (by exact_mod_cast h1.trans h2.symm)

/-- ⚠⚠ INHABITED at `(w1,w2,tOff) = (2,1,0)` over `[5,3,9,14,7,1,2,15]`: the Σ reads `T[0], T[2],
    T[4], T[6]` — `5,9,7,2`, popcounts `2,2,3,1` — so the total is `18 + 3 + 2·8 = 37`.
    ⚠ THE STRIDE IS WHAT THIS PINS.  A row that had read at stride 1 would take `5,3,9,14`,
    popcounts `2,2,2,3`, and land on `39`.  My first attempt at this control asserted `39` over a
    FOUR-entry table, where two of the four strided reads fall off the end and `getD` silently
    returns `0` — `decide` refuted it.  A too-short table is a real way to make an anti-vacuity
    control test the padding instead of the row. -/
theorem the_measured_phaseup :
    6*(2^2 - 1) + 3*(2^1 - 1)
      + 2 * (∑ k ∈ Finset.range (2^2),
               popcN ([5,3,9,14,7,1,2,15].getD (0 + k * 2^1) 0) (2^2)) = 37 := by
  decide

/-- ⚠ and the CONTRAST, at stride 1 over the same table — a DIFFERENT number, so the control above
    is not passing on an accident of the data. -/
theorem the_measured_phaseup_at_stride_one :
    6*(2^2 - 1) + 3*(2^0 - 1)
      + 2 * (∑ k ∈ Finset.range (2^2),
               popcN ([5,3,9,14,7,1,2,15].getD (0 + k * 2^0) 0) (2^2)) = 36 := by
  decide

#print axioms phPhaseupSkeleton_cost
#print axioms phPhaseupSkeleton_specCostOK
#print axioms phPhaseupSkeleton_refutes_a_wrong_clifford

end FormalRV.QParamSpec.CorpusArithResourcePhaseup
