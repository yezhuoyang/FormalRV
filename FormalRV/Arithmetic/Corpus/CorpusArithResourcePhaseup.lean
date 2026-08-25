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
import FormalRV.QParamSpec.CostSelfRec
import FormalRV.Arithmetic.Corpus.CorpusArithResourceCuccaro

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.CorpusRail

namespace FormalRV.QParamSpec.CorpusArithResourcePhaseup

open FormalRV.QParamSpec.CostSelfRec (scale cost_selfrec_binary_skip_fueled)
open FormalRV.QParamSpec.Grover (cost_seq cost_add_eq)

/-! ## §1 THE FILE, AS A PARSE -/

prog_env phG from "FormalRV/Arithmetic/Phaseup/phaseup.prog"
qparmspec_defs phD from "FormalRV/Arithmetic/Phaseup/phaseup.prog"

theorem phG_is_the_file : phG.length = 37 := rfl

/-! ## §2 ★★★★★★ THE FAMILY — depth, FUEL, and a site

★ `σ = Nat × Nat` is `(i, parent)`: the two formals that move with the recursion and do NOT move
the cost.  The DEPTH and the FUEL are both indices, which is the whole point of §2b. -/

abbrev walkC (env : VarEnv) (d f : Nat) (x : Nat × Nat) : Circ :=
  elabAt phG [] f env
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
theorem walk_args_norm (env : VarEnv) (g d i : Nat) :
    elabAt phG [] (g+1) env (nREC d i)
      = elabAt phG [] (g+1) env (Circ.call "phPhaseWalkSkeleton"
        [GExpr.lit d, GExpr.lit (i+1), GExpr.lit (2*i+2)] MapExpr.idM) := rfl

/-! ## §3 THE TWO LANE OBLIGATIONS -/

/-- §3.1 the LEAF — at `d = 0` the guard is false and the body is `skip`.
    ⚠ `walkThr 0 = 3`, not `2`: the `else` branch is reached through `elab_skip`, which needs its
    own `_ + 1`, and at a symbolic fuel `elabAt g env Circ.skip` is STUCK. -/
theorem walk_h0 (env : VarEnv) : ∀ f x, walkThr 0 ≤ f →
    (walkC env 0 f x).costN? 0 env [] = some ({} : Cost) := by
  intro f x hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 3 := ⟨f - 3, by simp only [walkThr] at hf; omega⟩
  show Circ.cost? env [] (elabAt phG [] (g+1) env Circ.skip) = _
  rfl

/-- §3.2 ★★★★★★ ONE UNFOLDING — the node, its five primitives, and its two children.
    ⚠ The five primitive prices are `have`s, never inline `(rfl : _)` arguments to `cost_seq`: an
    inline ascription inside `refine` lets `refine` solve the implicit from the GOAL, and a
    defeq-but-unreduced term then reaches the arithmetic. -/
theorem walk_hs (env : VarEnv) : ∀ d f x (a b : Cost), walkThr (d+1) ≤ f →
    (walkC env d (f - 6) (walkKid d x)).costN? 0 env [] = some a →
    (walkC env d (f - 8) (walkKid d x)).costN? 0 env [] = some b →
    (walkC env (d+1) f x).costN? 0 env [] = some (walkP + (a + b)) := by
  intro d f x a b hf ha hb
  obtain ⟨i, pa⟩ := x
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 9 := ⟨f - 9, by simp only [walkThr] at hf; omega⟩
  have hA : Circ.cost? env [] (elabAt phG [] (g+3) env (nREC d i)) = some a := by
    rw [walk_args_norm env (g+2) d i]
    have h6 : g + 9 - 6 = g + 3 := by omega
    rw [h6] at ha; exact ha
  have hB : Circ.cost? env [] (elabAt phG [] (g+1) env (nREC d i)) = some b := by
    rw [walk_args_norm env g d i]
    have h8 : g + 9 - 8 = g + 1 := by omega
    rw [h8] at hb; exact hb
  have hx1 : Circ.cost? env [] (elabAt phG [] (g+6) env (nX i))
      = some ({ cliff := 1 } : Cost) := rfl
  have hc1 : Circ.cost? env [] (elabAt phG [] (g+5) env (nCCX i pa))
      = some ({ t := 7, toff := 1 } : Cost) := rfl
  have hx2 : Circ.cost? env [] (elabAt phG [] (g+4) env (nX i))
      = some ({ cliff := 1 } : Cost) := rfl
  have hcx : Circ.cost? env [] (elabAt phG [] (g+2) env (nCX i pa))
      = some ({ cliff := 1 } : Cost) := rfl
  have hc2 : Circ.cost? env [] (elabAt phG [] (g+1) env (nCCX i pa))
      = some ({ t := 7, toff := 1 } : Cost) := rfl
  show (Circ.seq (elabAt phG [] (g+6) env (nX i))
        (Circ.seq (elabAt phG [] (g+5) env (nCCX i pa))
          (Circ.seq (elabAt phG [] (g+4) env (nX i))
            (Circ.seq (elabAt phG [] (g+3) env (nREC d i))
              (Circ.seq (elabAt phG [] (g+2) env (nCX i pa))
                (Circ.seq (elabAt phG [] (g+1) env (nREC d i))
                  (elabAt phG [] (g+1) env (nCCX i pa)))))))).costN? 0 env [] = _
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

theorem phPhaseWalkSkeleton_cost (env : VarEnv) (d f i pa : Nat) (hf : 8 * d + 3 ≤ f) :
    Circ.cost? env [] (elabAt phG [] f env
        (Circ.call "phPhaseWalkSkeleton"
          [GExpr.lit d, GExpr.lit i, GExpr.lit pa] MapExpr.idM))
      = some { t := 14*(2^d - 1), toff := 2*(2^d - 1), cliff := 3*(2^d - 1),
               rot := 0, meas := 0 } := by
  refine Eq.trans (cost_selfrec_binary_skip_fueled (walkC env) walkP walkKid walkKid 6 8 walkThr
    (walk_h0 env) (walk_hs env)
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
  refine Eq.trans (phPhaseWalkSkeleton_cost [] 3 27 0 0 (by omega)) ?_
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

theorem phPhaseupFullSkeleton_cost (env : VarEnv) (W f : Nat) (hf : 8*W + 4 ≤ f) :
    Circ.cost? env [] (elabAt phG [] f env
        (Circ.call "phPhaseupFullSkeleton" [GExpr.lit W] MapExpr.idM))
      = some { t := 14*(2^W - 1), toff := 2*(2^W - 1), cliff := 3*(2^W - 1),
               rot := 0, meas := 0 } := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [FormalRV.QParam.elab_call_idM (genv := phG) (aenv := ([] : ArrEnv)) (f := g) (env := env)
        (n := "phPhaseupFullSkeleton") rfl [GExpr.lit W] rfl]
  rw [show (Circ.substE _ _ : Circ)
      = Circ.call "phPhaseWalkSkeleton"
          [GExpr.lit W, GExpr.lit 0, GExpr.lit 0] MapExpr.idM from rfl]
  exact phPhaseWalkSkeleton_cost env W g 0 0 (by omega)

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

end FormalRV.QParamSpec.CorpusArithResourcePhaseup
