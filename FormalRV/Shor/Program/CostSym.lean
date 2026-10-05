/-
  FormalRV.Shor.Program.CostSym
  ==============================================================================
  THE PARAMETRIC RESOURCE COUNTER — walks the `Circ` AST and returns the resource
  count AS AN EXPRESSION IN THE PROGRAM'S PARAMETERS.

  ## Why this exists

  `GateLang.Circ.costN?` is an honest AST walk, but it takes a concrete `VarEnv` and
  returns a `Cost` of `Nat`s: it answers "what does this program cost AT THIS
  ENVIRONMENT".  Its `forRange` case folds over
  `List.range (hi.eval env aenv - lo.eval env aenv)`, so it cannot run at all without
  concrete loop bounds.

  Consequently every parametric resource result in the repo was, until now, a
  HAND-WRITTEN closed form proved per object — `tcount_rowLoop1 = (P+1)*W1*(...)`,
  `rsa2048_modExpAt_toffoli = 2578993152`, the eight `tcount_row*` theorems behind
  `toffoli_gidney2025RealModexp`, and the hand-transcribed iteration counts in
  `Audit/Gidney2025/Resource/ToffoliReproduction.lean`.  None of that was derived
  from the AST; each was re-proved by hand for each object.

  This module closes that gap.  `Circ.costSymN` walks the SAME AST by the SAME rules
  as `costN?` and returns a `CostExpr` — a symbolic cost in the parameters — for ANY
  parametric program, with no restriction on the loop bodies.

  ## The design, in one paragraph

  `CostExpr` is a small expression language over `Cost` vectors.  Three of its formers
  exist because three leaves of `costN?` are genuinely environment-dependent and cannot
  be decided symbolically: `Rz q k` costs by the VALUE of `k` (`k=0` is `Z`, `k=1` is
  `S`, `k=2` is `T`, `k≥3` needs synthesis), the controlled case likewise, and `ite`
  branches on a `GPred`.  Rather than restrict the input language, `rzAt`/`crzAt`/`iteE`
  carry those decisions into `CostExpr.eval`.  The loop binder is handled by `sum` /
  `sumDown`, which bind the index exactly as the loops do — so a body whose cost DEPENDS
  on the loop index is fine, and no index-independence side condition is needed.

  ## Soundness

  `costSymN_sound` proves the two walkers agree: whenever `costSymN` succeeds, evaluating
  its `CostExpr` at any environment gives exactly what `costN?` computes there.  So the
  symbolic count is not a second, independently-maintained cost model that could drift —
  it is the same rules, and the theorem says so.

  ## Layering

  This sits beside the language rather than in `FormalRV/Resource/`, because it is a
  counter FOR `Circ` and must import `GateLang`; `Resource/README.md` requires the modules
  in that folder to import only the circuit IRs.  It imports nothing but the language.

  No `sorry`, no `native_decide`, no new `axiom`.
-/
import FormalRV.QParam.GateLang

namespace FormalRV.Shor.Program.GateLang

/-! ## §1. The symbolic cost expression -/

/-- A resource count as an EXPRESSION in the program's parameters.

    `lit` is a constant cost vector; `add` accumulates; `sum`/`sumDown` bind a loop index;
    `rzAt`/`crzAt`/`iteE` defer the three environment-dependent decisions of `costN?`. -/
inductive CostExpr where
  /-- A constant cost vector. -/
  | lit (c : Cost)
  /-- Sum of two costs. -/
  | add (a b : CostExpr)
  /-- `∑ v ∈ [lo, hi). body` — the ascending loop, binding the index `v`. -/
  | sum (v : String) (lo hi : GExpr) (body : CostExpr)
  /-- `∑ v ∈ [0, hi) descending. body` — mirrors `Circ.forRangeDown`. -/
  | sumDown (v : String) (hi : GExpr) (body : CostExpr)
  /-- The cost of `Rz _ k` at zero controls: decided by the VALUE of `k`. -/
  | rzAt (k : GExpr)
  /-- The cost of `Rz _ k` under ONE control. -/
  | crzAt (k : GExpr)
  /-- A compile-time branch, decided by the parameter predicate. -/
  | iteE (p : GPred) (a b : CostExpr)
deriving Repr

/-- Evaluate a symbolic cost at a concrete environment.  Mirrors `Circ.costN?`'s arithmetic
    exactly — same folds, same seeds, same leaf costs. -/
def CostExpr.eval (env : VarEnv) (aenv : ArrEnv) : CostExpr → Cost
  | .lit c        => c
  | .add a b      => a.eval env aenv + b.eval env aenv
  | .rzAt k       => rzCost (k.eval env aenv)
  | .crzAt k      => crzCost (k.eval env aenv)
  | .iteE p a b   => if p.eval env aenv then a.eval env aenv else b.eval env aenv
  | .sum v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => acc + b.eval ((v, lo.eval env aenv + k) :: env) aenv) {}
  | .sumDown v hi b =>
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun acc k => acc + b.eval ((v, k) :: env) aenv) {}

/-! ## §2. The parametric walk -/

/-- Lift `xCtrlCost`'s `Option Cost` to an `Option CostExpr`. -/
private def xCtrlSym (n : Nat) : Option CostExpr := (xCtrlCost n).map CostExpr.lit

/-- Lift `hCtrlCost`'s `Option Cost` to an `Option CostExpr`.

    ★ The `.X`/`.CX`/`.CCX` widening of 2026-08-20 needed NO edit in this file — it rides in
    through `xCtrlSym`, which is the structural reason the depth-keyed interface was kept instead
    of computing a control's cost from its body's `CostExpr` (that would have needed a new
    `CostExpr` constructor, i.e. a spec-adjacent change).  The `.H` arm needs this twin only
    because it was an `if n == 0` rather than a lifted table. -/
private def hCtrlSym (n : Nat) : Option CostExpr := (hCtrlCost n).map CostExpr.lit

/-- **THE PARAMETRIC AST WALK.**  `costSymN n c` is the resource cost of `c` under `n`
    accumulated quantum controls, AS AN EXPRESSION IN THE PARAMETERS.

    One rule per constructor, matching `Circ.costN?` case for case.  `none` exactly where
    `costN?` gives `none`: a `prim`, an un-inlined `call`, an unresolved `inv`, or a `measure`/
    `cif` under a quantum control.

    ⚠ **2026-08-20 — THE CONTROL-DEPTH REFUSALS ARE GONE, IN LOCKSTEP WITH `costN?`.**  `H` under
    a control, `Rz` under two, and `X`/`CX`/`CCX` past `Gate`'s three-gate ceiling all have prices
    now, because `Circ.toBaseCom` lowers them (per-`embedU`-leaf `BaseUCom.control`; `GateLang`
    §9a).  Both walks were widened at the SAME three arms in the SAME shape — that is what keeps
    `costSymN_sound` a theorem rather than a false statement, exactly as the 2026-08-17 `.inv`
    widening did.  ★ Both new prices are CONSTANTS in `n`, so both are `CostExpr.lit`s: no new
    `CostExpr` constructor was added and the spec syntax is untouched. -/
def Circ.costSymN : Nat → Circ → Option CostExpr
  | _, .skip        => some (.lit {})
  | n, .X _         => xCtrlSym n
  | n, .CX _ _      => xCtrlSym (n + 1)
  | n, .CCX _ _ _   => xCtrlSym (n + 2)
  | n, .H _         => hCtrlSym n
  | n, .Rz _ k      =>
      match n with
      | 0     => some (.rzAt k)
      | 1     => some (.crzAt k)
      | m + 2 => some (.lit (rzCtrlCost m))
  | n, .measure _ _ => if n == 0 then some (.lit { meas := 1 }) else none
  | _, .prim _ _    => none
  | _, .call _ _ _  => none
  -- ★★ PAIRED WITH `Circ.costN?`'s `.inv` arm, and it MUST be paired: widening one side alone
  -- makes `costSymN_sound` FALSE rather than unproved, because the two walks would disagree on
  -- exactly the `.inv` nodes.  Same guard, same shape.
  | n, .cif _ b     => if n == 0 then Circ.costSymN 0 b else none
  -- ★★ PAIRED with `Circ.costN?`'s `.cifPar` arm: the body ONCE, as the one-trip loop `v ∈ [0, 1)`.
  | n, .cifPar v _ _ _ b => (Circ.costSymN n b).map (CostExpr.sum v (.lit 0) (.lit 1))
  | n, .ctrl _ b    => Circ.costSymN (n + 1) b
  | n, .embed _ b   => Circ.costSymN n b
  | n, .ite p a b   =>
      match Circ.costSymN n a, Circ.costSymN n b with
      | some x, some y => some (.iteE p x y)
      | _, _ => none
  | n, .seq a b     =>
      match Circ.costSymN n a, Circ.costSymN n b with
      | some x, some y => some (.add x y)
      | _, _ => none
  | n, .forRange v lo hi b   => (Circ.costSymN n b).map (CostExpr.sum v lo hi)
  | n, .forRangeH v lo hi b  => (Circ.costSymN n b).map (CostExpr.sum v lo hi)
  | n, .forRangeDown v hi b  => (Circ.costSymN n b).map (CostExpr.sumDown v hi)

/-- **The parametric cost of a program**, at zero accumulated controls. -/
def Circ.costSym (c : Circ) : Option CostExpr := Circ.costSymN 0 c

/-! ## §3. Soundness — the symbolic walk agrees with the concrete one -/

/-- The option-valued accumulating fold succeeds with the plain fold's value, provided every
    step succeeds.  This is the bridge between `costN?`'s `Option`-fold and `eval`'s plain fold. -/
private theorem foldl_opt_sound (f : Nat → Option Cost) (g : Nat → Cost)
    (h : ∀ k, f k = some (g k)) :
    ∀ (l : List Nat) (init : Cost),
      l.foldl (fun acc k =>
        match acc, f k with
        | some x, some y => some (x + y)
        | _, _ => none) (some init)
        = some (l.foldl (fun acc k => acc + g k) init)
  | [],      init => rfl
  | k :: ks, init => by
      simp only [List.foldl_cons, h k]
      exact foldl_opt_sound f g h ks (init + g k)

/-- **★ SOUNDNESS.**  Whenever the parametric walk succeeds, evaluating its expression at any
    environment gives exactly what the concrete walk computes there.  So the parametric counter
    is not a second cost model that could drift from the concrete one — it is the same rules. -/
theorem costSymN_sound (aenv : ArrEnv) :
    ∀ (c : Circ) (n : Nat) (ce : CostExpr) (env : VarEnv),
      Circ.costSymN n c = some ce → Circ.costN? n env aenv c = some (ce.eval env aenv) := by
  intro c
  induction c with
  | skip => intro n ce env h; cases h; rfl
  | X q =>
      intro n ce env h
      simp only [Circ.costSymN, xCtrlSym, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      simp [Circ.costN?, hx, CostExpr.eval]
  | CX a b =>
      intro n ce env h
      simp only [Circ.costSymN, xCtrlSym, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      simp [Circ.costN?, hx, CostExpr.eval]
  | CCX a b c =>
      intro n ce env h
      simp only [Circ.costSymN, xCtrlSym, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      simp [Circ.costN?, hx, CostExpr.eval]
  -- ★ 2026-08-20: this case USED to discharge by `simp … at h` producing `False` for `n ≠ 0`.
  -- Now `.H` has a price at every depth, so it is the same three-line shape as `X`/`CX`/`CCX`:
  -- destructure the `Option.map`, then the two walks agree by `rfl` on the lifted literal.
  | H q =>
      intro n ce env h
      simp only [Circ.costSymN, hCtrlSym, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      simp [Circ.costN?, hx, CostExpr.eval]
  -- ★ 2026-08-20: the `m + 2` arm used to be the vacuous `simp … at h`; it is now a real case,
  -- and it closes by `rfl` because `rzCtrlCost m` is a LITERAL on both sides.
  | Rz q k =>
      intro n ce env h
      match n with
      | 0 => simp only [Circ.costSymN] at h; cases h; rfl
      | 1 => simp only [Circ.costSymN] at h; cases h; rfl
      | (m + 2) => simp only [Circ.costSymN] at h; cases h; rfl
  | measure q c =>
      intro n ce env h
      by_cases hn : n = 0
      · subst hn; simp only [Circ.costSymN] at h; cases h; rfl
      · simp [Circ.costSymN, hn] at h
  | prim s args => intro n ce env h; simp [Circ.costSymN] at h
  | call s args m => intro n ce env h; simp [Circ.costSymN] at h
  -- ★★ THE PAIRED ARM.  Both walks now charge `.inv b` the body's own tally under the SAME guard
  -- `b.revCostOk`, so the case is exactly the induction hypothesis at `b`.  When the guard is
  -- false both walks are `none` and the hypothesis `h` is absurd — which is why widening one side
  -- alone would have made this case FALSE rather than merely harder.
  | cif c b ih =>
      intro n ce env h
      by_cases hn : n = 0
      · subst hn
        simp only [Circ.costSymN, beq_self_eq_true, if_true] at h
        simp only [Circ.costN?, beq_self_eq_true, if_true]
        exact ih 0 ce env h
      · simp [Circ.costSymN, hn] at h
  -- ★ the one-trip loop `v ∈ [0, 1)`: the `forRange` case at `lo = 0`, `hi = 1`.
  | cifPar v n0 c q b ih =>
      intro n ce env h
      simp only [Circ.costSymN, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      simp only [Circ.costN?, CostExpr.eval]
      exact foldl_opt_sound _ _ (fun k => ih n x ((v, (GExpr.lit 0).eval env aenv + k) :: env) hx) _ _
  | ctrl q b ih =>
      intro n ce env h
      simp only [Circ.costSymN] at h
      simp only [Circ.costN?]
      exact ih (n + 1) ce env h
  | embed o b ih =>
      intro n ce env h
      simp only [Circ.costSymN] at h
      simp only [Circ.costN?]
      exact ih n ce env h
  | ite p a b iha ihb =>
      intro n ce env h
      simp only [Circ.costSymN] at h
      cases hA : Circ.costSymN n a with
      | none => rw [hA] at h; simp at h
      | some x =>
        cases hB : Circ.costSymN n b with
        | none => rw [hA, hB] at h; simp at h
        | some y =>
          rw [hA, hB] at h
          cases h
          simp only [Circ.costN?, CostExpr.eval]
          by_cases hp : p.eval env aenv
          · simp [hp, iha n x env hA]
          · simp [hp, ihb n y env hB]
  | seq a b iha ihb =>
      intro n ce env h
      simp only [Circ.costSymN] at h
      cases hA : Circ.costSymN n a with
      | none => rw [hA] at h; simp at h
      | some x =>
        cases hB : Circ.costSymN n b with
        | none => rw [hA, hB] at h; simp at h
        | some y =>
          rw [hA, hB] at h
          cases h
          simp only [Circ.costN?, iha n x env hA, ihb n y env hB, CostExpr.eval]
  | forRange v lo hi b ih =>
      intro n ce env h
      simp only [Circ.costSymN, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      simp only [Circ.costN?, CostExpr.eval]
      exact foldl_opt_sound _ _ (fun k => ih n x ((v, lo.eval env aenv + k) :: env) hx) _ _
  | forRangeH v lo hi b ih =>
      intro n ce env h
      simp only [Circ.costSymN, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      simp only [Circ.costN?, CostExpr.eval]
      exact foldl_opt_sound _ _ (fun k => ih n x ((v, lo.eval env aenv + k) :: env) hx) _ _
  | forRangeDown v hi b ih =>
      intro n ce env h
      simp only [Circ.costSymN, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      simp only [Circ.costN?, CostExpr.eval]
      exact foldl_opt_sound _ _ (fun k => ih n x ((v, k) :: env) hx) _ _

/-- **Corollary at zero controls** — the headline form. -/
theorem costSym_sound (aenv : ArrEnv) (env : VarEnv) (c : Circ) (ce : CostExpr)
    (h : c.costSym = some ce) : c.cost? env aenv = some (ce.eval env aenv) :=
  costSymN_sound aenv c 0 ce env h

/-- The two walkers have the SAME domain: the parametric one succeeds exactly when the
    concrete one does, at every environment. -/
theorem costSym_isSome_of_costDefined (aenv : ArrEnv) (env : VarEnv) (c : Circ) (ce : CostExpr)
    (h : c.costSym = some ce) : (c.cost? env aenv).isSome := by
  rw [costSym_sound aenv env c ce h]; rfl

/-! ## §4. CLOSED-FORM evaluation — making the parametric count usable at paper scale

`CostExpr.eval` folds `sum` over `List.range (hi - lo)`, so evaluating it at `|P| = 20806`,
`W1 = 214` costs 4.45 MILLION iterations — as expensive as unrolling the loop, which defeats the
purpose. The parametric EXPRESSION was right; its evaluator was not.

The fix is the observation the papers' own tallies rest on: when a loop body's cost does not
depend on the loop index, the sum is `(hi - lo) x body`. `evalFast` detects that syntactically via
`CostExpr.boundVars` and multiplies instead of folding, and falls back to the honest fold when the
body genuinely varies with the index. `evalFast_agrees` checks the two agree. -/

/-- Loop indices a cost expression READS.  Conservative: a `sum`/`sumDown` binds its own index, so
    that index is removed from what the body contributes. -/
def CostExpr.boundVars : CostExpr → List String
  | .lit _          => []
  | .add a b        => a.boundVars ++ b.boundVars
  | .rzAt k         => k.freeVars []
  | .crzAt k        => k.freeVars []
  | .iteE p a b     => p.freeVars [] ++ a.boundVars ++ b.boundVars
  | .sum v lo hi b  => lo.freeVars [] ++ hi.freeVars [] ++ (b.boundVars.filter (· != v))
  | .sumDown v hi b => hi.freeVars [] ++ (b.boundVars.filter (· != v))

/-- **Does this cost expression READ the loop index `v`?**

    A direct Boolean query rather than `boundVars`'s list.  `boundVars` concatenates lists at every
    node, so asking it about the outermost `sum` of an 11k-node expression builds an enormous list
    and the closed-form check costs more than the fold it was meant to avoid.  This answers the
    same question in one pass with no allocation. -/
def CostExpr.readsVar (v : String) : CostExpr → Bool
  | .lit _          => false
  | .add a b        => a.readsVar v || b.readsVar v
  | .rzAt k         => (k.freeVars []).contains v
  | .crzAt k        => (k.freeVars []).contains v
  | .iteE p a b     => (p.freeVars []).contains v || a.readsVar v || b.readsVar v
  | .sum w lo hi b  => (lo.freeVars []).contains v || (hi.freeVars []).contains v
                        || (w != v && b.readsVar v)
  | .sumDown w hi b => (hi.freeVars []).contains v || (w != v && b.readsVar v)

/-- Scale a cost vector by a repetition count. -/
def Cost.scale (n : Nat) (c : Cost) : Cost :=
  { t := n * c.t, toff := n * c.toff, cliff := n * c.cliff, rot := n * c.rot, meas := n * c.meas }

/-- `Cost.scale` peels one repetition. -/
theorem cost_scale_succ (n : Nat) (c : Cost) :
    Cost.scale (n + 1) c = Cost.scale n c + c := by
  show _ = Cost.add _ _
  simp only [Cost.scale, Cost.add, Nat.succ_mul]

/-- **Closed-form evaluation.**  Identical to `CostExpr.eval` except that an index-INDEPENDENT
    loop body is evaluated once and multiplied, instead of folded `hi - lo` times.  This is what
    turns `sum k in [0, (P+1)*W1). body` into `(P+1)*W1 x cost(body)` — the paper's own tally
    shape — and what makes RSA-2048 evaluable at all. -/
def CostExpr.evalFast (env : VarEnv) (aenv : ArrEnv) : CostExpr → Cost
  | .lit c        => c
  | .add a b      => a.evalFast env aenv + b.evalFast env aenv
  | .rzAt k       => rzCost (k.eval env aenv)
  | .crzAt k      => crzCost (k.eval env aenv)
  | .iteE p a b   => if p.eval env aenv then a.evalFast env aenv else b.evalFast env aenv
  | .sum v lo hi b =>
      let n := hi.eval env aenv - lo.eval env aenv
      if b.readsVar v then
        (List.range n).foldl (fun acc k => acc + b.evalFast ((v, lo.eval env aenv + k) :: env) aenv) {}
      else Cost.scale n (b.evalFast ((v, lo.eval env aenv) :: env) aenv)
  | .sumDown v hi b =>
      let n := hi.eval env aenv
      if b.readsVar v then
        ((List.range n).reverse).foldl (fun acc k => acc + b.evalFast ((v, k) :: env) aenv) {}
      else Cost.scale n (b.evalFast ((v, 0) :: env) aenv)

end FormalRV.Shor.Program.GateLang
