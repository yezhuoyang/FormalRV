import FormalRV.QParamSpec.QParam.QParamAst

/-!
# Named evaluator steps for parsed spec expressions

This module names the `SExpr.evalF` steps a parsed `resource` or `outcomes` column reduces through
(`evalF_add_any`, `evalF_var_any`, `evalF_lit_any` and the others), so that a `simp` set descends through
the arithmetic and stops at a `Σ` (`evalF_sum'`) instead of unfolding it. It adds the boundaries from `ℂ`
to `ℤ` (`toI_intCast`), the popcount spec function `popCount` with `evalF_popcount`, the natural-number
`Σ` and powers of two (`evalF_sum_nat`, `evalF_pow_two_var`), and natural-number bridges for `+`, `−`,
`·` and `//`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.QParamSpec

/-! ## §1 The arms, named — a `simp` set that stops at `Σ` -/

theorem evalF_add' (de : DefEnv) (c : Ctx) (a b : SExpr) :
    SExpr.evalF de 64 c (.add a b) = SExpr.evalF de 64 c a + SExpr.evalF de 64 c b := by
  simp [SExpr.evalF]

/-- **`.add` AT ANY FUEL.**  The primed arms above are pinned at the literal fuel 64 the lanes
    use, which is right for them — but the STRUCTURAL rules of `QParamCompose` quantify `fuel`, so
    the sum rule needs the fuel-polymorphic form.  Only the arms that do NOT recurse through
    `.app` may be stated this way; `.app` is the one fuel-consuming constructor. -/
theorem evalF_add_any (de : DefEnv) (f : Nat) (c : Ctx) (a b : SExpr) :
    SExpr.evalF de f c (.add a b) = SExpr.evalF de f c a + SExpr.evalF de f c b := by
  simp [SExpr.evalF]

/-- The rest of the fuel-polymorphic arms, for the same reason as `evalF_add_any`.  Every one of
    these constructors is fuel-TRANSPARENT — only `.app` consumes fuel — so the primed fuel-64
    versions above and these agree wherever both apply. -/
theorem evalF_neg_any (de : DefEnv) (f : Nat) (c : Ctx) (a : SExpr) :
    SExpr.evalF de f c (.neg a) = -(SExpr.evalF de f c a) := by simp [SExpr.evalF]

theorem evalF_sub_any (de : DefEnv) (f : Nat) (c : Ctx) (a b : SExpr) :
    SExpr.evalF de f c (.sub a b) = SExpr.evalF de f c a - SExpr.evalF de f c b := by
  simp [SExpr.evalF]

theorem evalF_mul_any (de : DefEnv) (f : Nat) (c : Ctx) (a b : SExpr) :
    SExpr.evalF de f c (.mul a b) = SExpr.evalF de f c a * SExpr.evalF de f c b := by
  simp [SExpr.evalF]

theorem evalF_lit_any (de : DefEnv) (f : Nat) (c : Ctx) (m : Nat) :
    SExpr.evalF de f c (.lit m) = ((m : ℕ) : ℂ) := by simp [SExpr.evalF]

theorem evalF_var_any (de : DefEnv) (f : Nat) (c : Ctx) (v : String) :
    SExpr.evalF de f c (.var v) = c.lookupVar v := by simp [SExpr.evalF]

theorem evalF_max_any (de : DefEnv) (f : Nat) (c : Ctx) (a b : SExpr) :
    SExpr.evalF de f c (.max a b)
      = (if (SExpr.evalF de f c a).re ≤ (SExpr.evalF de f c b).re
         then SExpr.evalF de f c b else SExpr.evalF de f c a) := by simp [SExpr.evalF]

theorem evalF_min_any (de : DefEnv) (f : Nat) (c : Ctx) (a b : SExpr) :
    SExpr.evalF de f c (.min a b)
      = (if (SExpr.evalF de f c a).re ≤ (SExpr.evalF de f c b).re
         then SExpr.evalF de f c a else SExpr.evalF de f c b) := by simp [SExpr.evalF]

/-- The ℕ bridge for `.min`: `SExpr.min` compares real parts, so at two ℕ-valued arguments it is
    the ℕ minimum. -/
theorem evalF_min_nat (de : DefEnv) (f : Nat) (c : Ctx) (a b : SExpr) (av bv : Nat)
    (ha : SExpr.evalF de f c a = ((av : ℕ) : ℂ)) (hb : SExpr.evalF de f c b = ((bv : ℕ) : ℂ)) :
    SExpr.evalF de f c (.min a b) = ((min av bv : ℕ) : ℂ) := by
  rw [evalF_min_any, ha, hb]
  by_cases h : av ≤ bv
  · have hre : (((av : ℕ) : ℂ)).re ≤ (((bv : ℕ) : ℂ)).re := by
      simp only [Complex.natCast_re]; exact_mod_cast h
    rw [ite_eq_left hre, Nat.min_eq_left h]
  · have hre : ¬ (((av : ℕ) : ℂ)).re ≤ (((bv : ℕ) : ℂ)).re := by
      simp only [Complex.natCast_re, not_le]
      exact_mod_cast (by omega : bv < av)
    rw [ite_eq_right hre, Nat.min_eq_right (by omega)]

theorem evalF_iteCmp_any (de : DefEnv) (f : Nat) (c : Ctx) (op : CmpOp) (l r a b : SExpr) :
    SExpr.evalF de f c (.iteCmp op l r a b)
      = (if cmpHolds op (SExpr.evalF de f c l) (SExpr.evalF de f c r)
         then SExpr.evalF de f c a else SExpr.evalF de f c b) := by
  simp [SExpr.evalF]

/-- The value of a printed `2 * L`. -/
theorem twice_value (de : DefEnv) (F : Nat) (c : Ctx) (x : SExpr) :
    (SExpr.evalF de F c (.mul (.lit 2) x)).re = 2 * (SExpr.evalF de F c x).re := by
  simp [SExpr.evalF]

theorem evalF_fdiv_any (de : DefEnv) (f : Nat) (c : Ctx) (a b : SExpr) :
    SExpr.evalF de f c (.fdiv a b)
      = (if toI (SExpr.evalF de f c b) = 0 then 0
         else ((Int.fdiv (toI (SExpr.evalF de f c a)) (toI (SExpr.evalF de f c b)) : ℤ) : ℂ)) := by
  simp [SExpr.evalF]

theorem evalF_mod_any (de : DefEnv) (f : Nat) (c : Ctx) (a b : SExpr) :
    SExpr.evalF de f c (.mod a b)
      = (if toI (SExpr.evalF de f c b) = 0 then 0
         else ((Int.emod (toI (SExpr.evalF de f c a)) (toI (SExpr.evalF de f c b)) : ℤ) : ℂ)) := by
  simp [SExpr.evalF]

theorem evalF_shr_any (de : DefEnv) (f : Nat) (c : Ctx) (a b : SExpr) :
    SExpr.evalF de f c (.shr a b)
      = ((Int.fdiv (toI (SExpr.evalF de f c a)) (2 ^ toN (SExpr.evalF de f c b)) : ℤ) : ℂ) := by
  simp [SExpr.evalF]

theorem evalF_xor_any (de : DefEnv) (f : Nat) (c : Ctx) (a b : SExpr) :
    SExpr.evalF de f c (.xor a b)
      = ((Nat.xor (toN (SExpr.evalF de f c a)) (toN (SExpr.evalF de f c b)) : ℕ) : ℂ) := by
  simp [SExpr.evalF]

theorem evalF_isqrt_any (de : DefEnv) (f : Nat) (c : Ctx) (a : SExpr) :
    SExpr.evalF de f c (.isqrt a) = ((Nat.sqrt (toN (SExpr.evalF de f c a)) : ℕ) : ℂ) := by
  simp [SExpr.evalF]

theorem evalF_ilog2_any (de : DefEnv) (f : Nat) (c : Ctx) (a : SExpr) :
    SExpr.evalF de f c (.ilog2 a) = ((Nat.log 2 (toN (SExpr.evalF de f c a)) : ℕ) : ℂ) := by
  simp [SExpr.evalF]

theorem evalF_floorE_any (de : DefEnv) (f : Nat) (c : Ctx) (a : SExpr) :
    SExpr.evalF de f c (.floorE a) = ((toI (SExpr.evalF de f c a) : ℤ) : ℂ) := by
  simp [SExpr.evalF]

theorem evalF_sub' (de : DefEnv) (c : Ctx) (a b : SExpr) :
    SExpr.evalF de 64 c (.sub a b) = SExpr.evalF de 64 c a - SExpr.evalF de 64 c b := by
  simp [SExpr.evalF]

theorem evalF_mul' (de : DefEnv) (c : Ctx) (a b : SExpr) :
    SExpr.evalF de 64 c (.mul a b) = SExpr.evalF de 64 c a * SExpr.evalF de 64 c b := by
  simp [SExpr.evalF]

theorem evalF_var' (de : DefEnv) (c : Ctx) (v : String) :
    SExpr.evalF de 64 c (.var v) = c.lookupVar v := by
  simp [SExpr.evalF]

theorem evalF_lit' (de : DefEnv) (c : Ctx) (m : Nat) :
    SExpr.evalF de 64 c (.lit m) = ((m : ℕ) : ℂ) := by
  simp [SExpr.evalF]

theorem evalF_shr' (de : DefEnv) (c : Ctx) (a b : SExpr) :
    SExpr.evalF de 64 c (.shr a b)
      = ((Int.fdiv (toI (SExpr.evalF de 64 c a))
            (2 ^ toN (SExpr.evalF de 64 c b)) : ℤ) : ℂ) := by
  simp [SExpr.evalF]

theorem evalF_mod' (de : DefEnv) (c : Ctx) (a b : SExpr) :
    SExpr.evalF de 64 c (.mod a b)
      = (if toI (SExpr.evalF de 64 c b) = 0 then 0
         else ((Int.emod (toI (SExpr.evalF de 64 c a))
                  (toI (SExpr.evalF de 64 c b)) : ℤ) : ℂ)) := by
  simp [SExpr.evalF]

/-- The `if … then … else` of `GRAMMAR.md` §1, which DJ's `depth:` key is written in. -/
theorem evalF_iteCmp' (de : DefEnv) (c : Ctx) (op : CmpOp) (l r a b : SExpr) :
    SExpr.evalF de 64 c (.iteCmp op l r a b)
      = (if cmpHolds op (SExpr.evalF de 64 c l) (SExpr.evalF de 64 c r)
         then SExpr.evalF de 64 c a else SExpr.evalF de 64 c b) := by
  simp [SExpr.evalF]

/-- See the header: the `Σ` arm folds over a coerced LIST. -/
theorem foldl_cast_list (l : List ℕ) (g : ℂ → ℂ → ℂ) (init : ℂ) :
    (l >>= fun a => pure ((a : ℕ) : ℂ)).foldl g init
      = l.foldl (fun acc j => g acc ((j : ℕ) : ℂ)) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih => simpa using ih (g init ((a : ℕ) : ℂ))

theorem evalF_sum' (de : DefEnv) (c : Ctx) (v : String) (bd bo : SExpr) :
    SExpr.evalF de 64 c (.sum v bd bo)
      = (List.range (toN (SExpr.evalF de 64 c bd))).foldl
          (fun acc j => acc + SExpr.evalF de 64 (c.withVar v ((j : ℕ) : ℂ)) bo) 0 := by
  simp only [SExpr.evalF]
  exact foldl_cast_list _ _ _

/-- `Σ` at any fuel — `.sum` passes fuel through untouched, which is exactly why a nested
    `Σ … define(…)` can be peeled one `.app` at a time. -/
theorem evalF_sum_any (de : DefEnv) (f : Nat) (c : Ctx) (v : String) (bd bo : SExpr) :
    SExpr.evalF de f c (.sum v bd bo)
      = (List.range (toN (SExpr.evalF de f c bd))).foldl
          (fun acc j => acc + SExpr.evalF de f (c.withVar v ((j : ℕ) : ℂ)) bo) 0 := by
  simp only [SExpr.evalF]
  exact foldl_cast_list _ _ _

theorem evalF_idx_any (de : DefEnv) (f : Nat) (c : Ctx) (nm : String) (i : SExpr) :
    SExpr.evalF de f c (.idx nm i) = c.lookupArr nm (toN (SExpr.evalF de f c i)) := by
  simp [SExpr.evalF]

/-- **THE ONE FUEL-CONSUMING ARM, UNFOLDED ONCE.**

THE SUBSTITUTION IS A `Ctx` PREPEND, NOT A SYNTACTIC SUBST.  The callee's parameters SHADOW the
caller's bindings of the same name, and the caller's own bindings stay visible underneath — so a
`define` body that mentions a name it does not bind reads the CALLER's value.  That is the shipped
semantics (`SExpr.evalF` in `FormalRV/QParamSpec/QParam/QParamExpr.lean`); this lemma just names it. -/
theorem evalF_app_any (de : DefEnv) (f : Nat) (c : Ctx) (nm k : String) (args : List SExpr)
    (d : Defn) (hfind : de.find? (fun p => p.1 == nm) = some (k, d)) :
    SExpr.evalF de (f + 1) c (.app nm args)
      = SExpr.evalF de f
          { c with vars := (d.params.zip (args.map (fun a => SExpr.evalF de f c a))) ++ c.vars }
          d.body := by
  simp [SExpr.evalF, hfind]

/-! ## §2 The two ℂ → ℤ boundaries -/

/-- the companion of `toI_natCast`, and what `.shr` produces. -/
theorem toI_intCast (z : ℤ) : toI ((z : ℂ)) = z := by
  simp [toI]

/-- the shape every `specCostOK` / `specLayeringOK` clause reduces to. -/
theorem toI_of_natCast_eq {z : ℂ} {m : ℕ} (h : z = ((m : ℕ) : ℂ)) : (m : ℤ) = toI z := by
  rw [h, toI_natCast]

/-! ## §3 The popcount — the one spec function every lane inlines

BOTH DJ AND GROVER NEED IT, AND BOTH DESIGN-CORPUS FILES DECLARE IT AS A `define`
(`popCountBelow` in `FormalRV/Examples/Primer/primer.prog`, `zeroBits` in `FormalRV/Examples/Grover/Grover.prog`).  Neither can
be used as declared: `zeroBits` is RECURSIVE, hence fuel-bounded, and `popCountBelow` reaches DJ
only through `use primer.prog`, which is NOT file inclusion — the reader has no such mechanism,
so the name would resolve to nothing and evaluate to `0`.  Both lanes therefore inline
`Σ i < n . (x >> i) % 2`, and this section is the proof that the inlining is the same function. -/

/-- The popcount of the low `n` bits, as the tree's own `List.filter` count.
    `FormalRV/Examples/DJ/GadgetSpec.lean`'s `popCountBelow n a` is this with the arguments SWAPPED. -/
def popCount (s n : Nat) : Nat := ((List.range n).filter (fun i => s.testBit i)).length

theorem popCount_succ (s m : Nat) :
    popCount s (m + 1) = popCount s m + (if s.testBit m then 1 else 0) := by
  simp only [popCount, List.range_succ, List.filter_append, List.length_append]
  cases h : s.testBit m <;> simp [h]

/-- `(x >> i) % 2` in the spec language IS `Nat.testBit x i`, as a `0`/`1` in ℂ.  `.shr` is
    `Int.fdiv` by `2^i` and `.mod` is `Int.emod`; at a NON-NEGATIVE `x` both agree with the ℕ
    operations, which is what makes the cast go through. -/
theorem evalF_shr_nat (de : DefEnv) (c : Ctx) (nm iv : String) (s i : Nat)
    (hs : c.lookupVar nm = ((s : ℕ) : ℂ)) (hi : c.lookupVar iv = ((i : ℕ) : ℂ)) :
    SExpr.evalF de 64 c (.shr (.var nm) (.var iv)) = (((s / 2 ^ i : ℕ) : ℤ) : ℂ) := by
  rw [evalF_shr', evalF_var', evalF_var', hs, hi]
  simp only [toI_natCast, toN, Int.toNat_natCast]
  congr 1
  rw [show ((2 : ℤ) ^ i) = ((2 ^ i : ℕ) : ℤ) by push_cast; ring]
  exact (Int.ofNat_fdiv s (2 ^ i)).symm

theorem evalF_bit (de : DefEnv) (c : Ctx) (nm iv : String) (s i : Nat)
    (hs : c.lookupVar nm = ((s : ℕ) : ℂ)) (hi : c.lookupVar iv = ((i : ℕ) : ℂ)) :
    SExpr.evalF de 64 c (.mod (.shr (.var nm) (.var iv)) (.lit 2))
      = ((if s.testBit i then 1 else 0 : ℕ) : ℂ) := by
  have hbit : (if s.testBit i then (1 : ℕ) else 0) = s / 2 ^ i % 2 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : s / 2 ^ i % 2 = 1
    · simp [h]
    · have h0 : s / 2 ^ i % 2 = 0 := by omega
      simp [h0]
  rw [hbit, evalF_mod', evalF_shr_nat de c nm iv s i hs hi, evalF_lit', toI_natCast, toI_intCast,
    ite_eq_right (by norm_num : ¬((2 : ℕ) : ℤ) = 0)]
  norm_cast

/-- **THE PARSED `Σ` IS THE POPCOUNT.**  Proved by generalising over the fold's accumulator,
    which is what makes the induction go through at every prefix rather than only at `n`. -/
theorem evalF_popcount (de : DefEnv) (c : Ctx) (nm bnd : String) (n s : Nat)
    (hn : c.lookupVar bnd = ((n : ℕ) : ℂ)) (hs : c.lookupVar nm = ((s : ℕ) : ℂ))
    (hne : nm ≠ "i") :
    SExpr.evalF de 64 c
        (.sum "i" (.var bnd) (.mod (.shr (.var nm) (.var "i")) (.lit 2)))
      = ((popCount s n : ℕ) : ℂ) := by
  -- `hne` is load-bearing: the `Σ` binds `i` at the FRONT of `vars`, so a summand naming a
  --   variable actually called `i` would read the loop counter instead of the `params` entry.
  have hne' : ("i" == nm) = false := by
    rw [beq_eq_false_iff_ne]; exact fun h => hne h.symm
  have hlook : ∀ j : Nat, (c.withVar "i" ((j : ℕ) : ℂ)).lookupVar nm = ((s : ℕ) : ℂ) := by
    intro j
    have hfind : ((("i", ((j : ℕ) : ℂ)) :: c.vars).find? (fun p => p.1 == nm))
        = c.vars.find? (fun p => p.1 == nm) := by
      simp [List.find?_cons, hne']
    simp only [Ctx.withVar, Ctx.lookupVar, hfind]
    exact hs
  have hlooki : ∀ j : Nat, (c.withVar "i" ((j : ℕ) : ℂ)).lookupVar "i" = ((j : ℕ) : ℂ) := by
    intro j; simp [Ctx.withVar, Ctx.lookupVar]
  have key : ∀ (m : Nat) (acc : ℂ),
      (List.range m).foldl
          (fun a j => a + SExpr.evalF de 64 (c.withVar "i" ((j : ℕ) : ℂ))
            (.mod (.shr (.var nm) (.var "i")) (.lit 2))) acc
        = acc + ((popCount s m : ℕ) : ℂ) := by
    intro m
    induction m with
    | zero => intro acc; simp [popCount]
    | succ t ih =>
        intro acc
        rw [List.range_succ, List.foldl_append, ih]
        simp only [List.foldl_cons, List.foldl_nil]
        rw [evalF_bit de _ nm "i" s t (hlook t) (hlooki t), popCount_succ]
        cases h : s.testBit t <;> simp [h] <;> push_cast <;> ring
  rw [evalF_sum', evalF_var', hn, toN, toI_natCast]
  norm_num
  rw [key n 0]
  simp

/-! ## §4 The ℕ-valued `Σ`, and `2^d`

§3's `evalF_popcount` is pinned to ONE summand shape (`(x >> i) % 2`) at ONE fuel.  Lookup's
`clifford` line is `Σ k < 2^d . wordPop(W, T[k])` — a `Σ` over a `define` CALL over an ARRAY READ,
with a second `Σ` inside the callee's body.  Rather than write a fourth bespoke popcount lemma, this
section states the general fact once: **a `Σ` whose body reads as a ℕ-valued function of the index
reads as that function's ℕ sum.** -/

/-- **THE `Σ` RULE.**  General in the fuel, the binder name, the bound and the body. -/
theorem evalF_sum_nat (de : DefEnv) (f : Nat) (c : Ctx) (v : String) (bd bo : SExpr)
    (n : Nat) (g : Nat → Nat) (hn : toN (SExpr.evalF de f c bd) = n)
    (hpt : ∀ j, j < n → SExpr.evalF de f (c.withVar v ((j : ℕ) : ℂ)) bo = ((g j : ℕ) : ℂ)) :
    SExpr.evalF de f c (.sum v bd bo) = (((((List.range n).map g).sum : ℕ)) : ℂ) := by
  rw [evalF_sum_any, hn]
  have key : ∀ m, m ≤ n → ∀ acc : ℂ,
      (List.range m).foldl (fun a j => a + SExpr.evalF de f (c.withVar v ((j : ℕ) : ℂ)) bo) acc
        = acc + ((((List.range m).map g).sum : ℕ) : ℂ) := by
    intro m
    induction m with
    | zero => intro _ acc; simp
    | succ t ih =>
        intro ht acc
        rw [List.range_succ, List.foldl_append, ih (by omega)]
        simp only [List.foldl_cons, List.foldl_nil, List.map_append, List.sum_append,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        rw [hpt t (by omega)]
        push_cast
        ring
  rw [key n le_rfl 0, zero_add]

/-- `2^e` where the exponent is a bound VARIABLE.  `.pow` evaluates through `toI`, so the result
    is a ℂ `zpow`; this is the bridge back to the ℕ the `Cost` fields live in. -/
theorem evalF_pow_any (de : DefEnv) (f : Nat) (c : Ctx) (a b : SExpr) :
    SExpr.evalF de f c (.pow a b)
      = (SExpr.evalF de f c a) ^ toI (SExpr.evalF de f c b) := by simp [SExpr.evalF]

theorem evalF_sqrt_any (de : DefEnv) (f : Nat) (c : Ctx) (a : SExpr) :
    SExpr.evalF de f c (.sqrt a) = (Real.sqrt (SExpr.evalF de f c a).re : ℂ) := by
  simp [SExpr.evalF]

theorem evalF_div_any (de : DefEnv) (f : Nat) (c : Ctx) (a b : SExpr) :
    SExpr.evalF de f c (.div a b) = SExpr.evalF de f c a / SExpr.evalF de f c b := by
  simp [SExpr.evalF]

theorem evalF_pow_two_var (de : DefEnv) (f : Nat) (c : Ctx) (v : String) (e : Nat)
    (hv : c.lookupVar v = ((e : ℕ) : ℂ)) :
    SExpr.evalF de f c (.pow (.lit 2) (.var v)) = ((2 ^ e : ℕ) : ℂ) := by
  rw [evalF_pow_any, evalF_lit_any, evalF_var_any, hv, toI_natCast]
  rw [zpow_natCast]
  push_cast
  ring

/-! ## §5 The ℕ bridges for `+`, `−`, `·` and `//`

**`//` needs its own arm, and a whole lane depends on it.**  `SExpr.evalF` is ℂ-valued and
`.fdiv` lands in `Int.fdiv`, so without `evalF_fdiv_nat` a `resource` entry that reaches an integer
division has no route back to the ℕ a `Cost` field lives in.  `evalF_shr_nat` covers the `2^i`
special case only.  In `FormalRV/Audit/GidneyEkera2021/Resource/Logical/Summary/ResourceProof.lean`
`pieceCount(bits, gSep) = ceilDiv(bits, gSep) = (bits + gSep − 1)//gSep` sits inside `regWidth`,
and `regWidth` sits inside `readout`, `gLaRunwayAt`, `gModExpIdealLoaded` and `ge2021Ideal` alike.

These are stated at ARBITRARY sub-expressions with their ℕ values as hypotheses, not at `.var`s,
so they COMPOSE: the value of a nested `define` call is fed in as `ha`/`hb` and the same four
lemmas walk any arithmetic tree.  `.sub` needs `bv ≤ av` and there is no way around it — ℂ
subtraction is not ℕ subtraction, and a lemma without that hypothesis would be FALSE, not merely
weaker. -/

theorem evalF_add_nat (de : DefEnv) (f : Nat) (c : Ctx) (a b : SExpr) (av bv : Nat)
    (ha : SExpr.evalF de f c a = ((av : ℕ) : ℂ)) (hb : SExpr.evalF de f c b = ((bv : ℕ) : ℂ)) :
    SExpr.evalF de f c (.add a b) = ((av + bv : ℕ) : ℂ) := by
  rw [evalF_add_any, ha, hb]; push_cast; ring

theorem evalF_mul_nat (de : DefEnv) (f : Nat) (c : Ctx) (a b : SExpr) (av bv : Nat)
    (ha : SExpr.evalF de f c a = ((av : ℕ) : ℂ)) (hb : SExpr.evalF de f c b = ((bv : ℕ) : ℂ)) :
    SExpr.evalF de f c (.mul a b) = ((av * bv : ℕ) : ℂ) := by
  rw [evalF_mul_any, ha, hb]; push_cast; ring

/-- `hle` IS LOAD-BEARING.  `evalF` subtracts in ℂ; ℕ truncates at zero.  Without `bv ≤ av` the
    two disagree on exactly the inputs a `requires` is there to exclude. -/
theorem evalF_sub_nat (de : DefEnv) (f : Nat) (c : Ctx) (a b : SExpr) (av bv : Nat)
    (hle : bv ≤ av)
    (ha : SExpr.evalF de f c a = ((av : ℕ) : ℂ)) (hb : SExpr.evalF de f c b = ((bv : ℕ) : ℂ)) :
    SExpr.evalF de f c (.sub a b) = ((av - bv : ℕ) : ℂ) := by
  rw [evalF_sub_any, ha, hb, Nat.cast_sub hle]

/-- **THE DIVISION BRIDGE.**  `.fdiv` at two NON-NEGATIVE arguments is ℕ division.

    The `bv = 0` case is not excluded and does not need to be: the spec language returns `0` on a
    zero divisor and `Nat.div _ 0` is `0` as well, so the two agree there too.  That is worth
    stating rather than hypothesising away — a `0 < bv` side condition would have propagated into
    every column that uses it. -/
theorem evalF_fdiv_nat (de : DefEnv) (f : Nat) (c : Ctx) (a b : SExpr) (av bv : Nat)
    (ha : SExpr.evalF de f c a = ((av : ℕ) : ℂ)) (hb : SExpr.evalF de f c b = ((bv : ℕ) : ℂ)) :
    SExpr.evalF de f c (.fdiv a b) = ((av / bv : ℕ) : ℂ) := by
  rw [evalF_fdiv_any, ha, hb, toI_natCast, toI_natCast]
  have key : Int.fdiv ((av : ℕ) : ℤ) ((bv : ℕ) : ℤ) = ((av / bv : ℕ) : ℤ) :=
    (Int.ofNat_fdiv av bv).symm
  rcases Nat.eq_zero_or_pos bv with h | h
  · subst h; simp
  · have hb0 : ((bv : ℕ) : ℤ) ≠ 0 := by
      have : bv ≠ 0 := by omega
      exact_mod_cast this
    rw [ite_eq_right hb0, key]
    simp only [Int.cast_natCast]

/-- The `%` companion.  `0 < bv` IS REQUIRED HERE and is NOT required by `evalF_fdiv_nat`: the
    spec language returns `0` on a zero divisor, `Nat.div _ 0` is `0` too — but `Nat.mod _ 0` is the
    DIVIDEND.  The two arms of the same `if` disagree in one case and agree in the other, which is
    exactly the sort of asymmetry a shared hypothesis would have hidden. -/
theorem evalF_mod_nat (de : DefEnv) (f : Nat) (c : Ctx) (a b : SExpr) (av bv : Nat)
    (hbv : 0 < bv)
    (ha : SExpr.evalF de f c a = ((av : ℕ) : ℂ)) (hb : SExpr.evalF de f c b = ((bv : ℕ) : ℂ)) :
    SExpr.evalF de f c (.mod a b) = ((av % bv : ℕ) : ℂ) := by
  rw [evalF_mod_any, ha, hb, toI_natCast, toI_natCast]
  have key : Int.emod ((av : ℕ) : ℤ) ((bv : ℕ) : ℤ) = ((av % bv : ℕ) : ℤ) :=
    (Int.natCast_mod av bv).symm
  have hb0 : ((bv : ℕ) : ℤ) ≠ 0 := by
    have : bv ≠ 0 := by omega
    exact_mod_cast this
  rw [ite_eq_right hb0, key]
  simp only [Int.cast_natCast]

/-- `(e >> k) % 2` at ANY fuel and ANY two binder names — the fuel-general `evalF_bit`. -/
theorem evalF_bit_any (de : DefEnv) (f : Nat) (c : Ctx) (nm iv : String) (sv i : Nat)
    (hs : c.lookupVar nm = ((sv : ℕ) : ℂ)) (hi : c.lookupVar iv = ((i : ℕ) : ℂ)) :
    SExpr.evalF de f c (.mod (.shr (.var nm) (.var iv)) (.lit 2))
      = ((if sv.testBit i then 1 else 0 : ℕ) : ℂ) := by
  have hshr : SExpr.evalF de f c (.shr (.var nm) (.var iv)) = (((sv / 2 ^ i : ℕ) : ℤ) : ℂ) := by
    rw [evalF_shr_any, evalF_var_any, evalF_var_any, hs, hi]
    simp only [toI_natCast, toN, Int.toNat_natCast]
    congr 1
    rw [show ((2 : ℤ) ^ i) = ((2 ^ i : ℕ) : ℤ) by push_cast; ring]
    exact (Int.ofNat_fdiv sv (2 ^ i)).symm
  have hbit : (if sv.testBit i then (1 : ℕ) else 0) = sv / 2 ^ i % 2 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : sv / 2 ^ i % 2 = 1
    · simp [h]
    · have h0 : sv / 2 ^ i % 2 = 0 := by omega
      simp [h0]
  rw [hbit, evalF_mod_any, hshr, evalF_lit_any, toI_intCast, toI_natCast,
    ite_eq_right (by norm_num : ¬((2 : ℕ) : ℤ) = 0)]
  norm_cast

end FormalRV.QParamSpec.QParamSpec
