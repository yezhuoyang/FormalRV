import FormalRV.Descent.Passes.Noise.NoiseCount
import FormalRV.Descent.Passes.Budget.WindowBudget

/-!
# The step counts as specification expressions

A printed row states its logical-error term with the step counts `N_L`, `N_T` of the program.  This
module writes those counts in the specification language, one `define` per gadget and count —
`NL_g(params)`, `NT_g(params)` — and proves that the expression is at least the count of the
instantiated program (`renderLin_sound`), recursion included.

* A body's count is kept as a linear form `c + t₁ + … + tₙ` (`Lin`): the constant `c` sums its
  leaves, and each `tᵢ` is a call `NL_g(args)`, a loop `Σ v < hi . body` (guarded by
  `if v < lo then 0 else …` when the loop does not start at `0`), a decided branch
  `if … then … else …`, or a synthesis request of depth `d`, charged `synthBits[d]` (for `N_L`) or
  `tSynth[d]` (for `N_T`).
* Index arithmetic is `sidx`, the resource emitter's translation (`ResourceExpressions.index`):
  truncated subtraction as `max(0, a - b)`, floor division as `//`, remainder guarded at `0`.
* A call is a `define` application, which binds its parameters in front of the caller's context —
  as `inst` binds a gadget's parameters in front of the caller's environment.
* The context agrees with the environment off a list `S` of names the program never reads (the
  noise rates, `dim`), and on a list `A` of arrays it reads (`AgreeOff`).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpec.QParamSpec

/-! ## Index arithmetic -/

/-- Natural index arithmetic in the specification language. -/
def sidx : GExpr → Except String SExpr
  | .var v => pure (.var v)
  | .lit n => pure (.lit n)
  | .add a b => return .add (← sidx a) (← sidx b)
  | .sub a b => return .max (.lit 0) (.sub (← sidx a) (← sidx b))
  | .mul a b => return .mul (← sidx a) (← sidx b)
  | .div a b => return .fdiv (← sidx a) (← sidx b)
  | .pow a b => return .pow (← sidx a) (← sidx b)
  | .mod a b => do
      let a ← sidx a
      let b ← sidx b
      pure (.iteCmp .eq b (.lit 0) a (.mod a b))
  | .idx name i => return .idx name (← sidx i)
  | .ifLt a b x y => return .iteCmp .lt (← sidx a) (← sidx b) (← sidx x) (← sidx y)
  | .tableMax .. => throw "a table maximum has no index image here"
  | .recBand .. => throw "a record band has no index image"

/-! ## Which count -/

/-- `N_L` or `N_T`. -/
inductive CountKind
  | L
  | T
  deriving DecidableEq, Repr

/-- A derived gadget's name spelled as an identifier, as characters: the direction markers
`!rev!` and `!ctl!` at the front become the prefixes `rev_` and `ctl_`, repeatedly
(`Noise_count.ident_of`).  Any other name is unchanged. -/
def countNameL : List Char → List Char
  | '!' :: 'r' :: 'e' :: 'v' :: '!' :: r => 'r' :: 'e' :: 'v' :: '_' :: countNameL r
  | '!' :: 'c' :: 't' :: 'l' :: '!' :: r => 'c' :: 't' :: 'l' :: '_' :: countNameL r
  | r => r

/-- ★ **The identifier of a gadget's count functions**: `!rev!g` is `rev_g`, `!ctl!g` is `ctl_g`,
`!rev!!ctl!g` is `rev_ctl_g`; a name that does not start with `!` is its own identifier (the
fast path keeps the kernel's evaluation of a source gadget's name as cheap as before). -/
def countName (n : String) : String :=
  if n.startsWith "!" then String.ofList (countNameL n.toList) else n

/-- The count function of a gadget, under its identifier (`countName`). -/
def CountKind.fname : CountKind → String → String
  | .L, n => "NL_" ++ countName n
  | .T, n => "NT_" ++ countName n

/-- The count function of a gadget before derived names were mangled (the installed rule). -/
def CountKind.fnameRaw : CountKind → String → String
  | .L, n => "NL_" ++ n
  | .T, n => "NT_" ++ n

/-- ★ **On a name that does not start with `!` the two rules agree**: in particular on every
gadget of the three paper artifacts, which derive no gadget. -/
theorem fname_eq_raw (k : CountKind) (n : String) (h : n.startsWith "!" = false) :
    k.fname n = k.fnameRaw n := by
  cases k <;> simp [CountKind.fname, CountKind.fnameRaw, countName, h]

namespace CountNameTest
#guard countName "!rev!andChain" == "rev_andChain"
#guard countName "!ctl!modMulMCP" == "ctl_modMulMCP"
#guard countName "!rev!!ctl!g" == "rev_ctl_g"
#guard countName "!ctl!!rev!g" == "ctl_rev_g"
#guard countName "gLoop3" == "gLoop3"
#guard countName "!x!g" == "!x!g"
#guard CountKind.fname .L "!rev!andChain" == "NL_rev_andChain"
#guard CountKind.fname .T "!rev!!ctl!g" == "NT_rev_ctl_g"
end CountNameTest

/-- The array charged for a synthesis request. -/
def CountKind.arr : CountKind → String
  | .L => "synthBits"
  | .T => "tSynth"

/-- The count of a ground program, a request of depth `d` charged `w d`. -/
def CountKind.gcount (k : CountKind) (ae : ArrEnv) (w : Nat → Nat) (x : QParamPPMAST) : Nat :=
  match k with
  | .L => reqCountL ae w x
  | .T => reqCountT ae w x

/-- The count of one leaf. -/
def CountKind.leaf (k : CountKind) (x : QParamPPMAST) : Nat :=
  match k with
  | .L => countL x
  | .T => countT x

/-! ## Linear forms -/

/-- `c + t₁ + … + tₙ`. -/
abbrev Lin := Nat × List SExpr

def Lin.add (a b : Lin) : Lin := (a.1 + b.1, a.2 ++ b.2)

/-- The expression of a linear form, left-nested: `c + t₁ + t₂`, `t₁ + t₂` when `c = 0`. -/
def Lin.toExpr : Lin → SExpr
  | (c, []) => .lit c
  | (0, t :: ts) => ts.foldl .add t
  | (c, ts) => ts.foldl .add (.lit c)

/-- The value of a linear form. -/
noncomputable def Lin.val (de : DefEnv) (F : Nat) (c : Ctx) (l : Lin) : ℝ :=
  (l.1 : ℝ) + (l.2.map (fun t ↦ (SExpr.evalF de F c t).re)).sum

theorem foldl_add_evalF (de : DefEnv) (F : Nat) (c : Ctx) :
    ∀ (ts : List SExpr) (acc : SExpr),
      (SExpr.evalF de F c (ts.foldl .add acc)).re =
        (SExpr.evalF de F c acc).re + (ts.map (fun t ↦ (SExpr.evalF de F c t).re)).sum
  | [], acc => by simp
  | t :: ts, acc => by
      rw [List.foldl_cons, foldl_add_evalF de F c ts (.add acc t)]
      simp only [SExpr.evalF, Complex.add_re, List.map_cons, List.sum_cons]
      ring

theorem Lin.toExpr_val (de : DefEnv) (F : Nat) (c : Ctx) :
    ∀ l : Lin, (SExpr.evalF de F c l.toExpr).re = l.val de F c
  | (n, []) => by simp [Lin.toExpr, Lin.val, SExpr.evalF]
  | (0, t :: ts) => by
      simp only [Lin.toExpr, Lin.val, foldl_add_evalF, List.map_cons, List.sum_cons]
      simp
  | (n + 1, t :: ts) => by
      simp only [Lin.toExpr, Lin.val, foldl_add_evalF, List.map_cons, List.sum_cons]
      simp [SExpr.evalF]

theorem Lin.val_add (de : DefEnv) (F : Nat) (c : Ctx) (a b : Lin) :
    (a.add b).val de F c = a.val de F c + b.val de F c := by
  simp only [Lin.add, Lin.val, List.map_append, List.sum_append, Nat.cast_add]
  ring

/-! ## The rendering -/

/-- A predicate choosing between two expressions. -/
def renderPred (p : GPred) (a b : SExpr) : Except String SExpr :=
  match p with
  | .isZero e => return .iteCmp .eq (← sidx e) (.lit 0) a b
  | .nonzero e => return .iteCmp .ne (← sidx e) (.lit 0) a b
  | .testBit c n =>
      return .iteCmp .eq (.mod (.fdiv (← sidx c) (.pow (.lit 2) (← sidx n))) (.lit 2)) (.lit 1) a b

/-- A loop's sum: `Σ v < hi . body`, guarded when the loop does not start at `0`. -/
def renderLoop (v : String) (lo hi : GExpr) (body : Lin) : Except String Lin :=
  match body with
  | (0, []) => pure (0, [])
  | _ => do
    let h ← sidx hi
    match lo with
    | .lit 0 => pure (0, [.sum v h body.toExpr])
    | _ => pure (0, [.sum v h (.iteCmp .lt (.var v) (← sidx lo) (.lit 0) body.toExpr)])

/-- ★ **The count of a body, as a linear form of specification expressions.** -/
def renderLin (k : CountKind) : QParamPPMAST → Except String Lin
  | .nop => pure (0, [])
  -- ★ a record parity is classical: no logical step, no magic state
  | .parityC _ _ _ _ _ => pure (0, [])
  | .meas q c => pure (k.leaf (.meas q c), [])
  | .measP P d => pure (k.leaf (.measP P d), [])
  | .frameP P => pure (k.leaf (.frameP P), [])
  | .prepMagic sp a => pure (k.leaf (.prepMagic sp a), [])
  | .prepAutoCcz a => pure (k.leaf (.prepAutoCcz a), [])
  | .app a b => return (← renderLin k a).add (← renderLin k b)
  | .cond _ b => renderLin k b
  | .condNot _ b => renderLin k b
  | .embed _ b => renderLin k b
  | .ite p a b => do
      let x ← renderLin k a
      let y ← renderLin k b
      pure (0, [← renderPred p x.toExpr y.toExpr])
  | .forRange v lo hi b => do renderLoop v lo hi (← renderLin k b)
  | .forRangeH v lo hi b => do renderLoop v lo hi (← renderLin k b)
  | .forRangeDown v hi b => do renderLoop v (.lit 0) hi (← renderLin k b)
  | .call n args _ => return (0, [.app (k.fname n) (← args.mapM sidx)])
  | .ppmRot _ _ e _ _ _ _ _ => return (0, [.idx k.arr (← sidx e)])
  | .gate _ => throw "a gate leaf has no count"
  | .rot _ => throw "a rotation leaf has no count"
  | .frameC _ => throw "a Clifford frame has no count"

/-! ## What the program reads -/

/-- An index reads no name of `S`, and only the arrays of `A`. -/
def gOK (S A : List String) : GExpr → Bool
  | .var s => !S.contains s
  | .lit _ => true
  | .add a b | .sub a b | .mul a b | .div a b | .pow a b | .mod a b => gOK S A a && gOK S A b
  | .idx nm i => A.contains nm && gOK S A i
  | .ifLt a b x y => gOK S A a && gOK S A b && gOK S A x && gOK S A y
  | .tableMax _ _ => false
  | .recBand _ _ _ => false

/-- An index does not read the name `v`. -/
def gFree (v : String) : GExpr → Bool
  | .var s => s != v
  | .lit _ => true
  | .add a b | .sub a b | .mul a b | .div a b | .pow a b | .mod a b => gFree v a && gFree v b
  | .idx _ i => gFree v i
  | .ifLt a b x y => gFree v a && gFree v b && gFree v x && gFree v y
  | .tableMax _ b => gFree v b
  | .recBand a b c => gFree v a && gFree v b && gFree v c

/-- A predicate's indices obey `gOK`. -/
def predOK (S A : List String) : GPred → Bool
  | .isZero e | .nonzero e => gOK S A e
  | .testBit c n => gOK S A c && gOK S A n

/-- Every index the count reads obeys `gOK`, and every binder avoids `S` and the loop's own
bound. -/
def pOK (S A : List String) : QParamPPMAST → Bool
  | .app a b => pOK S A a && pOK S A b
  | .cond _ b | .condNot _ b | .embed _ b => pOK S A b
  | .ite p a b => predOK S A p && pOK S A a && pOK S A b
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      !S.contains v && gOK S A lo && gOK S A hi && gFree v lo && pOK S A b
  | .forRangeDown v hi b => !S.contains v && gOK S A hi && pOK S A b
  | .call _ args _ => args.all (gOK S A)
  | .ppmRot _ _ e _ _ _ _ _ => gOK S A e
  | _ => true

/-! ## Context agreement -/

/-- ★ The specification context agrees with the environment off the names `S`, and on the arrays
`A`. -/
def AgreeOff (S A : List String) (env : VarEnv) (ae : ArrEnv) (c : Ctx) : Prop :=
  (∀ s, S.contains s = false → c.lookupVar s = ((GExpr.var s).eval env ae : ℂ)) ∧
  (∀ nm, A.contains nm = true → ∀ j : Nat,
    c.lookupArr nm j = ((GExpr.idx nm (.lit j)).eval env ae : ℂ))

private theorem eval_clamped (de : DefEnv) (fuel : Nat) (c : Ctx) (a b : SExpr) (x y : Nat)
    (ha : SExpr.evalF de fuel c a = (x : ℂ)) (hb : SExpr.evalF de fuel c b = (y : ℂ)) :
    SExpr.evalF de fuel c (.max (.lit 0) (.sub a b)) = ((x - y : Nat) : ℂ) := by
  rw [evalF_max_any, evalF_lit_any, evalF_sub_any, ha, hb]
  simp only [Nat.cast_zero, Complex.zero_re, Complex.sub_re, Complex.natCast_re]
  by_cases h : y ≤ x
  · have hc : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast h
    rw [if_pos (sub_nonneg.mpr hc), Nat.cast_sub h]
  · have hc : (x : ℝ) < (y : ℝ) := by exact_mod_cast (Nat.lt_of_not_ge h)
    rw [if_neg (not_le.mpr (sub_neg.mpr hc)), Nat.sub_eq_zero_of_le (by omega)]
    simp only [Nat.cast_zero]

theorem eval_iteCmp (de : DefEnv) (fuel : Nat) (c : Ctx) (op : CmpOp) (a b x y : SExpr) :
    SExpr.evalF de fuel c (.iteCmp op a b x y) =
      if cmpHolds op (SExpr.evalF de fuel c a) (SExpr.evalF de fuel c b) then
        SExpr.evalF de fuel c x else SExpr.evalF de fuel c y := by simp [SExpr.evalF]

/-- ★ **The index translation evaluates to the index**, in an agreeing context. -/
theorem sidx_value {S A : List String} {env : VarEnv} {ae : ArrEnv} {c : Ctx}
    (h : AgreeOff S A env ae c) (de : DefEnv) (fuel : Nat) :
    ∀ (e : GExpr) (s : SExpr), sidx e = .ok s → gOK S A e = true →
      SExpr.evalF de fuel c s = (e.eval env ae : ℂ)
  | .var v, s, hs, he => by
      cases hs; exact (evalF_var_any de fuel c v).trans (h.1 v (by simpa [gOK] using he))
  | .lit n, s, hs, _ => by cases hs; exact evalF_lit_any de fuel c n
  | .add a b, s, hs, he | .sub a b, s, hs, he | .mul a b, s, hs, he | .div a b, s, hs, he
  | .pow a b, s, hs, he | .mod a b, s, hs, he => by
      simp only [gOK, Bool.and_eq_true] at he
      cases ha : sidx a with
      | error err => simp [sidx, ha, bind, Except.bind] at hs
      | ok sa =>
        cases hb : sidx b with
        | error err => simp [sidx, ha, hb, bind, Except.bind] at hs
        | ok sb =>
          simp only [sidx, ha, hb] at hs
          cases hs
          have va := sidx_value h de fuel a sa ha he.1
          have vb := sidx_value h de fuel b sb hb he.2
          first
          | exact evalF_add_nat de fuel c _ _ _ _ va vb
          | exact eval_clamped de fuel c _ _ _ _ va vb
          | exact evalF_mul_nat de fuel c _ _ _ _ va vb
          | exact evalF_fdiv_nat de fuel c _ _ _ _ va vb
          | (rw [evalF_pow_any, va, vb, toI_natCast, zpow_natCast]; simp [nexpr_eval])
          | (rw [eval_iteCmp, vb, evalF_lit_any, Nat.cast_zero]
             by_cases hz : b.eval env ae = 0
             · simp [cmpHolds, hz, va, nexpr_eval]
             · have hc : (b.eval env ae : ℂ) ≠ 0 := by exact_mod_cast hz
               rw [show cmpHolds .eq (b.eval env ae : ℂ) (0 : ℂ) = false by simp [cmpHolds, hc]]
               simp only [Bool.false_eq_true, if_false]
               rw [evalF_mod_nat de fuel c _ _ _ _ (Nat.pos_of_ne_zero hz) va vb]
               simp [nexpr_eval])
  | .idx nm i, s, hs, he => by
      simp only [gOK, Bool.and_eq_true] at he
      cases hi : sidx i with
      | error err => simp [sidx, hi, bind, Except.bind] at hs
      | ok si =>
        simp only [sidx, hi] at hs
        cases hs
        rw [evalF_idx_any, sidx_value h de fuel i si hi he.2, toN_natCast, h.2 nm he.1]
        simp [nexpr_eval]
  | .ifLt a b x y, s, hs, he => by
      simp only [gOK, Bool.and_eq_true] at he
      cases ha : sidx a <;> cases hb : sidx b <;> cases hx : sidx x <;> cases hy : sidx y <;>
        simp [sidx, ha, hb, hx, hy, bind, Except.bind] at hs
      cases hs
      rw [eval_iteCmp, sidx_value h de fuel a _ ha he.1.1.1, sidx_value h de fuel b _ hb he.1.1.2,
        sidx_value h de fuel x _ hx he.1.2, sidx_value h de fuel y _ hy he.2]
      simp only [cmpHolds, Complex.natCast_re, nexpr_eval, decide_eq_true_eq, Nat.cast_lt]
      split_ifs <;> rfl
  | .tableMax _ _, s, hs, _ => by simp [sidx] at hs
  | .recBand _ _ _, s, hs, _ => by simp [sidx] at hs

theorem AgreeOff.withVar {S A : List String} {env : VarEnv} {ae : ArrEnv} {c : Ctx}
    (h : AgreeOff S A env ae c) (v : String) (k : Nat) :
    AgreeOff S A ((v, k) :: env) ae (c.withVar v (k : ℂ)) := by
  refine ⟨fun s hs ↦ ?_, fun nm hn j ↦ ?_⟩
  · by_cases e : v = s
    · subst e; simp [Ctx.lookupVar, Ctx.withVar, nexpr_eval]
    · have hb : (v == s) = false := by simpa using e
      simpa [Ctx.lookupVar, Ctx.withVar, nexpr_eval, hb] using h.1 s hs
  · simpa [Ctx.lookupArr, Ctx.withVar, nexpr_eval] using h.2 nm hn j

theorem find_zip_append {β : Type} (ps : List String) (vs : List β) (rest : List (String × β))
    (s : String) :
    ((ps.zip vs ++ rest).find? (fun p ↦ p.1 == s)) =
      match (ps.zip vs).find? (fun p ↦ p.1 == s) with
      | some p => some p
      | none => rest.find? (fun p ↦ p.1 == s) := by
  rw [List.find?_append]
  cases (ps.zip vs).find? (fun p ↦ p.1 == s) <;> rfl

theorem find_zip_map {β γ : Type} (f : β → γ) :
    ∀ (ps : List String) (vs : List β) (s : String),
      ((ps.zip (vs.map f)).find? (fun p ↦ p.1 == s)).map (·.2) =
        ((ps.zip vs).find? (fun p ↦ p.1 == s)).map (fun p ↦ f p.2)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | p :: ps, v :: vs, s => by
      simp only [List.map_cons, List.zip_cons_cons, List.find?_cons]
      split
      · simp
      · exact find_zip_map f ps vs s

/-- Binding a call's parameters keeps the agreement. -/
theorem AgreeOff.bind {S A : List String} {env : VarEnv} {ae : ArrEnv} {c : Ctx}
    (h : AgreeOff S A env ae c) (ps : List String) (vals : List Nat) :
    AgreeOff S A (ps.zip vals ++ env) ae
      { c with vars := ps.zip (vals.map (fun n : Nat ↦ (n : ℂ))) ++ c.vars } := by
  refine ⟨fun s hs ↦ ?_, fun nm hn j ↦ ?_⟩
  · have h0 := h.1 s hs
    change ((c.vars.find? (fun p ↦ p.1 == s)).map (·.2)).getD 0 =
      ((((env.find? (fun p ↦ p.1 == s)).map (·.2)).getD 0 : ℕ) : ℂ) at h0
    change (((ps.zip (vals.map (fun n : Nat ↦ (n : ℂ))) ++ c.vars).find?
        (fun p ↦ p.1 == s)).map (·.2)).getD 0 =
      (((((ps.zip vals ++ env).find? (fun p ↦ p.1 == s)).map (·.2)).getD 0 : ℕ) : ℂ)
    rw [List.find?_append, List.find?_append]
    have e := find_zip_map (fun n : Nat ↦ (n : ℂ)) ps vals s
    cases hz : (ps.zip vals).find? (fun p ↦ p.1 == s) <;>
      cases hz' : (ps.zip (vals.map (fun n : Nat ↦ (n : ℂ)))).find? (fun p ↦ p.1 == s) <;>
      simp_all
  · simpa [Ctx.lookupArr, nexpr_eval] using h.2 nm hn j

/-! ## Soundness -/

theorem gFree_eval (v : String) (j : Nat) (env : VarEnv) (ae : ArrEnv) :
    ∀ e : GExpr, gFree v e = true → e.eval ((v, j) :: env) ae = e.eval env ae
  | .var s, h => by
      have hne : s ≠ v := by
        simp only [gFree, bne_iff_ne] at h
        exact h
      have hs : (v == s) = false := beq_false_of_ne (Ne.symm hne)
      change ((((v, j) :: env).find? (fun p ↦ p.1 == s)).map (·.2)).getD 0 =
        ((env.find? (fun p ↦ p.1 == s)).map (·.2)).getD 0
      rw [List.find?_cons]
      simp only [hs]
  | .lit _, _ => rfl
  | .add a b, h | .sub a b, h | .mul a b, h | .div a b, h | .pow a b, h | .mod a b, h => by
      simp only [gFree, Bool.and_eq_true] at h
      simp only [FormalRV.Symbolic.NExpr.eval, gFree_eval v j env ae a h.1,
        gFree_eval v j env ae b h.2]
  | .idx n i, h => by
      simp only [gFree] at h
      simp only [FormalRV.Symbolic.NExpr.eval, gFree_eval v j env ae i h]
  | .ifLt a b x y, h => by
      simp only [gFree, Bool.and_eq_true] at h
      simp only [FormalRV.Symbolic.NExpr.eval, gFree_eval v j env ae a h.1.1.1,
        gFree_eval v j env ae b h.1.1.2, gFree_eval v j env ae x h.1.2, gFree_eval v j env ae y h.2]
  | .tableMax n b, h => by
      simp only [gFree] at h
      simp only [FormalRV.Symbolic.NExpr.eval, gFree_eval v j env ae b h]
  | .recBand a b c, h => by
      simp only [gFree, Bool.and_eq_true] at h
      simp only [FormalRV.Symbolic.NExpr.eval, gFree_eval v j env ae a h.1.1,
        gFree_eval v j env ae b h.1.2, gFree_eval v j env ae c h.2]

theorem instOver_sum_le (F : QParamPPMAST → Nat) (ks : List Nat)
    (g : Nat → Option (List QParamPPMAST)) (bound : Nat → ℝ)
    (h : ∀ k ∈ ks, ∀ Lk, g k = some Lk → (((Lk.map F).sum : Nat) : ℝ) ≤ bound k) :
    ∀ L, instOver ks g = some L → (((L.map F).sum : Nat) : ℝ) ≤ (ks.map bound).sum := by
  induction ks with
  | nil => intro L hL; simp only [instOver, Option.some.injEq] at hL; subst hL; simp
  | cons k ks ih =>
    intro L hL
    simp only [instOver, Option.bind_eq_bind, Option.pure_def] at hL
    cases hx : g k with
    | none => simp [hx] at hL
    | some x =>
      cases hy : instOver ks g with
      | none => simp [hx, hy] at hL
      | some y =>
        simp only [hx, hy, Option.bind_some, Option.some.injEq] at hL
        subst hL
        have a := h k (by simp) x hx
        have b := ih (fun j hj ↦ h j (List.mem_cons_of_mem k hj)) y hy
        simp only [List.map_append, List.sum_append, Nat.cast_add, List.map_cons, List.sum_cons]
        linarith

theorem gcount_seqAll (k : CountKind) (ae : ArrEnv) (w : Nat → Nat) (L : List QParamPPMAST) :
    k.gcount ae w (QParamPPMAST.seqAll L) = (L.map (k.gcount ae w)).sum := by
  cases k
  · exact reqCountL_seqAll ae w L
  · exact reqCountT_seqAll ae w L

theorem sum_range_guard (f : Nat → ℝ) (l : Nat) :
    ∀ h : Nat, ((List.range h).map (fun j ↦ if j < l then 0 else f j)).sum =
      ((List.range (h - l)).map (fun i ↦ f (l + i))).sum
  | 0 => by simp
  | h + 1 => by
      rw [List.range_succ, List.map_append, List.sum_append, sum_range_guard f l h]
      by_cases hl : h < l
      · have : h + 1 - l = h - l := by omega
        simp [hl, this]
      · have : h + 1 - l = (h - l) + 1 := by omega
        rw [this, List.range_succ, List.map_append, List.sum_append]
        have e : l + (h - l) = h := by omega
        simp [hl, e]

theorem mapM_sidx_value {S A : List String} {env : VarEnv} {ae : ArrEnv} {c : Ctx}
    (h : AgreeOff S A env ae c) (de : DefEnv) (fuel : Nat) :
    ∀ (args : List GExpr) (ss : List SExpr), args.mapM sidx = .ok ss → args.all (gOK S A) →
      ss.map (SExpr.evalF de fuel c) = (args.map (fun a ↦ a.eval env ae)).map
        (fun n : Nat ↦ (n : ℂ))
  | [], ss, hs, _ => by
      simp only [List.mapM_nil] at hs
      cases hs; rfl
  | a :: as, ss, hs, ha => by
      simp only [List.all_cons, Bool.and_eq_true] at ha
      simp only [List.mapM_cons, bind, Except.bind] at hs
      cases hsa : sidx a with
      | error e => simp [hsa] at hs
      | ok sa =>
        simp only [hsa] at hs
        cases hss : as.mapM sidx with
        | error e => simp [hss] at hs
        | ok ss' =>
          simp only [hss, pure, Except.pure, Except.ok.injEq] at hs
          subst hs
          simp only [List.map_cons, sidx_value h de fuel a sa hsa ha.1,
            mapM_sidx_value h de fuel as ss' hss (by simpa using ha.2)]

theorem renderPred_value {S A : List String} {env : VarEnv} {ae : ArrEnv} {c : Ctx}
    (h : AgreeOff S A env ae c) (de : DefEnv) (fuel : Nat) (p : GPred) (a b s : SExpr)
    (hs : renderPred p a b = .ok s) (hp : predOK S A p = true) :
    SExpr.evalF de fuel c s =
      if p.eval env ae then SExpr.evalF de fuel c a else SExpr.evalF de fuel c b := by
  cases p with
  | isZero e =>
    simp only [predOK] at hp
    cases he : sidx e with
    | error err => simp [renderPred, he, bind, Except.bind] at hs
    | ok se =>
      simp only [renderPred, he, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hs
      subst hs
      rw [eval_iteCmp, sidx_value h de fuel e se he hp, evalF_lit_any]
      simp [cmpHolds, GPred.eval]
  | nonzero e =>
    simp only [predOK] at hp
    cases he : sidx e with
    | error err => simp [renderPred, he, bind, Except.bind] at hs
    | ok se =>
      simp only [renderPred, he, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hs
      subst hs
      rw [eval_iteCmp, sidx_value h de fuel e se he hp, evalF_lit_any]
      simp [cmpHolds, GPred.eval]
  | testBit x n =>
    simp only [predOK, Bool.and_eq_true] at hp
    cases hx : sidx x with
    | error err => simp [renderPred, hx, bind, Except.bind] at hs
    | ok sx =>
      cases hn : sidx n with
      | error err => simp [renderPred, hx, hn, bind, Except.bind] at hs
      | ok sn =>
        simp only [renderPred, hx, hn, bind, Except.bind, pure, Except.pure,
          Except.ok.injEq] at hs
        subst hs
        have vx := sidx_value h de fuel x sx hx hp.1
        have vn := sidx_value h de fuel n sn hn hp.2
        have v2 : SExpr.evalF de fuel c (.pow (.lit 2) sn) = ((2 ^ n.eval env ae : Nat) : ℂ) := by
          rw [evalF_pow_any, evalF_lit_any, vn, toI_natCast, zpow_natCast]; push_cast; rfl
        have vd := evalF_fdiv_nat de fuel c _ _ _ _ vx v2
        have vm := evalF_mod_nat de fuel c _ _ _ 2 (by norm_num) vd (evalF_lit_any de fuel c 2)
        rw [eval_iteCmp, vm, evalF_lit_any]
        simp only [GPred.eval, Nat.testBit_eq_decide_div_mod_eq, cmpHolds]
        by_cases hb : x.eval env ae / 2 ^ n.eval env ae % 2 = 1
        · simp [hb]
        · have : ((x.eval env ae / 2 ^ n.eval env ae % 2 : Nat) : ℂ) ≠ ((1 : Nat) : ℂ) := by
            exact_mod_cast hb
          simp [hb]

/-- ★ **The table of count functions**: every gadget's count is a `define`, found first under its
name, whose body reads what `pOK` allows. -/
def TableOK (k : CountKind) (genv : PPMGadgetEnv) (de : DefEnv) (S A : List String) : Prop :=
  ∀ g ∈ genv, ∃ l : Lin, renderLin k g.body = .ok l ∧
    de.find? (fun p ↦ p.1 == k.fname g.name) = some (k.fname g.name, ⟨g.params, [], l.toExpr⟩) ∧
    pOK S A g.body = true


theorem hw_withVar {k : CountKind} {w : Nat → Nat} {c : Ctx}
    (hw : ∀ d, (w d : ℝ) ≤ (c.lookupArr k.arr d).re) (v : String) (x : ℂ) :
    ∀ d, (w d : ℝ) ≤ ((c.withVar v x).lookupArr k.arr d).re := hw

theorem sum_foldl_re (de : DefEnv) (F : Nat) (c : Ctx) (v : String) (n : Nat) (body : SExpr) :
    (((List.range n).foldl (fun acc j ↦ acc + SExpr.evalF de F (c.withVar v ((j : ℕ) : ℂ)) body)
      0 : ℂ)).re =
      ((List.range n).map (fun j ↦ (SExpr.evalF de F (c.withVar v ((j : ℕ) : ℂ)) body).re)).sum := by
  rw [foldl_add_re]; simp

/-- ★★★ **The count expression bounds the count of the instantiated program.**  At every fuel
`F` at least the instantiation's, in a context agreeing with the environment, and with every
request's array entry at least its weight. -/
theorem renderLin_sound (k : CountKind) {genv : PPMGadgetEnv} {ae : ArrEnv} {de : DefEnv}
    {S A : List String} (hT : TableOK k genv de S A) (w : Nat → Nat) :
    ∀ (f : Nat) (env : VarEnv) (p : QParamPPMAST) (G : List QParamPPMAST),
      inst genv ae f env p = some G → ∀ l : Lin, renderLin k p = .ok l → pOK S A p = true →
      ∀ c : Ctx, AgreeOff S A env ae c → (∀ d, (w d : ℝ) ≤ (c.lookupArr k.arr d).re) →
      ∀ F, f ≤ F → (((G.map (k.gcount ae w)).sum : Nat) : ℝ) ≤ l.val de F c := by
  intro f
  induction f with
  | zero => intro env p G h; simp [inst] at h
  | succ f ih =>
    intro env p G hG l hl hp c hc hw F hF
    cases p with
    | nop =>
      simp only [inst, Option.some.injEq] at hG; subst hG
      simp only [renderLin, pure, Except.pure, Except.ok.injEq] at hl; subst hl
      simp [Lin.val]
    | meas q c' =>
      simp only [inst, Option.some.injEq] at hG; subst hG
      simp only [renderLin, pure, Except.pure, Except.ok.injEq] at hl; subst hl
      cases k <;> simp [Lin.val, CountKind.gcount, CountKind.leaf, reqCountL, reqCountT, countL,
        countT]
    | measP P d =>
      simp only [inst, Option.some.injEq] at hG; subst hG
      simp only [renderLin, pure, Except.pure, Except.ok.injEq] at hl; subst hl
      cases k <;> simp [Lin.val, CountKind.gcount, CountKind.leaf, reqCountL, reqCountT, countL,
        countT]
    | frameP P =>
      simp only [inst, Option.some.injEq] at hG; subst hG
      simp only [renderLin, pure, Except.pure, Except.ok.injEq] at hl; subst hl
      cases k <;> simp [Lin.val, CountKind.gcount, CountKind.leaf, reqCountL, reqCountT, countL,
        countT]
    | prepMagic sp a =>
      simp only [inst, Option.some.injEq] at hG; subst hG
      simp only [renderLin, pure, Except.pure, Except.ok.injEq] at hl; subst hl
      cases k <;> cases sp <;> simp [Lin.val, CountKind.gcount, CountKind.leaf, reqCountL,
        reqCountT, countL, countT]
    | prepAutoCcz a =>
      simp only [inst, Option.some.injEq] at hG; subst hG
      simp only [renderLin, pure, Except.pure, Except.ok.injEq] at hl; subst hl
      cases k <;> simp [Lin.val, CountKind.gcount, CountKind.leaf, reqCountL, reqCountT,
        countL, countT]
    | app a b =>
      simp only [inst, Option.bind_eq_bind, Option.pure_def] at hG
      obtain ⟨x, hx, hG⟩ := Option.bind_eq_some_iff.mp hG
      obtain ⟨y, hy, hG⟩ := Option.bind_eq_some_iff.mp hG
      cases hG
      simp only [pOK, Bool.and_eq_true] at hp
      cases ha : renderLin k a with
      | error e => simp [renderLin, ha, bind, Except.bind] at hl
      | ok la =>
        cases hb : renderLin k b with
        | error e => simp [renderLin, ha, hb, bind, Except.bind] at hl
        | ok lb =>
          simp only [renderLin, ha, hb, bind, Except.bind, pure, Except.pure,
            Except.ok.injEq] at hl
          subst hl
          rw [Lin.val_add]
          have h1 := ih env a x hx la ha hp.1 c hc hw F (by omega)
          have h2 := ih env b y hy lb hb hp.2 c hc hw F (by omega)
          simp only [List.map_append, List.sum_append, Nat.cast_add]
          linarith
    | cond cs b =>
      simp only [inst, Option.bind_eq_bind, Option.pure_def] at hG
      obtain ⟨x, hx, hG⟩ := Option.bind_eq_some_iff.mp hG
      cases hG
      simp only [renderLin] at hl
      simp only [pOK] at hp
      have h1 := ih env b x hx l hl hp c hc hw F (by omega)
      have e : k.gcount ae w (.cond (litC env ae cs) (QParamPPMAST.seqAll x)) =
          (x.map (k.gcount ae w)).sum := by
        rw [← gcount_seqAll]; cases k <;> rfl
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, e]
      exact h1
    | condNot cs b =>
      simp only [inst, Option.bind_eq_bind, Option.pure_def] at hG
      obtain ⟨x, hx, hG⟩ := Option.bind_eq_some_iff.mp hG
      cases hG
      simp only [renderLin] at hl
      simp only [pOK] at hp
      have h1 := ih env b x hx l hl hp c hc hw F (by omega)
      have e : k.gcount ae w (.condNot (litC env ae cs) (QParamPPMAST.seqAll x)) =
          (x.map (k.gcount ae w)).sum := by
        rw [← gcount_seqAll]; cases k <;> rfl
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, e]
      exact h1
    | embed o b =>
      simp only [inst, Option.bind_eq_bind, Option.pure_def] at hG
      obtain ⟨x, hx, hG⟩ := Option.bind_eq_some_iff.mp hG
      cases hG
      simp only [renderLin] at hl
      simp only [pOK] at hp
      have h1 := ih env b x hx l hl hp c hc hw F (by omega)
      have e : k.gcount ae w (.embed (litE env ae o) (QParamPPMAST.seqAll x)) =
          (x.map (k.gcount ae w)).sum := by
        rw [← gcount_seqAll]; cases k <;> rfl
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, e]
      exact h1
    | ite pr a b =>
      simp only [inst] at hG
      simp only [pOK, Bool.and_eq_true] at hp
      cases ha : renderLin k a with
      | error e => simp [renderLin, ha, bind, Except.bind] at hl
      | ok la =>
        cases hb : renderLin k b with
        | error e => simp [renderLin, ha, hb, bind, Except.bind] at hl
        | ok lb =>
          cases hs : renderPred pr la.toExpr lb.toExpr with
          | error e => simp [renderLin, ha, hb, hs, bind, Except.bind] at hl
          | ok sp =>
            simp only [renderLin, ha, hb, hs, bind, Except.bind, pure, Except.pure,
              Except.ok.injEq] at hl
            subst hl
            have hv := renderPred_value hc de F pr la.toExpr lb.toExpr sp hs hp.1.1
            simp only [Lin.val, Nat.cast_zero, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, add_zero, zero_add, hv]
            split at hG
            · rename_i hcnd
              rw [if_pos hcnd, Lin.toExpr_val]
              exact ih env a G hG la ha hp.1.2 c hc hw F (by omega)
            · rename_i hcnd
              rw [if_neg hcnd, Lin.toExpr_val]
              exact ih env b G hG lb hb hp.2 c hc hw F (by omega)
    | forRange v lo hi b | forRangeH v lo hi b =>
      simp only [inst] at hG
      simp only [pOK, Bool.and_eq_true] at hp
      obtain ⟨⟨⟨⟨hv, hlo⟩, hhi⟩, hfree⟩, hpb⟩ := hp
      cases hb : renderLin k b with
      | error e => simp [renderLin, hb, bind, Except.bind] at hl
      | ok lb =>
        simp only [renderLin, hb, bind, Except.bind] at hl
        have hiter : ∀ j ∈ List.range (hi.eval env ae - lo.eval env ae), ∀ Lj,
            inst genv ae f ((v, lo.eval env ae + j) :: env) b = some Lj →
            (((Lj.map (k.gcount ae w)).sum : Nat) : ℝ) ≤
              lb.val de F (c.withVar v ((lo.eval env ae + j : Nat) : ℂ)) :=
          fun j _ Lj hLj ↦ ih _ b Lj hLj lb hb hpb _ (hc.withVar v _) (hw_withVar hw v _) F
            (by omega)
        have htot := instOver_sum_le _ _ _ _ hiter G hG
        unfold renderLoop at hl
        split at hl
        · simp only [pure, Except.pure, Except.ok.injEq] at hl
          subst hl
          simpa [Lin.val] using htot
        · cases hh : sidx hi with
          | error e => simp [hh, bind, Except.bind] at hl
          | ok sh =>
            have vh := sidx_value hc de F hi sh hh hhi
            simp only [hh, bind, Except.bind] at hl
            split at hl
            · simp only [pure, Except.pure, Except.ok.injEq] at hl
              subst hl
              simp only [Lin.val, Nat.cast_zero, List.map_cons, List.map_nil, List.sum_cons,
                List.sum_nil, add_zero, zero_add]
              rw [evalF_sum_any, vh, toN_natCast, sum_foldl_re]
              simp only [FormalRV.Symbolic.NExpr.eval, Nat.sub_zero, zero_add,
                Lin.toExpr_val] at htot ⊢
              exact htot
            · cases hsl : sidx lo with
              | error e => simp [hsl, bind, Except.bind] at hl
              | ok slo =>
                simp only [hsl, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hl
                subst hl
                simp only [Lin.val, Nat.cast_zero, List.map_cons, List.map_nil, List.sum_cons,
                  List.sum_nil, add_zero, zero_add]
                rw [evalF_sum_any, vh, toN_natCast, sum_foldl_re]
                have hterm : ∀ j : Nat,
                    (SExpr.evalF de F (c.withVar v ((j : ℕ) : ℂ))
                      (.iteCmp .lt (.var v) slo (.lit 0) lb.toExpr)).re =
                    if j < lo.eval env ae then 0
                    else lb.val de F (c.withVar v ((j : ℕ) : ℂ)) := fun j ↦ by
                  rw [eval_iteCmp, evalF_var_any,
                    sidx_value (hc.withVar v j) de F lo slo hsl hlo, gFree_eval v j env ae lo hfree]
                  have hvj : (c.withVar v ((j : ℕ) : ℂ)).lookupVar v = ((j : ℕ) : ℂ) := by
                    simp [Ctx.lookupVar, Ctx.withVar]
                  rw [hvj]
                  by_cases hj : j < lo.eval env ae
                  · have : cmpHolds .lt ((j : ℕ) : ℂ) ((lo.eval env ae : ℕ) : ℂ) = true := by
                      simp [cmpHolds, hj]
                    rw [if_pos this, if_pos hj, evalF_lit_any]; simp
                  · have : cmpHolds .lt ((j : ℕ) : ℂ) ((lo.eval env ae : ℕ) : ℂ) = false := by
                      simp [cmpHolds, hj]
                    rw [if_neg (by simp [this]), if_neg hj, Lin.toExpr_val]
                simp only [hterm]
                rw [sum_range_guard (fun j ↦ lb.val de F (c.withVar v ((j : ℕ) : ℂ)))]
                exact htot
    | forRangeDown v hi b =>
      simp only [inst] at hG
      simp only [pOK, Bool.and_eq_true] at hp
      obtain ⟨⟨hv, hhi⟩, hpb⟩ := hp
      cases hb : renderLin k b with
      | error e => simp [renderLin, hb, bind, Except.bind] at hl
      | ok lb =>
        simp only [renderLin, hb, bind, Except.bind] at hl
        have hiter : ∀ j ∈ (List.range (hi.eval env ae)).reverse, ∀ Lj,
            inst genv ae f ((v, j) :: env) b = some Lj →
            (((Lj.map (k.gcount ae w)).sum : Nat) : ℝ) ≤
              lb.val de F (c.withVar v ((j : Nat) : ℂ)) :=
          fun j _ Lj hLj ↦ ih _ b Lj hLj lb hb hpb _ (hc.withVar v _) (hw_withVar hw v _) F
            (by omega)
        have htot := instOver_sum_le _ _ _ _ hiter G hG
        rw [List.map_reverse, List.sum_reverse] at htot
        unfold renderLoop at hl
        split at hl
        · simp only [pure, Except.pure, Except.ok.injEq] at hl
          subst hl
          simpa [Lin.val] using htot
        · cases hh : sidx hi with
          | error e => simp [hh, bind, Except.bind] at hl
          | ok sh =>
            have vh := sidx_value hc de F hi sh hh hhi
            simp only [hh, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hl
            subst hl
            simp only [Lin.val, Nat.cast_zero, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, add_zero, zero_add]
            rw [evalF_sum_any, vh, toN_natCast, sum_foldl_re]
            simp only [Lin.toExpr_val] at htot ⊢
            exact htot
    | call n args pl =>
      simp only [inst, Option.bind_eq_bind] at hG
      obtain ⟨g, hg, hG⟩ := Option.bind_eq_some_iff.mp hG
      split at hG
      · simp at hG
      obtain ⟨shift, -, hG⟩ := Option.bind_eq_some_iff.mp hG
      obtain ⟨x, hx, hG⟩ := Option.bind_eq_some_iff.mp hG
      have hsum : (G.map (k.gcount ae w)).sum = (x.map (k.gcount ae w)).sum := by
        cases shift with
        | none => simp only [Option.pure_def, Option.some.injEq] at hG; subst hG; rfl
        | some o =>
          simp only [Option.pure_def, Option.some.injEq] at hG; subst hG
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          rw [← gcount_seqAll]; cases k <;> rfl
      obtain ⟨hmem, hname⟩ := find_mem hg
      obtain ⟨lg, hlg, hde, hpg⟩ := hT g hmem
      rw [hname] at hde
      simp only [pOK] at hp
      cases hsa : args.mapM sidx with
      | error e => simp [renderLin, hsa, bind, Except.bind] at hl
      | ok ss =>
        simp only [renderLin, hsa, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hl
        subst hl
        obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
        simp only [Lin.val, Nat.cast_zero, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, zero_add]
        rw [evalF_app_any de F' c (k.fname n) (k.fname n) ss _ hde]
        rw [mapM_sidx_value hc de F' args ss hsa hp, hsum]
        have := ih (g.params.zip (args.map (fun e ↦ e.eval env ae)) ++ env) g.body x hx lg hlg hpg
          _ (hc.bind g.params _) hw F' (by omega)
        rw [Lin.toExpr_val]
        exact this
    | ppmRot neg P e m al ah cl ch =>
      simp only [inst, Option.some.injEq] at hG; subst hG
      simp only [pOK] at hp
      cases hse : sidx e with
      | error err => simp [renderLin, hse, bind, Except.bind] at hl
      | ok se =>
        simp only [renderLin, hse, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hl
        subst hl
        have ve := sidx_value hc de F e se hse hp
        simp only [Lin.val, Nat.cast_zero, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, zero_add]
        rw [evalF_idx_any, ve, toN_natCast]
        have := hw (e.eval env ae)
        cases k <;> simpa [CountKind.gcount, reqCountL, reqCountT, litE, nexpr_eval] using this
    | gate _ => simp [inst] at hG
    | rot _ => simp [inst] at hG
    | frameC _ => simp [inst] at hG
    | parityC v n s q d =>
      simp only [inst, Option.some.injEq] at hG; subst hG
      simp only [renderLin, pure, Except.pure, Except.ok.injEq] at hl; subst hl
      cases k <;> simp [Lin.val, CountKind.gcount, reqCountL, reqCountT, countL, countT]

#verify_clean renderLin_sound
#verify_clean fname_eq_raw

end FormalRV.Descent.Passes
