import FormalRV.Compile.Passes.Layout.LayoutKernels
import FormalRV.Compile.Passes.KernelEq
import FormalRV.Core.Symbolic.Canon

/-!
# Conversion: the rules' output and the compiler's printed output

The rules of `LayoutRules.lean` build their output from unnormalised cursor arithmetic
(`0 + 1`), nest sequences as the derivation does, and tag operands with no loop depth.  R1
prints folded expressions (`1`), and the artifact reader nests a block's statements to the
right and records loop depths.  None of this changes a run.

`conv q q'` decides that two programs agree after

* every index expression is replaced by its canonical form: conditionals become R1's
  Iverson arithmetic `[x<y]·a + (1−[x<y])·b` (`Gexpr.of_gexpr`), R1's folding of literals and
  guard clamps applies (`Gexpr.fold`), then the verified normaliser (`Poly.toExpr ∘ norm`,
  sound for natural subtraction, division and remainder) applies,
* depth metadata and the `commuting` annotations of merges and rotations are cleared,
* sequences are flattened and empty statements dropped, inside loops and guards too.

`conv_sound`: when `conv q q' = true`, every successful run of `q` is a successful run of `q'`
with the same branches, for every code model, environment and call algebra that reads its
arguments only through their values (`CallRespects`), as `enter` does.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Conv

open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Core.Symbolic (NExpr Poly norm)
open FormalRV.Compile.Passes.QecSemantics

/-! ## §1. Canonical statements -/

/-- Conditionals as R1 prints them: `[x<y]·a + (1−[x<y])·b`, with `[x<y] = 1−(1−(y−x))`. -/
def unIf : IdxExpr → IdxExpr
  | .add a b => .add (unIf a) (unIf b)
  | .sub a b => .sub (unIf a) (unIf b)
  | .mul a b => .mul (unIf a) (unIf b)
  | .div a b => .div (unIf a) (unIf b)
  | .pow a b => .pow (unIf a) (unIf b)
  | .mod a b => .mod (unIf a) (unIf b)
  | .idx n i => .idx n (unIf i)
  | .tableMax n b => .tableMax n (unIf b)
  | .ifLt x y a b =>
      let g : IdxExpr := .sub (.lit 1) (.sub (.lit 1) (.sub (unIf y) (unIf x)))
      .add (.mul g (unIf a)) (.mul (.sub (.lit 1) g) (unIf b))
  | .recBand lo hi st => .recBand (unIf lo) (unIf hi) (unIf st)
  | e => e

theorem unIf_eval {E : Type} [FormalRV.Core.Symbolic.ScalarEnv E] (σ : E)
    (aenv : FormalRV.Core.Symbolic.ArrEnv) : ∀ e : IdxExpr, (unIf e).eval σ aenv = e.eval σ aenv
  | .var _ | .lit _ => rfl
  | .add a b | .sub a b | .mul a b | .div a b | .pow a b | .mod a b => by
      simp only [unIf, NExpr.eval, unIf_eval σ aenv a, unIf_eval σ aenv b]
  | .idx n i => by simp only [unIf, NExpr.eval, unIf_eval σ aenv i]
  | .tableMax n b => by simp only [unIf, NExpr.eval, unIf_eval σ aenv b]
  | .recBand lo hi st => by
      simp only [unIf, NExpr.eval, unIf_eval σ aenv lo, unIf_eval σ aenv hi, unIf_eval σ aenv st]
  | .ifLt x y a b => by
      simp only [unIf, NExpr.eval, unIf_eval σ aenv x, unIf_eval σ aenv y, unIf_eval σ aenv a,
        unIf_eval σ aenv b]
      by_cases h : x.eval σ aenv < y.eval σ aenv
      · have h1 : 1 - (y.eval σ aenv - x.eval σ aenv) = 0 := by omega
        simp [h, h1]
      · have h1 : y.eval σ aenv - x.eval σ aenv = 0 := by omega
        simp [h, h1]

/-- One step of R1's folding (`Gexpr.fold`) at a node whose operands are folded: literal
arithmetic, `x − 0 = x`, `0 − x = 0`, `0·x = 0`, `1·x = x`, and one guard clamp absorbs
another (`1 − (1 − x)` is `min x 1`, which is idempotent).  R1 prints brackets folded this
way; the unfolded spelling normalises to a different nest of monus atoms. -/
def foldStep : IdxExpr → IdxExpr
  | .sub (.lit x) (.lit y) => .lit (x - y)
  | .sub a (.lit 0) => a
  | .sub (.lit 0) _ => .lit 0
  | .sub (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.sub (.lit 1) y))) =>
      .sub (.lit 1) (.sub (.lit 1) y)
  | .mul (.lit x) (.lit y) => .lit (x * y)
  | .mul (.lit 0) _ => .lit 0
  | .mul _ (.lit 0) => .lit 0
  | .mul (.lit 1) y => y
  | .mul y (.lit 1) => y
  | e => e

theorem foldStep_eval {E : Type} [FormalRV.Core.Symbolic.ScalarEnv E] (σ : E)
    (aenv : Core.Symbolic.ArrEnv) (e : IdxExpr) : (foldStep e).eval σ aenv = e.eval σ aenv := by
  unfold foldStep
  split <;> simp only [NExpr.eval, Nat.sub_zero, Nat.zero_sub, Nat.zero_mul, Nat.mul_zero,
    Nat.one_mul, Nat.mul_one]
  omega

/-- R1's folding, bottom-up. -/
def rfold : IdxExpr → IdxExpr
  | .add a b => .add (rfold a) (rfold b)
  | .sub a b => foldStep (.sub (rfold a) (rfold b))
  | .mul a b => foldStep (.mul (rfold a) (rfold b))
  | .div a b => .div (rfold a) (rfold b)
  | .pow a b => .pow (rfold a) (rfold b)
  | .mod a b => .mod (rfold a) (rfold b)
  | .idx n i => .idx n (rfold i)
  | .tableMax n b => .tableMax n (rfold b)
  | .ifLt x y a b => .ifLt (rfold x) (rfold y) (rfold a) (rfold b)
  | .recBand lo hi st => .recBand (rfold lo) (rfold hi) (rfold st)
  | e => e

theorem rfold_eval {E : Type} [FormalRV.Core.Symbolic.ScalarEnv E] (σ : E)
    (aenv : FormalRV.Core.Symbolic.ArrEnv) : ∀ e : IdxExpr, (rfold e).eval σ aenv = e.eval σ aenv
  | .var _ | .lit _ => rfl
  | .add a b | .div a b | .pow a b | .mod a b => by
      simp only [rfold, NExpr.eval, rfold_eval σ aenv a, rfold_eval σ aenv b]
  | .sub a b | .mul a b => by
      simp only [rfold, foldStep_eval, NExpr.eval, rfold_eval σ aenv a, rfold_eval σ aenv b]
  | .idx n i => by simp only [rfold, NExpr.eval, rfold_eval σ aenv i]
  | .tableMax n b => by simp only [rfold, NExpr.eval, rfold_eval σ aenv b]
  | .ifLt x y a b => by
      simp only [rfold, NExpr.eval, rfold_eval σ aenv x, rfold_eval σ aenv y,
        rfold_eval σ aenv a, rfold_eval σ aenv b]
  | .recBand lo hi st => by
      simp only [rfold, NExpr.eval, rfold_eval σ aenv lo, rfold_eval σ aenv hi,
        rfold_eval σ aenv st]

/-- The canonical spelling of an index expression. -/
def ce (e : IdxExpr) : IdxExpr := Poly.toExpr (norm (rfold (unIf e)))

theorem ce_eval {E : Type} [FormalRV.Core.Symbolic.ScalarEnv E] (σ : E)
    (aenv : FormalRV.Core.Symbolic.ArrEnv) (e : IdxExpr) : (ce e).eval σ aenv = e.eval σ aenv :=
  (FormalRV.Core.Symbolic.canon_eval (rfold (unIf e)) σ aenv).trans
    ((rfold_eval σ aenv _).trans (unIf_eval σ aenv e))

theorem eval_ce (env : Env) (e : IdxExpr) : env.eval (ce e) = env.eval e :=
  ce_eval _ _ e

def cBand (b : Band) : Band := ⟨ce b.lo, ce b.hi⟩

def cFactor (f : LFactor) : LFactor :=
  { f with patch := ce f.patch, logical := ce f.logical, boundDepth := 0 }

def cTarget (t : LTarget) : LTarget := t.map cFactor

def cSel : CSel → CSel
  | .bits r b _ => .bits r (cBand b) 0
  | .seam => .seam
  | .src r i => .src r (ce i)
  | .not s => .not (cSel s)

/-- A merge's bands in canonical form.  Its `commuting` annotation is R1's claim that the
factors commute, a certificate the next layer checks (`commuting=required` asks it to); the ideal
semantics never reads it, so conversion erases it. -/
def cMerged (m : MergedBlock) : MergedBlock :=
  { m with manc := cBand m.manc, mcheckAnc := cBand m.mcheckAnc, mout := cBand m.mout
           mcommuting := true }

def cExtract (s : ExtractSite) : ExtractSite :=
  { s with eblk := { s.eblk with blk := ce s.eblk.blk, log := ce s.eblk.log },
           edst := cBand s.edst, eanc := s.eanc.map cBand, eparents := s.eparents.map cTarget }

def cSplit (s : SplitSite) : SplitSite := { s with yields := cTarget s.yields }

def cStmt : Stmt → Stmt
  | .alloc r b => .alloc r (cBand b)
  | .prepPlus b => .prepPlus (cBand b)
  | .mergeOp t m => .mergeOp (cTarget t) (m.map cMerged)
  | .extract r s => .extract (ce r) (s.map cExtract)
  | .split s => .split (s.map cSplit)
  | .decode r x => .decode (ce r) (x.map fun p ↦ (p.1, cBand p.2))
  | .frame t => .frame (cTarget t)
  | .condFrame sels t => .condFrame (sels.map cSel) (cTarget t)
  | .magic kind c d => .magic kind (ce c) (d.map cBand)
  | .prepState st b => .prepState st (cBand b)
  | .ppmRot r => .ppmRot
      { r with
        raxis := cTarget r.raxis, rexp := ce r.rexp, rmagic := ce r.rmagic
        ranc := cBand r.ranc, rbits := cBand r.rbits, rrounds := ce r.rrounds
        rcommuting := true }
  | .storeSrc r i sel => .storeSrc r (ce i) (cSel sel)
  | .measLogical f b => .measLogical (cFactor f) (cBand b)
  | i => i

section stmt

variable {d : Type*} [Fintype d] [DecidableEq d] (M : Model d) (env : Env)

theorem recAt_ce (e : IdxExpr) : env.recAt (ce e) = env.recAt e := by
  simp only [Env.recAt, eval_ce]

theorem synAt_ce (e : IdxExpr) : env.synAt (ce e) = env.synAt e := by
  simp only [Env.synAt, eval_ce]

theorem physAt_ce (e : IdxExpr) : env.physAt (ce e) = env.physAt e := by
  simp only [Env.physAt, eval_ce]

theorem target_c (t : LTarget) : env.target (cTarget t) = env.target t := by
  simp only [Env.target, cTarget, List.map_map]
  apply List.map_congr_left
  intro f _
  simp only [Function.comp_apply, Env.ground, cFactor, eval_ce]
  rfl

omit [Fintype d] [DecidableEq d] in
theorem selector_c (s : State d) (sel : CSel) : selector env s (cSel sel) = selector env s sel := by
  induction sel with
  | seam => rfl
  | bits r b _ => cases r <;> simp only [cSel, cBand, selector, recAt_ce, synAt_ce]
  | src r i => simp only [cSel, selector, eval_ce]
  | not x ih => simp only [cSel, selector, ih]

omit [Fintype d] [DecidableEq d] in
theorem selectors_c (s : State d) :
    ∀ sels : List CSel, selectors env s (sels.map cSel) = selectors env s sels
  | [] => rfl
  | sel :: sels => by
      simp only [List.map_cons, selectors, selector_c, selectors_c s sels]

omit [Fintype d] [DecidableEq d] in
theorem logicalOf_c (t : LTarget) : logicalOf M env (cTarget t) = logicalOf M env t := by
  simp only [logicalOf, target_c]

/-- **Canonical statements mean the same.** -/
theorem stmt_c (i : Stmt) : stmt M env (cStmt i) = stmt M env i := by
  funext s
  cases i with
  | alloc r b => rfl
  | prepPlus b => simp only [cStmt, cBand, stmt, eval_ce, physAt_ce]
  | mergeOp t m =>
      cases m with
      | none => rfl
      | some m =>
          simp only [cStmt, Option.map_some, cMerged, cBand, stmt, physAt_ce, eval_ce, recAt_ce,
            Env.mergedTarget, target_c]
  | extract r x =>
      cases x with
      | none => rfl
      | some x =>
          obtain ⟨eblk, edst, eblocks, eanc, eparents, efan⟩ := x
          obtain ⟨q, rr, y, seam, src⟩ := s
          cases seam <;> cases eparents <;>
            simp only [cStmt, Option.map_some, Option.map_none, cExtract, cBand, stmt, target_c,
              Env.extractParents, eval_ce, synAt_ce]
          rfl
  | split x =>
      cases x with
      | none => rfl
      | some x => simp only [cStmt, Option.map_some, cSplit, stmt, target_c]
  | decode r x => rfl
  | frame t => simp only [cStmt, stmt, logicalOf_c]
  | condFrame sels t => simp only [cStmt, stmt, selectors_c, logicalOf_c]
  | magic kind c d =>
      cases d with
      | none => rfl
      | some b => simp only [cStmt, Option.map_some, cBand, stmt, eval_ce]
  | prepState st b => simp only [cStmt, cBand, stmt, eval_ce]
  | ppmRot r => simp only [cStmt, stmt, logicalOf_c, eval_ce]
  | storeSrc r i sel => simp only [cStmt, stmt, selector_c, eval_ce]
  | measLogical f b =>
      have h := logicalOf_c M env [f]
      simp only [cTarget, List.map_cons, List.map_nil] at h
      simp only [cStmt, cBand, stmt, h, eval_ce, recAt_ce]
  | request _ | condMerge _ _ _ | mergeBatch _ | release | transversal _ _ => rfl

end stmt

/-! ## §2. Canonical programs -/

def cProg : Prog → Prog
  | .skip => .skip
  | .stmt i => .stmt (cStmt i)
  | .seq a b => .seq (cProg a) (cProg b)
  | .forRange v lo hi b => .forRange v (ce lo) (ce hi) (cProg b)
  | .call n args => .call n (args.map ce)
  | .guard sels b => .guard (sels.map cSel) (cProg b)

/-- A call algebra that reads its arguments only through their values. -/
def CallRespects {d : Type*} (call : CallAlgebra d) : Prop :=
  ∀ env name (args args' : List IdxExpr), args.map env.eval = args'.map env.eval →
    call env name args = call env name args'

theorem runBody_c {d : Type*} [Fintype d] [DecidableEq d] (M : Model d) (call : CallAlgebra d)
    (hcall : CallRespects call) :
    ∀ (q : Prog) (env : Env), runBody M call env (cProg q) = runBody M call env q
  | .skip, _ => rfl
  | .stmt i, env => stmt_c M env i
  | .seq a b, env => by
      funext s
      simp only [cProg, runBody, runBody_c M call hcall a env, runBody_c M call hcall b env]
  | .forRange v lo hi b, env => by
      funext s
      simp only [cProg, runBody, eval_ce, runBody_c M call hcall b]
  | .call n args, env => by
      funext s
      simp only [cProg, runBody]
      rw [hcall env n (args.map ce) args (by simp [List.map_map, Function.comp_def, eval_ce])]
  | .guard sels b, env => by
      funext s
      simp only [cProg, runBody, selectors_c, runBody_c M call hcall b env]

/-! ## §3. Flat sequences -/

/-- Right-nested sequence of items; empty is `skip`. -/
def ofItems : List Prog → Prog
  | [] => .skip
  | [x] => x
  | x :: xs => .seq x (ofItems xs)

/-- The items of a program: sequences flattened and empty statements dropped, recursively. -/
def items : Prog → List Prog
  | .skip => []
  | .seq a b => items a ++ items b
  | .forRange v lo hi b => [.forRange v lo hi (ofItems (items b))]
  | .guard sels b => [.guard sels (ofItems (items b))]
  | p => [p]

def normal (q : Prog) : Prog := ofItems (items (cProg q))

/-- **The conversion check**: equal normal forms, compared constructor by constructor
(`KEq.prog`, which the kernel evaluates without transporting along field equalities). -/
def conv (q q' : Prog) : Bool := KEq.prog (normal q) (normal q')

section flat

variable {d : Type*}

/-- Two steps with the same successful results. -/
def SameOk (f g : Step d) : Prop := ∀ s T, f s = .ok T ↔ g s = .ok T

theorem SameOk.refl (f : Step d) : SameOk f f := fun _ _ ↦ Iff.rfl

theorem SameOk.symm {f g : Step d} (h : SameOk f g) : SameOk g f := fun s T ↦ (h s T).symm

theorem SameOk.trans {f g k : Step d} (h₁ : SameOk f g) (h₂ : SameOk g k) : SameOk f k :=
  fun s T ↦ (h₁ s T).trans (h₂ s T)

theorem SameOk.of_eq {f g : Step d} (h : f = g) : SameOk f g := h ▸ SameOk.refl f

theorem collect_ok_cons (f : Step d) (s : State d) (ss : List (State d)) (T : List (State d)) :
    collect f (s :: ss) = .ok T ↔
      ∃ T₁ T₂, f s = .ok T₁ ∧ collect f ss = .ok T₂ ∧ T = T₁ ++ T₂ := by
  simp only [collect]
  constructor
  · intro h
    split at h
    · cases h
    · rename_i out hout
      split at h
      · cases h
      · rename_i rest hrest
        exact ⟨out, rest, hout, hrest, (Except.ok.inj h).symm⟩
  · rintro ⟨T₁, T₂, h₁, h₂, rfl⟩
    rw [h₁, h₂]

theorem collect_ok_append (f : Step d) :
    ∀ (xs ys : List (State d)) (T : List (State d)), collect f (xs ++ ys) = .ok T ↔
      ∃ T₁ T₂, collect f xs = .ok T₁ ∧ collect f ys = .ok T₂ ∧ T = T₁ ++ T₂
  | [], ys, T => by
      simp only [List.nil_append, collect]
      exact ⟨fun h ↦ ⟨[], T, rfl, h, rfl⟩, fun ⟨T₁, T₂, h₁, h₂, h⟩ ↦ by
        cases Except.ok.inj h₁; simpa [h] using h₂⟩
  | x :: xs, ys, T => by
      rw [List.cons_append, collect_ok_cons]
      constructor
      · rintro ⟨A, B, hA, hB, rfl⟩
        obtain ⟨B₁, B₂, hB₁, hB₂, rfl⟩ := (collect_ok_append f xs ys B).mp hB
        exact ⟨A ++ B₁, B₂, (collect_ok_cons f x xs _).mpr ⟨A, B₁, hA, hB₁, rfl⟩, hB₂,
          (List.append_assoc _ _ _).symm⟩
      · rintro ⟨T₁, T₂, h₁, h₂, rfl⟩
        obtain ⟨A, B₁, hA, hB₁, rfl⟩ := (collect_ok_cons f x xs _).mp h₁
        exact ⟨A, B₁ ++ T₂, hA, (collect_ok_append f xs ys _).mpr ⟨B₁, T₂, hB₁, h₂, rfl⟩,
          List.append_assoc _ _ _⟩

theorem collect_congr {f g : Step d} (h : SameOk f g) :
    ∀ (ss : List (State d)) (T : List (State d)), collect f ss = .ok T ↔ collect g ss = .ok T
  | [], T => Iff.rfl
  | s :: ss, T => by
      rw [collect_ok_cons, collect_ok_cons]
      constructor
      · rintro ⟨A, B, hA, hB, rfl⟩
        exact ⟨A, B, (h s A).mp hA, (collect_congr h ss B).mp hB, rfl⟩
      · rintro ⟨A, B, hA, hB, rfl⟩
        exact ⟨A, B, (h s A).mpr hA, (collect_congr h ss B).mpr hB, rfl⟩

theorem follow_ok (r : Result d) (f : Step d) (T : List (State d)) :
    follow r f = .ok T ↔ ∃ L, r = .ok L ∧ collect f L = .ok T := by
  cases r with
  | error e => simp [follow]
  | ok L => simp [follow]

/-- Sequencing respects same successes. -/
theorem SameOk.follow {f f' g g' : Step d} (hf : SameOk f f') (hg : SameOk g g') :
    SameOk (fun s ↦ QecSemantics.follow (f s) g) (fun s ↦ QecSemantics.follow (f' s) g') := by
  intro s T
  simp only [follow_ok]
  constructor
  · rintro ⟨L, hL, hT⟩; exact ⟨L, (hf s L).mp hL, (collect_congr hg L T).mp hT⟩
  · rintro ⟨L, hL, hT⟩; exact ⟨L, (hf s L).mpr hL, (collect_congr hg L T).mpr hT⟩

/-- Sequencing is associative on successful runs. -/
theorem follow_assoc (f g k : Step d) :
    SameOk (fun s ↦ QecSemantics.follow (QecSemantics.follow (f s) g) k)
      (fun s ↦ QecSemantics.follow (f s) (fun u ↦ QecSemantics.follow (g u) k)) := by
  intro s T
  simp only [follow_ok]
  have key : ∀ (L T : List (State d)),
      (∃ M, collect g L = .ok M ∧ collect k M = .ok T) ↔
        collect (fun u ↦ QecSemantics.follow (g u) k) L = .ok T := by
    intro L
    induction L with
    | nil => intro T; simp [collect]
    | cons u L ih =>
        intro T
        rw [collect_ok_cons]
        constructor
        · rintro ⟨M, hM, hT⟩
          obtain ⟨A, B, hA, hB, rfl⟩ := (collect_ok_cons g u L M).mp hM
          obtain ⟨T₁, T₂, h₁, h₂, rfl⟩ := (collect_ok_append k A B T).mp hT
          exact ⟨T₁, T₂, (follow_ok _ _ _).mpr ⟨A, hA, h₁⟩, (ih T₂).mp ⟨B, hB, h₂⟩, rfl⟩
        · rintro ⟨T₁, T₂, h₁, h₂, rfl⟩
          obtain ⟨A, hA, hT₁⟩ := (follow_ok _ _ _).mp h₁
          obtain ⟨B, hB, hT₂⟩ := (ih T₂).mpr h₂
          exact ⟨A ++ B, (collect_ok_cons g u L _).mpr ⟨A, B, hA, hB, rfl⟩,
            (collect_ok_append k A B _).mpr ⟨T₁, T₂, hT₁, hT₂, rfl⟩⟩
  constructor
  · rintro ⟨L, ⟨L', hL', hL⟩, hT⟩
    exact ⟨L', hL', (key L' T).mp ⟨L, hL, hT⟩⟩
  · rintro ⟨L', hL', hT⟩
    obtain ⟨L, hL, hT'⟩ := (key L' T).mpr hT
    exact ⟨L, ⟨L', hL', hL⟩, hT'⟩

variable [Fintype d] [DecidableEq d] (M : Model d) (call : CallAlgebra d)

theorem ofItems_cons (env : Env) (x : Prog) (xs : List Prog) :
    SameOk (runBody M call env (ofItems (x :: xs)))
      (fun s ↦ QecSemantics.follow (runBody M call env x s) (runBody M call env (ofItems xs))) := by
  cases xs with
  | nil =>
      apply SameOk.of_eq
      funext s
      exact (Layout.follow_pureStep _).symm
  | cons y ys => exact SameOk.refl _

theorem ofItems_append (env : Env) :
    ∀ xs ys : List Prog, SameOk (runBody M call env (ofItems (xs ++ ys)))
      (fun s ↦ QecSemantics.follow (runBody M call env (ofItems xs) s)
        (runBody M call env (ofItems ys)))
  | [], ys => by
      apply SameOk.of_eq
      funext s
      exact (follow_pure s _).symm
  | x :: xs, ys => by
      refine (ofItems_cons M call env x (xs ++ ys)).trans ?_
      refine (SameOk.follow (SameOk.refl _) (ofItems_append env xs ys)).trans ?_
      refine (follow_assoc _ _ _).symm.trans ?_
      exact SameOk.follow (ofItems_cons M call env x xs).symm (SameOk.refl _)

/-- **Flattening keeps the successful runs.** -/
theorem items_sameOk : ∀ (q : Prog) (env : Env),
    SameOk (runBody M call env q) (runBody M call env (ofItems (items q)))
  | .skip, _ => SameOk.refl _
  | .stmt _, _ => SameOk.refl _
  | .call _ _, _ => SameOk.refl _
  | .seq a b, env =>
      (SameOk.follow (items_sameOk a env) (items_sameOk b env)).trans
        (ofItems_append M call env (items a) (items b)).symm
  | .forRange v lo hi b, env => by
      show SameOk (runBody M call env (.forRange v lo hi b))
        (runBody M call env (.forRange v lo hi (ofItems (items b))))
      intro s T
      simp only [Layout.runBody_forRange]
      generalize List.range (env.eval hi - env.eval lo) = js
      induction js generalizing s T with
      | nil => exact Iff.rfl
      | cons j js ih =>
          exact (SameOk.follow (items_sameOk b _) (fun s T ↦ ih s T)) s T
  | .guard sels b, env => by
      show SameOk (runBody M call env (.guard sels b))
        (runBody M call env (.guard sels (ofItems (items b))))
      intro s T
      simp only [runBody]
      split
      · exact Iff.rfl
      · exact items_sameOk b env s T
      · exact Iff.rfl

end flat

/-! ## §4. Soundness of the check -/

/-- **`conv` is sound**: the successful runs of `q` are successful runs of `q'`. -/
theorem conv_sound {d : Type*} [Fintype d] [DecidableEq d] (M : Model d) (call : CallAlgebra d)
    (hcall : CallRespects call)
    {q q' : Prog} (h : conv q q' = true) (env : Env) (s : State d) (T : List (State d))
    (hq : runBody M call env q s = .ok T) : runBody M call env q' s = .ok T := by
  have hn : normal q = normal q' := by simpa [conv] using h
  have h₁ : runBody M call env (normal q) s = .ok T := by
    rw [← runBody_c M call hcall q env] at hq
    exact (items_sameOk M call (cProg q) env s T).mp hq
  rw [hn] at h₁
  have h₂ := (items_sameOk M call (cProg q') env s T).mpr h₁
  rwa [runBody_c M call hcall q' env] at h₂

end FormalRV.Compile.Passes.Conv
