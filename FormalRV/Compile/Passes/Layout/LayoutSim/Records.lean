import FormalRV.Compile.Passes.Layout.LayoutRules
import FormalRV.Compile.Passes.WireView

/-!
# L5 simulation: environments, the encoding and record bindings

The two environments and their agreement (`EnvAgreeOn`, `Agrees`), the logical wires of a target
(`ancWire`, `groundWord`, `vtarget`) and the encoding of the logical register into the blocks
(`Encoding`). Record bindings: what an entry asserts and hides, `Holds` (every binding not
shadowed by a newer entry holds) and `Fresh` (every bound band lies below the record cursor), the
soundness of the separation facts (`sepConst_sound`, `famApart_sound`, `inRange_sound`), the
soundness of `lookup` (`lookup_holds`) and the frame rule for bindings (`holds_frame`).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Layout

open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Symbolic (ScalarEnv)
open FormalRV.Compile.Passes.Select (TUnit Quart cczPorts cczRecords VProg VLeaf Operand VContext vWord vWords rvDatabase)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.EncodingIsometry (encodeDensity)
open FormalRV.Compile.Passes.WireView (Wiring prepW bits)
open FormalRV.Compile.PreparationExecution (arity ket)
open scoped Kronecker

/-! ## §1. Environments -/

@[simp] theorem Env.eval_lit (env : Env) (n : Nat) : env.eval (.lit n) = n := rfl

theorem Env.eval_add (env : Env) (a b : IdxExpr) : env.eval (.add a b) = env.eval a + env.eval b :=
  rfl

theorem Env.eval_sub (env : Env) (a b : IdxExpr) : env.eval (.sub a b) = env.eval a - env.eval b :=
  rfl

theorem Env.eval_mul (env : Env) (a b : IdxExpr) : env.eval (.mul a b) = env.eval a * env.eval b :=
  rfl

theorem Env.bind_scope (env : Env) (x : String) (n : Nat) :
    (env.bind x n).vars ++ (env.bind x n).globals = (x, n) :: (env.vars ++ env.globals) := rfl

/-- Two environments with the same tables and frame, agreeing on the names `xs`. -/
structure EnvAgreeOn (xs : List String) (env env' : Env) : Prop where
  arrays : env'.arrays = env.arrays
  frame : env'.frame = env.frame
  scalars : ∀ x ∈ xs, ScalarEnv.get (env'.vars ++ env'.globals) x =
    ScalarEnv.get (env.vars ++ env.globals) x
  lfam : env'.logicalFamily = env.logicalFamily

theorem EnvAgreeOn.mono {xs ys : List String} {env env' : Env} (h : EnvAgreeOn xs env env')
    (hsub : ∀ x ∈ ys, x ∈ xs) : EnvAgreeOn ys env env' :=
  ⟨h.arrays, h.frame, fun x hx ↦ h.scalars x (hsub x hx), h.lfam⟩

theorem EnvAgreeOn.symm {xs : List String} {env env' : Env} (h : EnvAgreeOn xs env env') :
    EnvAgreeOn xs env' env :=
  ⟨h.arrays.symm, h.frame.symm, fun x hx ↦ (h.scalars x hx).symm, h.lfam.symm⟩

theorem EnvAgreeOn.eval {xs : List String} {env env' : Env} (h : EnvAgreeOn xs env env')
    {e : IdxExpr} (he : ∀ x ∈ e.freeVars [], x ∈ xs) : env'.eval e = env.eval e := by
  simp only [Env.eval, h.arrays]
  exact Select.eval_congr_on _ e _ _ (fun x hx ↦ h.scalars x (he x hx))

theorem EnvAgreeOn.recAt {xs : List String} {env env' : Env} (h : EnvAgreeOn xs env env')
    {e : IdxExpr} (he : ∀ x ∈ e.freeVars [], x ∈ xs) : env'.recAt e = env.recAt e := by
  simp only [Env.recAt, h.frame, h.eval he]

theorem envAgreeOn_bind {xs : List String} (env : Env) {x : String} (hx : x ∉ xs) (n : Nat) :
    EnvAgreeOn xs env (env.bind x n) := by
  refine ⟨rfl, rfl, fun y hy ↦ ?_, rfl⟩
  have hne : x ≠ y := by rintro rfl; exact hx hy
  rw [Env.bind_scope, Symbolic.ScalarEnv.get_cons, if_neg hne]

/-- Substitution evaluates as the scope that binds each substituted name to its value. -/
theorem eval_subst (σ : List (String × IdxExpr)) (ρ ρ₁ : FormalRV.Shor.Program.GateLang.VarEnv)
    (aenv : FormalRV.Shor.Program.GateLang.ArrEnv) :
    ∀ e : IdxExpr, (∀ x ∈ e.freeVars [], ScalarEnv.get ρ₁ x =
      match σ.find? (fun p ↦ p.1 == x) with
      | some p => p.2.eval ρ aenv
      | none => ScalarEnv.get ρ x) → (e.subst σ).eval ρ aenv = e.eval ρ₁ aenv
  | .var s, h => by
      have hs := h s (by simp [FormalRV.Symbolic.NExpr.freeVars])
      simp only [FormalRV.Symbolic.NExpr.subst]
      cases hf : σ.find? (fun p ↦ p.1 == s) with
      | none => rw [hf] at hs; simp only [FormalRV.Symbolic.NExpr.eval, hs]
      | some p => rw [hf] at hs; simp only [FormalRV.Symbolic.NExpr.eval, hs]
  | .lit _, _ => rfl
  | .add a b, h | .sub a b, h | .mul a b, h | .div a b, h | .pow a b, h | .mod a b, h => by
      simp only [FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.eval,
        eval_subst σ ρ ρ₁ aenv a (fun x hx ↦ h x (by simp [FormalRV.Symbolic.NExpr.freeVars, hx])),
        eval_subst σ ρ ρ₁ aenv b (fun x hx ↦ h x (by simp [FormalRV.Symbolic.NExpr.freeVars, hx]))]
  | .idx n i, h => by
      simp only [FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.eval,
        eval_subst σ ρ ρ₁ aenv i (fun x hx ↦ h x (by simpa [FormalRV.Symbolic.NExpr.freeVars] using hx))]
  | .tableMax n b, h => by
      simp only [FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.eval,
        eval_subst σ ρ ρ₁ aenv b (fun x hx ↦ h x (by simpa [FormalRV.Symbolic.NExpr.freeVars] using hx))]
  | .ifLt x y a b, h => by
      simp only [FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.eval,
        eval_subst σ ρ ρ₁ aenv x (fun z hz ↦ h z (by simp [FormalRV.Symbolic.NExpr.freeVars, hz])),
        eval_subst σ ρ ρ₁ aenv y (fun z hz ↦ h z (by simp [FormalRV.Symbolic.NExpr.freeVars, hz])),
        eval_subst σ ρ ρ₁ aenv a (fun z hz ↦ h z (by simp [FormalRV.Symbolic.NExpr.freeVars, hz])),
        eval_subst σ ρ ρ₁ aenv b (fun z hz ↦ h z (by simp [FormalRV.Symbolic.NExpr.freeVars, hz]))]
  | .recBand lo hi st, h => by
      simp only [FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.eval,
        eval_subst σ ρ ρ₁ aenv lo (fun z hz ↦ h z (by simp [FormalRV.Symbolic.NExpr.freeVars, hz])),
        eval_subst σ ρ ρ₁ aenv hi (fun z hz ↦ h z (by simp [FormalRV.Symbolic.NExpr.freeVars, hz])),
        eval_subst σ ρ ρ₁ aenv st (fun z hz ↦ h z (by simp [FormalRV.Symbolic.NExpr.freeVars, hz]))]

/-- Substituting `a` for one name evaluates as binding the name to `a`'s value. -/
theorem Env.eval_subst1 (env : Env) (x : String) (a e : IdxExpr) :
    env.eval (e.subst [(x, a)]) = (env.bind x (env.eval a)).eval e := by
  simp only [Env.eval, Env.bind_scope]
  refine eval_subst _ _ _ _ e (fun y _ ↦ ?_)
  rw [Symbolic.ScalarEnv.get_cons]
  by_cases h : x = y
  · subst h; simp
  · have hb : (x == y) = false := by simpa using h
    simp only [List.find?_cons, List.find?_nil, hb, if_neg h]

theorem Env.recAt_subst1 (env : Env) (x : String) (a e : IdxExpr) :
    env.recAt (e.subst [(x, a)]) = (env.bind x (env.eval a)).recAt e := by
  simp only [Env.recAt, Env.eval_subst1]; rfl

theorem Env.eval_bind_self (env : Env) (x : String) (n : Nat) :
    (env.bind x n).eval (.var x) = n := by
  show ScalarEnv.get ((env.bind x n).vars ++ (env.bind x n).globals) x = n
  rw [Env.bind_scope, Symbolic.ScalarEnv.get_cons, if_pos rfl]

theorem Env.eval_bind_bind (env : Env) (x : String) (a b : Nat) (e : IdxExpr) :
    ((env.bind x a).bind x b).eval e = (env.bind x b).eval e := by
  have h : EnvAgreeOn (e.freeVars []) (env.bind x b) ((env.bind x a).bind x b) := by
    refine ⟨rfl, rfl, fun y _ ↦ ?_, rfl⟩
    show ScalarEnv.get ((x, b) :: (x, a) :: (env.vars ++ env.globals)) y =
      ScalarEnv.get ((x, b) :: (env.vars ++ env.globals)) y
    rw [Symbolic.ScalarEnv.get_cons, Symbolic.ScalarEnv.get_cons, Symbolic.ScalarEnv.get_cons]
    by_cases hxy : x = y <;> simp [hxy]
  exact h.eval (fun y hy ↦ hy)

/-- Binding one name in both keeps agreement on the others and agrees on it. -/
theorem EnvAgreeOn.bind {xs ys : List String} {env env' : Env} (h : EnvAgreeOn xs env env')
    (x : String) (n : Nat) (hy : ∀ y ∈ ys, y ≠ x → y ∈ xs) :
    EnvAgreeOn ys (env.bind x n) (env'.bind x n) := by
  refine ⟨h.arrays, h.frame, fun y hy' ↦ ?_, h.lfam⟩
  rw [Env.bind_scope, Env.bind_scope, Symbolic.ScalarEnv.get_cons, Symbolic.ScalarEnv.get_cons]
  by_cases hyx : x = y
  · simp [hyx]
  · rw [if_neg hyx, if_neg hyx]; exact h.scalars y (hy y hy' (fun h' ↦ hyx h'.symm))

/-- A binding of a name an expression does not mention does not change it, under any later
binding. -/
theorem Env.eval_bind_other (env : Env) {v : String} {e : IdxExpr} (hv : v ∉ e.freeVars [])
    (a : Nat) (x : String) (n : Nat) : ((env.bind v a).bind x n).eval e = (env.bind x n).eval e :=
  ((envAgreeOn_bind env hv a).bind x n (fun _ hy _ ↦ hy)).eval (fun _ hy ↦ hy)

theorem Env.recAt_bind_other (env : Env) {v : String} {e : IdxExpr} (hv : v ∉ e.freeVars [])
    (a : Nat) (x : String) (n : Nat) :
    ((env.bind v a).bind x n).recAt e = (env.bind x n).recAt e :=
  ((envAgreeOn_bind env hv a).bind x n (fun _ hy _ ↦ hy)).recAt (fun _ hy ↦ hy)

/-- The QEC environment agrees with the VQEC context: same tables, the data family is not the
logical-ancilla family, and every name that is not reserved has the same value. -/
structure Agrees (fam : String) (vctx : VContext) (env : Env) : Prop where
  arrays : env.arrays = vctx.aenv
  family : fam ≠ env.logicalFamily
  lfam : env.logicalFamily = "LogicalAncilla"
  scalars : ∀ x, reserved x = false →
    ScalarEnv.get (env.vars ++ env.globals) x = ScalarEnv.get vctx.scope x

variable {fam : String}

theorem Agrees.eval {vctx : VContext} {env : Env} (h : Agrees fam vctx env) {e : IdxExpr}
    (he : srcFree e = true) : env.eval e = vctx.eval e := by
  simp only [Env.eval, VContext.eval, h.arrays]
  refine Select.eval_congr_on _ e _ _ (fun x hx ↦ h.scalars x ?_)
  have := List.all_eq_true.mp he x hx
  simpa using this

/-- Binding a reserved name keeps the agreement. -/
theorem agrees_bind_reserved {vctx : VContext} {env : Env} (h : Agrees fam vctx env) {x : String}
    (hx : reserved x = true) (n : Nat) : Agrees fam vctx (env.bind x n) := by
  refine ⟨h.arrays, h.family, h.lfam, fun y hy ↦ ?_⟩
  have hne : x ≠ y := by rintro rfl; simp [hx] at hy
  rw [Env.bind_scope, Symbolic.ScalarEnv.get_cons, if_neg hne]
  exact h.scalars y hy

/-- Binding a source name to the same value on both sides keeps the agreement. -/
theorem agrees_bind_source {vctx : VContext} {env : Env} (h : Agrees fam vctx env) {v : String}
    (hvd : v ≠ rvDatabase) (n : Nat) :
    Agrees fam { vctx with env := (v, n) :: vctx.env } (env.bind v n) := by
  refine ⟨h.arrays, h.family, h.lfam, fun y hy ↦ ?_⟩
  have hs := h.scalars y hy
  simp only [VContext.scope] at hs ⊢
  rw [Env.bind_scope]
  simp only [Symbolic.ScalarEnv.get_cons] at hs ⊢
  by_cases h1 : v = y
  · subst h1
    have h2 : rvDatabase ≠ v := fun h ↦ hvd h.symm
    simp [h2]
  · simp only [if_neg h1, hs]

/-! ## §2. Logical wires of a target, and the encoding -/

/-- The extended wire of logical index `j` of logical-ancilla block `b`: past the data wires. -/
def ancWire (dc k b j : Nat) : Nat := dc + b * k + j

/-- The logical wire of a ground factor: a data block's wires, or a logical-ancilla block's past
the data capacity. -/
def groundWord (dc lw k : Nat) (f : GroundFactor) : Option Word :=
  if f.1 = "LogicalAncilla" then
    if ancWire dc k f.2.1 f.2.2.1 < lw then some (f.2.2.2, ancWire dc k f.2.1 f.2.2.1) else none
  else
    let wire := f.2.1 * k + f.2.2.1
    if wire < lw ∧ wire < dc then some (f.2.2.2, wire) else none

def groundWords (dc lw k : Nat) (t : List GroundFactor) : Option (List Word) :=
  t.mapM (groundWord dc lw k)

/-- What the model delivers for a species. -/
def deliveryOf : FormalRV.QParamPPM.MagicSpecies → Delivery
  | .tState => .magic .tState
  | .cczState => .magic .cczState
  | .yState => .state .yPlus

/-- A target at a VQEC parameter point: family, block, logical index, kind. -/
def vground (vctx : VContext) (f : LFactor) : GroundFactor :=
  (f.lfam, vctx.eval f.patch, vctx.eval f.logical, f.lkind)

def vtarget (vctx : VContext) (t : LTarget) : List GroundFactor := t.map (vground vctx)

variable {width : Nat}

/-- An encoding of the logical register into the blocks.  For every target the code model
represents — a product over valid logical wires of the data family — the representative
intertwines the logical product, and the stabilizers of the addressed blocks fix the image. -/
structure Encoding (M : Model (Fin (2 ^ width))) (fam : String) (dc lw k : Nat) where
  V : Matrix (Fin (2 ^ width)) (Fin (2 ^ lw)) ℂ
  isometry : V.conjTranspose * V = 1
  logical : ∀ (t : List GroundFactor) (words : List Word) (P : Matrix (Fin (2 ^ width))
      (Fin (2 ^ width)) ℂ), (∀ f ∈ t, f.1 = fam ∨ f.1 = "LogicalAncilla") →
    groundWords dc lw k t = some words → M.logical t = some P →
      P * V = V * product lw words ∧ ∀ S ∈ (parentBlocks t).flatMap M.checks, S * V = V
  /-- A delivery on logical-ancilla blocks `[b, b + arity)` is on encoded blocks, and prepares
  the resource state on their first logical wires. -/
  deliver : ∀ (sp : FormalRV.QParamPPM.MagicSpecies) (b : Nat) (ch : Matrix (Fin (2 ^ width))
      (Fin (2 ^ width)) ℂ → Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ),
    M.deliver (deliveryOf sp) ("LogicalAncilla", b, b + arity sp) = some ch →
      ∃ hb : ∀ t : Fin (arity sp), ancWire dc k (b + t) 0 < lw,
        (∀ x y, ch (x + y) = ch x + ch y) ∧ ∀ R, ch (encodeDensity V R) =
          encodeDensity V (prepW lw (fun t ↦ ⟨ancWire dc k (b + t) 0, hb t⟩)
            (fun p ↦ ket sp (bits.symm p)) R)
  /-- A `|+⟩` on logical-ancilla block `b` is on the encoded block, and prepares `|+⟩` on its
  first logical wire (the fusions' ancilla, docs §8.11). -/
  deliverPlus : ∀ (b : Nat) (ch : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ →
      Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ),
    M.deliver (.state .plus) ("LogicalAncilla", b, b + 1) = some ch →
      ∃ hb : ancWire dc k b 0 < lw,
        (∀ x y, ch (x + y) = ch x + ch y) ∧ ∀ R, ch (encodeDensity V R) =
          encodeDensity V (prepW lw (fun _ : Fin 1 ↦ ⟨ancWire dc k b 0, hb⟩) WireView.plusKet R)

/-- A reserved-free data target grounds alike in agreeing environments. -/
theorem Agrees.target {vctx : VContext} {env : Env} (h : Agrees fam vctx env) {target : LTarget}
    (hfree : targetFree target = true) (hfam : ∀ f ∈ target, f.lfam = fam) :
    env.target target = vtarget vctx target := by
  simp only [Env.target, vtarget]
  apply List.map_congr_left
  intro f hf
  have hff := List.all_eq_true.mp hfree f hf
  simp only [Bool.and_eq_true] at hff
  have hne : ¬ f.lfam = env.logicalFamily := by rw [hfam f hf]; exact h.family
  simp only [Env.ground, vground, if_neg hne, Nat.zero_add, h.eval hff.1, h.eval hff.2]

/-! ## §3. Record bindings -/

/-- The slots a barrier on `w` hides: every value its index takes, at any point.  A literal
index hides that slot; `*` hides the whole register. -/
def covers (w : CSite) (r : FormalRV.QParamPPM.CReg) (i : Nat) : Prop :=
  r = w.reg ∧ ∃ env : Env, i = env.eval w.idx

def Covered (W : List CSite) (r : FormalRV.QParamPPM.CReg) (i : Nat) : Prop := ∃ w ∈ W, covers w r i

/-- The slots an entry shadows for older entries. -/
def Entry.hides (env : Env) : Entry → FormalRV.QParamPPM.CReg → Nat → Prop
  | .bound s _, r, i => r = s.reg ∧ i = env.eval s.idx
  | .barrier s, r, i => covers s r i
  | .family s x lo hi _, r, i =>
      r = s.reg ∧ ∃ n, env.eval lo ≤ n ∧ n < env.eval hi ∧ i = (env.bind x n).eval s.idx
  | .frozen r' cells, r, i => r = r' ∧ ∃ c ∈ cells, i = c.1

/-- What one entry asserts when its slot is not shadowed. -/
def Entry.Asserts (env : Env) (src : FormalRV.QParamPPM.CReg → Nat → Bool) (tgt : Nat → Bool)
    (H : FormalRV.QParamPPM.CReg → Nat → Prop) : Entry → Prop
  | .bound s band => ¬ H s.reg (env.eval s.idx) →
      src s.reg (env.eval s.idx) = parity tgt (env.recAt band.lo) (env.recAt band.hi)
  | .barrier _ => True
  | .family s x lo hi band => ∀ n, env.eval lo ≤ n → n < env.eval hi →
      ¬ H s.reg ((env.bind x n).eval s.idx) →
        src s.reg ((env.bind x n).eval s.idx) =
          parity tgt ((env.bind x n).recAt band.lo) ((env.bind x n).recAt band.hi)
  | .frozen r cells => ∀ c ∈ cells, ¬ H r c.1 → src r c.1 = parity tgt c.2.1 c.2.2

/-- Every binding not shadowed by a newer entry, nor hidden by `H`, holds. -/
def Holds (env : Env) (src : FormalRV.QParamPPM.CReg → Nat → Bool) (tgt : Nat → Bool) :
    (FormalRV.QParamPPM.CReg → Nat → Prop) → List Entry → Prop
  | _, [] => True
  | H, e :: rest => e.Asserts env src tgt H ∧
      Holds env src tgt (fun r i ↦ H r i ∨ e.hides env r i) rest

/-- Every bound band lies below the record cursor. -/
def Fresh (env : Env) (cursor : Nat) : List Entry → Prop
  | [] => True
  | .bound _ band :: rest => env.recAt band.hi ≤ cursor ∧ Fresh env cursor rest
  | .barrier _ :: rest => Fresh env cursor rest
  | .family _ x lo hi band :: rest =>
      (∀ n, env.eval lo ≤ n → n < env.eval hi → (env.bind x n).recAt band.hi ≤ cursor) ∧
        Fresh env cursor rest
  | .frozen _ cells :: rest => (∀ c ∈ cells, c.2.2 ≤ cursor) ∧ Fresh env cursor rest

theorem Env.eval_isConst (env : Env) {a : IdxExpr} {k : Nat}
    (h : FormalRV.Symbolic.Poly.isConst? (FormalRV.Symbolic.norm a) = some k) : env.eval a = k := by
  have := FormalRV.Symbolic.Poly.isConst?_eval (env.vars ++ env.globals) env.arrays _ h
  rw [FormalRV.Symbolic.norm_eval] at this
  exact this

theorem Env.eval_le (env : Env) {a b : IdxExpr}
    (h : FormalRV.Symbolic.Poly.le? (FormalRV.Symbolic.norm a) (FormalRV.Symbolic.norm b) = true) :
    env.eval a ≤ env.eval b := by
  have := FormalRV.Symbolic.Poly.le?_sound (env.vars ++ env.globals) env.arrays _ _ h
  rw [FormalRV.Symbolic.norm_eval, FormalRV.Symbolic.norm_eval] at this
  exact this

/-- `sepConst`: no value of the barrier's index, anywhere, is the constant read. -/
theorem sepConst_sound {a b : CSite} (h : sepConst a b = true) (env env' : Env) :
    env'.eval a.idx ≠ env.eval b.idx := by
  unfold sepConst at h
  split at h
  · rename_i k hk
    rw [Env.eval_isConst env hk]
    rcases Bool.or_eq_true_iff.mp h with h | h
    · have := Env.eval_le env' h
      rw [Env.eval_lit] at this
      omega
    · have := Env.eval_le env' h
      rw [Env.eval_add, Env.eval_lit, Env.eval_lit] at this
      omega
  · cases h

theorem distinct_not_covers (env : Env) {a b : CSite} (h : distinct a b = true) :
    ¬ covers a b.reg (env.eval b.idx) := by
  rintro ⟨hreg, env', hidx⟩
  unfold distinct at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · simp only [bne_iff_ne, ne_eq] at h
      exact h hreg.symm
    · revert h hidx
      cases ha : a.idx <;> cases hb : b.idx <;> simp_all
  · exact sepConst_sound h env env' hidx.symm

theorem distinct_sound (env : Env) {a b : CSite} (h : distinct a b = true) :
    (a.reg, env.eval a.idx) ≠ (b.reg, env.eval b.idx) := by
  intro heq
  simp only [Prod.mk.injEq] at heq
  exact distinct_not_covers env h ⟨heq.1.symm, env, heq.2.symm⟩

/-- `famApart`: the read is none of the family's slots, at any trip. -/
theorem famApart_sound (env : Env) {x : String} {f g : IdxExpr} (h : famApart x f g = true)
    (n : Nat) : (env.bind x n).eval f ≠ env.eval g := by
  unfold famApart at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hx, h⟩ := h
  have hxg : x ∉ g.freeVars [] := by simpa using hx
  have hg : (env.bind x n).eval g = env.eval g := (envAgreeOn_bind env hxg n).eval (fun _ h ↦ h)
  rw [← hg]
  rcases Bool.or_eq_true_iff.mp h with h | h
  · have := Env.eval_le (env.bind x n) h
    rw [Env.eval_add, Env.eval_lit] at this
    omega
  · have := Env.eval_le (env.bind x n) h
    rw [Env.eval_add, Env.eval_lit] at this
    omega

theorem litDistinct_sound (env : Env) {a b : IdxExpr} (h : litDistinct a b = true) :
    env.eval a ≠ env.eval b := by
  unfold litDistinct at h
  split at h
  · simp only [bne_iff_ne, ne_eq] at h
    simpa using h
  · cases h

theorem posConst_sound (env : Env) {e : IdxExpr} (h : posConst e = true) : 0 < env.eval e := by
  unfold posConst at h
  split at h
  · rename_i k hk
    have := FormalRV.Symbolic.Poly.isConst?_eval (env.vars ++ env.globals) env.arrays _ hk
    rw [FormalRV.Symbolic.norm_eval] at this
    show 0 < e.eval (env.vars ++ env.globals) env.arrays
    rw [this]
    simpa using h
  · cases h

theorem slotEq_sound (env : Env) {a b : IdxExpr} (h : slotEq a b = true) :
    env.eval a = env.eval b := by
  unfold slotEq at h
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with rfl | h
  · rfl
  · exact FormalRV.Symbolic.NExpr.eval_eq_of_norm_eq _ _ h (env.vars ++ env.globals) env.arrays

/-- `sepPoly`: one slot lies above the other. -/
theorem sepPoly_sound (env : Env) {a b : IdxExpr} (h : sepPoly a b = true) :
    env.eval a ≠ env.eval b := by
  unfold sepPoly at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · have := Env.eval_le env h
    rw [Env.eval_add, Env.eval_lit] at this
    omega
  · have := Env.eval_le env h
    rw [Env.eval_add, Env.eval_lit] at this
    omega

/-- `atLeastOnce`: the loop runs at least once. -/
theorem atLeastOnce_sound {lo hi : IdxExpr} (h : atLeastOnce lo hi = true) (env : Env) :
    env.eval lo < env.eval hi := by
  unfold atLeastOnce at h
  have := Env.eval_le env h
  rw [Env.eval_add, Env.eval_lit] at this
  omega

theorem pdistinct_sound (env : Env) {a b : IdxExpr} (h : pdistinct a b = true) :
    env.eval a ≠ env.eval b := by
  unfold pdistinct at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact litDistinct_sound env h
  · have := posConst_sound env h
    rw [Env.eval_sub] at this
    omega
  · have := posConst_sound env h
    rw [Env.eval_sub] at this
    omega
  · exact sepPoly_sound env h

/-- `sdistinct`: two slots that differ at every parameter point. -/
theorem sdistinct_sound (env : Env) {a b : CSite} (h : sdistinct a b = true) :
    (a.reg, env.eval a.idx) ≠ (b.reg, env.eval b.idx) := by
  intro heq
  simp only [Prod.mk.injEq] at heq
  unfold sdistinct at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · simp only [bne_iff_ne, ne_eq] at h; exact h heq.1
  · exact pdistinct_sound env h heq.2

/-- The facts place `e` in `[lo, hi)` (`inRange`). -/
theorem inRange_sound {env : Env} {F : List Fact} {e lo hi : IdxExpr} (hF : FactsHold env F)
    (h : inRange F e lo hi = true) : env.eval lo ≤ env.eval e ∧ env.eval e < env.eval hi := by
  have hc : ∀ {a : IdxExpr} {k : Nat},
      FormalRV.Symbolic.Poly.isConst? (FormalRV.Symbolic.norm a) = some k → env.eval a = k :=
    fun {a k} hk ↦ by
      have := FormalRV.Symbolic.Poly.isConst?_eval (env.vars ++ env.globals) env.arrays _ hk
      rw [FormalRV.Symbolic.norm_eval] at this
      exact this
  have hle : ∀ {a b : IdxExpr}, FormalRV.Symbolic.Poly.le? (FormalRV.Symbolic.norm a)
      (FormalRV.Symbolic.norm b) = true → env.eval a ≤ env.eval b := fun {a b} hab ↦ by
    have := FormalRV.Symbolic.Poly.le?_sound (env.vars ++ env.globals) env.arrays _ _ hab
    rw [FormalRV.Symbolic.norm_eval, FormalRV.Symbolic.norm_eval] at this
    exact this
  unfold inRange at h
  simp only [Bool.or_eq_true, List.any_eq_true] at h
  rcases h with (h | h) | ⟨f, hf, hfc⟩
  · split at h
    · rename_i c l u hce hcl hcu
      simp only [decide_eq_true_eq] at h
      rw [hc hce, hc hcl, hc hcu]
      exact h
    · cases h
  · simp only [Bool.and_eq_true] at h
    have h1 := hle h.1
    have h2 := hle h.2
    rw [Env.eval_add, Env.eval_lit] at h2
    exact ⟨h1, by omega⟩
  · cases f with
    | nz _ => cases hfc
    | range y lo' hi' =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfc
        obtain ⟨⟨hy, hl⟩, hu⟩ := hfc
        obtain ⟨h1, h2⟩ := hF _ hf
        have ey : env.eval e = env.eval (.var y) :=
          FormalRV.Symbolic.NExpr.eval_eq_of_norm_eq _ _ hy (env.vars ++ env.globals) env.arrays
        have := hle hl
        have := hle hu
        omega

/-- What agreement on a family's names gives: its range, and its slot and band at each trip. -/
theorem family_agree {env env' : Env} {s : CSite} {x : String} {lo hi : IdxExpr} {band : Band}
    (h : EnvAgreeOn (Entry.family s x lo hi band).freeVars env env') :
    env'.eval lo = env.eval lo ∧ env'.eval hi = env.eval hi ∧ ∀ n,
      (env'.bind x n).eval s.idx = (env.bind x n).eval s.idx ∧
      (env'.bind x n).recAt band.lo = (env.bind x n).recAt band.lo ∧
      (env'.bind x n).recAt band.hi = (env.bind x n).recAt band.hi := by
  have hb : ∀ n, EnvAgreeOn (s.idx.freeVars [] ++ band.lo.freeVars [] ++ band.hi.freeVars [])
      (env.bind x n) (env'.bind x n) := fun n ↦ h.bind x n (fun y hy hyx ↦
        List.mem_append_right _ (List.mem_filter.mpr ⟨hy, bne_iff_ne.mpr hyx⟩))
  refine ⟨h.eval (fun y hy ↦ by simp [Entry.freeVars, hy]),
    h.eval (fun y hy ↦ by simp [Entry.freeVars, hy]), fun n ↦ ⟨(hb n).eval (fun y hy ↦ by simp [hy]),
      (hb n).recAt (fun y hy ↦ by simp [hy]), (hb n).recAt (fun y hy ↦ by simp [hy])⟩⟩

theorem hides_covers (env : Env) {e : Entry} {r : FormalRV.QParamPPM.CReg} {i : Nat} (h : e.hides env r i) :
    covers e.slot r i := by
  cases e with
  | bound s band =>
      obtain ⟨hr, hi⟩ := h
      exact ⟨hr, env, hi⟩
  | barrier s => exact h
  | family s x lo hi band =>
      obtain ⟨hr, n, -, -, hi⟩ := h
      exact ⟨hr, env.bind x n, hi⟩
  | frozen r cells => exact ⟨h.1, env.bind "*" i, (Env.eval_bind_self env "*" i).symm⟩

theorem holds_weaken (env : Env) (src : FormalRV.QParamPPM.CReg → Nat → Bool) (tgt : Nat → Bool) :
    ∀ (recs : List Entry) (H H' : FormalRV.QParamPPM.CReg → Nat → Prop), (∀ r i, H r i → H' r i) →
      Holds env src tgt H recs → Holds env src tgt H' recs
  | [], _, _, _, _ => trivial
  | .bound _ _ :: rest, _, _, hsub, ⟨h1, h2⟩ =>
      ⟨fun hn ↦ h1 (fun hm ↦ hn (hsub _ _ hm)),
        holds_weaken env src tgt rest _ _ (fun r i hri ↦ hri.imp (hsub r i) id) h2⟩
  | .barrier _ :: rest, _, _, hsub, ⟨_, h2⟩ =>
      ⟨trivial, holds_weaken env src tgt rest _ _ (fun r i hri ↦ hri.imp (hsub r i) id) h2⟩
  | .family _ _ _ _ _ :: rest, _, _, hsub, ⟨h1, h2⟩ =>
      ⟨fun n hlo hhi hn ↦ h1 n hlo hhi (fun hm ↦ hn (hsub _ _ hm)),
        holds_weaken env src tgt rest _ _ (fun r i hri ↦ hri.imp (hsub r i) id) h2⟩
  | .frozen _ _ :: rest, _, _, hsub, ⟨h1, h2⟩ =>
      ⟨fun c hc hn ↦ h1 c hc (fun hm ↦ hn (hsub _ _ hm)),
        holds_weaken env src tgt rest _ _ (fun r i hri ↦ hri.imp (hsub r i) id) h2⟩

/-- **`lookup` is sound**: under the facts, the band it returns holds the source slot's current
value. -/
theorem lookup_holds (env : Env) (src : FormalRV.QParamPPM.CReg → Nat → Bool) (tgt : Nat → Bool)
    {F : List Fact} (hF : FactsHold env F) (s : CSite) :
    ∀ (recs : List Entry) (H : FormalRV.QParamPPM.CReg → Nat → Prop) (band : Band),
      lookup F s recs = some band → ¬ H s.reg (env.eval s.idx) → Holds env src tgt H recs →
        src s.reg (env.eval s.idx) = parity tgt (env.recAt band.lo) (env.recAt band.hi)
  | [], _, _, h, _, _ => by cases h
  | .bound s' band' :: rest, H, band, h, hn, ⟨h1, h2⟩ => by
      simp only [lookup] at h
      split at h
      · rename_i heq
        unfold siteEq at heq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at heq
        have hs := slotEq_sound env heq.2
        simp only [Option.some.injEq] at h
        subst h
        rw [← heq.1, ← hs]
        exact h1 (by rw [heq.1, hs]; exact hn)
      · split at h
        · rename_i _ hd
          refine lookup_holds env src tgt hF s rest _ band h ?_ h2
          rintro (hH | ⟨hr, hi⟩)
          · exact hn hH
          · unfold sdistinct at hd
            simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hd
            rcases hd with hd | hd
            · exact hd hr.symm
            · exact pdistinct_sound env hd hi.symm
        · cases h
  | .barrier s' :: rest, H, band, h, hn, ⟨_, h2⟩ => by
      simp only [lookup] at h
      split at h
      · rename_i hd
        refine lookup_holds env src tgt hF s rest _ band h ?_ h2
        rintro (hH | hh)
        · exact hn hH
        · exact distinct_not_covers env hd hh
      · cases h
  | .family s' x lo hi band' :: rest, H, band, h, hn, ⟨h1, h2⟩ => by
      simp only [lookup] at h
      split at h
      · rename_i hreg
        refine lookup_holds env src tgt hF s rest _ band h ?_ h2
        rintro (hH | ⟨hr, _⟩)
        · exact hn hH
        · simp only [bne_iff_ne, ne_eq] at hreg
          exact hreg hr.symm
      · rename_i hreg
        have hreg : s'.reg = s.reg := by simpa using hreg
        split at h
        · rename_i e he
          simp only [Option.some.injEq] at h
          subst h
          have hc := List.find?_some he
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨hnorm, hrange⟩ := hc
          have hidx : (env.bind x (env.eval e)).eval s'.idx = env.eval s.idx := by
            rw [← Env.eval_subst1]
            exact FormalRV.Symbolic.NExpr.eval_eq_of_norm_eq _ _ hnorm (env.vars ++ env.globals)
              env.arrays
          obtain ⟨hlo, hhi⟩ := inRange_sound hF hrange
          have := h1 (env.eval e) hlo hhi (by rw [hidx, hreg]; exact hn)
          rw [hidx, hreg] at this
          rw [this, Env.recAt_subst1, Env.recAt_subst1]
        · split at h
          · rename_i hap
            refine lookup_holds env src tgt hF s rest _ band h ?_ h2
            rintro (hH | ⟨_, n, _, _, hi⟩)
            · exact hn hH
            · exact famApart_sound env hap n hi.symm
          · cases h
  | .frozen _ _ :: _, _, _, h, _, _ => by simp [lookup] at h

theorem parity_congr (t t' : Nat → Bool) (lo hi : Nat) (h : ∀ j, lo ≤ j → j < hi → t' j = t j) :
    parity t' lo hi = parity t lo hi := by
  simp only [parity]
  apply List.foldl_ext
  intro acc j hj
  rw [List.mem_range] at hj
  rw [h (lo + j) (Nat.le_add_right lo j) (by omega)]

/-- **Frame rule for bindings.**  Changing the source only at hidden slots and the target only
at or above the cursor preserves every fresh binding. -/
theorem holds_frame (env : Env) (cursor : Nat) (src src' : FormalRV.QParamPPM.CReg → Nat → Bool)
    (tgt tgt' : Nat → Bool) (htgt : ∀ j, j < cursor → tgt' j = tgt j) :
    ∀ (recs : List Entry) (H : FormalRV.QParamPPM.CReg → Nat → Prop), (∀ r i, ¬ H r i → src' r i = src r i) →
      Fresh env cursor recs → Holds env src tgt H recs → Holds env src' tgt' H recs
  | [], _, _, _, _ => trivial
  | .bound s band :: rest, H, hsrc, ⟨hf1, hf2⟩, ⟨h1, h2⟩ => by
      refine ⟨fun hn ↦ ?_, holds_frame env cursor src src' tgt tgt' htgt rest _
        (fun r i hri ↦ hsrc r i (fun hm ↦ hri (Or.inl hm))) hf2 h2⟩
      rw [hsrc _ _ hn, h1 hn]
      exact (parity_congr tgt tgt' _ _ (fun j _ hj ↦ htgt j (by omega))).symm
  | .barrier s :: rest, H, hsrc, hf, ⟨_, h2⟩ =>
      ⟨trivial, holds_frame env cursor src src' tgt tgt' htgt rest _
        (fun r i hri ↦ hsrc r i (fun hm ↦ hri (Or.inl hm))) hf h2⟩
  | .family s x lo hi band :: rest, H, hsrc, ⟨hf1, hf2⟩, ⟨h1, h2⟩ => by
      refine ⟨fun n hlo hhi hn ↦ ?_, holds_frame env cursor src src' tgt tgt' htgt rest _
        (fun r i hri ↦ hsrc r i (fun hm ↦ hri (Or.inl hm))) hf2 h2⟩
      rw [hsrc _ _ hn, h1 n hlo hhi hn]
      have := hf1 n hlo hhi
      exact (parity_congr tgt tgt' _ _ (fun j _ hj ↦ htgt j (by omega))).symm
  | .frozen r cells :: rest, H, hsrc, ⟨hf1, hf2⟩, ⟨h1, h2⟩ => by
      refine ⟨fun c hc hn ↦ ?_, holds_frame env cursor src src' tgt tgt' htgt rest _
        (fun r i hri ↦ hsrc r i (fun hm ↦ hri (Or.inl hm))) hf2 h2⟩
      rw [hsrc _ _ hn, h1 c hc hn]
      have := hf1 c hc
      exact (parity_congr tgt tgt' _ _ (fun j _ hj ↦ htgt j (by omega))).symm

theorem fresh_mono (env : Env) {c c' : Nat} (hc : c ≤ c') :
    ∀ recs : List Entry, Fresh env c recs → Fresh env c' recs
  | [], _ => trivial
  | .bound _ _ :: rest, ⟨h1, h2⟩ => ⟨le_trans h1 hc, fresh_mono env hc rest h2⟩
  | .barrier _ :: rest, h => fresh_mono env hc rest h
  | .family _ _ _ _ _ :: rest, ⟨h1, h2⟩ =>
      ⟨fun n a b ↦ le_trans (h1 n a b) hc, fresh_mono env hc rest h2⟩
  | .frozen _ _ :: rest, ⟨h1, h2⟩ => ⟨fun c hc' ↦ le_trans (h1 c hc') hc, fresh_mono env hc rest h2⟩

/-- An entry's assertion weakens as more slots are hidden. -/
theorem asserts_mono {env : Env} {src : FormalRV.QParamPPM.CReg → Nat → Bool} {tgt : Nat → Bool}
    {H H' : FormalRV.QParamPPM.CReg → Nat → Prop} (hsub : ∀ r i, H r i → H' r i) :
    ∀ e : Entry, e.Asserts env src tgt H → e.Asserts env src tgt H'
  | .bound _ _, h => fun hn ↦ h (fun hm ↦ hn (hsub _ _ hm))
  | .barrier _, _ => trivial
  | .family _ _ _ _ _, h => fun n a b hn ↦ h n a b (fun hm ↦ hn (hsub _ _ hm))
  | .frozen _ _, h => fun c hc hn ↦ h c hc (fun hm ↦ hn (hsub _ _ hm))

/-- A band `lookup` answers lies below the cursor of a fresh record map. -/
theorem lookup_fresh (env : Env) {F : List Fact} (hF : FactsHold env F) (s : CSite) (c : Nat) :
    ∀ (recs : List Entry) (band : Band), lookup F s recs = some band → Fresh env c recs →
      env.recAt band.hi ≤ c
  | [], _, h, _ => by cases h
  | .bound s' band' :: rest, band, h, ⟨hf1, hf2⟩ => by
      simp only [lookup] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; exact hf1
      · split at h
        · exact lookup_fresh env hF s c rest band h hf2
        · cases h
  | .barrier s' :: rest, band, h, hf => by
      simp only [lookup] at h
      split at h
      · exact lookup_fresh env hF s c rest band h hf
      · cases h
  | .family s' x lo hi band' :: rest, band, h, ⟨hf1, hf2⟩ => by
      simp only [lookup] at h
      split at h
      · exact lookup_fresh env hF s c rest band h hf2
      · split at h
        · rename_i e he
          simp only [Option.some.injEq] at h
          subst h
          have hc := List.find?_some he
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨hlo, hhi⟩ := inRange_sound hF hc.2
          show env.recAt (band'.hi.subst [(x, e)]) ≤ c
          rw [Env.recAt_subst1]
          exact hf1 _ hlo hhi
        · split at h
          · exact lookup_fresh env hF s c rest band h hf2
          · cases h
  | .frozen _ _ :: _, _, h, _ => by simp [lookup] at h

/-- A slot whose value at the next trip normalises larger increases strictly with the trip. -/
theorem slot_strictMono (env : Env) {x : String} {f : IdxExpr}
    (h : posConst (.sub (f.subst [(x, .add (.var x) (.lit 1))]) f) = true) {n m : Nat}
    (hnm : n < m) : (env.bind x n).eval f < (env.bind x m).eval f := by
  have step : ∀ n, (env.bind x n).eval f < (env.bind x (n + 1)).eval f := by
    intro n
    have := posConst_sound (env.bind x n) h
    rw [Env.eval_sub, Env.eval_subst1] at this
    have e1 : (env.bind x n).eval (.add (.var x) (.lit 1)) = n + 1 := by
      rw [Env.eval_add, Env.eval_bind_self, Env.eval_lit]
    rw [e1, Env.eval_bind_bind] at this
    omega
  induction hnm with
  | refl => exact step n
  | step _ ih => exact lt_trans ih (step _)

/-- Newer entries only shadow: the older bindings hold except where the newer ones hide. -/
theorem holds_append (env : Env) (src : FormalRV.QParamPPM.CReg → Nat → Bool) (tgt : Nat → Bool)
    (recs : List Entry) :
    ∀ (pre : List Entry) (H : FormalRV.QParamPPM.CReg → Nat → Prop), Holds env src tgt H (pre ++ recs) →
      Holds env src tgt (fun r i ↦ H r i ∨ ∃ e ∈ pre, e.hides env r i) recs
  | [], H, h => holds_weaken env src tgt recs H _ (fun r i hri ↦ Or.inl hri) h
  | e :: pre, H, ⟨_, h⟩ => by
      refine holds_weaken env src tgt recs _ _ (fun r i hri ↦ ?_)
        (holds_append env src tgt recs pre _ h)
      rcases hri with (hH | he) | ⟨e', he', hh⟩
      · exact Or.inl hH
      · exact Or.inr ⟨e, List.mem_cons_self .., he⟩
      · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hh⟩

/-- A barrier prefix over `W` may hide what `W` covers. -/
theorem holds_barriers (env : Env) (src : FormalRV.QParamPPM.CReg → Nat → Bool) (tgt : Nat → Bool)
    (recs : List Entry) :
    ∀ (W : List CSite) (H₀ H : FormalRV.QParamPPM.CReg → Nat → Prop), (∀ r i, H r i → H₀ r i ∨ Covered W r i) →
      Holds env src tgt H recs → Holds env src tgt H₀ (W.map .barrier ++ recs)
  | [], H₀, H, hH, h => holds_weaken env src tgt recs _ _ (fun r i hri ↦ by
      rcases hH r i hri with h0 | ⟨_, hw, _⟩
      · exact h0
      · cases hw) h
  | w :: W, H₀, H, hH, h => ⟨trivial, holds_barriers env src tgt recs W _ H (fun r i hri ↦ by
      rcases hH r i hri with h0 | ⟨w', hw', hc⟩
      · exact Or.inl (Or.inl h0)
      · rcases List.mem_cons.mp hw' with rfl | hw'
        · exact Or.inl (Or.inr hc)
        · exact Or.inr ⟨w', hw', hc⟩) h⟩

theorem fresh_append (env : Env) (c : Nat) (recs : List Entry) :
    ∀ pre : List Entry, Fresh env c (pre ++ recs) → Fresh env c recs
  | [], h => h
  | .bound _ _ :: pre, ⟨_, h⟩ => fresh_append env c recs pre h
  | .barrier _ :: pre, h => fresh_append env c recs pre h
  | .family _ _ _ _ _ :: pre, ⟨_, h⟩ => fresh_append env c recs pre h
  | .frozen _ _ :: pre, ⟨_, h⟩ => fresh_append env c recs pre h

theorem holds_append_intro (env : Env) (src : FormalRV.QParamPPM.CReg → Nat → Bool)
    (tgt : Nat → Bool) (rest : List Entry) :
    ∀ (pre : List Entry) (H : FormalRV.QParamPPM.CReg → Nat → Prop),
      Holds env src tgt H pre →
      Holds env src tgt (fun r i ↦ H r i ∨ ∃ e ∈ pre, e.hides env r i) rest →
        Holds env src tgt H (pre ++ rest)
  | [], H, _, h => holds_weaken env src tgt rest _ H (fun r i hri ↦ by
      rcases hri with hq | ⟨_, he, _⟩
      · exact hq
      · cases he) h
  | e :: pre, H, ⟨h1, h2⟩, h => ⟨h1, holds_append_intro env src tgt rest pre _ h2
      (holds_weaken env src tgt rest _ _ (fun r i hri ↦ by
        rcases hri with hq | ⟨e₁, he₁, hh⟩
        · exact Or.inl (Or.inl hq)
        · rcases List.mem_cons.mp he₁ with rfl | he₁
          · exact Or.inl (Or.inr hh)
          · exact Or.inr ⟨e₁, he₁, hh⟩) h)⟩

theorem fresh_append_intro (env : Env) (c : Nat) (rest : List Entry) :
    ∀ pre : List Entry, Fresh env c pre → Fresh env c rest → Fresh env c (pre ++ rest)
  | [], _, h => h
  | .bound _ _ :: pre, ⟨h1, h2⟩, h => ⟨h1, fresh_append_intro env c rest pre h2 h⟩
  | .barrier _ :: pre, h1, h => fresh_append_intro env c rest pre h1 h
  | .family _ _ _ _ _ :: pre, ⟨h1, h2⟩, h => ⟨h1, fresh_append_intro env c rest pre h2 h⟩
  | .frozen _ _ :: pre, ⟨h1, h2⟩, h => ⟨h1, fresh_append_intro env c rest pre h2 h⟩

theorem fresh_barriers (env : Env) (c : Nat) (recs : List Entry) :
    ∀ W : List CSite, Fresh env c recs → Fresh env c (W.map .barrier ++ recs)
  | [], h => h
  | _ :: W, h => fresh_barriers env c recs W h

theorem hides_congr {env env' : Env} {e : Entry} (h : EnvAgreeOn e.freeVars env env') :
    e.hides env' = e.hides env := by
  cases e with
  | bound s band =>
      have hi : env'.eval s.idx = env.eval s.idx :=
        h.eval (fun x hx ↦ by simp [Entry.freeVars, hx])
      funext r i
      simp only [Entry.hides, hi]
  | barrier s => rfl
  | family s x lo hi band =>
      obtain ⟨hlo, hhi, hin⟩ := family_agree h
      have e1 : ∀ n, (env'.bind x n).eval s.idx = (env.bind x n).eval s.idx := fun n ↦ (hin n).1
      funext r i
      simp only [Entry.hides, hlo, hhi, e1]
  | frozen _ _ => rfl

theorem agreeOn_cons {env env' : Env} {e : Entry} {rest : List Entry}
    (h : EnvAgreeOn ((e :: rest).flatMap Entry.freeVars) env env') :
    EnvAgreeOn e.freeVars env env' ∧ EnvAgreeOn (rest.flatMap Entry.freeVars) env env' :=
  ⟨h.mono (fun x hx ↦ by simp only [List.flatMap_cons, List.mem_append]; exact Or.inl hx),
    h.mono (fun x hx ↦ by simp only [List.flatMap_cons, List.mem_append]; exact Or.inr hx)⟩

/-- Bindings mean the same in environments agreeing on their names. -/
theorem holds_congr {env env' : Env} (src : FormalRV.QParamPPM.CReg → Nat → Bool) (tgt : Nat → Bool) :
    ∀ (recs : List Entry) (H : FormalRV.QParamPPM.CReg → Nat → Prop),
      EnvAgreeOn (recs.flatMap Entry.freeVars) env env' →
        Holds env src tgt H recs → Holds env' src tgt H recs
  | [], _, _, _ => trivial
  | e :: rest, H, hag, ⟨h1, h2⟩ => by
      obtain ⟨hag1, hag2⟩ := agreeOn_cons hag
      refine ⟨?_, ?_⟩
      · cases e with
        | bound s band =>
            have hi : env'.eval s.idx = env.eval s.idx :=
              hag1.eval (fun x hx ↦ by simp [Entry.freeVars, hx])
            have hlo : env'.recAt band.lo = env.recAt band.lo :=
              hag1.recAt (fun x hx ↦ by simp [Entry.freeVars, hx])
            have hhi : env'.recAt band.hi = env.recAt band.hi :=
              hag1.recAt (fun x hx ↦ by simp [Entry.freeVars, hx])
            show ¬ H s.reg (env'.eval s.idx) → _
            rw [hi, hlo, hhi]
            exact h1
        | barrier s => trivial
        | family s x lo hi band =>
            obtain ⟨hlo, hhi, hin⟩ := family_agree hag1
            intro n a b hn
            rw [hlo] at a
            rw [hhi] at b
            rw [(hin n).1] at hn ⊢
            rw [(hin n).2.1, (hin n).2.2]
            exact h1 n a b hn
        | frozen _ _ => exact h1
      · rw [hides_congr hag1]
        exact holds_congr src tgt rest _ hag2 h2

theorem fresh_congr {env env' : Env} (c : Nat) :
    ∀ recs : List Entry, EnvAgreeOn (recs.flatMap Entry.freeVars) env env' →
      Fresh env c recs → Fresh env' c recs
  | [], _, _ => trivial
  | .bound s band :: rest, hag, ⟨h1, h2⟩ => by
      obtain ⟨hag1, hag2⟩ := agreeOn_cons hag
      have hhi : env'.recAt band.hi = env.recAt band.hi :=
        hag1.recAt (fun x hx ↦ by simp [Entry.freeVars, hx])
      exact ⟨hhi ▸ h1, fresh_congr c rest hag2 h2⟩
  | .barrier _ :: rest, hag, h => fresh_congr c rest (agreeOn_cons hag).2 h
  | .family s x lo hi band :: rest, hag, ⟨h1, h2⟩ => by
      obtain ⟨hag1, hag2⟩ := agreeOn_cons hag
      obtain ⟨hlo, hhi, hin⟩ := family_agree hag1
      exact ⟨fun n a b ↦ by rw [(hin n).2.2]; exact h1 n (hlo ▸ a) (hhi ▸ b),
        fresh_congr c rest hag2 h2⟩
  | .frozen _ _ :: rest, hag, ⟨h1, h2⟩ => ⟨h1, fresh_congr c rest (agreeOn_cons hag).2 h2⟩

theorem barriers_freeVars (W : List CSite) (recs : List Entry) :
    (W.map Entry.barrier ++ recs).flatMap Entry.freeVars = recs.flatMap Entry.freeVars := by
  induction W with
  | nil => rfl
  | cons w W ih => simp [Entry.freeVars, ih]

end FormalRV.Compile.Passes.Layout
