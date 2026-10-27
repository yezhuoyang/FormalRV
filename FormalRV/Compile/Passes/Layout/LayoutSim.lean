import FormalRV.Compile.Passes.Layout.LayoutRules
import FormalRV.Compile.Passes.WireView

/-!
# L5 simulation framework: environments, bindings, the branch relation, simulation

**Two environments.**  The VQEC program runs in a `VContext`; the emitted QEC program runs in an
`Env` that also binds the reserved names the rules introduce (branch trips, descending
counters).  `Agrees` states that the two agree on every other name.  A rule copies only
reserved-free expressions from VQEC (`srcFree`), so those evaluate alike on both sides.

**Bindings.**  A record binding is evaluated in the QEC environment: its slot index gives the
source slot, its band the `c` bits.  `Holds` states that every binding not shadowed by a newer
entry holds — the source bit is the parity of its band.  A barrier shadows its slot, and its
whole register when its index is not a literal; that set does not depend on the environment,
so a barrier stays meaningful after the loop whose binder it mentions.  `Fresh`: every bound
band lies below the record cursor.

**Ports.**  A port binding is evaluated in the QEC environment too: its slot gives the source
ancilla wire, its patch the logical-ancilla block.  The physical state encodes an *extended*
logical state `R` over the data wires and every logical-ancilla block (`ancWire`), and the
source state is its view through a wiring (`WireView`): which source wire each extended wire
carries.  `PortsOK` states that data wires carry themselves, every port binding not shadowed
holds (`PHolds`), and every live logical-ancilla wire lies below the cursor, so a preparation's
blocks are fresh.

**The branch relation.**  A VQEC branch and a QEC branch are related (`Rel`) when the physical
state is `V R V† ⊗ |0⟩` for an extended state `R` whose view is the source state, the seam is
idle, and the bindings hold and are fresh.  `V` is any isometric encoding in which each logical
product the program measures has a code representative intertwining it, `P̄ V = V P`, the
stabilizers of the blocks it addresses fix the code image, and the model's delivery prepares
the resource state on the encoded blocks (`Encoding`).

**Simulation.**  Branch lists are simulated up to mixture (`SimR`): the target list has the same
mixture as a list pointwise related to the source list.  A step is simulated through a kernel
(`SimKR`); `simR_follow` composes one step.  The relations are arbitrary here, so the loop
proofs can use an invariant between trips.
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
  rw [Env.bind_scope, Select.get_cons, if_neg hne]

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
  rw [Select.get_cons]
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
  rw [Env.bind_scope, Select.get_cons, if_pos rfl]

theorem Env.eval_bind_bind (env : Env) (x : String) (a b : Nat) (e : IdxExpr) :
    ((env.bind x a).bind x b).eval e = (env.bind x b).eval e := by
  have h : EnvAgreeOn (e.freeVars []) (env.bind x b) ((env.bind x a).bind x b) := by
    refine ⟨rfl, rfl, fun y _ ↦ ?_, rfl⟩
    show ScalarEnv.get ((x, b) :: (x, a) :: (env.vars ++ env.globals)) y =
      ScalarEnv.get ((x, b) :: (env.vars ++ env.globals)) y
    rw [Select.get_cons, Select.get_cons, Select.get_cons]
    by_cases hxy : x = y <;> simp [hxy]
  exact h.eval (fun y hy ↦ hy)

/-- Binding one name in both keeps agreement on the others and agrees on it. -/
theorem EnvAgreeOn.bind {xs ys : List String} {env env' : Env} (h : EnvAgreeOn xs env env')
    (x : String) (n : Nat) (hy : ∀ y ∈ ys, y ≠ x → y ∈ xs) :
    EnvAgreeOn ys (env.bind x n) (env'.bind x n) := by
  refine ⟨h.arrays, h.frame, fun y hy' ↦ ?_, h.lfam⟩
  rw [Env.bind_scope, Env.bind_scope, Select.get_cons, Select.get_cons]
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
  rw [Env.bind_scope, Select.get_cons, if_neg hne]
  exact h.scalars y hy

/-- Binding a source name to the same value on both sides keeps the agreement. -/
theorem agrees_bind_source {vctx : VContext} {env : Env} (h : Agrees fam vctx env) {v : String}
    (hvd : v ≠ rvDatabase) (n : Nat) :
    Agrees fam { vctx with env := (v, n) :: vctx.env } (env.bind v n) := by
  refine ⟨h.arrays, h.family, h.lfam, fun y hy ↦ ?_⟩
  have hs := h.scalars y hy
  simp only [VContext.scope] at hs ⊢
  rw [Env.bind_scope]
  simp only [Select.get_cons] at hs ⊢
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


/-! ## §3b. Port bindings -/

variable {lw : Nat}

/-- The source slots a port entry shadows for older entries. -/
def PEntry.hides (env : Env) : PEntry → Nat → Prop
  | .bound s _, i => i = env.eval s
  | .barrier s, i => ∀ n, s = .lit n → i = n
  | .frozen s _, i => i = s
  | .mask s, i => i = env.eval s

/-- The slots a port slot expression may denote: its literal, or every slot. -/
def pcovers (s : IdxExpr) (i : Nat) : Prop := ∀ n, s = .lit n → i = n

def PCovered (W : List IdxExpr) (i : Nat) : Prop := ∃ w ∈ W, pcovers w i

/-- What one port binding asserts when its slot is not shadowed: the first logical wire of the
block it names carries the slot's source wire. -/
def PEntry.Asserts (env : Env) (dc k : Nat) (ω : Wiring lw lw) (H : Nat → Prop) : PEntry → Prop
  | .bound s patch => ¬ H (env.eval s) →
      ∃ (he : ancWire dc k (env.frame.logical + env.eval patch) 0 < lw) (hw : dc + env.eval s < lw),
        ω.src ⟨_, he⟩ = some ⟨_, hw⟩
  | .barrier _ => True
  | .frozen s b => ¬ H s →
      ∃ (he : ancWire dc k b 0 < lw) (hw : dc + s < lw), ω.src ⟨_, he⟩ = some ⟨_, hw⟩
  | .mask _ => True

/-- Every port binding not shadowed by a newer entry, nor hidden by `H`, holds. -/
def PHolds (env : Env) (dc k : Nat) (ω : Wiring lw lw) : (Nat → Prop) → List PEntry → Prop
  | _, [] => True
  | H, e :: rest => e.Asserts env dc k ω H ∧ PHolds env dc k ω (fun i ↦ H i ∨ e.hides env i) rest

theorem pholds_weaken (env : Env) (dc k : Nat) (ω : Wiring lw lw) :
    ∀ (ports : List PEntry) (H H' : Nat → Prop), (∀ i, H i → H' i) →
      PHolds env dc k ω H ports → PHolds env dc k ω H' ports
  | [], _, _, _, _ => trivial
  | .bound _ _ :: rest, _, _, hsub, ⟨h1, h2⟩ =>
      ⟨fun hn ↦ h1 (fun hm ↦ hn (hsub _ hm)),
        pholds_weaken env dc k ω rest _ _ (fun i hi ↦ hi.imp (hsub i) id) h2⟩
  | .barrier _ :: rest, _, _, hsub, ⟨_, h2⟩ =>
      ⟨trivial, pholds_weaken env dc k ω rest _ _ (fun i hi ↦ hi.imp (hsub i) id) h2⟩
  | .frozen _ _ :: rest, _, _, hsub, ⟨h1, h2⟩ =>
      ⟨fun hn ↦ h1 (fun hm ↦ hn (hsub _ hm)),
        pholds_weaken env dc k ω rest _ _ (fun i hi ↦ hi.imp (hsub i) id) h2⟩
  | .mask _ :: rest, _, _, hsub, ⟨_, h2⟩ =>
      ⟨trivial, pholds_weaken env dc k ω rest _ _ (fun i hi ↦ hi.imp (hsub i) id) h2⟩

theorem litDistinct_not_covers (env : Env) {a b : IdxExpr} (h : litDistinct a b = true) :
    ¬ pcovers a (env.eval b) := by
  unfold litDistinct at h
  split at h
  · rename_i x y
    simp only [bne_iff_ne, ne_eq] at h
    intro hc
    exact h ((hc x rfl).symm.trans (by rfl))
  · cases h

theorem PEntry.hides_covers (env : Env) {e : PEntry} {i : Nat} (h : e.hides env i) :
    pcovers e.slot i := by
  cases e with
  | bound s _ => intro n hn; simp only [PEntry.slot] at hn; subst hn; exact h
  | barrier s => exact h
  | frozen s _ => intro n hn; simp only [PEntry.slot] at hn; cases hn; exact h
  | mask s => intro n hn; simp only [PEntry.slot] at hn; subst hn; simpa [PEntry.hides] using h

/-- **`plookup` is sound**: the block it returns carries the slot's source wire. -/
theorem plookup_holds (env : Env) (dc k : Nat) (ω : Wiring lw lw) (e : IdxExpr) :
    ∀ (ports : List PEntry) (H : Nat → Prop) (patch : IdxExpr),
      plookup e ports = some patch → ¬ H (env.eval e) → PHolds env dc k ω H ports →
        ∃ (he : ancWire dc k (env.frame.logical + env.eval patch) 0 < lw)
          (hw : dc + env.eval e < lw), ω.src ⟨_, he⟩ = some ⟨_, hw⟩
  | [], _, _, h, _, _ => by cases h
  | .bound s patch' :: rest, H, patch, h, hn, ⟨h1, h2⟩ => by
      simp only [plookup] at h
      split at h
      · rename_i heq
        have hs := slotEq_sound env heq
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨he, hw, hsrc⟩ := h1 (hs ▸ hn)
        exact ⟨he, hs ▸ hw, by rw [hsrc]; congr 2; exact congrArg (dc + ·) hs⟩
      · split at h
        · rename_i _ hd
          refine plookup_holds env dc k ω e rest _ patch h ?_ h2
          rintro (hH | hh)
          · exact hn hH
          · exact pdistinct_sound env hd hh.symm
        · cases h
  | .barrier s :: rest, H, patch, h, hn, ⟨_, h2⟩ => by
      simp only [plookup] at h
      split at h
      · rename_i hd
        refine plookup_holds env dc k ω e rest _ patch h ?_ h2
        rintro (hH | hh)
        · exact hn hH
        · exact litDistinct_not_covers env hd hh
      · cases h
  | .mask s :: rest, H, patch, h, hn, ⟨_, h2⟩ => by
      simp only [plookup] at h
      split at h
      · rename_i hd
        refine plookup_holds env dc k ω e rest _ patch h ?_ h2
        rintro (hH | hh)
        · exact hn hH
        · exact pdistinct_sound env hd hh.symm
      · cases h

/-- Newer port entries only shadow. -/
theorem pholds_append (env : Env) (dc k : Nat) (ω : Wiring lw lw) (ports : List PEntry) :
    ∀ (pre : List PEntry) (H : Nat → Prop), PHolds env dc k ω H (pre ++ ports) →
      PHolds env dc k ω (fun i ↦ H i ∨ ∃ e ∈ pre, e.hides env i) ports
  | [], H, h => pholds_weaken env dc k ω ports H _ (fun i hi ↦ Or.inl hi) h
  | e :: pre, H, ⟨_, h⟩ => by
      refine pholds_weaken env dc k ω ports _ _ (fun i hi ↦ ?_)
        (pholds_append env dc k ω ports pre _ h)
      rcases hi with (hH | he) | ⟨e', he', hh⟩
      · exact Or.inl hH
      · exact Or.inr ⟨e, List.mem_cons_self .., he⟩
      · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hh⟩

/-- A barrier prefix over `W` may hide what `W` covers. -/
theorem pholds_barriers (env : Env) (dc k : Nat) (ω : Wiring lw lw) (ports : List PEntry) :
    ∀ (W : List IdxExpr) (H₀ H : Nat → Prop), (∀ i, H i → H₀ i ∨ PCovered W i) →
      PHolds env dc k ω H ports → PHolds env dc k ω H₀ (W.map .barrier ++ ports)
  | [], H₀, H, hH, h => pholds_weaken env dc k ω ports _ _ (fun i hi ↦ by
      rcases hH i hi with h0 | ⟨_, hw, _⟩
      · exact h0
      · cases hw) h
  | w :: W, H₀, H, hH, h => ⟨trivial, pholds_barriers env dc k ω ports W _ H (fun i hi ↦ by
      rcases hH i hi with h0 | ⟨w', hw', hc⟩
      · exact Or.inl (Or.inl h0)
      · rcases List.mem_cons.mp hw' with rfl | hw'
        · exact Or.inl (Or.inr hc)
        · exact Or.inr ⟨w', hw', hc⟩) h⟩

/-- Port entries that assert nothing: barriers and masks. -/
def PEntry.Inert : PEntry → Prop
  | .barrier _ | .mask _ => True
  | _ => False

/-- An inert prefix may hide what `Mp` hides. -/
theorem pholds_inert (env : Env) (dc k : Nat) (ω : Wiring lw lw) (ports : List PEntry) :
    ∀ (Mp : List PEntry) (H₀ H : Nat → Prop), (∀ m ∈ Mp, m.Inert) →
      (∀ i, H i → H₀ i ∨ ∃ m ∈ Mp, m.hides env i) →
      PHolds env dc k ω H ports → PHolds env dc k ω H₀ (Mp ++ ports)
  | [], H₀, H, _, hH, h => pholds_weaken env dc k ω ports _ _ (fun i hi ↦ by
      rcases hH i hi with h0 | ⟨_, hm, _⟩
      · exact h0
      · cases hm) h
  | m :: Mp, H₀, H, hin, hH, h => by
      refine ⟨?_, pholds_inert env dc k ω ports Mp _ H
        (fun m' hm' ↦ hin m' (List.mem_cons_of_mem _ hm')) (fun i hi ↦ ?_) h⟩
      · have hm := hin m (List.mem_cons_self ..)
        cases m with
        | barrier _ => trivial
        | mask _ => trivial
        | bound _ _ => exact (hm : False).elim
        | frozen _ _ => exact (hm : False).elim
      · rcases hH i hi with h0 | ⟨m', hm', hh⟩
        · exact Or.inl (Or.inl h0)
        · rcases List.mem_cons.mp hm' with rfl | hm'
          · exact Or.inl (Or.inr hh)
          · exact Or.inr ⟨m', hm', hh⟩

theorem PEntry.hides_congr {env env' : Env} {e : PEntry} (h : EnvAgreeOn e.freeVars env env') :
    e.hides env' = e.hides env := by
  cases e with
  | bound s patch =>
      have hi : env'.eval s = env.eval s := h.eval (fun x hx ↦ by simp [PEntry.freeVars, hx])
      funext i
      simp only [PEntry.hides, hi]
  | barrier s => rfl
  | frozen _ _ => rfl
  | mask s =>
      have hi : env'.eval s = env.eval s := h.eval (fun x hx ↦ by simp [PEntry.freeVars, hx])
      funext i
      simp only [PEntry.hides, hi]

theorem pagreeOn_cons {env env' : Env} {e : PEntry} {rest : List PEntry}
    (h : EnvAgreeOn ((e :: rest).flatMap PEntry.freeVars) env env') :
    EnvAgreeOn e.freeVars env env' ∧ EnvAgreeOn (rest.flatMap PEntry.freeVars) env env' :=
  ⟨h.mono (fun x hx ↦ by simp only [List.flatMap_cons, List.mem_append]; exact Or.inl hx),
    h.mono (fun x hx ↦ by simp only [List.flatMap_cons, List.mem_append]; exact Or.inr hx)⟩

/-- Port bindings mean the same in environments agreeing on their names. -/
theorem pholds_congr {env env' : Env} (dc k : Nat) (ω : Wiring lw lw) :
    ∀ (ports : List PEntry) (H : Nat → Prop),
      EnvAgreeOn (ports.flatMap PEntry.freeVars) env env' →
        PHolds env dc k ω H ports → PHolds env' dc k ω H ports
  | [], _, _, _ => trivial
  | e :: rest, H, hag, ⟨h1, h2⟩ => by
      obtain ⟨hag1, hag2⟩ := pagreeOn_cons hag
      refine ⟨?_, ?_⟩
      · cases e with
        | bound s patch =>
            have hs : env'.eval s = env.eval s :=
              hag1.eval (fun x hx ↦ by simp [PEntry.freeVars, hx])
            have hp : env'.eval patch = env.eval patch :=
              hag1.eval (fun x hx ↦ by simp [PEntry.freeVars, hx])
            show ¬ H (env'.eval s) → _
            rw [hs, hp, hag1.frame]
            exact h1
        | barrier s => trivial
        | frozen s b => exact h1
        | mask s => trivial
      · rw [PEntry.hides_congr hag1]
        exact pholds_congr dc k ω rest _ hag2 h2

/-- A wiring change that keeps every carrier outside `S` keeps every binding not hidden by
`S`. -/
theorem pholds_frame (env : Env) (dc k : Nat) (ω ω' : Wiring lw lw) (S : Nat → Prop)
    (hω : ∀ e w, ω.src e = some w → ¬ S (w.val - dc) → ω'.src e = some w) :
    ∀ (ports : List PEntry) (H : Nat → Prop),
      PHolds env dc k ω H ports → PHolds env dc k ω' (fun i ↦ H i ∨ S i) ports
  | [], _, _ => trivial
  | .bound s patch :: rest, H, ⟨h1, h2⟩ => by
      refine ⟨fun hn ↦ ?_, pholds_weaken env dc k ω' rest _ _ ?_
        (pholds_frame env dc k ω ω' S hω rest _ h2)⟩
      · obtain ⟨he, hw, hsrc⟩ := h1 (fun h ↦ hn (Or.inl h))
        refine ⟨he, hw, hω _ _ hsrc ?_⟩
        simp only [Nat.add_sub_cancel_left]
        exact fun h ↦ hn (Or.inr h)
      · intro i hi
        rcases hi with (hH | hh) | hS
        · exact Or.inl (Or.inl hH)
        · exact Or.inr hh
        · exact Or.inl (Or.inr hS)
  | .barrier s :: rest, H, ⟨_, h2⟩ => by
      refine ⟨trivial, pholds_weaken env dc k ω' rest _ _ ?_
        (pholds_frame env dc k ω ω' S hω rest _ h2)⟩
      intro i hi
      rcases hi with (hH | hh) | hS
      · exact Or.inl (Or.inl hH)
      · exact Or.inr hh
      · exact Or.inl (Or.inr hS)
  | .frozen s b :: rest, H, ⟨h1, h2⟩ => by
      refine ⟨fun hn ↦ ?_, pholds_weaken env dc k ω' rest _ _ ?_
        (pholds_frame env dc k ω ω' S hω rest _ h2)⟩
      · obtain ⟨he, hw, hsrc⟩ := h1 (fun h ↦ hn (Or.inl h))
        refine ⟨he, hw, hω _ _ hsrc ?_⟩
        simp only [Nat.add_sub_cancel_left]
        exact fun h ↦ hn (Or.inr h)
      · intro i hi
        rcases hi with (hH | hh) | hS
        · exact Or.inl (Or.inl hH)
        · exact Or.inr hh
        · exact Or.inl (Or.inr hS)
  | .mask s :: rest, H, ⟨_, h2⟩ => by
      refine ⟨trivial, pholds_weaken env dc k ω' rest _ _ ?_
        (pholds_frame env dc k ω ω' S hω rest _ h2)⟩
      intro i hi
      rcases hi with (hH | hh) | hS
      · exact Or.inl (Or.inl hH)
      · exact Or.inr hh
      · exact Or.inl (Or.inr hS)

/-- Every live logical-ancilla wire lies below the first wire of block `c`. -/
def LiveBelow (dc k : Nat) (ω : Wiring lw lw) (c : Nat) : Prop :=
  ∀ e : Fin lw, dc ≤ e.val → (ω.src e).isSome → e.val < ancWire dc k c 0

theorem LiveBelow.mono {dc k : Nat} {ω : Wiring lw lw} {c c' : Nat} (h : LiveBelow dc k ω c)
    (hc : c ≤ c') : LiveBelow dc k ω c' := by
  intro e he hs
  have := h e he hs
  simp only [ancWire] at this ⊢
  have : c * k ≤ c' * k := Nat.mul_le_mul_right k hc
  omega

/-- **Ports and the wiring agree**: data wires carry themselves, the port bindings hold, and the
logical-ancilla wires at or past the cursor are free. -/
structure PortsOK (dc k : Nat) (env : Env) (Γ : LState) (ω : Wiring lw lw) : Prop where
  lfam : env.logicalFamily = "LogicalAncilla"
  data : ∀ (w : Nat) (hw : w < lw), w < dc → ω.src ⟨w, hw⟩ = some ⟨w, hw⟩
  holds : PHolds env dc k ω (fun _ ↦ False) Γ.ports
  below : LiveBelow dc k ω (env.frame.logical + env.eval Γ.cur.logical)


/-- **A request's words, both sides.**  The source words of a request resolved against the port
bindings, and the extended words of its target, are related by the wiring. -/
theorem portTarget_words {dc k : Nat} {vctx : VContext} {env : Env} (hA : Agrees fam vctx env)
    {Γ : LState} {ω : Wiring lw lw} (hP : PortsOK dc k env Γ ω) :
    ∀ (ops : List Operand) (target : LTarget) (words : List Word),
      portTarget fam Γ.ports ops = some target → opsFree ops = true →
      vWords dc lw k vctx ops = some words →
      ∃ words2, groundWords dc lw k (env.target target) = some words2 ∧ ω.WordsRel words2 words ∧
        ∀ f ∈ target, f.lfam = fam ∨ f.lfam = "LogicalAncilla"
  | [], target, words, ht, _, hw => by
      cases ht
      obtain rfl : ([] : List Word) = words := by simpa [vWords] using hw
      exact ⟨[], rfl, .nil, by simp⟩
  | .data f :: ops, target, words, ht, hfree, hw => by
      simp only [portTarget] at ht
      split at ht
      · rename_i hff
        obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp ht
        simp only [opsFree, Bool.and_eq_true] at hfree
        obtain ⟨⟨hp, hl⟩, hops⟩ := hfree
        simp only [vWords, List.mapM_cons] at hw
        cases hw1 : vWord dc lw k vctx (.data f) with
        | none => simp [hw1] at hw
        | some u =>
          cases hw2 : (ops.mapM (vWord dc lw k vctx)) with
          | none => simp [hw1, hw2] at hw
          | some us =>
            obtain rfl : u :: us = words := by simpa [hw1, hw2] using hw
            obtain ⟨ws2, hws2, hrel, hfam⟩ := portTarget_words hA hP ops rest us hrest hops hw2
            have hne : fam ≠ "LogicalAncilla" := hP.lfam ▸ hA.family
            simp only [vWord] at hw1
            split at hw1
            · rename_i hbound
              simp only [Option.some.injEq] at hw1
              subst hw1
              have hg : env.ground f = (f.lfam, vctx.eval f.patch, vctx.eval f.logical, f.lkind) := by
                simp only [Env.ground, hff, if_neg hA.family, Nat.zero_add,
                  hA.eval hp, hA.eval hl]
              refine ⟨(f.lkind, vctx.eval f.patch * k + vctx.eval f.logical) :: ws2, ?_,
                .cons ⟨rfl, hbound.1, hbound.1, hP.data _ hbound.1 hbound.2⟩ hrel, ?_⟩
              · simp only [Env.target, List.map_cons, groundWords, List.mapM_cons, hg]
                simp only [Env.target, groundWords] at hws2
                rw [hws2]
                simp [groundWord, hff, hne, hbound]
              · intro g hg'
                rcases List.mem_cons.mp hg' with rfl | hg'
                · exact Or.inl hff
                · exact hfam g hg'
            · cases hw1
      · cases ht
  | .port e kind :: ops, target, words, ht, hfree, hw => by
      simp only [portTarget] at ht
      split at ht
      · rename_i patch hpl
        obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp ht
        simp only [opsFree, Bool.and_eq_true] at hfree
        obtain ⟨he, hops⟩ := hfree
        simp only [vWords, List.mapM_cons] at hw
        cases hw1 : vWord dc lw k vctx (.port e kind) with
        | none => simp [hw1] at hw
        | some u =>
          cases hw2 : (ops.mapM (vWord dc lw k vctx)) with
          | none => simp [hw1, hw2] at hw
          | some us =>
            obtain rfl : u :: us = words := by simpa [hw1, hw2] using hw
            obtain ⟨ws2, hws2, hrel, hfam⟩ := portTarget_words hA hP ops rest us hrest hops hw2
            obtain ⟨hanc, hsw, hsrc⟩ := plookup_holds env dc k ω e Γ.ports _ patch hpl
              (fun h ↦ h) hP.holds
            simp only [vWord] at hw1
            split at hw1
            · simp only [Option.some.injEq] at hw1
              subst hw1
              have hev : env.eval e = vctx.eval e := hA.eval he
              have hg : env.ground ⟨"LogicalAncilla", patch, .lit 0, kind, 0⟩ =
                  ("LogicalAncilla", env.frame.logical + env.eval patch, 0, kind) := by
                simp [Env.ground, hP.lfam]
              have hsw' : dc + vctx.eval e < lw := hev ▸ hsw
              have hsrc' : ω.src ⟨ancWire dc k (env.frame.logical + env.eval patch) 0, hanc⟩ =
                  some ⟨dc + vctx.eval e, hsw'⟩ := by
                rw [hsrc]; exact congrArg some (Fin.ext (by simp [hev]))
              refine ⟨(kind, ancWire dc k (env.frame.logical + env.eval patch) 0) :: ws2, ?_,
                .cons ⟨rfl, hanc, hsw', hsrc'⟩ hrel, ?_⟩
              · simp only [Env.target, List.map_cons, groundWords, List.mapM_cons, hg]
                simp only [Env.target, groundWords] at hws2
                rw [hws2]
                simp [groundWord, hanc]
              · intro g hg'
                rcases List.mem_cons.mp hg' with rfl | hg'
                · exact Or.inr rfl
                · exact hfam g hg'
            · cases hw1
      · cases ht


/-! ## §3c. A preparation, on the wiring -/

theorem eval_portSlot (env : Env) (slot : IdxExpr) (i : Nat) :
    env.eval (portSlot slot i) = env.eval slot + i := by
  unfold portSlot
  split
  · rfl
  · split
    · rename_i h; subst h; rfl
    · rfl

/-- New bindings whose assertions hold outright go on top of bindings that hold under what they
hide. -/
theorem pholds_prepend (env : Env) (dc k : Nat) (ω : Wiring lw lw) (rest : List PEntry) :
    ∀ (pre : List PEntry) (H : Nat → Prop), (∀ e ∈ pre, ∀ H', e.Asserts env dc k ω H') →
      PHolds env dc k ω (fun i ↦ H i ∨ ∃ e ∈ pre, e.hides env i) rest →
        PHolds env dc k ω H (pre ++ rest)
  | [], H, _, h => pholds_weaken env dc k ω rest _ _ (fun i hi ↦ by
      rcases hi with hH | ⟨_, he, _⟩
      · exact hH
      · cases he) h
  | e :: pre, H, hpre, h => by
      refine ⟨hpre e (List.mem_cons_self ..) H, pholds_prepend env dc k ω rest pre _
        (fun e' he' ↦ hpre e' (List.mem_cons_of_mem _ he')) ?_⟩
      refine pholds_weaken env dc k ω rest _ _ (fun i hi ↦ ?_) h
      rcases hi with hH | ⟨e', he', hh⟩
      · exact Or.inl (Or.inl hH)
      · rcases List.mem_cons.mp he' with rfl | he'
        · exact Or.inl (Or.inr hh)
        · exact Or.inr ⟨e', he', hh⟩

/-- **After a preparation**: its fresh blocks carry the port's source wires, the old carriers of
those wires die, and every other binding survives. -/
theorem portsOK_prep {dc k : Nat} (hk : 0 < k) {env : Env} {Γ : LState} {ω : Wiring lw lw}
    (hP : PortsOK dc k env Γ ω) (sp : FormalRV.QParamPPM.MagicSpecies) (slot : IdxExpr)
    (W2 W : Fin (arity sp) → Fin lw)
    (hW2 : ∀ t, (W2 t).val = ancWire dc k (env.frame.logical + env.eval Γ.cur.logical + t) 0)
    (hW : ∀ t, (W t).val = dc + env.eval slot + t) :
    ∃ (_ : Function.Injective W2) (i1 : Function.Injective W) (_ : ∀ t, ω.src (W2 t) = none),
      PortsOK dc k env (Γ.afterPrep sp slot) (ω.rebind W2 W i1) := by
  set b := env.frame.logical + env.eval Γ.cur.logical with hbdef
  have i2 : Function.Injective W2 := by
    intro s t h
    have := congrArg Fin.val h
    rw [hW2, hW2] at this
    simp only [ancWire] at this
    have : (b + s) * k = (b + t) * k := by omega
    exact Fin.ext (by have := Nat.eq_of_mul_eq_mul_right hk this; omega)
  have i1 : Function.Injective W := by
    intro s t h
    have := congrArg Fin.val h
    rw [hW, hW] at this
    exact Fin.ext (by omega)
  have hW2ge : ∀ t, ancWire dc k b 0 ≤ (W2 t).val := by
    intro t
    rw [hW2]
    simp only [ancWire]
    have : b * k ≤ (b + t) * k := Nat.mul_le_mul_right k (Nat.le_add_right _ _)
    omega
  have hfresh : ∀ t, ω.src (W2 t) = none := by
    intro t
    cases h : ω.src (W2 t) with
    | none => rfl
    | some w =>
        exfalso
        have hdc : dc ≤ (W2 t).val := by
          have := hW2ge t; simp only [ancWire] at this; omega
        have h1 := hP.below (W2 t) hdc (by simp [h])
        rw [← hbdef] at h1
        have := hW2ge t
        omega
  refine ⟨i2, i1, hfresh, ?_⟩
  have hsrc : ∀ e, (ω.rebind W2 W i1).src e = ω.rebindSrc W2 W e := fun _ ↦ rfl
  -- every source wire of the port lies at or past the data capacity
  have hWdc : ∀ t, dc ≤ (W t).val := fun t ↦ by rw [hW]; omega
  refine ⟨hP.lfam, ?_, ?_, ?_⟩
  · -- data wires still carry themselves
    intro w hw hwdc
    rw [hsrc]
    have hpo : WireView.portOf W2 ⟨w, hw⟩ = none := by
      cases h : WireView.portOf W2 ⟨w, hw⟩ with
      | none => rfl
      | some t =>
          exfalso
          have := congrArg Fin.val (WireView.portOf_some h)
          have := hW2ge t
          simp only [ancWire] at *
          omega
    simp only [Wiring.rebindSrc, hpo]
    rw [Wiring.killSrcs_src, hP.data w hw hwdc]
    have : (⟨w, hw⟩ : Fin lw) ∉ List.ofFn W := by
      simp only [List.mem_ofFn, not_exists]
      intro t ht
      have := congrArg Fin.val ht
      have := hWdc t
      simp only at *
      omega
    simp [this]
  · -- the new bindings hold outright; the old ones hold except where the port hides them
    simp only [LState.afterPrep]
    refine pholds_prepend env dc k _ Γ.ports _ _ ?_ ?_
    · intro e he H'
      simp only [List.mem_map, List.mem_range] at he
      obtain ⟨i, hi, rfl⟩ := he
      intro _
      have hport := ω.rebind_src_port i2 i1 ⟨i, hi⟩
      have hlo : ancWire dc k (env.frame.logical + env.eval (.add Γ.cur.logical (.lit i))) 0 =
          (W2 ⟨i, hi⟩).val := by
        rw [hW2]; simp only [Env.eval_add, Env.eval_lit, ancWire]; ring
      have hw : dc + env.eval (portSlot slot i) = (W ⟨i, hi⟩).val := by
        rw [hW, eval_portSlot]; ring
      refine ⟨hlo ▸ (W2 ⟨i, hi⟩).isLt, hw ▸ (W ⟨i, hi⟩).isLt, ?_⟩
      have h1 : (⟨ancWire dc k (env.frame.logical + env.eval (.add Γ.cur.logical (.lit i))) 0,
          hlo ▸ (W2 ⟨i, hi⟩).isLt⟩ : Fin lw) = W2 ⟨i, hi⟩ := Fin.ext hlo
      have h2 : (⟨dc + env.eval (portSlot slot i), hw ▸ (W ⟨i, hi⟩).isLt⟩ : Fin lw) = W ⟨i, hi⟩ :=
        Fin.ext hw
      rw [h1, h2]
      exact hport
    · refine pholds_weaken env dc k _ Γ.ports _ _ ?_
        (pholds_frame env dc k ω (ω.rebind W2 W i1)
          (fun i ↦ ∃ j, j < arity sp ∧ i = env.eval slot + j) ?_ Γ.ports _ hP.holds)
      · intro i hi
        rcases hi with hF | ⟨j, hj, rfl⟩
        · exact hF.elim
        · refine Or.inr ⟨.bound (portSlot slot j) (.add Γ.cur.logical (.lit j)), ?_, ?_⟩
          · simp only [List.mem_map, List.mem_range]; exact ⟨j, hj, rfl⟩
          · simp only [PEntry.hides, eval_portSlot]
      · intro e w he hnS
        rw [hsrc]
        have hpo : WireView.portOf W2 e = none := by
          cases h : WireView.portOf W2 e with
          | none => rfl
          | some t =>
              exfalso
              have := WireView.portOf_some h
              rw [← this, hfresh t] at he
              cases he
        simp only [Wiring.rebindSrc, hpo]
        rw [Wiring.killSrcs_src, he]
        have : w ∉ List.ofFn W := by
          simp only [List.mem_ofFn, not_exists]
          intro t ht
          apply hnS
          refine ⟨t, t.isLt, ?_⟩
          have := congrArg Fin.val ht
          rw [hW] at this
          omega
        simp [this]
  · -- the live logical-ancilla wires lie below the new cursor
    intro e he hs
    rw [hsrc] at hs
    simp only [LState.afterPrep, Env.eval_add, Env.eval_lit]
    cases h : WireView.portOf W2 e with
    | some t =>
        have := WireView.portOf_some h
        rw [← this, hW2]
        simp only [ancWire]
        have : (b + t) * k < (b + arity sp) * k :=
          Nat.mul_lt_mul_of_pos_right (by have := t.isLt; omega) hk
        have hb' : env.frame.logical + (env.eval Γ.cur.logical + arity sp) = b + arity sp := by
          simp only [b]; ring
        rw [hb']
        omega
    | none =>
        simp only [Wiring.rebindSrc, h] at hs
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
        have hlive := (ω.killSrcs_src_some hv).2
        have := hP.below e he (by simp [hlive])
        simp only [ancWire] at this ⊢
        have : (env.frame.logical + env.eval Γ.cur.logical) * k ≤
            (env.frame.logical + (env.eval Γ.cur.logical + arity sp)) * k :=
          Nat.mul_le_mul_right k (by omega)
        omega

/-! ## §4. Structural facts about derivations -/

variable {π : Protocol} {nchecks : Nat} {sums : String → Option GSum} {C : IdxExpr} {F : List Fact}

/-- Every slot the new entries `pre` may hide is covered by the writes `W`. -/
def CoveredBy (pre : List Entry) (W : List CSite) : Prop :=
  ∀ e ∈ pre, ∀ r i, covers e.slot r i → Covered W r i

theorem coveredBy_barriers (W : List CSite) : CoveredBy (W.map Entry.barrier) W := by
  intro e he r i hc
  simp only [List.mem_map] at he
  obtain ⟨w, hw, rfl⟩ := he
  exact ⟨w, hw, hc⟩

theorem CoveredBy.mono {pre : List Entry} {W W' : List CSite} (h : CoveredBy pre W)
    (hW : ∀ w ∈ W, w ∈ W') : CoveredBy pre W' := by
  intro e he r i hc
  obtain ⟨w, hw, hcw⟩ := h e he r i hc
  exact ⟨w, hW w hw, hcw⟩

theorem CoveredBy.append {p₁ p₂ : List Entry} {W : List CSite} (h₁ : CoveredBy p₁ W)
    (h₂ : CoveredBy p₂ W) : CoveredBy (p₁ ++ p₂) W := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact h₁ e he
  · exact h₂ e he

/-- Rebinding a name to its own value changes nothing. -/
theorem Env.eval_bind_get (env : Env) (x : String) (e : IdxExpr) :
    (env.bind x (env.eval (.var x))).eval e = env.eval e := by
  have h : EnvAgreeOn (e.freeVars []) env (env.bind x (env.eval (.var x))) := by
    refine ⟨rfl, rfl, fun y _ ↦ ?_, rfl⟩
    rw [Env.bind_scope, Select.get_cons]
    by_cases hxy : x = y
    · subst hxy; rw [if_pos rfl]; rfl
    · rw [if_neg hxy]
  exact h.eval (fun y hy ↦ hy)

/-- An exported family is covered by the loop body's writes. -/
theorem coveredBy_exports {b : VProg} {v : String} {start stop : LState} {ex : List Export}
    (lo hi : IdxExpr) (hex : ∀ e ∈ ex, exportOK sums b v start stop e = true) :
    CoveredBy (ex.map (·.entry lo hi)) (written sums b) := by
  intro e he r i hc
  simp only [List.mem_map] at he
  obtain ⟨x, hx, rfl⟩ := he
  have hok := hex x hx
  unfold exportOK at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hvs⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hw⟩ := hok
  have hvs : v ∉ x.site.idx.freeVars [] := by simpa using hvs
  obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hwc
  obtain ⟨hr, env', hi⟩ := hc
  refine ⟨w, hw, hr.trans hwc.1.symm, env'.bind v (env'.eval (.var x.x)), ?_⟩
  have e1 : (env'.bind v (env'.eval (.var x.x))).eval w.idx =
      (env'.bind v (env'.eval (.var x.x))).eval (x.site.idx.subst [(x.x, .var v)]) :=
    FormalRV.Symbolic.NExpr.eval_eq_of_norm_eq _ _ hwc.2 _ _
  rw [e1, Env.eval_subst1, Env.eval_bind_self, Env.eval_bind_other env' hvs, Env.eval_bind_get]
  exact hi

/-- What an instantiated callee entry's slot covers, its covering site covers. -/
theorem covers_coverSite {σ : List (String × IdxExpr)} {cr : IdxExpr} {e : Entry}
    {r : FormalRV.QParamPPM.CReg} {i : Nat} (h : covers (e.inst σ cr).slot r i) :
    covers (e.coverSite σ) r i := by
  cases e with
  | bound s b => exact h
  | barrier s => exact h
  | frozen _ _ => exact h
  | family s x lo hi b =>
      obtain ⟨hr, env', _⟩ := h
      refine ⟨?_, env'.bind "*" i, (Env.eval_bind_self env' "*" i).symm⟩
      simp only [Entry.inst] at hr
      split at hr <;> exact hr

/-- Every slot of every register is covered by the call barriers. -/
theorem covered_callWrites (r : FormalRV.QParamPPM.CReg) (i : Nat) : Covered callWrites r i := by
  cases r with
  | c => exact ⟨⟨.var "*", .c⟩, by simp [callWrites], rfl, ({} : Env).bind "*" i,
      (Env.eval_bind_self _ "*" i).symm⟩
  | m => exact ⟨⟨.var "*", .m⟩, by simp [callWrites], rfl, ({} : Env).bind "*" i,
      (Env.eval_bind_self _ "*" i).symm⟩

/-- What a last-trip binding's slot covers, the trip's binding's slot covers. -/
theorem coveredBy_last {pre : List Entry} {W : List CSite} (x : String) (a : IdxExpr)
    (h : CoveredBy pre W) : CoveredBy (pre.map (Entry.last x a)) W := by
  intro e he r i hc
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
  refine h e₀ he₀ r i ?_
  cases e₀ with
  | bound s b =>
      obtain ⟨hr, env', hi⟩ := hc
      exact ⟨hr, env'.bind x (env'.eval a), by rw [hi]; exact Env.eval_subst1 env' x a s.idx⟩
  | barrier s => exact hc
  | frozen _ _ => exact hc
  | family s y lo hi b =>
      simp only [Entry.last] at hc
      split at hc
      · exact hc
      · obtain ⟨hr, env', hi⟩ := hc
        exact ⟨hr, env'.bind x (env'.eval a), by rw [hi]; exact Env.eval_subst1 env' x a s.idx⟩

theorem tripAdds_eq {start stop : LState} {pre : List Entry} (h : stop.recs = pre ++ start.recs) :
    tripAdds start stop = pre := by
  simp [tripAdds, h]

theorem coveredBy_lastIf {start stop : LState} {pre : List Entry} {W : List CSite}
    (hpre : stop.recs = pre ++ start.recs) (h : CoveredBy pre W) {last : Bool} {x : String}
    {a : IdxExpr} : CoveredBy (lastIf last x a start stop) W := by
  cases last
  · intro e he
    simp [lastIf] at he
  · show CoveredBy ((tripAdds start stop).map (Entry.last x a)) W
    rw [tripAdds_eq hpre]
    exact coveredBy_last x a h

theorem lays_recs {Γ Γ' : LState} {v : VProg} {q : Prog} (h : Lays fam π nchecks sums C F Γ v q Γ') :
    ∃ pre, Γ'.recs = pre ++ Γ.recs ∧ CoveredBy pre (written sums v) := by
  induction h with
  | skip => exact ⟨[], rfl, by simp [CoveredBy]⟩
  | seq _ _ iha ihb =>
      obtain ⟨p1, h1, s1⟩ := iha
      obtain ⟨p2, h2, s2⟩ := ihb
      refine ⟨p2 ++ p1, by rw [h2, h1, List.append_assoc], ?_⟩
      exact (s2.mono (fun w hw ↦ by simp [written, writtenBy, hw])).append
        (s1.mono (fun w hw ↦ by simp [written, writtenBy, hw]))
  | measure | measureStore | readout | readoutStore =>
      refine ⟨[.bound _ _], rfl, fun e he r i hc ↦ ?_⟩
      simp only [List.mem_singleton] at he
      subst he
      exact ⟨_, by simp [written, writtenBy, Entry.slot], hc⟩
  | fused => exact ⟨_, rfl, coveredBy_barriers _⟩
  | fusedH => exact ⟨_, rfl, coveredBy_barriers _⟩
  | hadamard => exact ⟨_, rfl, coveredBy_barriers _⟩
  | fusedPair => exact ⟨_, rfl, coveredBy_barriers _⟩
  | ccz => exact ⟨_, rfl, coveredBy_barriers _⟩
  | toffoli => exact ⟨_, rfl, coveredBy_barriers _⟩
  | frame => exact ⟨[], rfl, by simp [CoveredBy]⟩
  | condFrame => exact ⟨[], rfl, by simp [CoveredBy]⟩
  | condFrameSrc => exact ⟨[], rfl, by simp [CoveredBy]⟩
  | @guard _ Γ Γ₁ s b q band _ _ _ _ => exact ⟨_, rfl, coveredBy_barriers (written sums b)⟩
  | @guardSrc _ Γ Γ₁ s b q _ _ _ _ => exact ⟨_, rfl, coveredBy_barriers (written sums b)⟩
  | @ite _ Γ Γ₁ Γ₂ p a b qa qb _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact ⟨_, rfl, coveredBy_barriers (written sums a ++ written sums b)⟩
  | iteTrue _ _ ih =>
      obtain ⟨pre, h1, s1⟩ := ih
      exact ⟨pre, h1, s1.mono (fun w hw ↦ by simp [written, writtenBy, hw])⟩
  | iteFalse _ _ ih =>
      obtain ⟨pre, h1, s1⟩ := ih
      exact ⟨pre, h1, s1.mono (fun w hw ↦ by simp [written, writtenBy, hw])⟩
  | @forRange _ Γ Γb v lo hi b qb W ex _ _ _ _ _ _ _ _ _ _ hex _ _ last _ ih =>
      obtain ⟨pre, hpre, hcov⟩ := ih
      exact ⟨ex.map (·.entry lo hi) ++ (lastIf last v (.sub hi (.lit 1))
          (Γ.tripX sums b (.sub (.var v) lo) W (ex.map (·.entry lo (.var v)))) Γb ++
          (written sums b).map .barrier),
        by simp only [LState.afterLoopX, LState.afterLoop, List.append_assoc],
        (coveredBy_exports lo hi hex).append ((coveredBy_lastIf hpre hcov).append
          (coveredBy_barriers (written sums b)))⟩
  | @forDown _ Γ Γb v kv hi b qb W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ last _ ih =>
      obtain ⟨pre, hpre, hcov⟩ := ih
      exact ⟨(lastIf last v (.lit 0) (Γ.trip sums b (.var kv) W) Γb).map
          (Entry.last kv (.sub hi (.lit 1))) ++ (written sums b).map .barrier,
        by simp only [LState.afterLoopX, LState.afterLoop, List.append_assoc],
        (coveredBy_last _ _ (coveredBy_lastIf hpre hcov)).append
          (coveredBy_barriers (written sums b))⟩
  | @call _ Γ g args δ sg hfind _ _ _ _ =>
      refine ⟨sg.finish.recs.map (Entry.inst (callSubst sg.params args δ) Γ.cur.records),
        by simp only [LState.afterCall], ?_⟩
      intro e he r i hc
      show Covered (callSlots sums g args δ) r i
      simp only [callSlots, hfind]
      split
      · exact covered_callWrites r i
      · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
        exact ⟨_, List.mem_map_of_mem he₀, covers_coverSite hc⟩
  | prepare => exact ⟨[], rfl, by simp [CoveredBy]⟩
  | rotate => exact ⟨[], rfl, by simp [CoveredBy]⟩
  | selfCall hfind hrec =>
      refine ⟨callWrites.map Entry.barrier, rfl, ?_⟩
      intro e _ r i _
      show Covered (callSlots sums _ _ _) r i
      simp only [callSlots, hfind, hrec, Option.isSome_some, ↓reduceIte]
      exact covered_callWrites r i
  | conv _ _ ih => exact ih

/-! ### Frozen bindings -/

/-- A binding evaluated once in `env`, as frozen cells; a barrier stays. -/
def Entry.freeze (env : Env) : Entry → Entry
  | .bound s b => .frozen s.reg [(env.eval s.idx, env.recAt b.lo, env.recAt b.hi)]
  | .barrier s => .barrier s
  | .family s x lo hi b => .frozen s.reg ((List.range (env.eval hi - env.eval lo)).map fun k ↦
      ((env.bind x (env.eval lo + k)).eval s.idx, (env.bind x (env.eval lo + k)).recAt b.lo,
        (env.bind x (env.eval lo + k)).recAt b.hi))
  | .frozen r cells => .frozen r cells

theorem freeze_freeVars (env : Env) (recs : List Entry) :
    (recs.map (Entry.freeze env)).flatMap Entry.freeVars = [] := by
  induction recs with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [Entry.freeze, Entry.freeVars, ih]

theorem hides_freeze (env env' : Env) (e : Entry) : (e.freeze env).hides env' = e.hides env := by
  funext r i
  cases e with
  | bound s b => simp [Entry.freeze, Entry.hides]
  | barrier s => rfl
  | frozen _ _ => rfl
  | family s x lo hi b =>
      simp only [Entry.freeze, Entry.hides, List.mem_map, List.mem_range]
      apply propext
      constructor
      · rintro ⟨hr, c, ⟨k, hk, rfl⟩, hi'⟩
        exact ⟨hr, env.eval lo + k, by omega, by omega, hi'⟩
      · rintro ⟨hr, n, h1, h2, hi'⟩
        refine ⟨hr, _, ⟨n - env.eval lo, by omega, rfl⟩, ?_⟩
        simp only [Nat.add_sub_cancel' h1]
        exact hi'

theorem asserts_freeze (env env' : Env) (src : FormalRV.QParamPPM.CReg → Nat → Bool)
    (tgt : Nat → Bool) (H : FormalRV.QParamPPM.CReg → Nat → Prop) (e : Entry) :
    (e.freeze env).Asserts env' src tgt H ↔ e.Asserts env src tgt H := by
  cases e with
  | bound s b => simp [Entry.freeze, Entry.Asserts, Env.recAt]
  | barrier s => exact Iff.rfl
  | frozen _ _ => exact Iff.rfl
  | family s x lo hi b =>
      simp only [Entry.freeze, Entry.Asserts, List.mem_map, List.mem_range,
        forall_exists_index, and_imp]
      constructor
      · intro h n h1 h2 hn
        have := h _ (n - env.eval lo) (by omega) rfl
        simp only [Nat.add_sub_cancel' h1] at this
        exact this hn
      · rintro h c k hk rfl
        exact h _ (by omega) (by omega)

theorem holds_freeze (env env' : Env) (src : FormalRV.QParamPPM.CReg → Nat → Bool)
    (tgt : Nat → Bool) :
    ∀ (recs : List Entry) (H : FormalRV.QParamPPM.CReg → Nat → Prop),
      Holds env' src tgt H (recs.map (Entry.freeze env)) ↔ Holds env src tgt H recs
  | [], _ => Iff.rfl
  | e :: rest, H => by
      show (_ ∧ _) ↔ (_ ∧ _)
      rw [asserts_freeze, hides_freeze, holds_freeze env env' src tgt rest]

theorem fresh_freeze (env env' : Env) (c : Nat) :
    ∀ recs : List Entry, Fresh env' c (recs.map (Entry.freeze env)) ↔ Fresh env c recs
  | [] => Iff.rfl
  | .bound s b :: rest => by
      simp only [List.map_cons, Entry.freeze, Fresh, List.mem_singleton, forall_eq]
      rw [fresh_freeze env env' c rest]
  | .barrier s :: rest => by
      simp only [List.map_cons, Entry.freeze, Fresh]
      exact fresh_freeze env env' c rest
  | .frozen r cells :: rest => by
      simp only [List.map_cons, Entry.freeze, Fresh]
      rw [fresh_freeze env env' c rest]
  | .family s x lo hi b :: rest => by
      simp only [List.map_cons, Entry.freeze, Fresh, List.mem_map, List.mem_range,
        forall_exists_index, and_imp]
      rw [fresh_freeze env env' c rest]
      constructor
      · rintro ⟨h, h'⟩
        refine ⟨fun n h1 h2 ↦ ?_, h'⟩
        have := h _ (n - env.eval lo) (by omega) rfl
        simpa only [Nat.add_sub_cancel' h1] using this
      · rintro ⟨h, h'⟩
        exact ⟨fun cell k hk hc ↦ by subst hc; exact h _ (by omega) (by omega), h'⟩

theorem holds_prefix (env : Env) (src : FormalRV.QParamPPM.CReg → Nat → Bool) (tgt : Nat → Bool)
    (B : List Entry) :
    ∀ (A : List Entry) (H : FormalRV.QParamPPM.CReg → Nat → Prop),
      Holds env src tgt H (A ++ B) → Holds env src tgt H A
  | [], _, _ => trivial
  | _ :: A, _, ⟨h1, h2⟩ => ⟨h1, holds_prefix env src tgt B A _ h2⟩

theorem fresh_prefix (env : Env) (c : Nat) (B : List Entry) :
    ∀ A : List Entry, Fresh env c (A ++ B) → Fresh env c A
  | [], _ => trivial
  | .bound _ _ :: A, ⟨h1, h2⟩ => ⟨h1, fresh_prefix env c B A h2⟩
  | .barrier _ :: A, h => fresh_prefix env c B A h
  | .family _ _ _ _ _ :: A, ⟨h1, h2⟩ => ⟨h1, fresh_prefix env c B A h2⟩
  | .frozen _ _ :: A, ⟨h1, h2⟩ => ⟨h1, fresh_prefix env c B A h2⟩

/-! ### The last trip's bindings after the loop -/

theorem Env.eval_bind_comm (env : Env) {x y : String} (hxy : x ≠ y) (a b : Nat) (e : IdxExpr) :
    ((env.bind x a).bind y b).eval e = ((env.bind y b).bind x a).eval e := by
  have h : EnvAgreeOn (e.freeVars []) ((env.bind y b).bind x a) ((env.bind x a).bind y b) := by
    refine ⟨rfl, rfl, fun z _ ↦ ?_, rfl⟩
    simp only [Env.bind_scope, Select.get_cons]
    by_cases h1 : y = z <;> by_cases h2 : x = z <;> simp_all
  exact h.eval (fun z hz ↦ hz)

/-- A last-trip binding's expressions under a binding of a name the substitution neither binds
nor mentions (a family's trip variable). -/
theorem Env.eval_last_bind (env : Env) {x y : String} {a : IdxExpr} (hyx : y ≠ x)
    (hya : y ∉ a.freeVars []) (n : Nat) (e : IdxExpr) :
    (env.bind y n).eval (e.subst [(x, a)]) = ((env.bind x (env.eval a)).bind y n).eval e := by
  rw [Env.eval_subst1, (envAgreeOn_bind env hya n).eval (fun _ h ↦ h),
    Env.eval_bind_comm env hyx]

theorem Env.recAt_last_bind (env : Env) {x y : String} {a : IdxExpr} (hyx : y ≠ x)
    (hya : y ∉ a.freeVars []) (n : Nat) (e : IdxExpr) :
    (env.bind y n).recAt (e.subst [(x, a)]) = ((env.bind x (env.eval a)).bind y n).recAt e := by
  simp only [Env.recAt, Env.eval_last_bind env hyx hya]
  rfl

/-- **The last trip's bindings hold after the loop**: read with `x` at `a`, they hold where the
trip's environment bound `x` to `a`'s value. -/
theorem holds_last (env : Env) (x : String) (a : IdxExpr)
    (src : FormalRV.QParamPPM.CReg → Nat → Bool) (tgt : Nat → Bool) :
    ∀ (recs : List Entry) (H : FormalRV.QParamPPM.CReg → Nat → Prop),
      Holds (env.bind x (env.eval a)) src tgt H recs → Holds env src tgt H (recs.map (Entry.last x a))
  | [], _, _ => trivial
  | .bound s b :: rest, H, ⟨h1, h2⟩ => by
      have hh : (Entry.last x a (.bound s b)).hides env =
          (Entry.bound s b).hides (env.bind x (env.eval a)) := by
        funext r i
        simp only [Entry.last, Entry.hides, Env.eval_subst1]
      refine ⟨?_, ?_⟩
      · show ¬ H s.reg (env.eval (s.idx.subst [(x, a)])) → _
        rw [Env.eval_subst1, Env.recAt_subst1, Env.recAt_subst1]
        exact h1
      · rw [hh]
        exact holds_last env x a src tgt rest _ h2
  | .barrier s :: rest, H, ⟨_, h2⟩ => ⟨trivial, holds_last env x a src tgt rest _ h2⟩
  | .family s y lo hi b :: rest, H, ⟨h1, h2⟩ => by
      simp only [List.map_cons]
      cases hc : (y == x || (a.freeVars []).contains y) with
      | true =>
          simp only [Entry.last, hc, ↓reduceIte]
          refine ⟨trivial, holds_last env x a src tgt rest _
            (holds_weaken _ src tgt rest _ _ (fun r i hri ↦ ?_) h2)⟩
          rcases hri with hH | hh
          · exact Or.inl hH
          · exact Or.inr (hides_covers _ hh)
      | false =>
          simp only [Entry.last, hc, Bool.false_eq_true, ↓reduceIte]
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hc
          have hyx : y ≠ x := hc.1
          have hya : y ∉ a.freeVars [] := by simpa using hc.2
          have elo : env.eval (lo.subst [(x, a)]) = (env.bind x (env.eval a)).eval lo :=
            Env.eval_subst1 _ _ _ _
          have ehi : env.eval (hi.subst [(x, a)]) = (env.bind x (env.eval a)).eval hi :=
            Env.eval_subst1 _ _ _ _
          have e1 : ∀ n, (env.bind y n).eval (s.idx.subst [(x, a)]) =
              ((env.bind x (env.eval a)).bind y n).eval s.idx :=
            fun n ↦ Env.eval_last_bind env hyx hya n _
          have hh : (Entry.family ⟨s.idx.subst [(x, a)], s.reg⟩ y (lo.subst [(x, a)])
              (hi.subst [(x, a)]) ⟨b.lo.subst [(x, a)], b.hi.subst [(x, a)]⟩).hides env =
              (Entry.family s y lo hi b).hides (env.bind x (env.eval a)) := by
            funext r i
            simp only [Entry.hides, elo, ehi, e1]
          refine ⟨?_, ?_⟩
          · intro n hn1 hn2 hn
            simp only at hn1 hn2 hn ⊢
            rw [elo] at hn1
            rw [ehi] at hn2
            rw [e1] at hn ⊢
            rw [Env.recAt_last_bind env hyx hya, Env.recAt_last_bind env hyx hya]
            exact h1 n hn1 hn2 hn
          · rw [hh]
            exact holds_last env x a src tgt rest _ h2
  | .frozen r cells :: rest, H, ⟨h1, h2⟩ => ⟨h1, holds_last env x a src tgt rest _ h2⟩

theorem fresh_last (env : Env) (x : String) (a : IdxExpr) (c : Nat) :
    ∀ recs : List Entry, Fresh (env.bind x (env.eval a)) c recs →
      Fresh env c (recs.map (Entry.last x a))
  | [], _ => trivial
  | .bound s b :: rest, ⟨h1, h2⟩ =>
      ⟨by show env.recAt (b.hi.subst [(x, a)]) ≤ c; rw [Env.recAt_subst1]; exact h1,
        fresh_last env x a c rest h2⟩
  | .barrier _ :: rest, h => fresh_last env x a c rest h
  | .family s y lo hi b :: rest, ⟨h1, h2⟩ => by
      have hrest := fresh_last env x a c rest h2
      simp only [List.map_cons]
      cases hc : (y == x || (a.freeVars []).contains y) with
      | true =>
          simp only [Entry.last, hc, ↓reduceIte]
          exact hrest
      | false =>
          simp only [Entry.last, hc, Bool.false_eq_true, ↓reduceIte]
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hc
          have hyx : y ≠ x := hc.1
          have hya : y ∉ a.freeVars [] := by simpa using hc.2
          refine ⟨fun n hn1 hn2 ↦ ?_, hrest⟩
          simp only at hn1 hn2 ⊢
          rw [Env.eval_subst1] at hn1 hn2
          rw [Env.recAt_last_bind env hyx hya]
          exact h1 n hn1 hn2
  | .frozen _ _ :: rest, ⟨h1, h2⟩ => ⟨h1, fresh_last env x a c rest h2⟩

/-! ### Appending inert bindings -/

/-- The state with entries `X` appended below every binding. -/
def LState.addRecs (X : List Entry) (Γ : LState) : LState := { Γ with recs := Γ.recs ++ X }

theorem LState.freeVars_addRecs {X : List Entry} (hX : X.flatMap Entry.freeVars = [])
    (Γ : LState) : (Γ.addRecs X).freeVars = Γ.freeVars := by
  simp [LState.addRecs, LState.freeVars, List.flatMap_append, hX]

/-- A read `lookup` answers is answered alike below any appended entries. -/
theorem lookup_append (F : List Fact) (s : CSite) (X : List Entry) :
    ∀ (R : List Entry) (b : Band), lookup F s R = some b → lookup F s (R ++ X) = some b
  | [], _, h => by cases h
  | e :: R, b, h => by
      cases e with
      | bound s' b' =>
          simp only [lookup, List.cons_append] at h ⊢
          split at h
          · rename_i h1; rw [if_pos h1]; exact h
          · rename_i h1
            rw [if_neg h1]
            split at h
            · rename_i h2; rw [if_pos h2]; exact lookup_append F s X R b h
            · cases h
      | barrier s' =>
          simp only [lookup, List.cons_append] at h ⊢
          split at h
          · rename_i h1; rw [if_pos h1]; exact lookup_append F s X R b h
          · cases h
      | family s' x lo hi band =>
          simp only [lookup, List.cons_append] at h ⊢
          split at h
          · rename_i h1; rw [if_pos h1]; exact lookup_append F s X R b h
          · rename_i h1
            rw [if_neg h1]
            split at h
            · exact h
            · split at h
              · rename_i ha; rw [if_pos ha]; exact lookup_append F s X R b h
              · cases h
      | frozen _ _ => simp [lookup] at h

theorem trip_addRecs (X : List Entry) (Γ : LState) (b : VProg) (off : IdxExpr) (W : Cursors) :
    (Γ.addRecs X).trip sums b off W = (Γ.trip sums b off W).addRecs X := by
  simp [LState.addRecs, LState.trip, List.append_assoc]

theorem tripX_addRecs (X : List Entry) (Γ : LState) (b : VProg) (off : IdxExpr) (W : Cursors)
    (Xf : List Entry) : (Γ.addRecs X).tripX sums b off W Xf = (Γ.tripX sums b off W Xf).addRecs X := by
  simp [LState.addRecs, LState.tripX, LState.trip, List.append_assoc]

theorem afterLoop_addRecs (X : List Entry) (Γ : LState) (b : VProg) (n : IdxExpr) (W : Cursors)
    (blk : Nat) : (Γ.addRecs X).afterLoop sums b n W blk = (Γ.afterLoop sums b n W blk).addRecs X := by
  simp [LState.addRecs, LState.afterLoop, List.append_assoc]

theorem afterLoopX_addRecs (X : List Entry) (Γ : LState) (b : VProg) (n : IdxExpr)
    (W : Cursors) (blk : Nat) (Xf : List Entry) :
    (Γ.addRecs X).afterLoopX sums b n W blk Xf = (Γ.afterLoopX sums b n W blk Xf).addRecs X := by
  simp [LState.addRecs, LState.afterLoopX, LState.afterLoop, List.append_assoc]

theorem afterCall_addRecs (X : List Entry) (Γ : LState) (sg : GSum) (args : List IdxExpr)
    (δ : IdxExpr) : (Γ.addRecs X).afterCall sg args δ = (Γ.afterCall sg args δ).addRecs X := by
  simp [LState.addRecs, LState.afterCall, List.append_assoc]

theorem afterSelfCall_addRecs (X : List Entry) (Γ : LState) (sg : GSum) (ri : RecInfo)
    (args : List IdxExpr) (δ : IdxExpr) :
    (Γ.addRecs X).afterSelfCall sg ri args δ = (Γ.afterSelfCall sg ri args δ).addRecs X := by
  simp [LState.addRecs, LState.afterSelfCall, List.append_assoc]

/-- An export stays admissible below appended entries. -/
theorem exportOK_addRecs {b : VProg} {v : String} {start stop : LState} {e : Export}
    (X : List Entry) {pre : List Entry} (hpre : stop.recs = pre ++ start.recs)
    (h : exportOK sums b v start stop e = true) :
    exportOK sums b v (start.addRecs X) (stop.addRecs X) e = true := by
  have ht : ∀ (A B : List Entry), (A ++ B).take ((A ++ B).length - B.length) = A := fun A B ↦ by
    simp
  have htake : (stop.addRecs X).recs.take ((stop.addRecs X).recs.length -
      (start.addRecs X).recs.length) = stop.recs.take (stop.recs.length - start.recs.length) := by
    have h1 : (stop.addRecs X).recs = pre ++ (start.addRecs X).recs := by
      simp [LState.addRecs, hpre, List.append_assoc]
    rw [h1, ht, hpre, ht]
  unfold exportOK at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  refine ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, ?_⟩, ?_⟩, h9⟩
  · split at h7
    · rename_i band hb
      rw [show lookup [] _ (stop.addRecs X).recs = some band from lookup_append _ _ X _ _ hb]
      exact h7
    · cases h7
  · rw [htake]; exact h8

theorem tripAdds_addRecs {start stop : LState} {pre : List Entry} (X : List Entry)
    (hpre : stop.recs = pre ++ start.recs) :
    tripAdds (start.addRecs X) (stop.addRecs X) = tripAdds start stop := by
  rw [tripAdds_eq hpre, tripAdds_eq (pre := pre)]
  simp [LState.addRecs, hpre, List.append_assoc]

theorem lastIf_addRecs {start stop : LState} {pre : List Entry} (X : List Entry)
    (hpre : stop.recs = pre ++ start.recs) (last : Bool) (x : String) (a : IdxExpr) :
    lastIf last x a (start.addRecs X) (stop.addRecs X) = lastIf last x a start stop := by
  simp only [lastIf, lastOf, tripAdds_addRecs X hpre]

theorem Lays.out_eq {F : List Fact} {Γ Γ₁ Γ₂ : LState} {v : VProg} {q : Prog}
    (h : Lays fam π nchecks sums C F Γ v q Γ₁) (e : Γ₁ = Γ₂) : Lays fam π nchecks sums C F Γ v q Γ₂ :=
  e ▸ h

theorem Lays.in_eq {F : List Fact} {Γ Γ' Γ₁ : LState} {v : VProg} {q : Prog}
    (h : Lays fam π nchecks sums C F Γ v q Γ₁) (e : Γ = Γ') : Lays fam π nchecks sums C F Γ' v q Γ₁ :=
  e ▸ h

/-- **Weakening**: bindings appended below every entry, naming nothing, change no derivation:
every rule prepends, and every read a derivation makes is answered above them. -/
theorem lays_addRecs {X : List Entry} (hX : X.flatMap Entry.freeVars = []) {F : List Fact}
    {Γ Γ' : LState} {v : VProg} {q : Prog} (h : Lays fam π nchecks sums C F Γ v q Γ') :
    Lays fam π nchecks sums C F (Γ.addRecs X) v q (Γ'.addRecs X) := by
  have hfv := LState.freeVars_addRecs hX
  induction h with
  | skip => exact .skip
  | seq _ _ iha ihb => exact .seq iha ihb
  | measure width reserve ht hfree hdst hwidth hreserve hmir =>
      exact .measure width reserve ht hfree hdst hwidth hreserve (by exact hmir)
  | measureStore width reserve ht hfree hdst hwidth hreserve hmir =>
      exact .measureStore width reserve ht hfree hdst hwidth hreserve (by exact hmir)
  | readout ht hfree hdst hw hw0 hmir => exact .readout ht hfree hdst hw hw0 (by exact hmir)
  | readoutStore ht hfree hdst hw hw0 hmir =>
      exact .readoutStore ht hfree hdst hw hw0 (by exact hmir)
  | @fused F Γ g c t a₀ a₁ a₂ s₀ s₁ s₂ s₃ s₄ s₅ w w₁ r₁ w₂ r₂ hc ht hfree hrec hdist hports hkind
      hw₁ hw₂ hr₁ hr₂ hw hw0 hmir =>
      exact (Lays.fused (Γ := Γ.addRecs X) w₁ r₁ w₂ r₂ hc ht hfree hrec hdist hports hkind hw₁ hw₂
        hr₁ hr₂ hw hw0 (by exact hmir)).out_eq (by simp [LState.addRecs, LState.afterFused])
  | @fusedH F Γ c t h₁ p h₂ w w₁ r₁ w₂ r₂ hc ht hfree hpfree hrec hdist hports hkind hw₁ hw₂ hr₁
      hr₂ hw hw0 hmir =>
      exact (Lays.fusedH (Γ := Γ.addRecs X) w₁ r₁ w₂ r₂ hc ht hfree hpfree hrec hdist hports hkind
        hw₁ hw₂ hr₁ hr₂ hw hw0 (by exact hmir)).out_eq (by simp [LState.addRecs, LState.afterFused])
  | @hadamard F Γ q xFirst h w w₁ r₁ w₂ r₂ w₃ r₃ hq hfree hpfree hrec hdist hports hkind hw₁ hw₂ hw₃
      hr₁ hr₂ hr₃ hw hw0 hmir =>
      exact (Lays.hadamard (Γ := Γ.addRecs X) (xFirst := xFirst) w₁ r₁ w₂ r₂ w₃ r₃ hq hfree hpfree
        hrec hdist hports hkind hw₁ hw₂ hw₃ hr₁ hr₂ hr₃ hw hw0 (by exact hmir)).out_eq
        (by simp [LState.addRecs, LState.afterHad])
  | @fusedPair F Γ c t u p a₃ r₆ r₇ w w₁ r₁ w₂ r₂ hc ht hu hfree hpfree hrec hdist hkind hw₁ hw₂
      hr₁ hr₂ hw hw0 hmir =>
      exact (Lays.fusedPair (Γ := Γ.addRecs X) w₁ r₁ w₂ r₂ hc ht hu hfree hpfree hrec hdist hkind
        hw₁ hw₂ hr₁ hr₂ hw hw0 (by exact hmir)).out_eq (by simp [LState.addRecs, LState.afterFused])
  | @ccz F Γ a b c us ns wx wz wd ha hb hc hfree hpfree hrec hdist hkind hlen hwd hres hwx hwz hwx0
      hwz0 hmir =>
      exact (Lays.ccz (Γ := Γ.addRecs X) wd ha hb hc hfree hpfree hrec hdist hkind hlen hwd hres
        hwx hwz hwx0 hwz0 (by exact hmir)).out_eq (by simp [LState.addRecs, LState.afterCcz])
  | toffoli ha hb ht hfree hpfree hrec hdist hkind hlen hmir _ ih =>
      exact (Lays.toffoli ha hb ht hfree hpfree hrec hdist hkind hlen (by exact hmir) ih).out_eq
        (by simp [LState.addRecs, List.append_assoc])
  | frame ht hfree => exact .frame ht hfree
  | condFrame ht hfree hs hread => exact .condFrame ht hfree hs (lookup_append _ _ X _ _ hread)
  | condFrameSrc ht hfree hs hmir => exact .condFrameSrc ht hfree hs (by exact hmir)
  | guard hs hread _ ih =>
      exact (Lays.guard hs (lookup_append _ _ X _ _ hread) ih).out_eq
        (by simp [LState.addRecs, List.append_assoc])
  | guardSrc hs hmir _ ih =>
      exact (Lays.guardSrc hs (by exact hmir) ih).out_eq (by simp [LState.addRecs, List.append_assoc])
  | @ite F Γ Γ₁ Γ₂ p a b qa qb g gv ev hg hgfree hgv hev hgvΓ hevΓ hgvF hevF hgvC hevC _ _ hgv₁
      hev₂ iha ihb =>
      have hev' : ev ∉ (⟨(Γ₁.addRecs X).cur, (Γ.addRecs X).recs, (Γ.addRecs X).ports,
          (Γ₁.addRecs X).blk, (Γ.addRecs X).mirror⟩ : LState).freeVars := by
        have := hfv ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩
        simp only [LState.addRecs] at this ⊢
        rw [this]; exact hevΓ
      exact (Lays.ite g gv ev hg hgfree hgv hev (by rw [hfv]; exact hgvΓ) hev' hgvF hevF hgvC
        hevC iha ihb hgv₁ hev₂).out_eq (by simp [LState.addRecs, List.append_assoc])
  | iteTrue hp _ ih => exact .iteTrue hp ih
  | iteFalse hp _ ih => exact .iteFalse hp ih
  | @forRange F Γ Γb v lo hi b qb W ex hvd hlo hhi hvΓ hvlo hvhi hvW hvF hvC hbody hex hexn
      hpitch last hlast ih =>
      obtain ⟨pre, hpre, _⟩ := lays_recs hbody
      rw [← tripX_addRecs] at ih
      refine (Lays.forRange W ex hvd hlo hhi (by rw [hfv]; exact hvΓ) hvlo hvhi hvW hvF hvC ih
        (fun e he ↦ ?_) hexn hpitch last hlast).out_eq
        (by rw [tripX_addRecs, lastIf_addRecs X hpre]; exact afterLoopX_addRecs X Γ b _ W _ _)
      rw [tripX_addRecs]
      exact exportOK_addRecs X hpre (hex e he)
  | @forDown F Γ Γb v kv hi b qb W hvd hk hhi hkhi hvhi hvk hvΓ hkΓ hvW hkW hvF hkF hvC hkC
      hbody hpitch last hlast ih =>
      obtain ⟨pre, hpre, _⟩ := lays_recs hbody
      rw [← trip_addRecs] at ih
      exact (Lays.forDown W hvd hk hhi hkhi hvhi hvk (by rw [hfv]; exact hvΓ)
        (by rw [hfv]; exact hkΓ) hvW hkW hvF hkF hvC hkC ih hpitch last hlast).out_eq
        (by rw [trip_addRecs, lastIf_addRecs X hpre]; exact afterLoopX_addRecs X Γ b _ W _ _)
  | rotate ht hfree hexp => exact .rotate ht hfree hexp
  | prepare hslot => exact .prepare hslot
  | call hfind hlen hargs hδ hrank hmir =>
      exact (Lays.call hfind hlen hargs hδ hrank (by exact hmir)).out_eq (afterCall_addRecs X _ _ _ _)
  | selfCall hfind hrec hlen hargs hδ hrank hpos hmir =>
      exact (Lays.selfCall hfind hrec hlen hargs hδ hrank hpos (by exact hmir)).out_eq
        (afterSelfCall_addRecs X _ _ _ _ _)
  | conv _ hc ih => exact Lays.out_eq (.conv ih hc) rfl

/-! ### Appending inert port bindings -/

/-- A port binding frozen in the environment of its frame: a binding becomes its evaluated slot
and absolute block, a mask the literal barrier over its evaluated slot; a barrier names no
variable and is kept. -/
def PEntry.freeze (env : Env) : PEntry → PEntry
  | .bound s p => .frozen (env.eval s) (env.frame.logical + env.eval p)
  | .mask s => .barrier (.lit (env.eval s))
  | e => e

theorem pfreeze_freeVars (env : Env) :
    ∀ ports : List PEntry, (ports.map (PEntry.freeze env)).flatMap PEntry.freeVars = []
  | [] => rfl
  | .bound _ _ :: rest => by
      simp only [List.map_cons, List.flatMap_cons, PEntry.freeze, PEntry.freeVars, List.nil_append]
      exact pfreeze_freeVars env rest
  | .barrier _ :: rest => by
      simp only [List.map_cons, List.flatMap_cons, PEntry.freeze, PEntry.freeVars, List.nil_append]
      exact pfreeze_freeVars env rest
  | .frozen _ _ :: rest => by
      simp only [List.map_cons, List.flatMap_cons, PEntry.freeze, PEntry.freeVars, List.nil_append]
      exact pfreeze_freeVars env rest
  | .mask _ :: rest => by
      simp only [List.map_cons, List.flatMap_cons, PEntry.freeze, PEntry.freeVars, List.nil_append]
      exact pfreeze_freeVars env rest

/-- **Frozen port bindings hold exactly when the bindings do**, in any environment. -/
theorem pholds_freeze (env env₁ : Env) (dc k : Nat) (ω : Wiring lw lw) :
    ∀ (ports : List PEntry) (H : Nat → Prop),
      PHolds env₁ dc k ω H (ports.map (PEntry.freeze env)) ↔ PHolds env dc k ω H ports
  | [], _ => Iff.rfl
  | .bound _ _ :: rest, _ => and_congr Iff.rfl (pholds_freeze env env₁ dc k ω rest _)
  | .barrier _ :: rest, _ => and_congr Iff.rfl (pholds_freeze env env₁ dc k ω rest _)
  | .frozen _ _ :: rest, _ => and_congr Iff.rfl (pholds_freeze env env₁ dc k ω rest _)
  | .mask s :: rest, H => by
      constructor
      · rintro ⟨_, h2⟩
        refine ⟨trivial, (pholds_freeze env env₁ dc k ω rest _).mp
          (pholds_weaken env₁ dc k ω _ _ _ (fun i hi ↦ ?_) h2)⟩
        rcases hi with hH | hh
        · exact Or.inl hH
        · exact Or.inr (hh _ rfl)
      · rintro ⟨_, h2⟩
        refine ⟨trivial, pholds_weaken env₁ dc k ω _ _ _ (fun i hi ↦ ?_)
          ((pholds_freeze env env₁ dc k ω rest _).mpr h2)⟩
        rcases hi with hH | hh
        · exact Or.inl hH
        · exact Or.inr (fun n hn ↦ by cases hn; exact hh)

/-- The state with port entries `X` appended below every binding. -/
def LState.addPorts (X : List PEntry) (Γ : LState) : LState := { Γ with ports := Γ.ports ++ X }

theorem LState.freeVars_addPorts {X : List PEntry} (hX : X.flatMap PEntry.freeVars = [])
    (Γ : LState) : (Γ.addPorts X).freeVars = Γ.freeVars := by
  simp [LState.addPorts, LState.freeVars, List.flatMap_append, hX]

/-- A port `plookup` resolves is resolved alike below any appended entries. -/
theorem plookup_append (e : IdxExpr) (X : List PEntry) :
    ∀ (R : List PEntry) (p : IdxExpr), plookup e R = some p → plookup e (R ++ X) = some p
  | [], _, h => by cases h
  | .bound s q :: R, p, h => by
      simp only [plookup, List.cons_append] at h ⊢
      split at h
      · rename_i h1; rw [if_pos h1]; exact h
      · rename_i h1
        rw [if_neg h1]
        split at h
        · rename_i h2; rw [if_pos h2]; exact plookup_append e X R p h
        · cases h
  | .barrier s :: R, p, h => by
      simp only [plookup, List.cons_append] at h ⊢
      split at h
      · rename_i h1; rw [if_pos h1]; exact plookup_append e X R p h
      · cases h
  | .frozen _ _ :: R, p, h => by simp [plookup] at h
  | .mask s :: R, p, h => by
      simp only [plookup, List.cons_append] at h ⊢
      split at h
      · rename_i h1; rw [if_pos h1]; exact plookup_append e X R p h
      · cases h

theorem portTarget_append (fam : String) (X : List PEntry) (R : List PEntry) :
    ∀ (ops : List Operand) (t : LTarget), portTarget fam R ops = some t →
      portTarget fam (R ++ X) ops = some t
  | [], _, h => h
  | .data f :: ops, t, h => by
      simp only [portTarget] at h ⊢
      split at h
      · rename_i hf
        rw [if_pos hf]
        obtain ⟨t2, ht2, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [portTarget_append fam X R ops t2 ht2]
        rfl
      · cases h
  | .port e kind :: ops, t, h => by
      simp only [portTarget] at h ⊢
      split at h
      · rename_i patch hp
        obtain ⟨t2, ht2, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [plookup_append e X R patch hp]
        simp only [portTarget_append fam X R ops t2 ht2, Option.map_some]
      · cases h

theorem lastIf_addPorts (X : List PEntry) (last : Bool) (x : String) (a : IdxExpr)
    (start stop : LState) :
    lastIf last x a (start.addPorts X) (stop.addPorts X) = lastIf last x a start stop := rfl

theorem trip_addPorts (X : List PEntry) (Γ : LState) (b : VProg) (off : IdxExpr) (W : Cursors) :
    (Γ.addPorts X).trip sums b off W = (Γ.trip sums b off W).addPorts X := by
  simp [LState.addPorts, LState.trip, List.append_assoc]

theorem tripX_addPorts (X : List PEntry) (Γ : LState) (b : VProg) (off : IdxExpr) (W : Cursors)
    (Xf : List Entry) :
    (Γ.addPorts X).tripX sums b off W Xf = (Γ.tripX sums b off W Xf).addPorts X := by
  simp [LState.addPorts, LState.tripX, LState.trip, List.append_assoc]

theorem afterLoop_addPorts (X : List PEntry) (Γ : LState) (b : VProg) (n : IdxExpr) (W : Cursors)
    (blk : Nat) :
    (Γ.addPorts X).afterLoop sums b n W blk = (Γ.afterLoop sums b n W blk).addPorts X := by
  simp [LState.addPorts, LState.afterLoop, List.append_assoc]

theorem afterLoopX_addPorts (X : List PEntry) (Γ : LState) (b : VProg) (n : IdxExpr)
    (W : Cursors) (blk : Nat) (Xf : List Entry) :
    (Γ.addPorts X).afterLoopX sums b n W blk Xf = (Γ.afterLoopX sums b n W blk Xf).addPorts X := by
  simp [LState.addPorts, LState.afterLoopX, LState.afterLoop, List.append_assoc]

theorem afterCall_addPorts (X : List PEntry) (Γ : LState) (sg : GSum) (args : List IdxExpr)
    (δ : IdxExpr) : (Γ.addPorts X).afterCall sg args δ = (Γ.afterCall sg args δ).addPorts X := by
  simp [LState.addPorts, LState.afterCall, List.append_assoc]

theorem afterSelfCall_addPorts (X : List PEntry) (Γ : LState) (sg : GSum) (ri : RecInfo)
    (args : List IdxExpr) (δ : IdxExpr) :
    (Γ.addPorts X).afterSelfCall sg ri args δ = (Γ.afterSelfCall sg ri args δ).addPorts X := by
  simp [LState.addPorts, LState.afterSelfCall, List.append_assoc]

/-- **Weakening for ports**: port entries appended below every entry, naming nothing, change no
derivation: every rule prepends, and every port a derivation resolves is resolved above them. -/
theorem lays_addPorts {X : List PEntry} (hX : X.flatMap PEntry.freeVars = []) {F : List Fact}
    {Γ Γ' : LState} {v : VProg} {q : Prog} (h : Lays fam π nchecks sums C F Γ v q Γ') :
    Lays fam π nchecks sums C F (Γ.addPorts X) v q (Γ'.addPorts X) := by
  have hfv := LState.freeVars_addPorts hX
  induction h with
  | skip => exact .skip
  | seq _ _ iha ihb => exact .seq iha ihb
  | measure width reserve ht hfree hdst hwidth hreserve hmir =>
      exact (Lays.measure width reserve (portTarget_append _ X _ _ _ ht) hfree hdst hwidth
        hreserve (by exact hmir)).out_eq (by simp [LState.addPorts])
  | measureStore width reserve ht hfree hdst hwidth hreserve hmir =>
      exact (Lays.measureStore width reserve (portTarget_append _ X _ _ _ ht) hfree hdst hwidth
        hreserve (by exact hmir)).out_eq (by simp [LState.addPorts])
  | readout ht hfree hdst hw hw0 hmir =>
      exact (Lays.readout (portTarget_append _ X _ _ _ ht) hfree hdst hw hw0
        (by exact hmir)).out_eq (by simp [LState.addPorts, LState.afterReadout])
  | readoutStore ht hfree hdst hw hw0 hmir =>
      exact (Lays.readoutStore (portTarget_append _ X _ _ _ ht) hfree hdst hw hw0
        (by exact hmir)).out_eq (by simp [LState.addPorts, LState.afterReadout])
  | @fused F Γ g c t a₀ a₁ a₂ s₀ s₁ s₂ s₃ s₄ s₅ w w₁ r₁ w₂ r₂ hc ht hfree hrec hdist hports hkind
      hw₁ hw₂ hr₁ hr₂ hw hw0 hmir =>
      exact (Lays.fused (Γ := Γ.addPorts X) w₁ r₁ w₂ r₂ hc ht hfree hrec hdist hports hkind hw₁ hw₂
        hr₁ hr₂ hw hw0 (by exact hmir)).out_eq (by simp [LState.addPorts, LState.afterFused])
  | @fusedH F Γ c t h₁ p h₂ w w₁ r₁ w₂ r₂ hc ht hfree hpfree hrec hdist hports hkind hw₁ hw₂ hr₁
      hr₂ hw hw0 hmir =>
      exact (Lays.fusedH (Γ := Γ.addPorts X) w₁ r₁ w₂ r₂ hc ht hfree hpfree hrec hdist hports hkind
        hw₁ hw₂ hr₁ hr₂ hw hw0 (by exact hmir)).out_eq (by simp [LState.addPorts, LState.afterFused])
  | @hadamard F Γ q xFirst h w w₁ r₁ w₂ r₂ w₃ r₃ hq hfree hpfree hrec hdist hports hkind hw₁ hw₂ hw₃
      hr₁ hr₂ hr₃ hw hw0 hmir =>
      exact (Lays.hadamard (Γ := Γ.addPorts X) (xFirst := xFirst) w₁ r₁ w₂ r₂ w₃ r₃ hq hfree hpfree
        hrec hdist hports hkind hw₁ hw₂ hw₃ hr₁ hr₂ hr₃ hw hw0 (by exact hmir)).out_eq
        (by simp [LState.addPorts, LState.afterHad])
  | @fusedPair F Γ c t u p a₃ r₆ r₇ w w₁ r₁ w₂ r₂ hc ht hu hfree hpfree hrec hdist hkind hw₁ hw₂
      hr₁ hr₂ hw hw0 hmir =>
      exact (Lays.fusedPair (Γ := Γ.addPorts X) w₁ r₁ w₂ r₂ hc ht hu hfree hpfree hrec hdist hkind
        hw₁ hw₂ hr₁ hr₂ hw hw0 (by exact hmir)).out_eq (by simp [LState.addPorts, LState.afterFused])
  | @ccz F Γ a b c us ns wx wz wd ha hb hc hfree hpfree hrec hdist hkind hlen hwd hres hwx hwz hwx0
      hwz0 hmir =>
      exact (Lays.ccz (Γ := Γ.addPorts X) wd ha hb hc hfree hpfree hrec hdist hkind hlen hwd hres
        hwx hwz hwx0 hwz0 (by exact hmir)).out_eq (by simp [LState.addPorts, LState.afterCcz])
  | toffoli ha hb ht hfree hpfree hrec hdist hkind hlen hmir _ ih =>
      exact (Lays.toffoli ha hb ht hfree hpfree hrec hdist hkind hlen (by exact hmir) ih).out_eq
        (by simp [LState.addPorts, List.append_assoc])
  | frame ht hfree => exact .frame (portTarget_append _ X _ _ _ ht) hfree
  | condFrame ht hfree hs hread => exact .condFrame (portTarget_append _ X _ _ _ ht) hfree hs hread
  | condFrameSrc ht hfree hs hmir =>
      exact .condFrameSrc (portTarget_append _ X _ _ _ ht) hfree hs (by exact hmir)
  | @guard F Γ Γ₁ s b q band hs hread _ ih =>
      exact (Lays.guard (Γ := Γ.addPorts X) (Γ₁ := Γ₁.addPorts X) hs hread ih).out_eq
        (by simp [LState.addPorts, List.append_assoc])
  | @guardSrc F Γ Γ₁ s b q hs hmir _ ih =>
      exact (Lays.guardSrc (Γ := Γ.addPorts X) (Γ₁ := Γ₁.addPorts X) hs (by exact hmir) ih).out_eq
        (by simp [LState.addPorts, List.append_assoc])
  | @ite F Γ Γ₁ Γ₂ p a b qa qb g gv ev hg hgfree hgv hev hgvΓ hevΓ hgvF hevF hgvC hevC _ _ hgv₁
      hev₂ iha ihb =>
      have hev2 : ev ∉ (⟨(Γ₁.addPorts X).cur, (Γ.addPorts X).recs, (Γ.addPorts X).ports,
          (Γ₁.addPorts X).blk, (Γ.addPorts X).mirror⟩ : LState).freeVars := by
        have := hfv ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩
        simp only [LState.addPorts] at this ⊢
        rw [this]; exact hevΓ
      exact (Lays.ite g gv ev hg hgfree hgv hev (by rw [hfv]; exact hgvΓ) hev2 hgvF hevF hgvC
        hevC iha ihb hgv₁ hev₂).out_eq (by simp [LState.addPorts, List.append_assoc])
  | iteTrue hp _ ih => exact .iteTrue hp ih
  | iteFalse hp _ ih => exact .iteFalse hp ih
  | @forRange F Γ Γb v lo hi b qb W ex hvd hlo hhi hvΓ hvlo hvhi hvW hvF hvC hbody hex hexn
      hpitch last hlast ih =>
      rw [← tripX_addPorts] at ih
      refine (Lays.forRange W ex hvd hlo hhi (by rw [hfv]; exact hvΓ) hvlo hvhi hvW hvF hvC ih
        (fun e he ↦ ?_) hexn hpitch last hlast).out_eq
        (by rw [tripX_addPorts, lastIf_addPorts]; exact afterLoopX_addPorts X Γ b _ W _ _)
      rw [tripX_addPorts]
      exact hex e he
  | @forDown F Γ Γb v kv hi b qb W hvd hk hhi hkhi hvhi hvk hvΓ hkΓ hvW hkW hvF hkF hvC hkC
      hbody hpitch last hlast ih =>
      rw [← trip_addPorts] at ih
      exact (Lays.forDown W hvd hk hhi hkhi hvhi hvk (by rw [hfv]; exact hvΓ)
        (by rw [hfv]; exact hkΓ) hvW hkW hvF hkF hvC hkC ih hpitch last hlast).out_eq
        (by rw [trip_addPorts, lastIf_addPorts]; exact afterLoopX_addPorts X Γ b _ W _ _)
  | rotate ht hfree hexp =>
      exact (Lays.rotate (portTarget_append _ X _ _ _ ht) hfree hexp).out_eq
        (by simp [LState.addPorts, LState.afterRot])
  | prepare hslot =>
      exact (Lays.prepare hslot).out_eq
        (by simp [LState.addPorts, LState.afterPrep, List.append_assoc])
  | call hfind hlen hargs hδ hrank hmir =>
      exact (Lays.call hfind hlen hargs hδ hrank (by exact hmir)).out_eq (afterCall_addPorts X _ _ _ _)
  | selfCall hfind hrec hlen hargs hδ hrank hpos hmir =>
      exact (Lays.selfCall hfind hrec hlen hargs hδ hrank hpos (by exact hmir)).out_eq
        (afterSelfCall_addPorts X _ _ _ _ _)
  | conv _ hc ih => exact Lays.out_eq (.conv ih hc) rfl

/-- Every slot the new port entries `pre` may hide is covered by the preparations `W`. -/
def PCoveredBy (pre : List PEntry) (W : List IdxExpr) : Prop :=
  ∀ e ∈ pre, ∀ i, pcovers e.slot i → PCovered W i

theorem pcoveredBy_barriers (W : List IdxExpr) : PCoveredBy (W.map PEntry.barrier) W := by
  intro e he i hc
  simp only [List.mem_map] at he
  obtain ⟨w, hw, rfl⟩ := he
  exact ⟨w, hw, hc⟩

theorem PCoveredBy.mono {pre : List PEntry} {W W' : List IdxExpr} (h : PCoveredBy pre W)
    (hW : ∀ w ∈ W, w ∈ W') : PCoveredBy pre W' := by
  intro e he i hc
  obtain ⟨w, hw, hcw⟩ := h e he i hc
  exact ⟨w, hW w hw, hcw⟩

theorem PCoveredBy.append {p₁ p₂ : List PEntry} {W : List IdxExpr} (h₁ : PCoveredBy p₁ W)
    (h₂ : PCoveredBy p₂ W) : PCoveredBy (p₁ ++ p₂) W := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact h₁ e he
  · exact h₂ e he

theorem barriers_inert (W : List IdxExpr) : ∀ m ∈ W.map PEntry.barrier, m.Inert := by
  intro m hm
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hm
  trivial

theorem pmasks_inert (pcs : String → List IdxExpr → IdxExpr → List IdxExpr) :
    ∀ v : VProg, ∀ m ∈ pmasksBy pcs v, m.Inert
  | .skip => by simp [pmasksBy]
  | .leaf (.measure _ _) => by simp [pmasksBy]
  | .leaf (.rotate _ _ _ _ _ _ _ _) => by simp [pmasksBy]
  | .leaf (.frame _) => by simp [pmasksBy]
  | .leaf (.condFrame _ _) => by simp [pmasksBy]
  | .leaf (.prepare sp slot) => by
      intro m hm
      simp only [pmasksBy, List.mem_map, List.mem_range] at hm
      obtain ⟨j, _, rfl⟩ := hm
      split <;> trivial
  | .leaf (.readout slot _ _) => by
      intro m hm
      simp only [pmasksBy, List.mem_singleton] at hm
      subst hm
      split <;> trivial
  | .leaf (.fused _ _ _ a₀ a₁ a₂ _ _ _ _ _ _) => by
      intro m hm
      simp only [pmasksBy, List.mem_map] at hm
      obtain ⟨a, -, rfl⟩ := hm
      split <;> trivial
  | .leaf (.fusedH _ _ h₁ p h₂) => by
      intro m hm
      simp only [pmasksBy, List.mem_map] at hm
      obtain ⟨a, -, rfl⟩ := hm
      split <;> trivial
  | .leaf (.hadamard _ _ h) => by
      intro m hm
      simp only [pmasksBy, List.mem_map] at hm
      obtain ⟨a, -, rfl⟩ := hm
      split <;> trivial
  | .leaf (.fusedPair _ _ _ p a₃ _ _) => by
      intro m hm
      simp only [pmasksBy, List.mem_map] at hm
      obtain ⟨a, -, rfl⟩ := hm
      split <;> trivial
  | .leaf (.ccz _ _ _ us ns) => by
      intro m hm
      simp only [pmasksBy, List.mem_map] at hm
      obtain ⟨a, -, rfl⟩ := hm
      split <;> trivial
  | .leaf (.toffoli _ _ _ pre x₁ us ns x₂ post) => by
      intro m hm
      simp only [pmasksBy, List.mem_map] at hm
      obtain ⟨a, -, rfl⟩ := hm
      split <;> trivial
  | .seq a b => fun m hm ↦ (List.mem_append.mp hm).elim (pmasks_inert pcs a m)
      (pmasks_inert pcs b m)
  | .ite _ a b => fun m hm ↦ (List.mem_append.mp hm).elim (pmasks_inert pcs a m)
      (pmasks_inert pcs b m)
  | .guard _ b => pmasks_inert pcs b
  | .forRange _ _ _ b => barriers_inert _
  | .forDown _ _ b => barriers_inert _
  | .call _ _ _ => barriers_inert _

/-- What a guard or branch body may prepare is covered by the slots it may prepare. -/
theorem pmasks_pcovered (pcs : String → List IdxExpr → IdxExpr → List IdxExpr) :
    ∀ v : VProg, PCoveredBy (pmasksBy pcs v) (pwrittenBy pcs v)
  | .skip => by simp [PCoveredBy, pmasksBy]
  | .leaf (.measure _ _) => by simp [PCoveredBy, pmasksBy]
  | .leaf (.rotate _ _ _ _ _ _ _ _) => by simp [PCoveredBy, pmasksBy]
  | .leaf (.frame _) => by simp [PCoveredBy, pmasksBy]
  | .leaf (.condFrame _ _) => by simp [PCoveredBy, pmasksBy]
  | .leaf (.prepare sp slot) => by
      intro e he i hc
      simp only [pmasksBy, List.mem_map, List.mem_range] at he
      obtain ⟨j, hj, rfl⟩ := he
      refine ⟨portSlot slot j, ?_, ?_⟩
      · simp only [pwrittenBy, List.mem_map, List.mem_range]
        exact ⟨j, hj, rfl⟩
      · split at hc <;> exact hc
  | .leaf (.readout slot _ _) => by
      intro e he i hc
      simp only [pmasksBy, List.mem_singleton] at he
      subst he
      refine ⟨slot, by simp [pwrittenBy], ?_⟩
      split at hc <;> exact hc
  | .leaf (.fused _ _ _ a₀ a₁ a₂ _ _ _ _ _ _) => by
      intro e he i hc
      simp only [pmasksBy, List.mem_map] at he
      obtain ⟨a, ha, rfl⟩ := he
      refine ⟨a, by simpa [pwrittenBy] using ha, ?_⟩
      split at hc <;> exact hc
  | .leaf (.fusedH _ _ h₁ p h₂) => by
      intro e he i hc
      simp only [pmasksBy, List.mem_map] at he
      obtain ⟨a, ha, rfl⟩ := he
      refine ⟨a, by simpa only [pwrittenBy] using ha, ?_⟩
      split at hc <;> exact hc
  | .leaf (.hadamard _ _ h) => by
      intro e he i hc
      simp only [pmasksBy, List.mem_map] at he
      obtain ⟨a, ha, rfl⟩ := he
      refine ⟨a, by simpa only [pwrittenBy] using ha, ?_⟩
      split at hc <;> exact hc
  | .leaf (.fusedPair _ _ _ p a₃ _ _) => by
      intro e he i hc
      simp only [pmasksBy, List.mem_map] at he
      obtain ⟨a, ha, rfl⟩ := he
      refine ⟨a, by simpa only [pwrittenBy] using ha, ?_⟩
      split at hc <;> exact hc
  | .leaf (.ccz _ _ _ us ns) => by
      intro e he i hc
      simp only [pmasksBy, List.mem_map] at he
      obtain ⟨a, ha, rfl⟩ := he
      refine ⟨a, by simpa only [pwrittenBy] using ha, ?_⟩
      split at hc <;> exact hc
  | .leaf (.toffoli _ _ _ pre x₁ us ns x₂ post) => by
      intro e he i hc
      simp only [pmasksBy, List.mem_map] at he
      obtain ⟨a, ha, rfl⟩ := he
      refine ⟨a, by simpa only [pwrittenBy] using ha, ?_⟩
      split at hc <;> exact hc
  | .seq a b => ((pmasks_pcovered pcs a).mono fun w hw ↦ List.mem_append_left _ hw).append
      ((pmasks_pcovered pcs b).mono fun w hw ↦ List.mem_append_right _ hw)
  | .ite _ a b => ((pmasks_pcovered pcs a).mono fun w hw ↦ List.mem_append_left _ hw).append
      ((pmasks_pcovered pcs b).mono fun w hw ↦ List.mem_append_right _ hw)
  | .guard _ b => pmasks_pcovered pcs b
  | .forRange _ _ _ b => pcoveredBy_barriers _
  | .forDown _ _ b => pcoveredBy_barriers _
  | .call _ _ _ => pcoveredBy_barriers _

theorem portSlot_freeVars {slot : IdxExpr} {j : Nat} {x : String}
    (h : x ∈ (portSlot slot j).freeVars []) : x ∈ slot.freeVars [] := by
  unfold portSlot at h
  split at h
  · simp [FormalRV.Symbolic.NExpr.freeVars] at h
  · split at h
    · exact h
    · simpa [FormalRV.Symbolic.NExpr.freeVars] using h

/-- The masks name only source names. -/
theorem pmasks_free (pcs : String → List IdxExpr → IdxExpr → List IdxExpr) :
    ∀ v : VProg, ∀ m ∈ pmasksBy pcs v, ∀ x ∈ m.freeVars, reserved x = false
  | .skip => by simp [pmasksBy]
  | .leaf (.measure _ _) => by simp [pmasksBy]
  | .leaf (.rotate _ _ _ _ _ _ _ _) => by simp [pmasksBy]
  | .leaf (.frame _) => by simp [pmasksBy]
  | .leaf (.condFrame _ _) => by simp [pmasksBy]
  | .leaf (.prepare sp slot) => by
      intro m hm x hx
      simp only [pmasksBy, List.mem_map, List.mem_range] at hm
      obtain ⟨j, _, rfl⟩ := hm
      split at hx
      · rename_i hs
        have := List.all_eq_true.mp hs x (portSlot_freeVars hx)
        simpa using this
      · simp [PEntry.freeVars] at hx
  | .leaf (.readout slot _ _) => by
      intro m hm x hx
      simp only [pmasksBy, List.mem_singleton] at hm
      subst hm
      split at hx
      · rename_i hs
        simp only [PEntry.freeVars] at hx
        have := List.all_eq_true.mp hs x hx
        simpa using this
      · simp [PEntry.freeVars] at hx
  | .leaf (.fused _ _ _ a₀ a₁ a₂ _ _ _ _ _ _) => by
      intro m hm x hx
      simp only [pmasksBy, List.mem_map] at hm
      obtain ⟨a, -, rfl⟩ := hm
      split at hx
      · rename_i hs
        simp only [PEntry.freeVars] at hx
        have := List.all_eq_true.mp hs x hx
        simpa using this
      · simp [PEntry.freeVars] at hx
  | .leaf (.fusedH _ _ h₁ p h₂) => by
      intro m hm x hx
      simp only [pmasksBy, List.mem_map] at hm
      obtain ⟨a, -, rfl⟩ := hm
      split at hx
      · rename_i hs
        simp only [PEntry.freeVars] at hx
        have := List.all_eq_true.mp hs x hx
        simpa using this
      · simp [PEntry.freeVars] at hx
  | .leaf (.hadamard _ _ h) => by
      intro m hm x hx
      simp only [pmasksBy, List.mem_map] at hm
      obtain ⟨a, -, rfl⟩ := hm
      split at hx
      · rename_i hs
        simp only [PEntry.freeVars] at hx
        have := List.all_eq_true.mp hs x hx
        simpa using this
      · simp [PEntry.freeVars] at hx
  | .leaf (.fusedPair _ _ _ p a₃ _ _) => by
      intro m hm x hx
      simp only [pmasksBy, List.mem_map] at hm
      obtain ⟨a, -, rfl⟩ := hm
      split at hx
      · rename_i hs
        simp only [PEntry.freeVars] at hx
        have := List.all_eq_true.mp hs x hx
        simpa using this
      · simp [PEntry.freeVars] at hx
  | .leaf (.ccz _ _ _ us ns) => by
      intro m hm x hx
      simp only [pmasksBy, List.mem_map] at hm
      obtain ⟨a, -, rfl⟩ := hm
      split at hx
      · rename_i hs
        simp only [PEntry.freeVars] at hx
        have := List.all_eq_true.mp hs x hx
        simpa using this
      · simp [PEntry.freeVars] at hx
  | .leaf (.toffoli _ _ _ pre x₁ us ns x₂ post) => by
      intro m hm x hx
      simp only [pmasksBy, List.mem_map] at hm
      obtain ⟨a, -, rfl⟩ := hm
      split at hx
      · rename_i hs
        simp only [PEntry.freeVars] at hx
        have := List.all_eq_true.mp hs x hx
        simpa using this
      · simp [PEntry.freeVars] at hx
  | .seq a b => fun m hm ↦ (List.mem_append.mp hm).elim (pmasks_free pcs a m)
      (pmasks_free pcs b m)
  | .ite _ a b => fun m hm ↦ (List.mem_append.mp hm).elim (pmasks_free pcs a m)
      (pmasks_free pcs b m)
  | .guard _ b => pmasks_free pcs b
  | .forRange _ _ _ b => fun m hm x hx ↦ by
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hm
      simp [PEntry.freeVars] at hx
  | .forDown _ _ b => fun m hm x hx ↦ by
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hm
      simp [PEntry.freeVars] at hx
  | .call _ _ _ => fun m hm x hx ↦ by
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hm
      simp [PEntry.freeVars] at hx

/-- Where the recurrence's port barriers pass `pbarOK`, they cover every slot an instantiated
finish entry may hide. -/
theorem pbar_pcovers {pbar : List IdxExpr} {ports : List PEntry} (h : pbarOK pbar ports = true)
    (σ : List (String × IdxExpr)) (lab : IdxExpr) :
    ∀ e ∈ ports, ∀ i, pcovers (e.inst σ lab).slot i → PCovered pbar i := by
  intro e he i hc
  have h1 := List.all_eq_true.mp h e he
  simp only [Bool.or_eq_true, List.any_eq_true] at h1
  rcases h1 with ⟨w, hw, hnl⟩ | h2
  · refine ⟨w, hw, fun n hn ↦ ?_⟩
    subst hn
    simp at hnl
  · split at h2
    · rename_i n hs
      refine ⟨.lit n, List.contains_iff_mem.mp h2, ?_⟩
      have hsl : (e.inst σ lab).slot = .lit n := by
        cases e with
        | bound s p => simp only [PEntry.slot] at hs; subst hs; rfl
        | barrier s => simp only [PEntry.slot] at hs; subst hs; rfl
        | frozen s b => simp only [PEntry.slot] at hs; exact hs
        | mask s => simp only [PEntry.slot] at hs; subst hs; rfl
      rw [hsl] at hc
      exact hc
    · cases h2

theorem lays_ports {Γ Γ' : LState} {v : VProg} {q : Prog} (h : Lays fam π nchecks sums C F Γ v q Γ') :
    ∃ pre, Γ'.ports = pre ++ Γ.ports ∧ PCoveredBy pre (pwritten sums v) := by
  induction h with
  | skip => exact ⟨[], rfl, by simp [PCoveredBy]⟩
  | seq _ _ iha ihb =>
      obtain ⟨p1, h1, s1⟩ := iha
      obtain ⟨p2, h2, s2⟩ := ihb
      refine ⟨p2 ++ p1, by rw [h2, h1, List.append_assoc], ?_⟩
      exact (s2.mono (fun w hw ↦ by simp [pwritten, pwrittenBy, hw])).append
        (s1.mono (fun w hw ↦ by simp [pwritten, pwrittenBy, hw]))
  | measure | measureStore => exact ⟨[], rfl, by simp [PCoveredBy]⟩
  | readout | readoutStore =>
      refine ⟨[.mask _], rfl, fun m hm i hc ↦ ?_⟩
      simp only [List.mem_singleton] at hm
      subst hm
      exact ⟨_, by simp [pwritten, pwrittenBy, PEntry.slot], hc⟩
  | fused =>
      refine ⟨_, rfl, fun m hm i hc ↦ ?_⟩
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;>
        exact ⟨_, by simp [pwritten, pwrittenBy, PEntry.slot], hc⟩
  | fusedH | hadamard | fusedPair | ccz | toffoli =>
      refine ⟨_, rfl, fun m hm i hc ↦ ?_⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
      exact ⟨a, by simpa only [pwritten, pwrittenBy, PEntry.slot] using ha, hc⟩
  | frame => exact ⟨[], rfl, by simp [PCoveredBy]⟩
  | condFrame | condFrameSrc => exact ⟨[], rfl, by simp [PCoveredBy]⟩
  | @guard _ Γ Γ₁ s b q band _ _ _ _ => exact ⟨_, rfl, pmasks_pcovered _ b⟩
  | @guardSrc _ Γ Γ₁ s b q _ _ _ _ => exact ⟨_, rfl, pmasks_pcovered _ b⟩
  | @ite _ Γ Γ₁ Γ₂ p a b qa qb _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact ⟨_, rfl, ((pmasks_pcovered _ a).mono fun w hw ↦ List.mem_append_left _ hw).append
        ((pmasks_pcovered _ b).mono fun w hw ↦ List.mem_append_right _ hw)⟩
  | iteTrue _ _ ih =>
      obtain ⟨pre, h1, s1⟩ := ih
      exact ⟨pre, h1, s1.mono (fun w hw ↦ by simp [pwritten, pwrittenBy, hw])⟩
  | iteFalse _ _ ih =>
      obtain ⟨pre, h1, s1⟩ := ih
      exact ⟨pre, h1, s1.mono (fun w hw ↦ by simp [pwritten, pwrittenBy, hw])⟩
  | @forRange _ Γ Γb v lo hi b qb W _ _ _ _ _ _ _ _ _ =>
      exact ⟨_, rfl, pcoveredBy_barriers (pwritten sums b)⟩
  | @forDown _ Γ Γb v kv hi b qb W _ _ _ _ _ _ _ _ _ _ _ =>
      exact ⟨_, rfl, pcoveredBy_barriers (pwritten sums b)⟩
  | @call _ Γ g args δ sg hfind _ _ _ _ =>
      refine ⟨sg.finish.ports.map (PEntry.inst (callSubst sg.params args δ) Γ.cur.logical), rfl, ?_⟩
      intro e he i hc
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      cases hr : sg.recur with
      | none =>
          refine ⟨x.pcover (callSubst sg.params args δ), ?_, ?_⟩
          · rw [show pwritten sums (.call g args δ) =
                sg.finish.ports.map (PEntry.pcover (callSubst sg.params args δ)) by
              simp [pwritten, pwrittenBy, pcallSlots, hfind, hr]]
            exact List.mem_map_of_mem hx
          · cases x <;> exact hc
      | some ri =>
          by_cases hok : pbarOK ri.pbar sg.finish.ports = true
          · rw [show pwritten sums (.call g args δ) = ri.pbar by
              simp [pwritten, pwrittenBy, pcallSlots, hfind, hr, hok]]
            exact pbar_pcovers hok _ _ x hx i hc
          · exact ⟨.var "*", by simp [pwritten, pwrittenBy, pcallSlots, hfind, hr, hok],
              fun n hn ↦ by cases hn⟩
  | @prepare _ Γ sp slot _ =>
      refine ⟨_, rfl, ?_⟩
      intro e he i hc
      simp only [List.mem_map, List.mem_range] at he
      obtain ⟨j, hj, rfl⟩ := he
      exact ⟨portSlot slot j, by simp [pwritten, pwrittenBy]; exact ⟨j, hj, rfl⟩, hc⟩
  | rotate => exact ⟨[], rfl, by simp [PCoveredBy]⟩
  | @selfCall _ Γ g args δ sg ri hfind hrec _ _ _ _ _ =>
      refine ⟨ri.pbar.map .barrier, rfl, ?_⟩
      intro e he i hc
      by_cases hok : pbarOK ri.pbar sg.finish.ports = true
      · rw [show pwritten sums (.call g args δ) = ri.pbar by
          simp [pwritten, pwrittenBy, pcallSlots, hfind, hrec, hok]]
        exact pcoveredBy_barriers ri.pbar e he i hc
      · exact ⟨.var "*", by simp [pwritten, pwrittenBy, pcallSlots, hfind, hrec, hok],
          fun n hn ↦ by cases hn⟩
  | conv _ _ ih => exact ih

/-- At a parameter point, every slot the entries `pre` hide, some entry of `M` hides. -/
def PMaskedBy (env : Env) (pre M : List PEntry) : Prop :=
  ∀ e ∈ pre, ∀ i, e.hides env i → ∃ m ∈ M, m.hides env i

theorem PMaskedBy.mono {env : Env} {pre M M' : List PEntry} (h : PMaskedBy env pre M)
    (hM : ∀ m ∈ M, m ∈ M') : PMaskedBy env pre M' := by
  intro e he i hh
  obtain ⟨m, hm, hmh⟩ := h e he i hh
  exact ⟨m, hM m hm, hmh⟩

theorem PMaskedBy.append {env : Env} {p₁ p₂ M : List PEntry} (h₁ : PMaskedBy env p₁ M)
    (h₂ : PMaskedBy env p₂ M) : PMaskedBy env (p₁ ++ p₂) M := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact h₁ e he
  · exact h₂ e he

theorem pmaskedBy_self (env : Env) (M : List PEntry) : PMaskedBy env M M :=
  fun e he _ hh ↦ ⟨e, he, hh⟩

theorem pmaskedBy_barriers (env : Env) {pre : List PEntry} {W : List IdxExpr}
    (h : PCoveredBy pre W) : PMaskedBy env pre (W.map .barrier) := by
  intro e he i hh
  obtain ⟨w, hw, hc⟩ := h e he i (PEntry.hides_covers env hh)
  exact ⟨.barrier w, List.mem_map_of_mem hw, hc⟩

/-- **A body's new port entries are masked by its `pmasks`**, at every parameter point. -/
theorem lays_pmasks {Γ Γ' : LState} {v : VProg} {q : Prog}
    (h : Lays fam π nchecks sums C F Γ v q Γ') :
    ∃ pre, Γ'.ports = pre ++ Γ.ports ∧ ∀ env, PMaskedBy env pre (pmasks sums v) := by
  induction h with
  | skip => exact ⟨[], rfl, fun _ ↦ by simp [PMaskedBy]⟩
  | seq _ _ iha ihb =>
      obtain ⟨p1, h1, s1⟩ := iha
      obtain ⟨p2, h2, s2⟩ := ihb
      refine ⟨p2 ++ p1, by rw [h2, h1, List.append_assoc], fun env ↦ ?_⟩
      exact ((s2 env).mono fun m hm ↦ List.mem_append_right _ hm).append
        ((s1 env).mono fun m hm ↦ List.mem_append_left _ hm)
  | measure | measureStore => exact ⟨[], rfl, fun _ ↦ by simp [PMaskedBy]⟩
  | readout _ hfree =>
      refine ⟨[.mask _], rfl, fun env ↦ ?_⟩
      simp only [pmasks, pmasksBy, hfree, if_true]
      exact pmaskedBy_self env _
  | readoutStore _ hfree =>
      refine ⟨[.mask _], rfl, fun env ↦ ?_⟩
      simp only [pmasks, pmasksBy, hfree, if_true]
      exact pmaskedBy_self env _
  | fused _ _ _ _ _ _ hfree =>
      refine ⟨_, rfl, fun env ↦ ?_⟩
      simp only [opsFree, Bool.and_eq_true] at hfree
      simp only [pmasks, pmasksBy, List.map_cons, List.map_nil, hfree, if_true]
      exact pmaskedBy_self env _
  | fusedH _ _ _ _ _ _ _ hpfree =>
      refine ⟨_, rfl, fun env ↦ ?_⟩
      simp only [pmasks, pmasksBy]
      rw [List.map_congr_left (fun a ha ↦ if_pos (List.all_eq_true.mp hpfree a ha))]
      exact pmaskedBy_self env _
  | hadamard _ _ _ _ _ _ _ _ hpfree =>
      refine ⟨_, rfl, fun env ↦ ?_⟩
      simp only [pmasks, pmasksBy]
      rw [List.map_congr_left (fun a ha ↦ if_pos (List.all_eq_true.mp hpfree a ha))]
      exact pmaskedBy_self env _
  | fusedPair _ _ _ _ _ _ _ _ hpfree =>
      refine ⟨_, rfl, fun env ↦ ?_⟩
      simp only [pmasks, pmasksBy]
      rw [List.map_congr_left (fun a ha ↦ if_pos (List.all_eq_true.mp hpfree a ha))]
      exact pmaskedBy_self env _
  | ccz _ _ _ _ _ hpfree =>
      refine ⟨_, rfl, fun env ↦ ?_⟩
      simp only [pmasks, pmasksBy]
      rw [List.map_congr_left (fun a ha ↦ if_pos (List.all_eq_true.mp hpfree a ha))]
      exact pmaskedBy_self env _
  | toffoli _ _ _ _ hpfree =>
      refine ⟨_, rfl, fun env ↦ ?_⟩
      simp only [pmasks, pmasksBy]
      rw [List.map_congr_left (fun a ha ↦ if_pos (List.all_eq_true.mp hpfree a ha))]
      exact pmaskedBy_self env _
  | frame => exact ⟨[], rfl, fun _ ↦ by simp [PMaskedBy]⟩
  | condFrame | condFrameSrc => exact ⟨[], rfl, fun _ ↦ by simp [PMaskedBy]⟩
  | guard | guardSrc => exact ⟨_, rfl, fun env ↦ pmaskedBy_self env _⟩
  | ite => exact ⟨_, rfl, fun env ↦ pmaskedBy_self env _⟩
  | iteTrue _ _ ih =>
      obtain ⟨pre, h1, s1⟩ := ih
      exact ⟨pre, h1, fun env ↦ (s1 env).mono fun m hm ↦ List.mem_append_left _ hm⟩
  | iteFalse _ _ ih =>
      obtain ⟨pre, h1, s1⟩ := ih
      exact ⟨pre, h1, fun env ↦ (s1 env).mono fun m hm ↦ List.mem_append_right _ hm⟩
  | forRange => exact ⟨_, rfl, fun env ↦ pmaskedBy_self env _⟩
  | forDown => exact ⟨_, rfl, fun env ↦ pmaskedBy_self env _⟩
  | @call F Γ g args δ sg hfind hlen hargs hδ hrank hmir =>
      obtain ⟨pre, h1, s1⟩ := lays_ports (Lays.call (fam := fam) (π := π) (nchecks := nchecks)
        (C := C) (F := F) (Γ := Γ) hfind hlen hargs hδ hrank hmir)
      exact ⟨pre, h1, fun env ↦ pmaskedBy_barriers env s1⟩
  | @prepare F Γ sp slot hslot =>
      refine ⟨_, rfl, fun env e he i hh ↦ ?_⟩
      simp only [List.mem_map, List.mem_range] at he
      obtain ⟨j, hj, rfl⟩ := he
      refine ⟨.mask (portSlot slot j), ?_, hh⟩
      simp only [pmasks, pmasksBy, hslot, if_true, List.mem_map, List.mem_range]
      exact ⟨j, hj, rfl⟩
  | rotate => exact ⟨[], rfl, fun _ ↦ by simp [PMaskedBy]⟩
  | @selfCall F Γ g args δ sg ri hfind hrec hlen hargs hδ hrank hpos hmir =>
      obtain ⟨pre, h1, s1⟩ := lays_ports (Lays.selfCall (fam := fam) (π := π)
        (nchecks := nchecks) (C := C) (F := F) (Γ := Γ) hfind hrec hlen hargs hδ hrank hpos hmir)
      exact ⟨pre, h1, fun env ↦ pmaskedBy_barriers env s1⟩
  | conv _ _ ih => exact ih

theorem shift_records (env : Env) (c W : Cursors) (n : IdxExpr) :
    env.eval (c.shift n W).records = env.eval c.records + env.eval n * env.eval W.records := rfl

theorem lays_cursor (env : Env) {Γ Γ' : LState} {v : VProg} {q : Prog}
    (h : Lays fam π nchecks sums C F Γ v q Γ') : env.eval Γ.cur.records ≤ env.eval Γ'.cur.records := by
  induction h with
  | skip => exact le_refl _
  | seq _ _ iha ihb => exact le_trans iha ihb
  | measure | measureStore =>
      simp only [Cursors.advance, Env.eval_add]
      exact Nat.le_add_right _ _
  | readout | readoutStore =>
      simp only [LState.afterReadout, Env.eval_add]
      exact Nat.le_add_right _ _
  | fused | fusedH | fusedPair =>
      simp only [LState.afterFused, Cursors.fused₄, Cursors.fused₃, Cursors.fused₂,
        Cursors.fused₁, Cursors.advance, Env.eval_add]
      omega
  | ccz =>
      simp only [LState.afterCcz, cczPlan, Cursors.fused₄, Cursors.fused₃, Cursors.fused₂,
        Cursors.fused₁, Cursors.advance, Env.eval_add, Env.eval_lit]
      omega
  | toffoli _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | hadamard =>
      simp only [LState.afterHad, Cursors.had₅, Cursors.had₄, Cursors.had₃, Cursors.had₂,
        Cursors.fused₁, Cursors.advance, Env.eval_add]
      omega
  | frame => exact le_refl _
  | condFrame | condFrameSrc => exact le_refl _
  | guard _ _ _ ih => exact ih
  | guardSrc _ _ _ ih => exact ih
  | ite _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ iha ihb => exact le_trans iha ihb
  | iteTrue _ _ ih => exact ih
  | iteFalse _ _ ih => exact ih
  | forRange =>
      simp only [LState.afterLoopX, LState.afterLoop, shift_records]
      exact Nat.le_add_right _ _
  | forDown =>
      simp only [LState.afterLoopX, LState.afterLoop, shift_records]
      exact Nat.le_add_right _ _
  | call =>
      simp only [LState.afterCall, Cursors.plus, Env.eval_add]
      exact Nat.le_add_right _ _
  | prepare => exact le_refl _
  | rotate =>
      simp only [LState.afterRot, Env.eval_add]
      exact Nat.le_add_right _ _
  | selfCall =>
      simp only [LState.afterSelfCall, Cursors.plus, Env.eval_add]
      exact Nat.le_add_right _ _
  | conv _ hc ih => exact le_of_le_of_eq ih (hc env).2.2.2

theorem shift_logical (env : Env) (c W : Cursors) (n : IdxExpr) :
    env.eval (c.shift n W).logical = env.eval c.logical + env.eval n * env.eval W.logical := rfl

theorem lays_logical (env : Env) {Γ Γ' : LState} {v : VProg} {q : Prog}
    (h : Lays fam π nchecks sums C F Γ v q Γ') : env.eval Γ.cur.logical ≤ env.eval Γ'.cur.logical := by
  induction h with
  | skip => exact le_refl _
  | seq _ _ iha ihb => exact le_trans iha ihb
  | measure | measureStore | readout | readoutStore => exact le_refl _
  | fused | fusedH | fusedPair =>
      simp only [LState.afterFused, Cursors.fused₄, Cursors.fused₃, Cursors.fused₂,
        Cursors.fused₁, Cursors.advance, Env.eval_add, Env.eval_lit]
      omega
  | ccz =>
      simp only [LState.afterCcz, cczPlan, Cursors.fused₄, Cursors.fused₃, Cursors.fused₂,
        Cursors.fused₁, Cursors.advance, Env.eval_add, Env.eval_lit]
      omega
  | toffoli _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | hadamard =>
      simp only [LState.afterHad, Cursors.had₅, Cursors.had₄, Cursors.had₃, Cursors.had₂,
        Cursors.fused₁, Cursors.advance, Env.eval_add, Env.eval_lit]
      omega
  | frame => exact le_refl _
  | condFrame | condFrameSrc => exact le_refl _
  | guard _ _ _ ih => exact ih
  | guardSrc _ _ _ ih => exact ih
  | ite _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ iha ihb => exact le_trans iha ihb
  | iteTrue _ _ ih => exact ih
  | iteFalse _ _ ih => exact ih
  | forRange =>
      simp only [LState.afterLoopX, LState.afterLoop, shift_logical]
      exact Nat.le_add_right _ _
  | forDown =>
      simp only [LState.afterLoopX, LState.afterLoop, shift_logical]
      exact Nat.le_add_right _ _
  | call =>
      simp only [LState.afterCall, Cursors.plus, Env.eval_add]
      exact Nat.le_add_right _ _
  | prepare =>
      simp only [LState.afterPrep, Env.eval_add]
      exact Nat.le_add_right _ _
  | rotate => exact le_refl _
  | selfCall =>
      simp only [LState.afterSelfCall, Cursors.plus, Env.eval_add]
      exact Nat.le_add_right _ _
  | conv _ hc ih => exact le_of_le_of_eq ih (hc env).2.2.1

/-- No rule changes the registers kept in the source record register. -/
theorem lays_mirror {Γ Γ' : LState} {v : VProg} {q : Prog}
    (h : Lays fam π nchecks sums C F Γ v q Γ') : Γ'.mirror = Γ.mirror := by
  induction h with
  | seq _ _ iha ihb => exact ihb.trans iha
  | guard _ _ _ ih | guardSrc _ _ _ ih => exact ih
  | toffoli _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | ite _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihb => exact ihb
  | iteTrue _ _ ih | iteFalse _ _ ih => exact ih
  | conv _ _ ih => exact ih
  | _ => rfl

theorem lays_recAt (env : Env) {Γ Γ' : LState} {v : VProg} {q : Prog}
    (h : Lays fam π nchecks sums C F Γ v q Γ') : env.recAt Γ.cur.records ≤ env.recAt Γ'.cur.records :=
  Nat.add_le_add_left (lays_cursor env h) _

/-! ## §5. The branch relation and simulation of branch lists -/

variable {M : Model (Fin (2 ^ width))} {dc lw k : Nat}

/-- The encoded QEC state of a logical density matrix. -/
noncomputable def encoded (E : Encoding M fam dc lw k) (ρ : Density lw) : Q (Fin (2 ^ width)) :=
  encodeDensity E.V ρ ⊗ₖ zeroState

abbrev SState (lw : Nat) := FormalRV.QParamPPM.Instrument.State (Density lw)
abbrev TState (width : Nat) := State (Fin (2 ^ width))

/-- **The branch relation.**  The target state encodes a logical state whose view through the
branch's wiring is the source state, once every source wire the wiring does not carry (a dead
port) is reset: `ω.clean`.  No validated program reads a dead wire again. -/
structure Rel (E : Encoding M fam dc lw k) (env : Env) (Γ : LState) (s : SState lw)
    (t : TState width) : Prop where
  quantum : ∃ (ω : Wiring lw lw) (R : Density lw), PortsOK dc k env Γ ω ∧
    t.quantum = encoded E R ∧ ω.clean s.quantum = ω.view R
  seam : t.seam = .idle
  holds : Holds env s.records t.records (fun _ _ ↦ False) Γ.recs
  fresh : Fresh env (env.recAt Γ.cur.records) Γ.recs
  /-- A register the program keeps in the source record register reads as the source's records. -/
  mirror : ∀ r ∈ Γ.mirror, t.source r = s.records r

/-- `Rel`, with the source record register claimed only off the one cell `x`: the state between
a measurement and the store that follows it. -/
structure RelAt (E : Encoding M fam dc lw k) (env : Env) (Γ : LState)
    (x : FormalRV.QParamPPM.CReg × Nat) (s : SState lw) (t : TState width) : Prop where
  quantum : ∃ (ω : Wiring lw lw) (R : Density lw), PortsOK dc k env Γ ω ∧
    t.quantum = encoded E R ∧ ω.clean s.quantum = ω.view R
  seam : t.seam = .idle
  holds : Holds env s.records t.records (fun _ _ ↦ False) Γ.recs
  fresh : Fresh env (env.recAt Γ.cur.records) Γ.recs
  mirror : ∀ r ∈ Γ.mirror, ∀ j, (r, j) ≠ x → t.source r j = s.records r j

/-- Off the registers the program keeps, the exempted cell exempts nothing. -/
theorem RelAt.rel {E : Encoding M fam dc lw k} {env : Env} {Γ : LState}
    {x : FormalRV.QParamPPM.CReg × Nat} (hx : x.1 ∉ Γ.mirror) {s : SState lw} {t : TState width}
    (h : RelAt E env Γ x s t) : Rel E env Γ s t :=
  ⟨h.quantum, h.seam, h.holds, h.fresh, fun r hr ↦ funext fun j ↦
    h.mirror r hr j (fun he ↦ hx (by rw [← he]; exact hr))⟩

/-- The relation reads the cursors only through their values. -/
theorem Rel.conv {E : Encoding M fam dc lw k} {env : Env} {Γ : LState} {c : Cursors}
    (hc : Cursors.EvalEq env Γ.cur c) {s : SState lw} {t : TState width} (h : Rel E env Γ s t) :
    Rel E env { Γ with cur := c } s t := by
  obtain ⟨ω, R, hP, hq, hs⟩ := h.quantum
  refine ⟨⟨ω, R, ⟨hP.lfam, hP.data, hP.holds, ?_⟩, hq, hs⟩, h.seam, h.holds, ?_, h.mirror⟩
  · show LiveBelow dc k ω (env.frame.logical + env.eval c.logical)
    rw [← hc.2.2.1]
    exact hP.below
  · show Fresh env (env.frame.record + env.eval c.records) Γ.recs
    rw [← hc.2.2.2]
    exact h.fresh

/-- A target list simulates a source list under `R`: every target branch has an idle seam, and
the target has the mixture of a list pointwise related to the source. -/
def SimR (R : SState lw → TState width → Prop) (S : List (SState lw)) (T : List (TState width)) :
    Prop :=
  (∀ t ∈ T, t.seam = .idle) ∧ ∃ T', mix T = mix T' ∧ List.Forall₂ R S T'

/-- The target step is the kernel on idle branches, and its outputs are idle. -/
def Steps (g : Step (Fin (2 ^ width))) (K : Kernel (Fin (2 ^ width))) : Prop :=
  K.Additive ∧ ImplementsOn (fun c ↦ c.seam = .idle) g K ∧
    ∀ c : Config, c.seam = .idle → ∀ p ∈ K c, p.1.seam = .idle

/-- One step simulates another from `R` to `R'` through the kernel `K`. -/
def SimKR (R R' : SState lw → TState width → Prop)
    (f : FormalRV.QParamPPM.Instrument.Step (Density lw)) (g : Step (Fin (2 ^ width)))
    (K : Kernel (Fin (2 ^ width))) : Prop :=
  Steps g K ∧ ∀ s t, R s t → ∃ S', f s = .ok S' ∧ SimR R' S' (K.apply t)

abbrev Sim (E : Encoding M fam dc lw k) (env : Env) (Γ : LState) := SimR (Rel E env Γ)

abbrev SimK (E : Encoding M fam dc lw k) (env : Env) (Γ Γ' : LState) :=
  SimKR (Rel E env Γ) (Rel E env Γ')

theorem forall₂_append {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β} {l₃ : List α} {l₄ : List β},
      List.Forall₂ R l₁ l₂ → List.Forall₂ R l₃ l₄ → List.Forall₂ R (l₁ ++ l₃) (l₂ ++ l₄)
  | [], [], _, _, .nil, h => h
  | _ :: _, _ :: _, _, _, .cons hab h₁, h₂ => .cons hab (forall₂_append h₁ h₂)

theorem mix_flatMap_forall₂ {K : Kernel (Fin (2 ^ width))} {R' : SState lw → TState width → Prop}
    (f : FormalRV.QParamPPM.Instrument.Step (Density lw)) :
    ∀ (S : List (SState lw)) (T' : List (TState width)),
      List.Forall₂ (fun s t ↦ ∃ S', f s = .ok S' ∧ SimR R' S' (K.apply t)) S T' →
        ∃ S' T'', FormalRV.QParamPPM.Instrument.collect f S = .ok S' ∧
          mix (T'.flatMap K.apply) = mix T'' ∧ List.Forall₂ R' S' T''
  | [], [], .nil => ⟨[], [], rfl, rfl, .nil⟩
  | s :: S, t :: T', .cons ⟨Ss, hfs, _, T₁, hm₁, hr₁⟩ hrest => by
      obtain ⟨S₂, T₂, hc₂, hm₂, hr₂⟩ := mix_flatMap_forall₂ f S T' hrest
      refine ⟨Ss ++ S₂, T₁ ++ T₂, ?_, ?_, forall₂_append hr₁ hr₂⟩
      · simp only [FormalRV.QParamPPM.Instrument.collect, hfs, hc₂]
      · funext c
        rw [List.flatMap_cons, mix_append, mix_append, congrFun hm₁ c, congrFun hm₂ c]

/-- **Composition with one step.** -/
theorem simR_follow {R R' : SState lw → TState width → Prop}
    {f : FormalRV.QParamPPM.Instrument.Step (Density lw)} {g : Step (Fin (2 ^ width))}
    {K : Kernel (Fin (2 ^ width))} (hsim : SimKR R R' f g K)
    {S : List (SState lw)} {T : List (TState width)} (hST : SimR R S T) :
    ∃ S', FormalRV.QParamPPM.Instrument.collect f S = .ok S' ∧
      collect g T = .ok (T.flatMap K.apply) ∧ SimR R' S' (T.flatMap K.apply) := by
  obtain ⟨⟨hK, hg, hidle⟩, hpt⟩ := hsim
  obtain ⟨hTidle, T', hmix, hrel⟩ := hST
  have hpairs : List.Forall₂ (fun s t ↦ ∃ S', f s = .ok S' ∧ SimR R' S' (K.apply t)) S T' :=
    List.Forall₂.imp (fun a b hr ↦ hpt a b hr) hrel
  obtain ⟨S', T'', hcS, hm, hr⟩ := mix_flatMap_forall₂ f S T' hpairs
  refine ⟨S', hcS, collect_implementsOn hg T (fun t ht ↦ hTidle t ht), ?_, ?_⟩
  · intro t ht
    obtain ⟨u, hu, ht⟩ := List.mem_flatMap.mp ht
    simp only [Kernel.apply, List.mem_map] at ht
    obtain ⟨p, hp, rfl⟩ := ht
    exact hidle u.config (hTidle u hu) p hp
  · exact ⟨T'', (mix_flatMap_congr hK hmix).trans hm, hr⟩

theorem simR_mono {R R' : SState lw → TState width → Prop} (hR : ∀ s t, R s t → R' s t)
    {S : List (SState lw)} {T : List (TState width)} (h : SimR R S T) : SimR R' S T := by
  obtain ⟨hidle, T', hm, hr⟩ := h
  exact ⟨hidle, T', hm, List.Forall₂.imp (fun a b hab ↦ hR a b hab) hr⟩

theorem simKR_mono {R R' R₀ R₀' : SState lw → TState width → Prop}
    {f : FormalRV.QParamPPM.Instrument.Step (Density lw)} {g : Step (Fin (2 ^ width))}
    {K : Kernel (Fin (2 ^ width))} (h : SimKR R R' f g K) (hpre : ∀ s t, R₀ s t → R s t)
    (hpost : ∀ s t, R' s t → R₀' s t) : SimKR R₀ R₀' f g K := by
  refine ⟨h.1, fun s t hr ↦ ?_⟩
  obtain ⟨S', hS', hsim⟩ := h.2 s t (hpre s t hr)
  exact ⟨S', hS', simR_mono hpost hsim⟩

/-- Equal steps simulate alike. -/
theorem simKR_congr {R R' : SState lw → TState width → Prop}
    {f f' : FormalRV.QParamPPM.Instrument.Step (Density lw)} {g g' : Step (Fin (2 ^ width))}
    {K : Kernel (Fin (2 ^ width))} (h : SimKR R R' f g K) (hf : f' = f) (hg : g' = g) :
    SimKR R R' f' g' K := by
  subst hf hg; exact h

/-! ## §6. Moving the relation between layout states and environments -/

variable (E : Encoding M fam dc lw k)

/-- The same bindings, read in an environment agreeing on their names, from later cursors. -/
theorem rel_move {env env' : Env} {Γ Γ' : LState} (hrecs : Γ'.recs = Γ.recs)
    (hports : Γ'.ports = Γ.ports) (hmirror : Γ'.mirror = Γ.mirror)
    (hag : EnvAgreeOn (Γ.recs.flatMap Entry.freeVars) env env')
    (hagp : EnvAgreeOn (Γ.ports.flatMap PEntry.freeVars) env env')
    (hcur : env.recAt Γ.cur.records ≤ env'.recAt Γ'.cur.records)
    (hlog : env.eval Γ.cur.logical ≤ env'.eval Γ'.cur.logical)
    {s : SState lw} {t : TState width} (hr : Rel E env Γ s t) : Rel E env' Γ' s t := by
  obtain ⟨ω, R, hP, hq, hs⟩ := hr.quantum
  refine ⟨⟨ω, R, ⟨hag.lfam.trans hP.lfam, hP.data, ?_, ?_⟩, hq, hs⟩, hr.seam, ?_, ?_, ?_⟩
  · rw [hports]; exact pholds_congr dc k ω _ _ hagp hP.holds
  · rw [hag.frame]; exact hP.below.mono (Nat.add_le_add_left hlog _)
  · rw [hrecs]; exact holds_congr _ _ _ _ hag hr.holds
  · rw [hrecs]; exact fresh_mono env' hcur _ (fresh_congr _ _ hag hr.fresh)
  · rw [hmirror]; exact hr.mirror

/-- Leaving a body that added `pre` over `recs`: its writes become barriers over `W`.  The
freshness of `recs` is the entry state's, which the body's run does not change. -/
theorem rel_exit {env env' : Env} {Γ₁ : LState} {recs pre : List Entry} {W : List CSite}
    {ports ppre : List PEntry} {Wp : List IdxExpr}
    {c0 : Nat} (cur : Cursors) (blk : Nat) (hrecs : Γ₁.recs = pre ++ recs)
    (hpre : CoveredBy pre W) (hag : EnvAgreeOn (recs.flatMap Entry.freeVars) env' env)
    (hfresh : Fresh env c0 recs) (hcur : c0 ≤ env.recAt cur.records)
    (hports : Γ₁.ports = ppre ++ ports) (hppre : PCoveredBy ppre Wp)
    (hagp : EnvAgreeOn (ports.flatMap PEntry.freeVars) env' env)
    (hlog : env'.eval Γ₁.cur.logical ≤ env.eval cur.logical)
    {mir : List FormalRV.QParamPPM.CReg} (hmir : Γ₁.mirror = mir)
    {s : SState lw} {t : TState width} (hr : Rel E env' Γ₁ s t) :
    Rel E env ⟨cur, W.map .barrier ++ recs, Wp.map .barrier ++ ports, blk, mir⟩ s t := by
  obtain ⟨ω, R, hP, hq, hs⟩ := hr.quantum
  have hholds : PHolds env dc k ω (fun _ ↦ False) (Wp.map .barrier ++ ports) := by
    have h1 := hP.holds
    rw [hports] at h1
    refine pholds_barriers env dc k ω ports Wp _ _ (fun i hi ↦ ?_)
      (pholds_congr dc k ω ports _ hagp (pholds_append env' dc k ω ports ppre _ h1))
    rcases hi with hF | ⟨e, he, hh⟩
    · exact hF.elim
    · exact Or.inr (hppre e he i (PEntry.hides_covers env' hh))
  refine ⟨⟨ω, R, ⟨hag.lfam.trans hP.lfam, hP.data, hholds, ?_⟩, hq, hs⟩, hr.seam, ?_,
    fresh_barriers _ _ _ _ (fresh_mono _ hcur _ hfresh),
    fun r h ↦ hr.mirror r (by rw [hmir]; exact h)⟩
  · show LiveBelow dc k ω (env.frame.logical + env.eval cur.logical)
    rw [hag.frame]; exact hP.below.mono (Nat.add_le_add_left hlog _)
  have h1 := hr.holds
  rw [hrecs] at h1
  refine holds_barriers env _ _ recs W _ _ (fun r i hri ↦ ?_)
    (holds_congr _ _ recs _ hag (holds_append env' _ _ recs pre _ h1))
  rcases hri with hF | ⟨e, he, hh⟩
  · exact hF.elim
  · exact Or.inr (hpre e he r i (hides_covers env' hh))

/-- Leaving a guard or branch body that added `ppre` over `ports`: its preparations become the
inert entries `Mp`, which hide in the exit environment every slot `ppre` hid in the body's. -/
theorem rel_exitM {env env' : Env} {Γ₁ : LState} {recs pre : List Entry} {W : List CSite}
    {ports ppre Mp : List PEntry} {c0 : Nat} (cur : Cursors) (blk : Nat)
    (hrecs : Γ₁.recs = pre ++ recs) (hpre : CoveredBy pre W)
    (hag : EnvAgreeOn (recs.flatMap Entry.freeVars) env' env)
    (hfresh : Fresh env c0 recs) (hcur : c0 ≤ env.recAt cur.records)
    (hports : Γ₁.ports = ppre ++ ports) (hin : ∀ m ∈ Mp, m.Inert)
    (hppre : ∀ e ∈ ppre, ∀ i, e.hides env' i → ∃ m ∈ Mp, m.hides env i)
    (hagp : EnvAgreeOn (ports.flatMap PEntry.freeVars) env' env)
    (hlog : env'.eval Γ₁.cur.logical ≤ env.eval cur.logical)
    {mir : List FormalRV.QParamPPM.CReg} (hmir : Γ₁.mirror = mir)
    {s : SState lw} {t : TState width} (hr : Rel E env' Γ₁ s t) :
    Rel E env ⟨cur, W.map .barrier ++ recs, Mp ++ ports, blk, mir⟩ s t := by
  obtain ⟨ω, R, hP, hq, hs⟩ := hr.quantum
  have hholds : PHolds env dc k ω (fun _ ↦ False) (Mp ++ ports) := by
    have h1 := hP.holds
    rw [hports] at h1
    refine pholds_inert env dc k ω ports Mp _ _ hin (fun i hi ↦ ?_)
      (pholds_congr dc k ω ports _ hagp (pholds_append env' dc k ω ports ppre _ h1))
    rcases hi with hF | ⟨e, he, hh⟩
    · exact hF.elim
    · exact Or.inr (hppre e he i hh)
  refine ⟨⟨ω, R, ⟨hag.lfam.trans hP.lfam, hP.data, hholds, ?_⟩, hq, hs⟩, hr.seam, ?_,
    fresh_barriers _ _ _ _ (fresh_mono _ hcur _ hfresh),
    fun r h ↦ hr.mirror r (by rw [hmir]; exact h)⟩
  · show LiveBelow dc k ω (env.frame.logical + env.eval cur.logical)
    rw [hag.frame]; exact hP.below.mono (Nat.add_le_add_left hlog _)
  have h1 := hr.holds
  rw [hrecs] at h1
  refine holds_barriers env _ _ recs W _ _ (fun r i hri ↦ ?_)
    (holds_congr _ _ recs _ hag (holds_append env' _ _ recs pre _ h1))
  rcases hri with hF | ⟨e, he, hh⟩
  · exact hF.elim
  · exact Or.inr (hpre e he r i (hides_covers env' hh))

end FormalRV.Compile.Passes.Layout
