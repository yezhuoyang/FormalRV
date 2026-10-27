import FormalRV.Compile.Passes.Ccz.CczSource
import FormalRV.Compile.Passes.Toffoli.ToffoliAlgebra

/-!
# ppmc’s `CCX` pattern and the program `fuse-toffoli` lays out, run

Design: `docs/design/QPPM_TO_QEC_PASSES.md` §8.12.  The source side of `fuse-toffoli`: the leaf
`toffoli a b t pre x₁ us ns x₂ post` means ppmc’s items (`toffGItems`), and its layout is the
program `toffV` (a negative quarter on `Z_t` for each absent bracket, the teleported `CCZ` with
the factor `X_t`).  Both run to explicit branch lists (`runGItems_toff`, `vevalBody_toffV`),
and every branch of either, its ports reset, is a weight times `U ρ U†` for one operator `U`
(`quarter_ccz`), so each source branch is a fixed multiple of the program branch it is paired
with (`toff_resets`).

* §1: quarters, evaluated (`QV`), and optional ones (`optB`).
* §2: the two runs.
* §3: the branches, viewed.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Fusion

open Matrix
open FormalRV.Compile.Passes.Select
open FormalRV.Compile.Passes.WireView
open FormalRV.QParamPPM
open FormalRV.QParamPPM.Instrument
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.PauliRotation (projHalf)
open FormalRV.PPM.Prog (PKind)
open FormalRV.Shor.Program.GateLang (GExpr)
open FormalRV.QParamQEC.Syntax (LFactor)
open FormalRV.Compile.PreparationExecution (ket arity)
open FormalRV.Compile.Passes.Layout (prodL prodEval)

variable {dc lw k : Nat}

/-! ## §1. Quarters, evaluated -/

/-- A `|Y+⟩` quarter, evaluated: its port, the port’s carrier, its two record cells. -/
structure QV (lw : Nat) where
  y : Fin lw
  W : Fin 1 → Fin lw
  ra : Nat × CReg
  rb : Nat × CReg

/-- A quarter’s branch at the outcomes `o`, on the axis `P`, negative when `u`. -/
noncomputable def QV.out (v : QV lw) (P : Density lw) (u : Bool) (o : Bool × Bool)
    (s : State (Density lw)) : State (Density lw) :=
  injOut P v.y v.W v.ra v.rb u s o.1 o.2

structure QV.Good (dc : Nat) (v : QV lw) : Prop where
  y : dc ≤ v.y.val
  W : v.W 0 = v.y

variable (dc lw) in
/-- The quarter at the port and records of `q`. -/
noncomputable def quartV (ctx : VContext) (q : Quart) (h : dc + ctx.eval q.a + 1 ≤ lw) : QV lw :=
  ⟨⟨dc + ctx.eval q.a, by omega⟩,
    FormalRV.Compile.CanonicalPreparationChart.boundedPorts lw (dc + ctx.eval q.a)
      (arity .yState) h,
    (ctx.eval q.r₀.idx, q.r₀.reg), (ctx.eval q.r₁.idx, q.r₁.reg)⟩

theorem quartV_good (ctx : VContext) (q : Quart) (h : dc + ctx.eval q.a + 1 ≤ lw) :
    (quartV dc lw ctx q h).Good dc :=
  ⟨Nat.le_add_right _ _, Fin.ext rfl⟩

/-- **A quarter, run.** -/
theorem runK_quart (ctx : VContext) (ops : List Operand) (words : List Word) (q : Quart) (u : Bool)
    (g : Step (Density lw)) (hops : vWords dc lw k ctx ops = some words)
    (h : dc + ctx.eval q.a + 1 ≤ lw)
    (h01 : ¬ (q.r₁.reg = q.r₀.reg ∧ ctx.eval q.r₁.idx = ctx.eval q.r₀.idx))
    (s : State (Density lw)) :
    runK dc lw k ctx (injectLeaves ops q.a q.r₀ q.r₁ u) g s =
      collect g (quadB.map fun o ↦ (quartV dc lw ctx q h).out (product lw words) u o s) := by
  rw [runK_inject ctx ops words q.a q.r₀ q.r₁ u g hops h h01 s, quad_eq]
  rfl

/-- An optional quarter’s outcomes. -/
def optI : Option (QV lw) → List (Option (Bool × Bool))
  | some _ => quadB.map some
  | none => [none]

/-- An optional quarter’s branch. -/
noncomputable def optOut (v : Option (QV lw)) (P : Density lw) (u : Bool)
    (o : Option (Bool × Bool)) (s : State (Density lw)) : State (Density lw) :=
  match v, o with
  | some v, some o => v.out P u o s
  | _, _ => s

/-- An optional quarter’s branches. -/
noncomputable def optB (v : Option (QV lw)) (P : Density lw) (u : Bool) (s : State (Density lw)) :
    List (State (Density lw)) :=
  (optI v).map fun o ↦ optOut v P u o s

variable (dc lw) in
/-- An optional quarter at the port and records of `q`. -/
noncomputable def optV (ctx : VContext) :
    (q : Option Quart) → (∀ q₀ ∈ q, dc + ctx.eval q₀.a + 1 ≤ lw) → Option (QV lw)
  | some q, h => some (quartV dc lw ctx q (h q rfl))
  | none, _ => none

/-- **An optional quarter, run.** -/
theorem runK_opt (ctx : VContext) (ops : List Operand) (words : List Word) (u : Bool)
    (g : Step (Density lw)) (hops : vWords dc lw k ctx ops = some words) :
    ∀ (q : Option Quart) (h : ∀ q₀ ∈ q, dc + ctx.eval q₀.a + 1 ≤ lw),
      (∀ q₀ ∈ q, ¬ (q₀.r₁.reg = q₀.r₀.reg ∧ ctx.eval q₀.r₁.idx = ctx.eval q₀.r₀.idx)) →
      ∀ s : State (Density lw), runK dc lw k ctx (optLeaves ops u q) g s =
        collect g (optB (optV dc lw ctx q h) (product lw words) u s)
  | none, _, _, s => by
      simp only [optLeaves, optV, optB, optI, List.map_cons, List.map_nil, optOut, collect_single]
      rfl
  | some q, h, h01, s => by
      simp only [optLeaves, optV, optB, optI, List.map_map]
      rw [runK_quart ctx ops words q u g hops (h q rfl) (h01 q rfl) s]
      rfl

/-- The negative quarter an absent bracket leaves, on the consumed quarter `x`. -/
def negV (x : QV lw) : Option Quart → Option (QV lw)
  | some _ => none
  | none => some x

/-- **A bracket’s negative quarter, run.** -/
theorem runK_neg (ctx : VContext) (t : LFactor) (words : List Word) (x : Quart)
    (hx : dc + ctx.eval x.a + 1 ≤ lw)
    (h01 : ¬ (x.r₁.reg = x.r₀.reg ∧ ctx.eval x.r₁.idx = ctx.eval x.r₀.idx))
    (g : Step (Density lw)) (hops : vWords dc lw k ctx [.data t] = some words) :
    ∀ (q : Option Quart) (s : State (Density lw)), runK dc lw k ctx (negLeaves t x q) g s =
      collect g (optB (negV (quartV dc lw ctx x hx) q) (product lw words) true s)
  | some _, s => by
      simp only [negLeaves, negV, optB, optI, List.map_cons, List.map_nil, optOut, collect_single]
      rfl
  | none, s => by
      simp only [negLeaves, negV, optB, optI, List.map_map]
      rw [runK_quart ctx [.data t] words x true g hops hx h01 s]
      rfl

theorem runK_append (ctx : VContext) :
    ∀ (A B : List VLeaf) (g : Step (Density lw)),
      runK dc lw k ctx (A ++ B) g = runK dc lw k ctx A (runK dc lw k ctx B g)
  | [], _, _ => rfl
  | l :: A, B, g => by
      funext s
      simp only [List.cons_append, runK, runK_append ctx A B g]

/-- A frame on the axis `P`, on a state. -/
noncomputable def frOut (P : Density lw) (s : State (Density lw)) : State (Density lw) :=
  { s with quantum := frameIf P true s.quantum }

theorem runK_frame (ctx : VContext) (ops : List Operand) (words : List Word)
    (hops : vWords dc lw k ctx ops = some words) (g : Step (Density lw)) (s : State (Density lw)) :
    runK dc lw k ctx [.frame ops] g s = g (frOut (product lw words) s) := by
  simp only [runK, vBase, frame_step ctx ops words hops, follow_single]
  rfl

/-! ## §2. The two runs -/

/-- The branches of ppmc’s `CCX` pattern: `[Q(Z_t)] Q(X_t)`, the frame `Z_t`, the `CCZ` units,
`Q(X_t) [Q(Z_t)]`, the first outcome outermost. -/
noncomputable def toffS (preV : Option (QV lw)) (x₁V : QV lw) (Us : List (TUnitV lw)) (x₂V : QV lw)
    (postV : Option (QV lw)) (Pz Px : Density lw) (s : State (Density lw)) :
    List (State (Density lw)) :=
  (optB preV Pz false s).flatMap fun s₁ ↦
    (quadB.map fun o ↦ x₁V.out Px false o s₁).flatMap fun s₂ ↦
      ((prodL (unitsL Us)).map fun bs ↦ unitsOut Us bs (frOut Pz s₂)).flatMap fun s₃ ↦
        (quadB.map fun o ↦ x₂V.out Px false o s₃).flatMap fun s₄ ↦ optB postV Pz false s₄

/-- The branches of the program `fuse-toffoli` lays out: a negative quarter for an absent
bracket, the `CCZ` units on `X_t`, a negative quarter for the other. -/
noncomputable def toffVB (n₁ : Option (QV lw)) (Us : List (TUnitV lw)) (n₂ : Option (QV lw))
    (Pz : Density lw) (s : State (Density lw)) : List (State (Density lw)) :=
  (optB n₁ Pz true s).flatMap fun s₁ ↦
    ((prodL (unitsL Us)).map fun bs ↦ unitsOut Us bs s₁).flatMap fun s₂ ↦ optB n₂ Pz true s₂

/-- **ppmc’s `CCX` pattern, run.** -/
theorem runGItems_toff (ctx : VContext) {a b t : LFactor} {pre : Option Quart} {x₁ : Quart}
    {us : List TUnit} {ns : List Quart} {x₂ : Quart} {post : Option Quart}
    {wz wx : List Word} (hwz : vWords dc lw k ctx [.data t] = some wz)
    (hwx : vWords dc lw k ctx [.data t.asX] = some wx)
    (hpre : ∀ q ∈ pre, dc + ctx.eval q.a + 1 ≤ lw) (hpost : ∀ q ∈ post, dc + ctx.eval q.a + 1 ≤ lw)
    (h₁ : dc + ctx.eval x₁.a + 1 ≤ lw) (h₂ : dc + ctx.eval x₂.a + 1 ≤ lw)
    (hpre01 : ∀ q ∈ pre, ¬ (q.r₁.reg = q.r₀.reg ∧ ctx.eval q.r₁.idx = ctx.eval q.r₀.idx))
    (hpost01 : ∀ q ∈ post, ¬ (q.r₁.reg = q.r₀.reg ∧ ctx.eval q.r₁.idx = ctx.eval q.r₀.idx))
    (h₁01 : ¬ (x₁.r₁.reg = x₁.r₀.reg ∧ ctx.eval x₁.r₁.idx = ctx.eval x₁.r₀.idx))
    (h₂01 : ¬ (x₂.r₁.reg = x₂.r₀.reg ∧ ctx.eval x₂.r₁.idx = ctx.eval x₂.r₀.idx))
    (Us : List (TUnitV lw))
    (hccz : ∀ rest s, runGItems dc lw k ctx (cczGItems a b t us ns ++ rest) s =
      collect (runGItems dc lw k ctx rest) ((prodL (unitsL Us)).map fun bs ↦ unitsOut Us bs s))
    (s : State (Density lw)) :
    runGItems dc lw k ctx (toffGItems a b t pre x₁ us ns x₂ post) s =
      .ok (toffS (optV dc lw ctx pre hpre) (quartV dc lw ctx x₁ h₁) Us (quartV dc lw ctx x₂ h₂)
        (optV dc lw ctx post hpost) (product lw wz) (product lw wx) s) := by
  have hL2 : ∀ s₄, runGItems dc lw k ctx
      ((injectLeaves [.data t.asX] x₂.a x₂.r₀ x₂.r₁ false ++ optLeaves [.data t] false post).map
        GItem.leaf) s₄ =
      .ok ((quadB.map fun o ↦ (quartV dc lw ctx x₂ h₂).out (product lw wx) false o s₄).flatMap
        fun s₅ ↦ optB (optV dc lw ctx post hpost) (product lw wz) false s₅) := by
    intro s₄
    have e := runGItems_leaves (dc := dc) (lw := lw) (k := k) ctx
      (injectLeaves [.data t.asX] x₂.a x₂.r₀ x₂.r₁ false ++ optLeaves [.data t] false post) []
    rw [List.append_nil] at e
    rw [e, runK_append, runK_quart ctx _ wx x₂ false _ hwx h₂ h₂01 s₄]
    refine collect_map_ok _ _ (fun s₅ ↦ ?_) _
    rw [runK_opt ctx [.data t] wz false _ hwz post hpost hpost01 s₅]
    exact collect_pureStep _
  have hC : ∀ s₃, runGItems dc lw k ctx (cczGItems a b t us ns ++
      (injectLeaves [.data t.asX] x₂.a x₂.r₀ x₂.r₁ false ++ optLeaves [.data t] false post).map
        GItem.leaf) s₃ =
      .ok (((prodL (unitsL Us)).map fun bs ↦ unitsOut Us bs s₃).flatMap fun s₄ ↦
        (quadB.map fun o ↦ (quartV dc lw ctx x₂ h₂).out (product lw wx) false o s₄).flatMap
          fun s₅ ↦ optB (optV dc lw ctx post hpost) (product lw wz) false s₅) := by
    intro s₃
    rw [hccz]
    exact collect_map_ok _ _ hL2 _
  rw [toffGItems, List.append_assoc, runGItems_leaves, runK_append, runK_append,
    runK_opt ctx [.data t] wz false _ hwz pre hpre hpre01 s]
  refine collect_map_ok _ _ (fun s₁ ↦ ?_) _
  rw [runK_quart ctx _ wx x₁ false _ hwx h₁ h₁01 s₁]
  refine collect_map_ok _ _ (fun s₂ ↦ ?_) _
  rw [runK_frame ctx [.data t] wz hwz _ s₂, hC]

theorem vevalBody_leavesV_base (vcall : VCallAlgebra (Density lw)) (ctx : VContext) :
    ∀ (A rest : List VLeaf), (∀ l ∈ A, ∀ s, vLeaf dc lw k ctx l s = vBase dc lw k ctx l s) →
      vevalBody (vLeaf dc lw k) vcall ctx (leavesV (A ++ rest)) =
        runK dc lw k ctx A (vevalBody (vLeaf dc lw k) vcall ctx (leavesV rest))
  | [], _, _ => rfl
  | l :: A, rest, h => by
      funext s
      simp only [List.cons_append, leavesV, vevalBody, runK]
      rw [h l (List.mem_cons_self ..) s,
        vevalBody_leavesV_base vcall ctx A rest (fun l₂ hl₂ ↦ h l₂ (List.mem_cons_of_mem _ hl₂))]

theorem injectLeaves_base (ctx : VContext) (ops : List Operand) (a : GExpr) (ra rb : CSite)
    (u : Bool) : ∀ l ∈ injectLeaves ops a ra rb u, ∀ s,
      vLeaf dc lw k ctx l s = vBase dc lw k ctx l s := by
  intro l hl s
  have key : ∀ l ∈ ([VLeaf.prepare .yState a, .measure (ops ++ [.port a .z]) ra,
      .measure [.port a .x] rb, .condFrame ra ops, .condFrame rb ops, .frame ops] : List VLeaf),
      vLeaf dc lw k ctx l s = vBase dc lw k ctx l s := by
    intro l₂ hl₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl₂
    rcases hl₂ with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  apply key
  cases u <;> simp [injectLeaves] at hl ⊢ <;> tauto

theorem negLeaves_base (ctx : VContext) (t : LFactor) (x : Quart) :
    ∀ (q : Option Quart), ∀ l ∈ negLeaves t x q, ∀ s,
      vLeaf dc lw k ctx l s = vBase dc lw k ctx l s
  | some _ => by simp [negLeaves]
  | none => injectLeaves_base ctx _ _ _ _ _

/-- **The program `fuse-toffoli` lays out, run.** -/
theorem vevalBody_toffV (vcall : VCallAlgebra (Density lw)) (ctx : VContext) {a b t : LFactor}
    {pre : Option Quart} {x₁ : Quart} {us : List TUnit} {ns : List Quart} {x₂ : Quart}
    {post : Option Quart} {wz : List Word} (hwz : vWords dc lw k ctx [.data t] = some wz)
    (h₁ : dc + ctx.eval x₁.a + 1 ≤ lw) (h₂ : dc + ctx.eval x₂.a + 1 ≤ lw)
    (h₁01 : ¬ (x₁.r₁.reg = x₁.r₀.reg ∧ ctx.eval x₁.r₁.idx = ctx.eval x₁.r₀.idx))
    (h₂01 : ¬ (x₂.r₁.reg = x₂.r₀.reg ∧ ctx.eval x₂.r₁.idx = ctx.eval x₂.r₀.idx))
    (Us : List (TUnitV lw))
    (hccz : ∀ rest s, runGItems dc lw k ctx (cczGItems a b t.asX us ns ++ rest) s =
      collect (runGItems dc lw k ctx rest) ((prodL (unitsL Us)).map fun bs ↦ unitsOut Us bs s))
    (s : State (Density lw)) :
    vevalBody (vLeaf dc lw k) vcall ctx (toffV a b t pre x₁ us ns x₂ post) s =
      .ok (toffVB (negV (quartV dc lw ctx x₁ h₁) pre) Us (negV (quartV dc lw ctx x₂ h₂) post)
        (product lw wz) s) := by
  have hN2 : ∀ s₂, vevalBody (vLeaf dc lw k) vcall ctx (leavesV (negLeaves t x₂ post)) s₂ =
      .ok (optB (negV (quartV dc lw ctx x₂ h₂) post) (product lw wz) true s₂) := by
    intro s₂
    have e := vevalBody_leavesV_base (dc := dc) (k := k) vcall ctx (negLeaves t x₂ post) []
      (negLeaves_base (dc := dc) (lw := lw) (k := k) ctx t x₂ post)
    rw [List.append_nil] at e
    rw [e]
    rw [runK_neg ctx t wz x₂ h₂ h₂01 _ hwz post s₂]
    exact collect_pureStep _
  have hC : ∀ s₁, vevalBody (vLeaf dc lw k) vcall ctx
      (leavesV (.ccz a b t.asX us ns :: negLeaves t x₂ post)) s₁ =
      .ok (((prodL (unitsL Us)).map fun bs ↦ unitsOut Us bs s₁).flatMap fun s₂ ↦
        optB (negV (quartV dc lw ctx x₂ h₂) post) (product lw wz) true s₂) := by
    intro s₁
    have e := hccz [] s₁
    rw [List.append_nil] at e
    simp only [leavesV, vevalBody]
    show follow (runGItems dc lw k ctx (cczGItems a b t.asX us ns) s₁) _ = _
    rw [e, runGItems, collect_pureStep, follow_ok_eq]
    exact collect_map_ok _ _ hN2 _
  rw [toffV, toffVLeaves, List.append_assoc, List.singleton_append,
    vevalBody_leavesV_base vcall ctx _ _ (negLeaves_base (dc := dc) (lw := lw) (k := k) ctx t x₁ pre),
    runK_neg ctx t wz x₁ h₁ h₁01 _ hwz pre s]
  exact collect_map_ok _ _ hC _

/-! ## §3. The branches, viewed -/

/-- A weighted conjugation. -/
noncomputable def wcj (c : ℂ) (O X : Density lw) : Density lw := c • (O * X * Oᴴ)

theorem wcj_wcj (c c₂ : ℂ) (O O₂ X : Density lw) : wcj c O (wcj c₂ O₂ X) = wcj (c * c₂) (O * O₂) X := by
  simp only [wcj, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

/-- An optional quarter’s ports, weight and operator. -/
def optP : Option (QV lw) → List (Fin lw)
  | some v => [v.y]
  | none => []

noncomputable def optW : Option (QV lw) → ℂ
  | some _ => 1 / 4
  | none => 1

noncomputable def optQ (v : Option (QV lw)) (P : Density lw) (u : Bool) : Density lw :=
  match v with
  | some _ => injQ P u
  | none => 1

theorem killSrcs_nil (ω : Wiring lw lw) : ω.killSrcs [] = ω := rfl

/-- **An optional quarter under the branch relation**: its port killed, each branch cleans to
the view of `w · Q R Q†`. -/
theorem opt_view {P : Density lw} (hP : P * P = 1) (hPh : Pᴴ = P) {words : List Word}
    (hPw : P = product lw words) (hdw : DataWords dc lw words) (u : Bool) :
    ∀ (v : Option (QV lw)), (∀ x ∈ v, x.Good dc) → ∀ {ω : Wiring lw lw}, DataFixed dc ω →
      ∀ {s : State (Density lw)} {R : Density lw}, ω.clean s.quantum = ω.view R →
      ∀ o ∈ optI v, (ω.killSrcs (optP v)).clean (optOut v P u o s).quantum =
        (ω.killSrcs (optP v)).view (wcj (optW v) (optQ v P u) R)
  | none, _, ω, _, s, R, hq, o, ho => by
      simp only [optI, List.mem_singleton] at ho
      subst ho
      simp only [optP, killSrcs_nil, optOut, optW, optQ, wcj, one_smul, Matrix.one_mul,
        Matrix.conjTranspose_one, Matrix.mul_one]
      exact hq
  | some x, hx, ω, hfix, s, R, hq, o, ho => by
      simp only [optI, List.mem_map] at ho
      obtain ⟨o₁, -, rfl⟩ := ho
      have hG := hx x rfl
      have hy : OffWire lw x.y P := by rw [hPw]; exact offWire_product_port hdw hG.y
      have hl : (ω.killSrcs [x.y]).Lifts P P := by
        rw [hPw]; exact (hfix.kill1 hG.y).lifts hdw
      have hlift : (ω.killSrcs [x.y]).Lifts (injQ P u) (injQ P u) :=
        (ω.killSrcs [x.y]).lifts_add (lifts_eigP hl)
          ((ω.killSrcs [x.y]).lifts_smul _ (lifts_eigM hl))
      have hd : ∀ w, ¬ ω.Live w → OffWire lw w P := by rw [hPw]; exact hfix.dead hdw
      simp only [optP, optOut, optW, optQ, QV.out, wcj]
      exact inj_view hP hPh hy x.W hG.W u x.ra x.rb hd hlift hq o₁.1 o₁.2

/-- **A frame under the branch relation.** -/
theorem frOut_view {P : Density lw} {words : List Word} (hPw : P = product lw words)
    (hdw : DataWords dc lw words) {ω : Wiring lw lw} (hfix : DataFixed dc ω)
    {s : State (Density lw)} {R : Density lw} (hq : ω.clean s.quantum = ω.view R) :
    ω.clean (frOut P s).quantum = ω.view (wcj 1 P R) := by
  have hd : ∀ w, ¬ ω.Live w → OffWire lw w P := by rw [hPw]; exact hfix.dead hdw
  have hl : ω.Lifts P P := by rw [hPw]; exact hfix.lifts hdw
  simp only [frOut, frameIf, if_true, wcj, one_smul]
  rw [ω.clean_conj hd (fun w hw ↦ (hd w hw).conjTranspose), hq,
    ω.lifts_conj hl (ω.lifts_conjTranspose hl)]

/-- An index of ppmc’s `CCX` pattern’s branches: the outcomes of `[Q(Z_t)]`, `Q(X_t)`, the
`CCZ` units, `Q(X_t)`, `[Q(Z_t)]`. -/
abbrev SIdx := Option (Bool × Bool) × (Bool × Bool) × List TBits × (Bool × Bool) ×
  Option (Bool × Bool)

/-- The pattern’s branch at an index. -/
noncomputable def fS (preV : Option (QV lw)) (x₁V : QV lw) (Us : List (TUnitV lw)) (x₂V : QV lw)
    (postV : Option (QV lw)) (Pz Px : Density lw) (s : State (Density lw)) (i : SIdx) :
    State (Density lw) :=
  optOut postV Pz false i.2.2.2.2 (x₂V.out Px false i.2.2.2.1
    (unitsOut Us i.2.2.1 (frOut Pz (x₁V.out Px false i.2.1 (optOut preV Pz false i.1 s)))))

/-- The pattern’s indices, in the order of its run. -/
def sIdx (preV : Option (QV lw)) (Us : List (TUnitV lw)) (postV : Option (QV lw)) : List SIdx :=
  (optI preV).flatMap fun o₀ ↦ quadB.flatMap fun o₁ ↦ (prodL (unitsL Us)).flatMap fun m ↦
    quadB.flatMap fun o₂ ↦ (optI postV).map fun o₃ ↦ (o₀, o₁, m, o₂, o₃)

theorem toffS_eq (preV : Option (QV lw)) (x₁V : QV lw) (Us : List (TUnitV lw)) (x₂V : QV lw)
    (postV : Option (QV lw)) (Pz Px : Density lw) (s : State (Density lw)) :
    toffS preV x₁V Us x₂V postV Pz Px s =
      (sIdx preV Us postV).map (fS preV x₁V Us x₂V postV Pz Px s) := by
  simp only [toffS, sIdx, optB, List.flatMap_map, List.map_flatMap, List.map_map]
  rfl

/-- An index of the laid-out program’s branches: the outcomes of the first negative quarter,
the `CCZ` units, the second. -/
abbrev VIdx := Option (Bool × Bool) × List TBits × Option (Bool × Bool)

noncomputable def fV (n₁ : Option (QV lw)) (Us : List (TUnitV lw)) (n₂ : Option (QV lw))
    (Pz : Density lw) (s : State (Density lw)) (j : VIdx) : State (Density lw) :=
  optOut n₂ Pz true j.2.2 (unitsOut Us j.2.1 (optOut n₁ Pz true j.1 s))

def vIdx (n₁ : Option (QV lw)) (Us : List (TUnitV lw)) (n₂ : Option (QV lw)) : List VIdx :=
  (optI n₁).flatMap fun o₁ ↦ (prodL (unitsL Us)).flatMap fun m ↦ (optI n₂).map fun o₂ ↦ (o₁, m, o₂)

theorem toffVB_eq (n₁ : Option (QV lw)) (Us : List (TUnitV lw)) (n₂ : Option (QV lw))
    (Pz : Density lw) (s : State (Density lw)) :
    toffVB n₁ Us n₂ Pz s = (vIdx n₁ Us n₂).map (fV n₁ Us n₂ Pz s) := by
  simp only [toffVB, vIdx, optB, List.flatMap_map, List.map_flatMap, List.map_map]
  rfl

theorem optP_ge {v : Option (QV lw)} (hv : ∀ x ∈ v, x.Good dc) : ∀ y ∈ optP v, dc ≤ y.val := by
  cases v with
  | none => simp [optP]
  | some x =>
      intro y hy
      simp only [optP, List.mem_singleton] at hy
      subst hy
      exact (hv x rfl).y

theorem unitsPorts_ge {Us : List (TUnitV lw)} (hG : ∀ U ∈ Us, U.Good dc) :
    ∀ y ∈ unitsPorts Us, dc ≤ y.val := by
  intro y hy
  obtain ⟨U, hU, hyU⟩ := mem_unitsPorts hy
  have hGU := hG U hU
  simp only [TUnitV.ports, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hyU
  rcases hyU with hyU | rfl | rfl
  · revert hyU
    cases htn : U.tn with
    | none => simp
    | some t =>
        intro hyU
        simp only [List.mem_singleton] at hyU
        rw [hyU]
        exact (hGU.tn t (by rw [htn]; rfl)).1
  · exact hGU.yq
  · exact hGU.y

/-- **The pattern’s branches under the branch relation**: each, its ports killed, is the view of
`w · U R U†`. -/
theorem fS_view {Pz Px : Density lw} {wz wx : List Word} (hPz : Pz = product lw wz)
    (hPx : Px = product lw wx) (hdz : DataWords dc lw wz) (hdx : DataWords dc lw wx)
    (hzz : Pz * Pz = 1) (hzh : Pzᴴ = Pz) (hxx : Px * Px = 1) (hxh : Pxᴴ = Px)
    {preV postV : Option (QV lw)} {x₁V x₂V : QV lw} (hpre : ∀ x ∈ preV, x.Good dc)
    (hpost : ∀ x ∈ postV, x.Good dc) (h₁ : x₁V.Good dc) (h₂ : x₂V.Good dc)
    {Us : List (TUnitV lw)} (hG : ∀ U ∈ Us, U.Good dc) {ω : Wiring lw lw} (hfix : DataFixed dc ω)
    {s : State (Density lw)} {R : Density lw} (hq : ω.clean s.quantum = ω.view R) (i : SIdx)
    (hi : i ∈ sIdx preV Us postV) :
    (((((ω.killSrcs (optP preV)).killSrcs [x₁V.y]).killSrcs (unitsPorts Us)).killSrcs
        [x₂V.y]).killSrcs (optP postV)).clean (fS preV x₁V Us x₂V postV Pz Px s i).quantum =
      (((((ω.killSrcs (optP preV)).killSrcs [x₁V.y]).killSrcs (unitsPorts Us)).killSrcs
        [x₂V.y]).killSrcs (optP postV)).view (wcj (optW postV * (1 / 4 * (unitsWt Us i.2.2.1 *
          (1 * (1 / 4 * optW preV)))))
          (optQ postV Pz false * (injQ Px false * (unitsQ Us * (Pz * (injQ Px false *
            optQ preV Pz false))))) R) := by
  obtain ⟨o₀, o₁, m, o₂, o₃⟩ := i
  simp only [sIdx, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hi
  obtain ⟨p₀, h0, p₁, -, m₁, hm, p₂, -, p₃, h3, rfl, rfl, rfl, rfl, rfl⟩ := hi
  have hfix0 := hfix.killSrcs (optP_ge hpre)
  have e0 := opt_view hzz hzh hPz hdz false preV hpre hfix hq p₀ h0
  have hx₁ : ∀ x ∈ some x₁V, x.Good dc := fun x hx ↦ by cases hx; exact h₁
  have hx₂ : ∀ x ∈ some x₂V, x.Good dc := fun x hx ↦ by cases hx; exact h₂
  have e1 := opt_view hxx hxh hPx hdx false (some x₁V) hx₁ hfix0 e0 (some p₁)
    (List.mem_map.mpr ⟨p₁, by rcases p₁ with ⟨_ | _, _ | _⟩ <;> decide, rfl⟩)
  have hfix1 := hfix0.killSrcs (optP_ge hx₁)
  have e2 := frOut_view hPz hdz hfix1 e1
  have hlen : m₁.length = Us.length := by
    rw [mem_prodL_length _ _ hm, unitsL, List.length_map]
  have e3 : (((ω.killSrcs (optP preV)).killSrcs [x₁V.y]).killSrcs (unitsPorts Us)).clean
      (unitsOut Us m₁ (frOut Pz (optOut (some x₁V) Px false (some p₁)
        (optOut preV Pz false p₀ s)))).quantum =
      (((ω.killSrcs (optP preV)).killSrcs [x₁V.y]).killSrcs (unitsPorts Us)).view
        (wcj (unitsWt Us m₁) (unitsQ Us) (wcj 1 Pz (wcj (optW (some x₁V)) (optQ (some x₁V) Px false)
          (wcj (optW preV) (optQ preV Pz false) R)))) :=
    units_view Us hG _ _ _ hfix1 e2 m₁ hlen
  have hfix3 := hfix1.killSrcs (unitsPorts_ge hG)
  have e4 := opt_view hxx hxh hPx hdx false (some x₂V) hx₂ hfix3 e3 (some p₂)
    (List.mem_map.mpr ⟨p₂, by rcases p₂ with ⟨_ | _, _ | _⟩ <;> decide, rfl⟩)
  have hfix4 := hfix3.killSrcs (optP_ge hx₂)
  have e5 := opt_view hzz hzh hPz hdz false postV hpost hfix4 e4 p₃ h3
  simp only [wcj_wcj] at e5
  exact e5

/-- **The program’s branches under the branch relation.** -/
theorem fV_view {Pz : Density lw} {wz : List Word} (hPz : Pz = product lw wz)
    (hdz : DataWords dc lw wz) (hzz : Pz * Pz = 1) (hzh : Pzᴴ = Pz)
    {n₁ n₂ : Option (QV lw)} (hn₁ : ∀ x ∈ n₁, x.Good dc) (hn₂ : ∀ x ∈ n₂, x.Good dc)
    {Us : List (TUnitV lw)} (hG : ∀ U ∈ Us, U.Good dc) {ω : Wiring lw lw} (hfix : DataFixed dc ω)
    {s : State (Density lw)} {R : Density lw} (hq : ω.clean s.quantum = ω.view R) (j : VIdx)
    (hj : j ∈ vIdx n₁ Us n₂) :
    (((ω.killSrcs (optP n₁)).killSrcs (unitsPorts Us)).killSrcs (optP n₂)).clean
        (fV n₁ Us n₂ Pz s j).quantum =
      (((ω.killSrcs (optP n₁)).killSrcs (unitsPorts Us)).killSrcs (optP n₂)).view
        (wcj (optW n₂ * (unitsWt Us j.2.1 * optW n₁))
          (optQ n₂ Pz true * (unitsQ Us * optQ n₁ Pz true)) R) := by
  obtain ⟨o₁, m, o₂⟩ := j
  simp only [vIdx, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hj
  obtain ⟨p₁, h1, m₁, hm, p₂, h2, rfl, rfl, rfl⟩ := hj
  have hfix0 := hfix.killSrcs (optP_ge hn₁)
  have e0 := opt_view hzz hzh hPz hdz true n₁ hn₁ hfix hq p₁ h1
  have hlen : m₁.length = Us.length := by
    rw [mem_prodL_length _ _ hm, unitsL, List.length_map]
  have e1 : ((ω.killSrcs (optP n₁)).killSrcs (unitsPorts Us)).clean
      (unitsOut Us m₁ (optOut n₁ Pz true p₁ s)).quantum =
      ((ω.killSrcs (optP n₁)).killSrcs (unitsPorts Us)).view
        (wcj (unitsWt Us m₁) (unitsQ Us) (wcj (optW n₁) (optQ n₁ Pz true) R)) :=
    units_view Us hG _ _ _ hfix0 e0 m₁ hlen
  have hfix1 := hfix0.killSrcs (unitsPorts_ge hG)
  have e2 := opt_view hzz hzh hPz hdz true n₂ hn₂ hfix1 e1 p₂ h2
  simp only [wcj_wcj] at e2
  exact e2

/-! ## §4. The two sides compared -/

theorem clean_id (ρ : Density lw) : (Wiring.id lw).clean ρ = ρ := by
  have h : (List.finRange lw).filter (fun w ↦ !decide ((Wiring.id lw).Live w)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro w _
    simp [Wiring.Live, Wiring.id]
  simp only [Wiring.clean, h]
  rfl

theorem id_fixed : DataFixed dc (Wiring.id lw) := fun _ _ _ ↦ rfl

theorem killSrcs_killSrcs (ω : Wiring lw lw) (A B : List (Fin lw)) :
    (ω.killSrcs A).killSrcs B = ω.killSrcs (B ++ A) := by
  simp only [Wiring.killSrcs, List.foldr_append]

/-- Through the identity wiring with some carriers killed, cleaning and viewing are resetting. -/
theorem id_killed_clean (ws : List (Fin lw)) (ρ : Density lw) :
    ((Wiring.id lw).killSrcs ws).clean ρ = resets lw ws ρ := by
  rw [Wiring.clean_killSrcs, clean_id]

theorem id_killed_view (ws : List (Fin lw)) (R : Density lw) :
    ((Wiring.id lw).killSrcs ws).view R = resets lw ws R := by
  rw [← Wiring.resets_view, Wiring.id_view]

theorem resets_absorb {l l₂ : List (Fin lw)} (h : ∀ w ∈ l₂, w ∈ l) (ρ : Density lw) :
    resets lw l (resets lw l₂ ρ) = resets lw l ρ := by
  rw [← resets_append]
  exact resets_congr (fun w ↦ ⟨fun hw ↦ (List.mem_append.mp hw).elim id (h w),
    fun hw ↦ List.mem_append_left _ hw⟩) ρ

/-- **Two runs with the same operator, compared**: branches of both, their ports reset, are
multiples of `U ρ U†`, the ratio of their weights. -/
theorem resets_compare {PS PV : List (Fin lw)} {X Y : Density lw} {US UV : Density lw}
    {wS wV c r : ℂ} {ρ : Density lw}
    (hS : resets lw PS X = resets lw PS (wcj wS US ρ)) (hV : resets lw PV Y = resets lw PV (wcj wV UV ρ))
    (hU : US = c • UV) (hc : c * star c = 1) (hw : wS = r * wV) :
    resets lw (PS ++ PV) X = r • resets lw (PS ++ PV) Y := by
  have hSS : resets lw (PS ++ PV) X = resets lw (PS ++ PV) (wcj wS US ρ) := by
    rw [← resets_absorb (l := PS ++ PV) (l₂ := PS) (fun w hw ↦ List.mem_append_left _ hw) X, hS,
      resets_absorb (fun w hw ↦ List.mem_append_left _ hw)]
  have hVV : resets lw (PS ++ PV) Y = resets lw (PS ++ PV) (wcj wV UV ρ) := by
    rw [← resets_absorb (l := PS ++ PV) (l₂ := PV) (fun w hw ↦ List.mem_append_right _ hw) Y, hV,
      resets_absorb (fun w hw ↦ List.mem_append_right _ hw)]
  have hcj : wcj wS US ρ = r • wcj wV UV ρ := by
    simp only [wcj, hU, hw, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, smul_smul]
    congr 1
    rw [mul_comm (star c) c, hc, mul_one]
  rw [hSS, hVV, hcj, resets_smul]

/-- An optional quarter on the target’s `Z`, present when `b`. -/
noncomputable def optQb : Bool → Density lw → Bool → Density lw
  | true, P, u => injQ P u
  | false, _, _ => 1

theorem optQ_optV (ctx : VContext) (P : Density lw) (u : Bool) :
    ∀ (q : Option Quart) (h : ∀ q₀ ∈ q, dc + ctx.eval q₀.a + 1 ≤ lw),
      optQ (optV dc lw ctx q h) P u = optQb q.isSome P u
  | some _, _ => rfl
  | none, _ => rfl

theorem optQ_negV (x : QV lw) (P : Density lw) (u : Bool) :
    ∀ q : Option Quart, optQ (negV x q) P u = optQb (!q.isSome) P u
  | some _ => rfl
  | none => rfl

theorem optW_optV (ctx : VContext) :
    ∀ (q : Option Quart) (h : ∀ q₀ ∈ q, dc + ctx.eval q₀.a + 1 ≤ lw),
      optW (optV dc lw ctx q h) = if q.isSome then 1 / 4 else 1
  | some _, _ => rfl
  | none, _ => rfl

theorem optW_negV (x : QV lw) : ∀ q : Option Quart,
    optW (negV x q) = if q.isSome then 1 else 1 / 4
  | some _ => rfl
  | none => rfl

theorem qm_inv₂ : qm (FormalRV.BQCode.Pauli.Z).toMatrix true *
    qm (FormalRV.BQCode.Pauli.Z).toMatrix false = 1 := by
  rw [pauliZ_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [qm, injPhase, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

theorem injQ_inv₂ (w : Fin lw) : injQ (zW w) true * injQ (zW w) false = 1 := by
  rw [injQ_qm, injQ_qm, wireOp_mul_same, qm_inv₂, wireOp_one]

/-- **The pattern’s operator is the program’s**, up to the phase `i`, for every pair of
brackets: present ones cancel the program’s negative quarters. -/
theorem toff_ops {ya yb yt : Fin lw} (hab : ya ≠ yb) (hat : ya ≠ yt) (hbt : yb ≠ yt)
    (p q : Bool) :
    optQb q (zW yt) false * (injQ (wireOp lw yt (FormalRV.BQCode.Pauli.X).toMatrix) false *
      (ccz3 (zW ya) (zW yb) (zW yt) * (zW yt *
        (injQ (wireOp lw yt (FormalRV.BQCode.Pauli.X).toMatrix) false * optQb p (zW yt) false)))) =
      Complex.I • (optQb (!q) (zW yt) true *
        (ccz3 (zW ya) (zW yb) (wireOp lw yt (FormalRV.BQCode.Pauli.X).toMatrix) *
          optQb (!p) (zW yt) true)) := by
  have key := quarter_ccz hab hat hbt
  have e : ∀ M : Density lw, injQ (wireOp lw yt (FormalRV.BQCode.Pauli.X).toMatrix) false *
      (ccz3 (zW ya) (zW yb) (zW yt) * (zW yt *
        (injQ (wireOp lw yt (FormalRV.BQCode.Pauli.X).toMatrix) false * M))) =
      (Complex.I • (injQ (zW yt) true *
        ccz3 (zW ya) (zW yb) (wireOp lw yt (FormalRV.BQCode.Pauli.X).toMatrix) *
          injQ (zW yt) true)) * M := by
    intro M
    rw [← key]
    simp only [Matrix.mul_assoc]
  rw [e]
  have hi1 := injQ_inv yt
  have hi2 := injQ_inv₂ yt
  cases p <;> cases q
  · simp only [optQb, Bool.not_false, ↓reduceIte, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  · simp only [optQb, Bool.not_false, Bool.not_true, ↓reduceIte, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (injQ (zW yt) false), hi1, Matrix.one_mul]
  · simp only [optQb, Bool.not_false, Bool.not_true, ↓reduceIte, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    rw [hi2, Matrix.mul_one]
  · simp only [optQb, Bool.not_true, ↓reduceIte, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (injQ (zW yt) false), hi1, Matrix.one_mul, hi2, Matrix.mul_one]

/-! ## §5. Records -/

/-- An optional quarter’s record cells. -/
def optC : Option (QV lw) → List (Nat × CReg)
  | some v => [v.ra, v.rb]
  | none => []

theorem optOut_records (P : Density lw) (u : Bool) (s : State (Density lw)) (reg : CReg)
    (n : Nat) : ∀ (v : Option (QV lw)) (o : Option (Bool × Bool)), (n, reg) ∉ optC v →
      (optOut v P u o s).records reg n = s.records reg n
  | none, _, _ => rfl
  | some _, none, _ => rfl
  | some x, some o, h => by
      simp only [optC, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
      exact injOut_records _ _ _ _ _ _ _ _ _ _ _ ⟨h.1, h.2⟩

theorem frOut_records (P : Density lw) (s : State (Density lw)) (reg : CReg) (n : Nat) :
    (frOut P s).records reg n = s.records reg n := rfl

/-- A pattern branch keeps the records off the pattern’s cells. -/
theorem fS_records (preV : Option (QV lw)) (x₁V : QV lw) (Us : List (TUnitV lw)) (x₂V : QV lw)
    (postV : Option (QV lw)) (Pz Px : Density lw) (s : State (Density lw)) (i : SIdx)
    (reg : CReg) (n : Nat)
    (h : (n, reg) ∉ optC preV ∧ (n, reg) ≠ x₁V.ra ∧ (n, reg) ≠ x₁V.rb ∧
      (∀ U ∈ Us, (n, reg) ∉ U.cells) ∧ (n, reg) ≠ x₂V.ra ∧ (n, reg) ≠ x₂V.rb ∧
      (n, reg) ∉ optC postV) :
    (fS preV x₁V Us x₂V postV Pz Px s i).records reg n = s.records reg n := by
  obtain ⟨h0, h1a, h1b, hU, h2a, h2b, h3⟩ := h
  simp only [fS]
  rw [optOut_records _ _ _ _ _ _ _ h3, QV.out, injOut_records _ _ _ _ _ _ _ _ _ _ _ ⟨h2a, h2b⟩,
    units_records _ _ _ _ _ hU, frOut_records, QV.out,
    injOut_records _ _ _ _ _ _ _ _ _ _ _ ⟨h1a, h1b⟩, optOut_records _ _ _ _ _ _ _ h0]

/-- A program branch keeps the records off its cells. -/
theorem fV_records (n₁ : Option (QV lw)) (Us : List (TUnitV lw)) (n₂ : Option (QV lw))
    (Pz : Density lw) (s : State (Density lw)) (j : VIdx) (reg : CReg) (n : Nat)
    (h : (n, reg) ∉ optC n₁ ∧ (∀ U ∈ Us, (n, reg) ∉ U.cells) ∧ (n, reg) ∉ optC n₂) :
    (fV n₁ Us n₂ Pz s j).records reg n = s.records reg n := by
  obtain ⟨h1, hU, h2⟩ := h
  simp only [fV]
  rw [optOut_records _ _ _ _ _ _ _ h2, units_records _ _ _ _ _ hU,
    optOut_records _ _ _ _ _ _ _ h1]

end FormalRV.Compile.Passes.Fusion
