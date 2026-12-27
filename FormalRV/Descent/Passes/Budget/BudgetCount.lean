import FormalRV.Descent.Passes.Ground.GroundBudget

/-!
# The synthesis budget, by counting requests

`reqCount` counts the synthesis requests of a ground program, the nodes `budget` charges.
`budget_le_count`: when every request's `eps` is at most `δ`, the budget is at most
`δ · reqCount`.  Instantiation writes every request's depth as a literal (`inst_reqLit`), so a
policy whose `eps` is bounded on literal requests bounds the whole budget.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM

/-- The synthesis requests of a ground instruction, counted as `budget` charges them. -/
def reqCount : QParamPPMAST → Nat
  | .ppmRot .. => 1
  | .app a b => reqCount a + reqCount b
  | .cond _ b => reqCount b
  | .condNot _ b => reqCount b
  | .embed _ b => reqCount b
  | _ => 0

/-- Every request has a literal depth. -/
def reqLit : QParamPPMAST → Bool
  | .ppmRot _ _ (.lit _) _ _ _ _ _ => true
  | .ppmRot .. => false
  | .app a b => reqLit a && reqLit b
  | .cond _ b => reqLit b
  | .condNot _ b => reqLit b
  | .embed _ b => reqLit b
  | _ => true

def countAll (G : List QParamPPMAST) : Nat := (G.map reqCount).sum

theorem reqBudget_le_count (eps : Synthesis.Request → ℝ) {δ : ℝ}
    (h : ∀ q : Synthesis.Request, (∃ e, q.exp = .lit e) → eps q ≤ δ) (hδ : 0 ≤ δ) :
    ∀ x : QParamPPMAST, reqLit x = true → reqBudget eps x ≤ δ * reqCount x
  | .ppmRot neg P e m al ah cl ch, hx => by
      cases e with
      | lit k =>
        simp only [reqBudget, reqCount, Nat.cast_one, mul_one]
        exact h _ ⟨k, rfl⟩
      | _ => simp [reqLit] at hx
  | .app a b, hx => by
      simp only [reqLit, Bool.and_eq_true] at hx
      simp only [reqBudget, reqCount, Nat.cast_add, mul_add]
      exact add_le_add (reqBudget_le_count eps h hδ a hx.1) (reqBudget_le_count eps h hδ b hx.2)
  | .cond _ b, hx => by
      simp only [reqLit] at hx
      simpa [reqBudget, reqCount] using! reqBudget_le_count eps h hδ b hx
  | .condNot _ b, hx => by
      simp only [reqLit] at hx
      simpa [reqBudget, reqCount] using! reqBudget_le_count eps h hδ b hx
  | .embed _ b, hx => by
      simp only [reqLit] at hx
      simpa [reqBudget, reqCount] using! reqBudget_le_count eps h hδ b hx
  | .nop, _ | .gate _, _ | .rot _, _ | .meas _ _, _ | .measP _ _, _ | .frameP _, _
  | .frameC _, _ | .prepMagic _ _, _ | .ite _ _ _, _ | .forRange _ _ _ _, _
  | .forRangeH _ _ _ _, _ | .forRangeDown _ _ _, _ | .call _ _ _, _
  | .parityC _ _ _ _ _, _ | .prepAutoCcz _, _ => by
      simp [reqBudget, reqCount]

/-- **The budget is at most `δ` per request.** -/
theorem budget_le_count (eps : Synthesis.Request → ℝ) {δ : ℝ}
    (h : ∀ q : Synthesis.Request, (∃ e, q.exp = .lit e) → eps q ≤ δ) (hδ : 0 ≤ δ) :
    ∀ G : List QParamPPMAST, (∀ x ∈ G, reqLit x = true) → budget eps G ≤ δ * countAll G
  | [], _ => by simp [budget, countAll]
  | x :: G, hG => by
      have h1 := reqBudget_le_count eps h hδ x (hG x (by simp))
      have h2 := budget_le_count eps h hδ G (fun y hy ↦ hG y (by simp [hy]))
      simp only [budget, countAll, List.map_cons, List.sum_cons, Nat.cast_add, mul_add] at h1 h2 ⊢
      linarith

theorem reqLit_seqAll : ∀ L : List QParamPPMAST, (∀ x ∈ L, reqLit x = true) →
    reqLit (QParamPPMAST.seqAll L) = true
  | [], _ => rfl
  | [x], h => by simpa [QParamPPMAST.seqAll] using! h x (by simp)
  | x :: y :: L, h => by
      have := reqLit_seqAll (y :: L) (fun z hz ↦ h z (by simp [hz]))
      simp only [QParamPPMAST.seqAll, reqLit, Bool.and_eq_true]
      exact ⟨h x (by simp), this⟩

theorem instOver_reqLit (g : Nat → Option (List QParamPPMAST))
    (hg : ∀ k G, g k = some G → ∀ x ∈ G, reqLit x = true) :
    ∀ (ks : List Nat) (G : List QParamPPMAST), instOver ks g = some G →
      ∀ x ∈ G, reqLit x = true
  | [], G, h => by simp [instOver] at h; subst h; simp
  | k :: ks, G, h => by
      simp only [instOver, Option.bind_eq_bind] at h
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.pure_def, Option.some.injEq] at h
      subst h
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hg k x hx z hz
      · exact instOver_reqLit g hg ks y hy z hz

/-- **Instantiation writes every request's depth as a literal.** -/
theorem inst_reqLit (genv : PPMGadgetEnv) (ae : ArrEnv) :
    ∀ (f : Nat) (env : VarEnv) (p : QParamPPMAST) (G : List QParamPPMAST),
      inst genv ae f env p = some G → ∀ x ∈ G, reqLit x = true := by
  intro f
  induction f with
  | zero => intro env p G h; simp [inst] at h
  | succ f ih =>
    intro env p G h
    cases p with
    | nop => simp [inst] at h; subst h; simp
    | meas q c => simp [inst] at h; subst h; simp [reqLit]
    | measP P d => simp [inst] at h; subst h; simp [reqLit]
    | frameP P => simp [inst] at h; subst h; simp [reqLit]
    | prepMagic sp a => simp [inst] at h; subst h; simp [reqLit]
    | prepAutoCcz a => simp [inst] at h; subst h; simp [reqLit]
    | ppmRot neg P e m al ah cl ch =>
        simp [inst] at h; subst h; simp [reqLit, litE]
    | app a b =>
        simp only [inst, Option.bind_eq_bind] at h
        obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
        simp only [Option.pure_def, Option.some.injEq] at h
        subst h
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact ih env a x hx z hz
        · exact ih env b y hy z hz
    | cond c b =>
        simp only [inst, Option.bind_eq_bind] at h
        obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
        simp only [Option.pure_def, Option.some.injEq] at h
        subst h
        intro z hz
        simp only [List.mem_singleton] at hz
        subst hz
        exact reqLit_seqAll x (ih env b x hx)
    | condNot c b =>
        simp only [inst, Option.bind_eq_bind] at h
        obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
        simp only [Option.pure_def, Option.some.injEq] at h
        subst h
        intro z hz
        simp only [List.mem_singleton] at hz
        subst hz
        exact reqLit_seqAll x (ih env b x hx)
    | embed o b =>
        simp only [inst, Option.bind_eq_bind] at h
        obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
        simp only [Option.pure_def, Option.some.injEq] at h
        subst h
        intro z hz
        simp only [List.mem_singleton] at hz
        subst hz
        exact reqLit_seqAll x (ih env b x hx)
    | ite c a b =>
        simp only [inst] at h
        split at h
        · exact ih env a G h
        · exact ih env b G h
    | forRange v lo hi b =>
        exact instOver_reqLit _ (fun k G' h' ↦ ih _ b G' h') _ G h
    | forRangeH v lo hi b =>
        exact instOver_reqLit _ (fun k G' h' ↦ ih _ b G' h') _ G h
    | forRangeDown v hi b =>
        exact instOver_reqLit _ (fun k G' h' ↦ ih _ b G' h') _ G h
    | call name args place =>
        simp only [inst, Option.bind_eq_bind] at h
        obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · simp at h
        · obtain ⟨sh, hsh, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
          have hxl := ih _ g.body x hx
          split at h
          · simp only [Option.pure_def, Option.some.injEq] at h; subst h; exact hxl
          · simp only [Option.pure_def, Option.some.injEq] at h
            subst h
            intro z hz
            simp only [List.mem_singleton] at hz
            subst hz
            exact reqLit_seqAll x hxl
    | parityC v n s q d => simp [inst] at h; subst h; simp [reqLit]
    | gate _ => simp [inst] at h
    | rot _ => simp [inst] at h
    | frameC _ => simp [inst] at h

#verify_clean budget_le_count
#verify_clean inst_reqLit

end FormalRV.Descent.Passes
