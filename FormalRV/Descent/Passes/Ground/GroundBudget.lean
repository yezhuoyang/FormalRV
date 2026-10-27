import FormalRV.Descent.Passes.Ground.GroundItems

/-!
# Synthesis requests at a parameter point

At a parameter point a synthesis request is ground: its depth and bands are numbers
(`inst`).  The synthesis policy resolves it to a PPM realisation (`rsv`), and the certified
policy's error for it is `eps` of the request.  The error budget of a ground list is the sum
of `eps` over the requests it contains (`budget`) — the `Σ synthEps` of the `.qppm` cost model.

A list without requests (`ReqFree`) resolves to itself and has budget zero; the exact
templates of P5 are such lists.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.DJTransport (measNorm)

/-! ## The budget -/

/-- The certified error of the synthesis requests in one ground instruction. -/
def reqBudget (eps : Synthesis.Request → ℝ) : QParamPPMAST → ℝ
  | .ppmRot neg P e m al ah cl ch => eps ⟨neg, P, e, m, al, ah, cl, ch⟩
  | .app a b => reqBudget eps a + reqBudget eps b
  | .cond _ b => reqBudget eps b
  | .condNot _ b => reqBudget eps b
  | .embed _ b => reqBudget eps b
  | _ => 0

/-- ★ **The error budget of a ground list**: `Σ eps` over its synthesis requests. -/
def budget (eps : Synthesis.Request → ℝ) (L : List QParamPPMAST) : ℝ :=
  (L.map (reqBudget eps)).sum

variable (eps : Synthesis.Request → ℝ)

@[simp] theorem budget_nil : budget eps [] = 0 := rfl

@[simp] theorem budget_cons (x : QParamPPMAST) (L : List QParamPPMAST) :
    budget eps (x :: L) = reqBudget eps x + budget eps L := by
  simp [budget]

@[simp] theorem budget_append (A B : List QParamPPMAST) :
    budget eps (A ++ B) = budget eps A + budget eps B := by
  simp [budget]

theorem budget_flatMap (G : Nat → List QParamPPMAST) :
    ∀ ks : List Nat, budget eps (ks.flatMap G) = (ks.map (fun k ↦ budget eps (G k))).sum
  | [] => rfl
  | k :: ks => by simp [List.flatMap_cons, budget_flatMap G ks]

theorem reqBudget_seqAll : ∀ L : List QParamPPMAST,
    reqBudget eps (QParamPPMAST.seqAll L) = budget eps L
  | [] => rfl
  | [x] => by simp [QParamPPMAST.seqAll]
  | x :: y :: L => by
      show reqBudget eps (.app x (QParamPPMAST.seqAll (y :: L))) = _
      rw [reqBudget, reqBudget_seqAll (y :: L)]
      simp

theorem reqBudget_measNorm : ∀ x : QParamPPMAST, reqBudget eps (measNorm x) = reqBudget eps x
  | .app a b => by simp [measNorm, reqBudget, reqBudget_measNorm a, reqBudget_measNorm b]
  | .cond c b => by simp [measNorm, reqBudget, reqBudget_measNorm b]
  | .condNot c b => by simp [measNorm, reqBudget, reqBudget_measNorm b]
  | .embed o b => by simp [measNorm, reqBudget, reqBudget_measNorm b]
  | .meas _ _ | .nop | .measP _ _ | .frameP _ | .prepMagic _ _ | .gate _ | .rot _ | .frameC _
  | .ppmRot .. | .call .. | .ite .. | .forRange .. | .forRangeH .. | .forRangeDown ..
  | .parityC .. | .prepAutoCcz _ => rfl

theorem budget_measNorm (L : List QParamPPMAST) : budget eps (L.map measNorm) = budget eps L := by
  simp [budget, Function.comp_def, reqBudget_measNorm]

/-! ## Request-free instructions -/

/-- No synthesis request anywhere in the instruction. -/
def ReqFree : QParamPPMAST → Bool
  | .ppmRot .. => false
  | .app a b => ReqFree a && ReqFree b
  | .cond _ b => ReqFree b
  | .condNot _ b => ReqFree b
  | .embed _ b => ReqFree b
  | .ite _ a b => ReqFree a && ReqFree b
  | .forRange _ _ _ b => ReqFree b
  | .forRangeH _ _ _ b => ReqFree b
  | .forRangeDown _ _ b => ReqFree b
  | _ => true

theorem reqFree_seqAll : ∀ L : List QParamPPMAST,
    ReqFree (QParamPPMAST.seqAll L) = L.all ReqFree
  | [] => rfl
  | [x] => by simp [QParamPPMAST.seqAll]
  | x :: y :: L => by
      show ReqFree (.app x (QParamPPMAST.seqAll (y :: L))) = _
      rw [ReqFree, reqFree_seqAll (y :: L)]
      simp

theorem resolve_free (pol : Synthesis.Policy) :
    ∀ x : QParamPPMAST, ReqFree x = true → Synthesis.resolve pol x = some x
  | .app a b, h => by
      simp only [ReqFree, Bool.and_eq_true] at h
      simp [Synthesis.resolve, resolve_free pol a h.1, resolve_free pol b h.2]
  | .cond c b, h => by simp [Synthesis.resolve, resolve_free pol b h]
  | .condNot c b, h => by simp [Synthesis.resolve, resolve_free pol b h]
  | .embed o b, h => by simp [Synthesis.resolve, resolve_free pol b h]
  | .ite p a b, h => by
      simp only [ReqFree, Bool.and_eq_true] at h
      simp [Synthesis.resolve, resolve_free pol a h.1, resolve_free pol b h.2]
  | .forRange v l hi b, h => by simp [Synthesis.resolve, resolve_free pol b h]
  | .forRangeH v l hi b, h => by simp [Synthesis.resolve, resolve_free pol b h]
  | .forRangeDown v hi b, h => by simp [Synthesis.resolve, resolve_free pol b h]
  | .ppmRot .., h => by simp [ReqFree] at h
  | .meas _ _, _ | .nop, _ | .measP _ _, _ | .frameP _, _ | .prepMagic _ _, _ | .gate _, _
  | .rot _, _ | .frameC _, _ | .call .., _ | .parityC .., _ | .prepAutoCcz _, _ => rfl

theorem reqBudget_free : ∀ x : QParamPPMAST, ReqFree x = true → reqBudget eps x = 0
  | .app a b, h => by
      simp only [ReqFree, Bool.and_eq_true] at h
      simp [reqBudget, reqBudget_free a h.1, reqBudget_free b h.2]
  | .cond c b, h => by simp [reqBudget, reqBudget_free b h]
  | .condNot c b, h => by simp [reqBudget, reqBudget_free b h]
  | .embed o b, h => by simp [reqBudget, reqBudget_free b h]
  | .ppmRot .., h => by simp [ReqFree] at h
  | .meas _ _, _ | .nop, _ | .measP _ _, _ | .frameP _, _ | .prepMagic _ _, _ | .gate _, _
  | .rot _, _ | .frameC _, _ | .call .., _ | .ite .., _ | .forRange .., _ | .forRangeH .., _
  | .forRangeDown .., _ | .parityC .., _ | .prepAutoCcz _, _ => rfl

theorem budget_free (L : List QParamPPMAST) (h : ∀ x ∈ L, ReqFree x = true) :
    budget eps L = 0 := by
  unfold budget
  rw [List.map_congr_left (fun x hx ↦ reqBudget_free eps x (h x hx))]
  simp

/-! ## Resolution of a ground list -/

/-- ★ **Resolve the synthesis requests of a ground list** with the policy. -/
def rsv (pol : Synthesis.Policy) (L : List QParamPPMAST) : Option (List QParamPPMAST) :=
  L.mapM (Synthesis.resolve pol)

variable (pol : Synthesis.Policy)

theorem rsv_append {A B A' B' : List QParamPPMAST} (ha : rsv pol A = some A')
    (hb : rsv pol B = some B') : rsv pol (A ++ B) = some (A' ++ B') := by
  simp only [rsv, List.mapM_append] at ha hb ⊢
  simp [ha, hb]

theorem rsv_free (L : List QParamPPMAST) (h : ∀ x ∈ L, ReqFree x = true) : rsv pol L = some L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [rsv, List.mapM_cons] at ih ⊢
    rw [resolve_free pol x (h x (by simp)), ih (fun y hy ↦ h y (by simp [hy]))]
    rfl

theorem rsv_flatMap (G G' : Nat → List QParamPPMAST) :
    ∀ ks : List Nat, (∀ k ∈ ks, rsv pol (G k) = some (G' k)) →
      rsv pol (ks.flatMap G) = some (ks.flatMap G')
  | [], _ => rfl
  | k :: ks, h => by
      simp only [List.flatMap_cons]
      exact rsv_append pol (h k (by simp)) (rsv_flatMap G G' ks (fun j hj ↦ h j (by simp [hj])))

theorem rsv_cons (x : QParamPPMAST) (L L' : List QParamPPMAST) :
    rsv pol (x :: L) = some L' ↔ ∃ x' L'', Synthesis.resolve pol x = some x' ∧
      rsv pol L = some L'' ∧ L' = x' :: L'' := by
  simp only [rsv, List.mapM_cons]
  cases hx : Synthesis.resolve pol x <;> cases hL : L.mapM (Synthesis.resolve pol) <;>
    simp [hx, hL, eq_comm]

theorem resolve_seqAll : ∀ (L L' : List QParamPPMAST), rsv pol L = some L' →
    Synthesis.resolve pol (QParamPPMAST.seqAll L) = some (QParamPPMAST.seqAll L')
  | [], L', h => by
      simp only [rsv, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
      subst h; rfl
  | [x], L', h => by
      obtain ⟨x', L'', hx, hL, rfl⟩ := (rsv_cons pol x [] L').mp h
      simp only [rsv, List.mapM_nil, Option.pure_def, Option.some.injEq] at hL
      subst hL
      simpa [QParamPPMAST.seqAll] using hx
  | x :: y :: L, L', h => by
      obtain ⟨x', L'', hx, hL, rfl⟩ := (rsv_cons pol x (y :: L) L').mp h
      obtain ⟨y', L3, hy, hL3, rfl⟩ := (rsv_cons pol y L L'').mp hL
      have ih := resolve_seqAll (y :: L) (y' :: L3) hL
      show Synthesis.resolve pol (.app x (QParamPPMAST.seqAll (y :: L))) =
        some (.app x' (QParamPPMAST.seqAll (y' :: L3)))
      simp [Synthesis.resolve, hx, ih]

theorem rsv_embed (o : GExpr) (L L' : List QParamPPMAST) (h : rsv pol L = some L') :
    rsv pol [.embed o (QParamPPMAST.seqAll L)] = some [.embed o (QParamPPMAST.seqAll L')] := by
  simp [rsv, Synthesis.resolve, resolve_seqAll pol L L' h]

theorem rsv_cond (c : CSite) (L L' : List QParamPPMAST) (h : rsv pol L = some L') :
    rsv pol [.cond c (QParamPPMAST.seqAll L)] = some [.cond c (QParamPPMAST.seqAll L')] := by
  simp [rsv, Synthesis.resolve, resolve_seqAll pol L L' h]

/-! ## The exact templates are request-free -/

theorem free_quarter (a m0 m1 : GExpr) (r : RotSym) :
    ∀ x ∈ NamedQuarterAllocation.instructions a m0 m1 r, ReqFree x = true := by
  cases h : r.neg <;> simp [NamedQuarterAllocation.instructions, h, ReqFree]

theorem free_tmpl (a b c : GExpr) (m : Nat → GExpr) (r : RotSym) :
    ∀ x ∈ tmplList a b c m r, ReqFree x = true := by
  unfold tmplList
  split
  · simp [ReqFree]
  · exact free_quarter _ _ _ r
  · cases h : r.neg <;>
      simp [NamedTAllocation.instructions, h, ReqFree, reqFree_seqAll, free_quarter,
        NamedQuarterAllocation.instructions]
  · simp

theorem free_groundBlock (env : VarEnv) (ae : ArrEnv) (σ : Cursor) :
    ∀ (n mn : Nat) (rs : List RotSym), ∀ x ∈ groundBlock env ae σ n mn rs, ReqFree x = true
  | _, _, [] => by simp [groundBlock]
  | n, mn, r :: rs => by
      intro x hx
      simp only [groundBlock, List.mem_append] at hx
      rcases hx with hx | hx
      · exact free_tmpl _ _ _ _ _ x hx
      · exact free_groundBlock env ae σ _ _ rs x hx

#verify_clean resolve_free
#verify_clean resolve_seqAll
#verify_clean free_groundBlock

end FormalRV.Descent.Passes
