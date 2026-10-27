import FormalRV.Descent.Passes.Noise.NoisySpec

/-!
# Counting the steps a logical error is charged for

`noisyGround_close` bounds a realisation by `(1 + pL)^N_L · (1 + pT)^N_T − 1`, with `N_L`, `N_T`
counted on the scoped program — after synthesis resolution and scoping.  This module moves the
counts back to the instantiated program, whose synthesis requests are still requests:

* scoping preserves both counts (`inlineAt_countL`, `scopeL_countL`, and for `T`);
* resolution replaces each request by the policy's block, so a request of depth `d` is charged the
  weights `wL d` and `wT d` (`reqCountL`, `reqCountT`), provided every block of the policy stays
  within them (`PolicyWithin`).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls
open FormalRV.Framework FormalRV.Framework.BaseCom
open scoped ComplexOrder

/-! ## Counts with requests as declared -/

/-- `countL`, a request of depth `d` charged `w d`. -/
def reqCountL (ae : ArrEnv) (w : Nat → Nat) : QParamPPMAST → Nat
  | .ppmRot _ _ e _ _ _ _ _ => w (e.eval [] ae)
  | .app a b => reqCountL ae w a + reqCountL ae w b
  | .cond _ b => reqCountL ae w b
  | .condNot _ b => reqCountL ae w b
  | .embed _ b => reqCountL ae w b
  | x => countL x

/-- `countT`, a request of depth `d` charged `w d`. -/
def reqCountT (ae : ArrEnv) (w : Nat → Nat) : QParamPPMAST → Nat
  | .ppmRot _ _ e _ _ _ _ _ => w (e.eval [] ae)
  | .app a b => reqCountT ae w a + reqCountT ae w b
  | .cond _ b => reqCountT ae w b
  | .condNot _ b => reqCountT ae w b
  | .embed _ b => reqCountT ae w b
  | x => countT x

/-- Every block of the policy stays within the weights of its request's depth. -/
def PolicyWithin (ae : ArrEnv) (pol : Synthesis.Policy) (wL wT : Nat → Nat) : Prop :=
  ∀ q b, pol q = some b → countL b ≤ wL (q.exp.eval [] ae) ∧ countT b ≤ wT (q.exp.eval [] ae)

/-- ★ **Resolution charges a request at most its declaration.** -/
theorem resolve_count {ae : ArrEnv} {pol : Synthesis.Policy} {wL wT : Nat → Nat} (hpol : PolicyWithin ae pol wL wT) :
    ∀ (x x' : QParamPPMAST), Synthesis.resolve pol x = some x' →
      countL x' ≤ reqCountL ae wL x ∧ countT x' ≤ reqCountT ae wT x
  | .ppmRot neg axis e m al ah cl ch, x', h => by
      simp only [Synthesis.resolve] at h
      exact hpol _ _ h
  | .app a b, x', h => by
      simp only [Synthesis.resolve, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      have := resolve_count hpol a a' ha
      have := resolve_count hpol b b' hb
      simp only [countL, countT, reqCountL, reqCountT]
      omega
  | .cond c b, x', h => by
      simp only [Synthesis.resolve, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      simpa [countL, countT, reqCountL, reqCountT] using resolve_count hpol b b' hb
  | .condNot c b, x', h => by
      simp only [Synthesis.resolve, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      simpa [countL, countT, reqCountL, reqCountT] using resolve_count hpol b b' hb
  | .embed o b, x', h => by
      simp only [Synthesis.resolve, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      simpa [countL, countT, reqCountL, reqCountT] using resolve_count hpol b b' hb
  | .ite p a b, x', h => by
      simp only [Synthesis.resolve, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨a', -, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b', -, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      simp [countL, countT, reqCountL, reqCountT]
  | .forRange v lo hi b, x', h | .forRangeH v lo hi b, x', h => by
      simp only [Synthesis.resolve, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨b', -, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      simp [countL, countT, reqCountL, reqCountT]
  | .forRangeDown v hi b, x', h => by
      simp only [Synthesis.resolve, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨b', -, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      simp [countL, countT, reqCountL, reqCountT]
  | .nop, x', h | .gate _, x', h | .rot _, x', h | .meas _ _, x', h | .measP _ _, x', h
  | .frameP _, x', h | .call _ _ _, x', h | .prepMagic _ _, x', h | .frameC _, x', h
  | .parityC _ _ _ _ _, x', h | .prepAutoCcz _, x', h => by
      simp only [Synthesis.resolve, Option.some.injEq] at h
      subst h
      exact ⟨le_of_eq (by simp [reqCountL]), le_of_eq (by simp [reqCountT])⟩

theorem countL_seqAll : ∀ L : List QParamPPMAST,
    countL (QParamPPMAST.seqAll L) = (L.map countL).sum
  | [] => by simp [QParamPPMAST.seqAll, countL]
  | [x] => by simp [QParamPPMAST.seqAll]
  | x :: y :: L => by
      rw [show QParamPPMAST.seqAll (x :: y :: L) = .app x (QParamPPMAST.seqAll (y :: L)) from rfl,
        countL, countL_seqAll (y :: L)]
      simp

theorem countT_seqAll : ∀ L : List QParamPPMAST,
    countT (QParamPPMAST.seqAll L) = (L.map countT).sum
  | [] => by simp [QParamPPMAST.seqAll, countT]
  | [x] => by simp [QParamPPMAST.seqAll]
  | x :: y :: L => by
      rw [show QParamPPMAST.seqAll (x :: y :: L) = .app x (QParamPPMAST.seqAll (y :: L)) from rfl,
        countT, countT_seqAll (y :: L)]
      simp

theorem reqCountL_seqAll (ae : ArrEnv) (w : Nat → Nat) : ∀ L : List QParamPPMAST,
    reqCountL ae w (QParamPPMAST.seqAll L) = (L.map (reqCountL ae w)).sum
  | [] => by simp [QParamPPMAST.seqAll, reqCountL, countL]
  | [x] => by simp [QParamPPMAST.seqAll]
  | x :: y :: L => by
      rw [show QParamPPMAST.seqAll (x :: y :: L) = .app x (QParamPPMAST.seqAll (y :: L)) from rfl,
        reqCountL, reqCountL_seqAll ae w (y :: L)]
      simp

theorem reqCountT_seqAll (ae : ArrEnv) (w : Nat → Nat) : ∀ L : List QParamPPMAST,
    reqCountT ae w (QParamPPMAST.seqAll L) = (L.map (reqCountT ae w)).sum
  | [] => by simp [QParamPPMAST.seqAll, reqCountT, countT]
  | [x] => by simp [QParamPPMAST.seqAll]
  | x :: y :: L => by
      rw [show QParamPPMAST.seqAll (x :: y :: L) = .app x (QParamPPMAST.seqAll (y :: L)) from rfl,
        reqCountT, reqCountT_seqAll ae w (y :: L)]
      simp

/-- ★ **Resolving a ground list charges each request at most its declaration.** -/
theorem rsv_count {ae : ArrEnv} {pol : Synthesis.Policy} {wL wT : Nat → Nat} (hpol : PolicyWithin ae pol wL wT) :
    ∀ (G G' : List QParamPPMAST), rsv pol G = some G' →
      (G'.map countL).sum ≤ (G.map (reqCountL ae wL)).sum ∧
        (G'.map countT).sum ≤ (G.map (reqCountT ae wT)).sum
  | [], G', h => by
      simp only [rsv, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
      subst h; simp
  | x :: G, G', h => by
      obtain ⟨x', G'', hx, hG, rfl⟩ := (rsv_cons pol x G G').mp h
      have h1 := resolve_count hpol x x' hx
      have h2 := rsv_count hpol G G'' hG
      simp only [List.map_cons, List.sum_cons]
      omega

/-! ## Scoping preserves the counts -/

theorem countL_substE (avoid : List String) : ∀ (σ : List (String × GExpr)) (x : QParamPPMAST),
    countL (x.substEWithAvoid avoid σ) = countL x ∧ countT (x.substEWithAvoid avoid σ) = countT x
  | σ, .app a b => by
      simp only [QParamPPMAST.substEWithAvoid, countL, countT]
      rw [(countL_substE avoid σ a).1, (countL_substE avoid σ b).1,
        (countL_substE avoid σ a).2, (countL_substE avoid σ b).2]
      exact ⟨rfl, rfl⟩
  | σ, .cond c b => by
      simp only [QParamPPMAST.substEWithAvoid, countL, countT]
      exact countL_substE avoid σ b
  | σ, .condNot c b => by
      simp only [QParamPPMAST.substEWithAvoid, countL, countT]
      exact countL_substE avoid σ b
  | σ, .embed o b => by
      simp only [QParamPPMAST.substEWithAvoid, countL, countT]
      exact countL_substE avoid σ b
  | σ, .prepMagic sp a => by cases sp <;> simp [QParamPPMAST.substEWithAvoid, countL, countT]
  | σ, .gate g => by cases g <;> simp [QParamPPMAST.substEWithAvoid, countL, countT]
  | σ, .nop | σ, .rot _ | σ, .meas _ _ | σ, .measP _ _ | σ, .frameP _ | σ, .frameC _
  | σ, .ite _ _ _ | σ, .forRange _ _ _ _ | σ, .forRangeH _ _ _ _ | σ, .forRangeDown _ _ _
  | σ, .call _ _ _ | σ, .ppmRot _ _ _ _ _ _ _ _ | σ, .parityC _ _ _ _ _ | σ, .prepAutoCcz _ => by
      simp [QParamPPMAST.substEWithAvoid, countL, countT]

theorem CallFree_substE (avoid : List String) : ∀ (σ : List (String × GExpr)) (x : QParamPPMAST),
    CallFree (x.substEWithAvoid avoid σ) = CallFree x
  | σ, .app a b => by
      simp only [QParamPPMAST.substEWithAvoid, CallFree]
      rw [CallFree_substE avoid σ a, CallFree_substE avoid σ b]
  | σ, .ite p a b => by
      simp only [QParamPPMAST.substEWithAvoid, CallFree]
      rw [CallFree_substE avoid σ a, CallFree_substE avoid σ b]
  | σ, .cond c b => by
      simp only [QParamPPMAST.substEWithAvoid, CallFree]
      exact CallFree_substE avoid σ b
  | σ, .condNot c b => by
      simp only [QParamPPMAST.substEWithAvoid, CallFree]
      exact CallFree_substE avoid σ b
  | σ, .embed o b => by
      simp only [QParamPPMAST.substEWithAvoid, CallFree]
      exact CallFree_substE avoid σ b
  | σ, .forRange v l h b => by
      simp only [QParamPPMAST.substEWithAvoid, CallFree]
      exact CallFree_substE avoid _ b
  | σ, .forRangeH v l h b => by
      simp only [QParamPPMAST.substEWithAvoid, CallFree]
      exact CallFree_substE avoid _ b
  | σ, .forRangeDown v h b => by
      simp only [QParamPPMAST.substEWithAvoid, CallFree]
      exact CallFree_substE avoid _ b
  | σ, .gate g => by cases g <;> simp [QParamPPMAST.substEWithAvoid, CallFree]
  | σ, .nop | σ, .rot _ | σ, .meas _ _ | σ, .measP _ _ | σ, .frameP _ | σ, .frameC _
  | σ, .call _ _ _ | σ, .ppmRot _ _ _ _ _ _ _ _ | σ, .prepMagic _ _ | σ, .parityC _ _ _ _ _
  | σ, .prepAutoCcz _ => by
      simp [QParamPPMAST.substEWithAvoid, CallFree]

/-- ★ **The resource scoper preserves both counts** of a call-free instruction. -/
theorem inlineAt_count (genv : PPMGadgetEnv) :
    ∀ (fuel : Nat) (base : GExpr) (am : AMap) (x : QParamPPMAST) (r : Result),
      CallFree x = true → inlineAt genv fuel base am x = some r →
        countL r.1 = countL x ∧ countT r.1 = countT x
  | 0, _, _, _, _, _, h => by simp [inlineAt] at h
  | fuel + 1, base, am, x, r, hc, h => by
    cases x with
    | nop => simp [inlineAt] at h; subst h; simp
    | meas q c => simp [inlineAt] at h; subst h; simp
    | parityC v n s q d => simp [inlineAt] at h; subst h; simp
    | measP ps c =>
        simp only [inlineAt, Option.bind_eq_bind, Option.pure_def] at h
        obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        cases h; simp [countL, countT]
    | frameP ps =>
        simp only [inlineAt, Option.bind_eq_bind, Option.pure_def] at h
        obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        cases h; simp [countL, countT]
    | prepMagic sp a =>
        simp only [inlineAt] at h
        split at h <;> (cases h; cases sp <;> simp [countL, countT])
    | prepAutoCcz a => simp [inlineAt] at h; subst h; simp [countL, countT]
    | app a b =>
        simp only [CallFree, Bool.and_eq_true] at hc
        simp only [inlineAt, Option.bind_eq_bind, Option.pure_def] at h
        obtain ⟨⟨a', na, ama⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨b', nb, amb⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        have e1 := inlineAt_count genv fuel base am a _ hc.1 ha
        have e2 := inlineAt_count genv fuel na ama b _ hc.2 hb
        simp only [countL, countT] at e1 e2 ⊢
        exact ⟨by rw [e1.1, e2.1], by rw [e1.2, e2.2]⟩
    | cond c b =>
        simp only [CallFree] at hc
        simp only [inlineAt, Option.bind_eq_bind, Option.pure_def] at h
        obtain ⟨⟨b', nb, amb⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        simpa [countL, countT] using inlineAt_count genv fuel base am b _ hc hb
    | condNot c b =>
        simp only [CallFree] at hc
        simp only [inlineAt, Option.bind_eq_bind, Option.pure_def] at h
        obtain ⟨⟨b', nb, amb⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        simpa [countL, countT] using inlineAt_count genv fuel base am b _ hc hb
    | embed o b =>
        simp only [CallFree] at hc
        simp only [inlineAt, Option.bind_eq_bind, Option.pure_def] at h
        obtain ⟨⟨b', nb, amb⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        have hc' : CallFree (b.substEWithAvoid (o.freeVars []) []) = true := by
          rw [CallFree_substE]; exact hc
        have e := inlineAt_count genv fuel base am _ _ hc' hb
        have e2 := countL_substE (o.freeVars []) [] b
        simp only [countL, countT]
        exact ⟨e.1.trans e2.1, e.2.trans e2.2⟩
    | ite p a b =>
        simp only [inlineAt, Option.bind_eq_bind, Option.pure_def] at h
        obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        cases h; simp [countL, countT]
    | forRange v lo hi b | forRangeH v lo hi b | forRangeDown v hi b =>
        simp only [inlineAt, Option.bind_eq_bind, Option.pure_def] at h
        obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · simp at h
        · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
          cases h; simp [countL, countT]
    | call n args pl => simp [CallFree] at hc
    | gate g => simp [inlineAt] at h
    | rot r => simp [inlineAt] at h
    | frameC r => simp [inlineAt] at h
    | ppmRot _ _ _ _ _ _ _ _ => simp [inlineAt] at h

/-- ★ **Scoping a call-free ground list preserves both counts.** -/
theorem scopeL_count (genv : PPMGadgetEnv) (fuel : Nat) :
    ∀ (L : List QParamPPMAST) (base : GExpr) (am : AMap) (outs : List QParamPPMAST) (b : GExpr)
      (am' : AMap), (∀ x ∈ L, CallFree x = true) →
      scopeL genv fuel base am L = some (outs, b, am') →
        (outs.map countL).sum = (L.map countL).sum ∧ (outs.map countT).sum = (L.map countT).sum
  | [], base, am, outs, b, am', _, h => by
      simp only [scopeL, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      simp
  | x :: L, base, am, outs, b, am', hc, h => by
      simp only [scopeL, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨⟨x', b1, am1⟩, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨L', b2, am2⟩, hL, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      have e1 := inlineAt_count genv fuel base am x _ (hc x (by simp)) hx
      have e2 := scopeL_count genv fuel L b1 am1 L' b2 am2 (fun y hy ↦ hc y (by simp [hy])) hL
      simp only [List.map_cons, List.sum_cons]
      exact ⟨by rw [e1.1, e2.1], by rw [e1.2, e2.2]⟩

theorem pow_mono_one {p : ℝ} (hp : 0 ≤ p) {m n : Nat} (h : m ≤ n) : (1 + p) ^ m ≤ (1 + p) ^ n :=
  pow_le_pow_right₀ (by linarith) h

/-- ★★★ **The machine's realisation is charged the instantiated program's counts.**  Every
realisation of the program on a machine with the noise rates `ns` is within
`(1 + pL)^N_L · (1 + pT)^N_T − 1` of the ideal channel on every observable, where `N_L`, `N_T` are
counted on the instantiated program `G`, each synthesis request of depth `d` charged `wL d`,
`wT d`. -/
theorem noisyGround_counts {dim : Nat} {ns : NoiseRates} (hns : ns.Nonneg)
    {policy : Synthesis.Policy} {genv : PPMGadgetEnv} {f F : Nat} {ae : ArrEnv}
    {ab mb ma : Nat} {env : VarEnv} {p : QParamPPMAST} {actual : BaseCom dim}
    {N : Square dim → Square dim}
    {wL wT : Nat → Nat}
    (hpol : ∀ q b, policy q = some b → CallFree b = true) (hwithin : PolicyWithin ae policy wL wT)
    (hden : groundDenote policy genv f F ae dim ab mb ma env p = some actual)
    (hN : NoisyGround ns policy genv f F ae dim ab mb ma env p N) :
    Chan N ∧ ∃ G : List QParamPPMAST, inst genv ae f env p = some G ∧
      ∀ ρ : Square dim, ρ.PosSemidef → ∀ O : Square dim, Obs O →
        ‖(O * (N ρ - c_eval actual ρ)).trace‖ ≤
          ((1 + ns.pL) ^ (G.map (reqCountL ae wL)).sum * (1 + ns.pT) ^ (G.map (reqCountT ae wT)).sum
            - 1) * ρ.trace.re := by
  obtain ⟨cN, G, G', outs, bx, am, hi, hv, hs, err⟩ := noisyGround_close hns hden hN
  refine ⟨cN, G, hi, fun ρ hρ O hO ↦ ?_⟩
  have hcG : ∀ x ∈ G, CallFree x = true := fun x hx ↦ inst_callFree genv ae f env p G hi x hx
  have hcG' : ∀ x ∈ G', CallFree x = true := callFree_rsv policy hpol G G' hcG hv
  obtain ⟨sL, sT⟩ := scopeL_count genv F G' (.lit 0) [] outs bx am hcG' hs
  obtain ⟨rL, rT⟩ := rsv_count hwithin G G' hv
  have hr := re_trace_nonneg hρ
  obtain ⟨h1, h2⟩ := hns
  have hF : noiseFactor ns (QParamPPMAST.seqAll outs) ≤
      (1 + ns.pL) ^ (G.map (reqCountL ae wL)).sum * (1 + ns.pT) ^ (G.map (reqCountT ae wT)).sum := by
    rw [noiseFactor_eq, countL_seqAll, countT_seqAll, sL, sT]
    have a := pow_mono_one h1 rL
    have b := pow_mono_one h2 rT
    have a0 : 0 ≤ (1 + ns.pL) ^ (G'.map countL).sum := by positivity
    have b0 : 0 ≤ (1 + ns.pT) ^ (G'.map countT).sum := by positivity
    gcongr
  calc _ ≤ (noiseFactor ns (QParamPPMAST.seqAll outs) - 1) * ρ.trace.re := err ρ hρ O hO
    _ ≤ _ := by gcongr

#verify_clean noisyGround_counts

end FormalRV.Descent.Passes
