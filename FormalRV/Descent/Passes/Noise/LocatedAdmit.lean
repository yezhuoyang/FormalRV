import FormalRV.Descent.Passes.Noise.LocatedIdeal
import FormalRV.Descent.Passes.CliffordT.CliffordTEndpoint

/-!
# The checker, from what the pass chain establishes

`LocatedIdeal.groundOKB` is the condition under which the located noise model is satisfiable and
trace preserving.  This module derives it from the pass chain's own hypotheses, so that no
per-point check is left.

* `GOK`: what a ground program must satisfy on its data — every data factor and every retained
  record below `D` — with a predicate `A` for its ancilla indices.  `DOK` is `GOK` with no
  ancilla condition (before the scoper); `GOK … (· < B)` bounds the ancilla sites (after it).
* `rsv_GOK`: resolution keeps `DOK`, for a policy whose blocks keep it (`PolicyOK`).
* `scopeL_GOK`: the scoper gives every preparation a site below its final base.
* `alloc_circOK`: with the layout and the fit, the allocator's circuit passes `circOKB`.
* `groundOKB_of_data`: the three composed.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)
open FormalRV.QParamSpecPPM.AllocatedNormalization (controlWire alloc_condNot_eq)
open FormalRV.QParamSpecPPM.AllocatorStructure (alloc_app_some_iff)

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

/-! ## The data condition -/

/-- One Pauli factor: a data factor acts below `D`; an ancilla factor's index meets `A`. -/
def FacOK (ae : ArrEnv) (D : Nat) (A : Nat → Prop) (off : Nat) (f : PFactorS) : Prop :=
  match f.reg with
  | .q => off + f.qubit.eval [] ae < D
  | .anc => A (f.qubit.eval [] ae)

/-- **The data condition of a ground program** at data offset `off`: every data factor and every
retained record lies below `D`; every ancilla index meets `A`; a placement's offset is a literal;
a record parity reads retained records into a fresh one; a request's axis is on the data. -/
def GOK (ae : ArrEnv) (D : Nat) (A : Nat → Prop) : Nat → QParamPPMAST → Prop
  | _, .nop => True
  | off, .meas q c => off + q.eval [] ae < D ∧ c.eval [] ae < D
  | off, .measP P dst =>
      (∀ f ∈ P, FacOK ae D A off f) ∧ (dst.reg = .c → dst.idx.eval [] ae < D)
  | off, .frameP P => ∀ f ∈ P, FacOK ae D A off f
  | _, .prepMagic sp a =>
      A (a.eval [] ae) ∧ (sp = .cczState → A (a.eval [] ae + 1) ∧ A (a.eval [] ae + 2))
  | _, .parityC v n s _ d =>
      ∃ len, n = .lit len ∧ s.reg = .c ∧ d.reg = .m ∧
        ∀ k < len, (s.idx.subst [(v, .lit k)]).eval [] ae < D
  | off, .ppmRot _ P _ _ _ _ _ _ => ∀ f ∈ P, f.reg = .q ∧ off + f.qubit.eval [] ae < D
  | off, .app a b => GOK ae D A off a ∧ GOK ae D A off b
  | off, .cond c b => (c.reg = .c → c.idx.eval [] ae < D) ∧ GOK ae D A off b
  | off, .condNot c b => (c.reg = .c → c.idx.eval [] ae < D) ∧ GOK ae D A off b
  | off, .embed o b => ∃ n, o = .lit n ∧ GOK ae D A (off + n) b
  | _, .prepAutoCcz a => ∀ k < 9, A (a.eval [] ae + k)
  | _, _ => False

/-- The data condition before the scoper: no condition on ancilla handles. -/
abbrev DOK (ae : ArrEnv) (D : Nat) : Nat → QParamPPMAST → Prop := GOK ae D (fun _ ↦ True)

theorem FacOK.mono {ae : ArrEnv} {D : Nat} {A A' : Nat → Prop} (hA : ∀ n, A n → A' n) {off : Nat}
    {f : PFactorS} (h : FacOK ae D A off f) : FacOK ae D A' off f := by
  unfold FacOK at h ⊢
  cases hr : f.reg <;> simp only [hr] at h ⊢
  · exact h
  · exact hA _ h

theorem GOK.mono {ae : ArrEnv} {D : Nat} {A A' : Nat → Prop} (hA : ∀ n, A n → A' n) :
    ∀ (x : QParamPPMAST) (off : Nat), GOK ae D A off x → GOK ae D A' off x
  | .nop, _, _ => by simp only [GOK]
  | .meas _ _, _, h => by simpa only [GOK] using h
  | .measP P dst, off, h => by
      simp only [GOK] at h ⊢
      exact ⟨fun f hf ↦ (h.1 f hf).mono hA, h.2⟩
  | .frameP P, off, h => by
      simp only [GOK] at h ⊢
      exact fun f hf ↦ (h f hf).mono hA
  | .prepMagic sp a, _, h => by
      simp only [GOK] at h ⊢
      exact ⟨hA _ h.1, fun e ↦ ⟨hA _ (h.2 e).1, hA _ (h.2 e).2⟩⟩
  | .parityC _ _ _ _ _, _, h => by simpa only [GOK] using h
  | .ppmRot _ _ _ _ _ _ _ _, _, h => by simpa only [GOK] using h
  | .app a b, off, h => by
      simp only [GOK] at h ⊢
      exact ⟨GOK.mono hA a off h.1, GOK.mono hA b off h.2⟩
  | .cond c b, off, h => by
      simp only [GOK] at h ⊢
      exact ⟨h.1, GOK.mono hA b off h.2⟩
  | .condNot c b, off, h => by
      simp only [GOK] at h ⊢
      exact ⟨h.1, GOK.mono hA b off h.2⟩
  | .prepAutoCcz a, _, h => by
      simp only [GOK] at h ⊢
      exact fun k hk ↦ hA _ (h k hk)
  | .embed o b, off, h => by
      simp only [GOK] at h ⊢
      obtain ⟨n, hn, hb⟩ := h
      exact ⟨n, hn, GOK.mono hA b _ hb⟩
  | .gate _, _, h => by simp [GOK] at h
  | .rot _, _, h => by simp [GOK] at h
  | .ite _ _ _, _, h => by simp [GOK] at h
  | .forRange _ _ _ _, _, h => by simp [GOK] at h
  | .forRangeH _ _ _ _, _, h => by simp [GOK] at h
  | .forRangeDown _ _ _, _, h => by simp [GOK] at h
  | .call _ _ _, _, h => by simp [GOK] at h
  | .frameC _, _, h => by simp [GOK] at h

theorem GOK_seqAll {ae : ArrEnv} {D : Nat} {A : Nat → Prop} {off : Nat} :
    ∀ L : List QParamPPMAST, (∀ x ∈ L, GOK ae D A off x) → GOK ae D A off (QParamPPMAST.seqAll L)
  | [], _ => by simp only [QParamPPMAST.seqAll, GOK]
  | [x], h => by simpa [QParamPPMAST.seqAll] using h x (by simp)
  | x :: y :: L, h => by
      simp only [QParamPPMAST.seqAll, GOK]
      exact ⟨h x (by simp), GOK_seqAll (y :: L) (fun z hz ↦ h z (by simp_all))⟩

theorem locShape_seqAll : ∀ L : List QParamPPMAST, (∀ x ∈ L, locShape x = true) →
    locShape (QParamPPMAST.seqAll L) = true
  | [], _ => rfl
  | [x], h => by simpa [QParamPPMAST.seqAll] using h x (by simp)
  | x :: y :: L, h => by
      simp only [QParamPPMAST.seqAll, locShape, Bool.and_eq_true]
      exact ⟨h x (by simp), locShape_seqAll (y :: L) (fun z hz ↦ h z (by simp_all))⟩

/-! ## Resolution -/

/-- **A policy whose blocks keep the data condition**: the block of a request on a data axis
below `D` acts on the data below `D`. -/
def PolicyOK (ae : ArrEnv) (D : Nat) (pol : Synthesis.Policy) : Prop :=
  ∀ (q : Synthesis.Request) (b : QParamPPMAST) (off : Nat), pol q = some b →
    (∀ f ∈ q.axis, f.reg = .q ∧ off + f.qubit.eval [] ae < D) → DOK ae D off b

theorem resolve_GOK {ae : ArrEnv} {D : Nat} {pol : Synthesis.Policy} (hpol : PolicyOK ae D pol) :
    ∀ (x x' : QParamPPMAST) (off : Nat), Synthesis.resolve pol x = some x' → DOK ae D off x →
      DOK ae D off x'
  | .ppmRot neg axis e m al ah cl ch, x', off, h, hx => by
      simp only [Synthesis.resolve] at h
      simp only [GOK] at hx
      exact hpol _ _ off h hx
  | .app a b, x', off, h, hx => by
      simp only [Synthesis.resolve, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      simp only [GOK] at hx ⊢
      exact ⟨resolve_GOK hpol a a' off ha hx.1, resolve_GOK hpol b b' off hb hx.2⟩
  | .cond c b, x', off, h, hx => by
      simp only [Synthesis.resolve, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      simp only [GOK] at hx ⊢
      exact ⟨hx.1, resolve_GOK hpol b b' off hb hx.2⟩
  | .condNot c b, x', off, h, hx => by
      simp only [Synthesis.resolve, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      simp only [GOK] at hx ⊢
      exact ⟨hx.1, resolve_GOK hpol b b' off hb hx.2⟩
  | .embed o b, x', off, h, hx => by
      simp only [Synthesis.resolve, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      simp only [GOK] at hx ⊢
      obtain ⟨n, hn, hb'⟩ := hx
      exact ⟨n, hn, resolve_GOK hpol b b' _ hb hb'⟩
  | .nop, x', _, h, hx | .meas _ _, x', _, h, hx | .measP _ _, x', _, h, hx
  | .frameP _, x', _, h, hx | .prepMagic _ _, x', _, h, hx | .parityC _ _ _ _ _, x', _, h, hx
  | .prepAutoCcz _, x', _, h, hx => by
      simp only [Synthesis.resolve, Option.some.injEq] at h
      subst h
      exact hx
  | .gate _, _, _, _, hx => by simp [GOK] at hx
  | .rot _, _, _, _, hx => by simp [GOK] at hx
  | .ite _ _ _, _, _, _, hx => by simp [GOK] at hx
  | .forRange _ _ _ _, _, _, _, hx => by simp [GOK] at hx
  | .forRangeH _ _ _ _, _, _, _, hx => by simp [GOK] at hx
  | .forRangeDown _ _ _, _, _, _, hx => by simp [GOK] at hx
  | .call _ _ _, _, _, _, hx => by simp [GOK] at hx
  | .frameC _, _, _, _, hx => by simp [GOK] at hx

theorem rsv_GOK {ae : ArrEnv} {D : Nat} {pol : Synthesis.Policy} (hpol : PolicyOK ae D pol)
    (off : Nat) : ∀ (G G' : List QParamPPMAST), rsv pol G = some G' →
      (∀ x ∈ G, DOK ae D off x) → ∀ x ∈ G', DOK ae D off x
  | [], G', h, _ => by
      simp only [rsv, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
      subst h; simp
  | x :: G, G', h, hG => by
      obtain ⟨x', G'', hx, hr, rfl⟩ := (rsv_cons pol x G G').mp h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact resolve_GOK hpol x _ off hx (hG x (by simp))
      · exact rsv_GOK hpol off G G'' hr (fun z hz ↦ hG z (by simp [hz])) y hy

/-! ## The scoper -/

theorem factor_GOK {ae : ArrEnv} {D : Nat} {off : Nat} {am : AMap} {B : Nat}
    (ham : ∀ e ∈ am, e.2.eval [] ae < B) {f f' : PFactorS} (h : factor am f = some f')
    (hf : FacOK ae D (fun _ ↦ True) off f) : FacOK ae D (· < B) off f' := by
  unfold factor at h
  cases hr : f.reg with
  | q =>
    simp only [hr, Option.some.injEq] at h
    subst h
    unfold FacOK at hf ⊢
    simp only [hr] at hf ⊢
    exact hf
  | anc =>
    simp only [hr, Option.bind_eq_bind, Option.pure_def] at h
    obtain ⟨⟨k, a⟩, hfind, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq] at h
    subst h
    unfold FacOK
    exact ham _ (List.mem_of_find?_eq_some hfind)

theorem axis_mem {am : AMap} : ∀ (ps ps' : List PFactorS), axis am ps = some ps' →
    ∀ f' ∈ ps', ∃ f ∈ ps, factor am f = some f'
  | [], ps', h, f', hf' => by
      simp only [axis, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
      subst h; simp at hf'
  | p :: ps, ps', h, f', hf' => by
      simp only [axis, List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨p', hp, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨qs, hqs, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.some.injEq] at h
      subst h
      rcases List.mem_cons.mp hf' with rfl | hf'
      · exact ⟨p, by simp, hp⟩
      · obtain ⟨f, hf, e⟩ := axis_mem ps qs hqs f' hf'
        exact ⟨f, by simp [hf], e⟩

/-- **The scoper gives every preparation a site below its final base**, keeps the data
condition, and leaves a program of the located shape. -/
theorem inlineAt_GOK (genv : PPMGadgetEnv) {ae : ArrEnv} {D : Nat} :
    ∀ (fuel : Nat) (base : GExpr) (am : AMap) (x : QParamPPMAST) (r : Result) (off : Nat),
      inlineAt genv fuel base am x = some r → DOK ae D off x →
      (∀ e ∈ am, e.2.eval [] ae < base.eval [] ae) →
      GOK ae D (· < r.2.1.eval [] ae) off r.1 ∧ locShape r.1 = true ∧
        base.eval [] ae ≤ r.2.1.eval [] ae ∧ ∀ e ∈ r.2.2, e.2.eval [] ae < r.2.1.eval [] ae
  | 0, _, _, _, _, _, h, _, _ => by simp [inlineAt] at h
  | fuel + 1, base, am, x, r, off, h, hx, ham => by
    cases x with
    | nop =>
        simp [inlineAt] at h; subst h
        exact ⟨by simp only [GOK], rfl, le_rfl, ham⟩
    | meas q c =>
        simp [inlineAt] at h; subst h
        exact ⟨by simpa only [GOK] using hx, rfl, le_rfl, ham⟩
    | parityC v n s q d =>
        simp [inlineAt] at h; subst h
        exact ⟨by simpa only [GOK] using hx, rfl, le_rfl, ham⟩
    | measP ps c =>
        simp only [inlineAt, Option.bind_eq_bind, Option.pure_def] at h
        obtain ⟨ps', hps, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        simp only [GOK] at hx ⊢
        refine ⟨⟨fun f' hf' ↦ ?_, hx.2⟩, rfl, le_rfl, ham⟩
        obtain ⟨f, hf, e⟩ := axis_mem ps ps' hps f' hf'
        exact factor_GOK ham e (hx.1 f hf)
    | frameP ps =>
        simp only [inlineAt, Option.bind_eq_bind, Option.pure_def] at h
        obtain ⟨ps', hps, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        simp only [GOK] at hx ⊢
        refine ⟨fun f' hf' ↦ ?_, rfl, le_rfl, ham⟩
        obtain ⟨f, hf, e⟩ := axis_mem ps ps' hps f' hf'
        exact factor_GOK ham e (hx f hf)
    | prepMagic sp a =>
        simp only [inlineAt] at h
        split at h
        · cases h
          simp only [GOK]
          simp only [addIndex_eval, nexpr_eval]
          refine ⟨⟨by omega, fun _ ↦ ⟨by omega, by omega⟩⟩, rfl, by omega, fun e he ↦ ?_⟩
          simp only [List.mem_cons] at he
          rcases he with rfl | rfl | rfl | he
          · simp only [addIndex_eval, nexpr_eval]; omega
          · simp only [addIndex_eval, nexpr_eval]; omega
          · simp only; omega
          · have := ham e he; omega
        · rename_i hs
          cases h
          simp only [GOK]
          simp only [addIndex_eval, nexpr_eval]
          refine ⟨⟨by omega, fun e ↦ by subst e; simp at hs⟩, rfl, by omega, fun e he ↦ ?_⟩
          rcases List.mem_cons.mp he with rfl | he
          · simp only; omega
          · have := ham e he; omega
    | prepAutoCcz a =>
        simp only [inlineAt] at h
        cases h
        simp only [GOK, addIndex_eval, nexpr_eval]
        refine ⟨fun k hk ↦ by omega, rfl, by omega, fun e he ↦ ?_⟩
        simp only [List.mem_cons] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | he
        all_goals first
          | (have := ham e he; omega)
          | (simp only [addIndex_eval, nexpr_eval]; omega)
    | app a b =>
        simp only [inlineAt, Option.bind_eq_bind, Option.pure_def] at h
        obtain ⟨⟨a', na, ama⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨b', nb, amb⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        simp only [GOK] at hx
        obtain ⟨ga, sa, la, ma⟩ := inlineAt_GOK genv fuel base am a _ off ha hx.1 ham
        obtain ⟨gb, sb, lb, mb⟩ := inlineAt_GOK genv fuel na ama b _ off hb hx.2 ma
        simp only [GOK, locShape, Bool.and_eq_true] at ga gb ⊢
        exact ⟨⟨GOK.mono (fun n hn ↦ lt_of_lt_of_le hn lb) _ _ ga, gb⟩, ⟨sa, sb⟩,
          le_trans la lb, mb⟩
    | cond c b =>
        simp only [inlineAt, Option.bind_eq_bind, Option.pure_def] at h
        obtain ⟨⟨b', nb, amb⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        simp only [GOK] at hx
        obtain ⟨gb, sb, lb, -⟩ := inlineAt_GOK genv fuel base am b _ off hb hx.2 ham
        simp only [GOK, locShape] at gb ⊢
        refine ⟨⟨hx.1, gb⟩, sb, lb, fun e he ↦ ?_⟩
        split at he
        · exact lt_of_lt_of_le (ham e he) lb
        · simp at he
    | condNot c b =>
        simp only [inlineAt, Option.bind_eq_bind, Option.pure_def] at h
        obtain ⟨⟨b', nb, amb⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        simp only [GOK] at hx
        obtain ⟨gb, sb, lb, -⟩ := inlineAt_GOK genv fuel base am b _ off hb hx.2 ham
        simp only [GOK, locShape] at gb ⊢
        refine ⟨⟨hx.1, gb⟩, sb, lb, fun e he ↦ ?_⟩
        split at he
        · exact lt_of_lt_of_le (ham e he) lb
        · simp at he
    | embed o b =>
        simp only [GOK] at hx
        obtain ⟨n, rfl, hb'⟩ := hx
        simp only [inlineAt, Option.bind_eq_bind, Option.pure_def] at h
        obtain ⟨⟨b', nb, amb⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        rw [show (GExpr.lit n).freeVars [] = [] from rfl, substEWithAvoid_nil] at hb
        obtain ⟨gb, sb, lb, mb⟩ := inlineAt_GOK genv fuel base am b _ _ hb hb' ham
        simp only [GOK, locShape] at gb ⊢
        exact ⟨⟨n, rfl, gb⟩, sb, lb, mb⟩
    | ppmRot _ _ _ _ _ _ _ _ => simp [inlineAt] at h
    | gate g => simp [GOK] at hx
    | rot r => simp [GOK] at hx
    | ite p a b => simp [GOK] at hx
    | forRange v lo hi b => simp [GOK] at hx
    | forRangeH v lo hi b => simp [GOK] at hx
    | forRangeDown v hi b => simp [GOK] at hx
    | call n args pl => simp [GOK] at hx
    | frameC r => simp [GOK] at hx

theorem scopeL_GOK (genv : PPMGadgetEnv) {ae : ArrEnv} {D : Nat} (F : Nat) (off : Nat) :
    ∀ (L : List QParamPPMAST) (base : GExpr) (am : AMap) (outs : List QParamPPMAST) (b : GExpr)
      (am' : AMap), scopeL genv F base am L = some (outs, b, am') →
      (∀ x ∈ L, DOK ae D off x) → (∀ e ∈ am, e.2.eval [] ae < base.eval [] ae) →
      (∀ x ∈ outs, GOK ae D (· < b.eval [] ae) off x ∧ locShape x = true) ∧
        base.eval [] ae ≤ b.eval [] ae ∧ ∀ e ∈ am', e.2.eval [] ae < b.eval [] ae
  | [], base, am, outs, b, am', h, _, ham => by
      simp only [scopeL, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨by simp, le_rfl, ham⟩
  | x :: L, base, am, outs, b, am', h, hL, ham => by
      simp only [scopeL, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨⟨x', b1, am1⟩, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨L', b2, am2⟩, hL', h⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨g1, s1, l1, m1⟩ := inlineAt_GOK genv F base am x _ off hx (hL x (by simp)) ham
      obtain ⟨g2, l2, m2⟩ := scopeL_GOK genv F off L b1 am1 L' b2 am2 hL'
        (fun y hy ↦ hL y (by simp [hy])) m1
      refine ⟨fun y hy ↦ ?_, le_trans l1 l2, m2⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨GOK.mono (fun n hn ↦ lt_of_lt_of_le hn l2) _ _ g1, s1⟩
      · exact g2 y hy

/-! ## The allocator -/

theorem alloc_cond_raw (cfg : Placement) (base : GExpr) (cm : CMap) (c : CSite)
    (p : QParamPPMAST) :
    allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff base cm (.cond c p) =
      (controlWire ⟨base, cm⟩ c).bind (fun w ↦
        (allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff base cm p).map
          (fun r ↦ (Circ.cif w r.1, r.2.1, r.2.2))) :=
  alloc_cond_eq' cfg ⟨base, cm⟩ c p

theorem alloc_condNot_raw (cfg : Placement) (base : GExpr) (cm : CMap) (c : CSite)
    (p : QParamPPMAST) :
    allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff base cm (.condNot c p) =
      (controlWire ⟨base, cm⟩ c).bind (fun w ↦
        (allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff base cm p).map
          (fun r ↦ (Circ.seq (.X w) (Circ.seq (Circ.cif w r.1) (.X w)), r.2.1, r.2.2))) :=
  alloc_condNot_eq cfg ⟨base, cm⟩ c p

/-- The allocator's record cursor never decreases. -/
theorem alloc_mono {ae : ArrEnv} : ∀ (x : QParamPPMAST) (cfg : Placement) (base : GExpr)
    (cm : CMap) (c : Circ) (base' : GExpr) (cm' : CMap), locShape x = true →
    allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff base cm x = some (c, base', cm') →
    base.eval [] ae ≤ base'.eval [] ae
  | .nop, cfg, base, cm, c, base', cm', _, h => by
      simp only [allocCircAt, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h; exact le_rfl
  | .gate g, cfg, base, cm, c, base', cm', _, h => by
      simp only [allocCircAt, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h; exact le_rfl
  | .meas q k, cfg, base, cm, c, base', cm', _, h => by
      simp only [allocCircAt, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h; exact le_rfl
  | .frameP P, cfg, base, cm, c, base', cm', _, h => by
      simp only [allocCircAt, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h; exact le_rfl
  | .measP P dst, cfg, base, cm, c, base', cm', _, h => by
      obtain ⟨idx, reg⟩ := dst
      cases reg <;> simp only [allocCircAt, Option.some.injEq, Prod.mk.injEq] at h <;>
        obtain ⟨-, rfl, -⟩ := h
      · exact le_rfl
      · simp only [nexpr_eval]; omega
  | .prepMagic sp a, cfg, base, cm, c, base', cm', _, h => by
      simp only [allocCircAt] at h
      split at h <;>
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨c0, -, h⟩ := h
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        simp only [nexpr_eval]; omega
  | .parityC v n s q d, cfg, base, cm, c, base', cm', _, h => by
      simp only [allocCircAt] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        simp only [nexpr_eval]; omega
      · simp at h
  | .app a b, cfg, base, cm, c, base', cm', hs, h => by
      simp only [locShape, Bool.and_eq_true] at hs
      obtain ⟨ca, b1, cm1, cb, ha, hb, -⟩ := (alloc_app_some_iff _ _ _ _ _ _ _ _ _ _ _).mp h
      exact le_trans (alloc_mono a cfg base cm ca b1 cm1 hs.1 ha)
        (alloc_mono b cfg b1 cm1 cb base' cm' hs.2 hb)
  | .cond cs b, cfg, base, cm, c, base', cm', hs, h => by
      rw [alloc_cond_raw] at h
      cases hw : controlWire ⟨base, cm⟩ cs with
      | none => simp [hw] at h
      | some w =>
        simp only [hw, Option.bind_some, Option.map_eq_some_iff] at h
        obtain ⟨⟨cb, b2, cm2⟩, hb, heq⟩ := h
        simp only [Prod.mk.injEq] at heq
        obtain ⟨-, rfl, -⟩ := heq
        exact alloc_mono b cfg base cm cb b2 cm2 hs hb
  | .condNot cs b, cfg, base, cm, c, base', cm', hs, h => by
      rw [alloc_condNot_raw] at h
      cases hw : controlWire ⟨base, cm⟩ cs with
      | none => simp [hw] at h
      | some w =>
        simp only [hw, Option.bind_some, Option.map_eq_some_iff] at h
        obtain ⟨⟨cb, b2, cm2⟩, hb, heq⟩ := h
        simp only [Prod.mk.injEq] at heq
        obtain ⟨-, rfl, -⟩ := heq
        exact alloc_mono b cfg base cm cb b2 cm2 hs hb
  | .prepAutoCcz a, cfg, base, cm, c, base', cm', _, h => by
      simp only [allocCircAt, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      simp only [nexpr_eval]; omega
  | .embed o b, cfg, base, cm, c, base', cm', hs, h =>
      alloc_mono b { cfg with dataOff := .add cfg.dataOff o } base cm c base' cm' hs h
  | .rot _, _, _, _, _, _, _, hs, _ => by simp [locShape, isLeaf] at hs
  | .ite _ _ _, _, _, _, _, _, _, hs, _ => by simp [locShape, isLeaf] at hs
  | .forRange _ _ _ _, _, _, _, _, _, _, hs, _ => by simp [locShape, isLeaf] at hs
  | .forRangeH _ _ _ _, _, _, _, _, _, _, hs, _ => by simp [locShape, isLeaf] at hs
  | .forRangeDown _ _ _, _, _, _, _, _, _, hs, _ => by simp [locShape, isLeaf] at hs
  | .call _ _ _, _, _, _, _, _, _, hs, _ => by simp [locShape, isLeaf] at hs
  | .ppmRot _ _ _ _ _ _ _ _, _, _, _, _, _, _, hs, _ => by simp [locShape, isLeaf] at hs
  | .frameC _, _, _, _, _, _, _, hs, _ => by simp [locShape, isLeaf] at hs

theorem fac_wire {ae : ArrEnv} {D B ancB mB : Nat} {cfg : Placement} {o : Nat} (hD : D ≤ ancB)
    (hA : ancB + B ≤ mB) (ha : cfg.ancBase.eval [] ae = ancB) (ho : cfg.dataOff.eval [] ae = o)
    {f : PFactorS} (h : FacOK ae D (· < B) o f) :
    (wireOf cfg.ancBase cfg.dataOff f).eval [] ae < mB := by
  unfold FacOK at h
  unfold wireOf
  cases hr : f.reg <;> simp only [hr] at h ⊢ <;> simp only [nexpr_eval] <;> omega

theorem controlWire_lt {ae : ArrEnv} {dim : Nat} {base : GExpr} {cm : CMap} {cs : CSite}
    {w : GExpr} (hw : controlWire ⟨base, cm⟩ cs = some w)
    (hc : cs.reg = .c → cs.idx.eval [] ae < dim) (hcm : ∀ e ∈ cm, e.2.eval [] ae < dim) :
    w.eval [] ae < dim := by
  obtain ⟨idx, reg⟩ := cs
  cases reg with
  | c =>
    simp only [controlWire, Option.some.injEq] at hw
    subst hw
    exact hc rfl
  | m =>
    simp only [controlWire] at hw
    obtain ⟨e, hfind, rfl⟩ := Option.map_eq_some_iff.mp hw
    exact hcm e (List.mem_of_find?_eq_some hfind)

/-- **With the layout and the fit, the allocator's circuit passes the checker.**  Data below
`D`, `B` ancilla sites from `ancB`, `R` records from `mB`, the parity workspace `mA` on the
device; the program has the data condition with ancilla sites below `B`, and its allocation ends
within `R` records. -/
theorem alloc_circOK {ae : ArrEnv} {dim D B R ancB mB mA : Nat} (hD : D ≤ ancB)
    (hA : ancB + B ≤ mB) (hR : mB + R ≤ mA) (hM : mA < dim) :
    ∀ (x : QParamPPMAST) (cfg : Placement) (o : Nat) (base : GExpr) (cm : CMap) (c : Circ)
      (base' : GExpr) (cm' : CMap),
      cfg.ancBase.eval [] ae = ancB → cfg.mBase.eval [] ae = mB → cfg.measAnc.eval [] ae = mA →
      cfg.dataOff.eval [] ae = o → GOK ae D (· < B) o x → locShape x = true →
      allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff base cm x = some (c, base', cm') →
      base'.eval [] ae ≤ R → (∀ e ∈ cm, e.2.eval [] ae < dim) →
      circOKB ae dim [] 0 c = true ∧ ∀ e ∈ cm', e.2.eval [] ae < dim
  | .nop, cfg, o, base, cm, c, base', cm', _, _, _, _, _, _, h, _, hcm => by
      simp only [allocCircAt, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, hcm⟩
  | .meas q k, cfg, o, base, cm, c, base', cm', ha, hmb, hma, ho, hx, _, h, hbR, hcm => by
      simp only [GOK] at hx
      have hok := progOKB_meas (dim := dim) cfg ⟨base, cm⟩ ae [] q k
        (by simp only [nexpr_eval]; omega) (by omega)
      have hc := progOKB_circ hok h
      simp only [allocCircAt, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      exact ⟨hc, hcm⟩
  | .frameP P, cfg, o, base, cm, c, base', cm', ha, hmb, hma, ho, hx, _, h, hbR, hcm => by
      simp only [GOK] at hx
      have hok := progOKB_frameP (dim := dim) cfg ⟨base, cm⟩ ae [] P
        (fun f hf ↦ by have := fac_wire hD hA ha ho (hx f hf); omega)
      have hc := progOKB_circ hok h
      simp only [allocCircAt, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      exact ⟨hc, hcm⟩
  | .measP P dst, cfg, o, base, cm, c, base', cm', ha, hmb, hma, ho, hx, _, h, hbR, hcm => by
      simp only [GOK] at hx
      obtain ⟨idx, reg⟩ := dst
      have hP : ∀ f ∈ P, (wireOf cfg.ancBase cfg.dataOff f).eval [] ae < dim ∧
          (wireOf cfg.ancBase cfg.dataOff f).eval [] ae ≠ cfg.measAnc.eval [] ae := by
        intro f hf
        have := fac_wire hD hA ha ho (hx.1 f hf)
        constructor <;> omega
      have hm : cfg.measAnc.eval [] ae < dim := by omega
      cases reg with
      | c =>
        have hok := progOKB_measP (dim := dim) cfg ⟨base, cm⟩ ae [] P ⟨idx, .c⟩ hP hm
          (by show idx.eval [] ae < dim
              have := hx.2 rfl
              simp only at this
              omega)
        have hc := progOKB_circ hok h
        simp only [allocCircAt, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, rfl⟩ := h
        exact ⟨hc, hcm⟩
      | m =>
        have h0 := h
        simp only [allocCircAt, Option.some.injEq, Prod.mk.injEq] at h0
        obtain ⟨-, rfl, rfl⟩ := h0
        simp only [nexpr_eval] at hbR
        have hw : (GExpr.add cfg.mBase base).eval [] ae < dim := by
          simp only [nexpr_eval]; omega
        have hok := progOKB_measP (dim := dim) cfg ⟨base, cm⟩ ae [] P ⟨idx, .m⟩ hP hm hw
        refine ⟨progOKB_circ hok h, fun e he ↦ ?_⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact hw
        · exact hcm e he
  | .prepMagic sp a, cfg, o, base, cm, c, base', cm', ha, hmb, hma, ho, hx, _, h, hbR, hcm => by
      simp only [GOK] at hx
      have h0 := h
      simp only [allocCircAt] at h0
      by_cases hs : sp = .cczState
      · subst hs
        simp only [beq_self_eq_true, ite_true, Option.map_eq_some_iff] at h0
        obtain ⟨c0, -, h0⟩ := h0
        simp only [Prod.mk.injEq] at h0
        obtain ⟨-, rfl, rfl⟩ := h0
        simp only [nexpr_eval] at hbR
        obtain ⟨h1, h2⟩ := hx.2 rfl
        have hok := progOKB_prepCcz (dim := dim) cfg ⟨base, cm⟩ ae [] a
          (by simp only [nexpr_eval]; omega) (by simp only [nexpr_eval]; omega)
        exact ⟨progOKB_circ hok h, hcm⟩
      · have hb : (sp == MagicSpecies.cczState) = false := by cases sp <;> simp_all
        simp only [hb, Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at h0
        obtain ⟨c0, -, h0⟩ := h0
        simp only [Prod.mk.injEq] at h0
        obtain ⟨-, rfl, rfl⟩ := h0
        simp only [nexpr_eval] at hbR
        have hok := progOKB_prepMagic (dim := dim) cfg ⟨base, cm⟩ ae [] sp a hs
          (by simp only [nexpr_eval]; omega) (by simp only [nexpr_eval]; omega)
        exact ⟨progOKB_circ hok h, hcm⟩
  | .parityC v n s q d, cfg, o, base, cm, c, base', cm', ha, hmb, hma, ho, hx, _, h, hbR,
      hcm => by
      simp only [GOK] at hx
      obtain ⟨len, rfl, hs, hd, hk⟩ := hx
      obtain ⟨sidx, sreg⟩ := s
      obtain ⟨didx, dreg⟩ := d
      simp only at hs hd
      subst hs hd
      have h0 := h
      simp only [allocCircAt, Option.some.injEq, Prod.mk.injEq] at h0
      obtain ⟨-, rfl, rfl⟩ := h0
      simp only [nexpr_eval] at hbR
      have hw : (GExpr.add cfg.mBase base).eval [] ae < dim := by
        simp only [nexpr_eval]; omega
      have hok := progOKB_parityC (dim := dim) cfg ⟨base, cm⟩ ae [] v len sidx q didx hw
        (fun k hk' ↦ by
          have := hk k hk'
          simp only at this
          omega)
      refine ⟨progOKB_circ hok h, fun e he ↦ ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact hw
      · exact hcm e he
  | .app a b, cfg, o, base, cm, c, base', cm', ha, hmb, hma, ho, hx, hs, h, hbR, hcm => by
      simp only [GOK] at hx
      simp only [locShape, Bool.and_eq_true] at hs
      obtain ⟨ca, b1, cm1, cb, ha', hb', rfl⟩ := (alloc_app_some_iff _ _ _ _ _ _ _ _ _ _ _).mp h
      have hm := alloc_mono (ae := ae) b cfg b1 cm1 cb base' cm' hs.2 hb'
      obtain ⟨c1, i1⟩ := alloc_circOK hD hA hR hM a cfg o base cm ca b1 cm1 ha hmb hma ho hx.1
        hs.1 ha' (le_trans hm hbR) hcm
      obtain ⟨c2, i2⟩ := alloc_circOK hD hA hR hM b cfg o b1 cm1 cb base' cm' ha hmb hma ho hx.2
        hs.2 hb' hbR i1
      exact ⟨by simp only [circOKB, c1, c2, Bool.and_self], i2⟩
  | .cond cs b, cfg, o, base, cm, c, base', cm', ha, hmb, hma, ho, hx, hs, h, hbR, hcm => by
      simp only [GOK] at hx
      rw [alloc_cond_raw] at h
      cases hw : controlWire ⟨base, cm⟩ cs with
      | none => simp [hw] at h
      | some w =>
        simp only [hw, Option.bind_some, Option.map_eq_some_iff] at h
        obtain ⟨⟨cb, b2, cm2⟩, hb, heq⟩ := h
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl, rfl⟩ := heq
        obtain ⟨c1, i1⟩ := alloc_circOK hD hA hR hM b cfg o base cm cb b2 cm2 ha hmb hma ho hx.2
          hs hb hbR hcm
        have hwd : w.eval [] ae < dim :=
          controlWire_lt hw (fun hr ↦ by have := hx.1 hr; omega) hcm
        exact ⟨by simp only [circOKB, c1, hwd, decide_true, Bool.and_self], i1⟩
  | .condNot cs b, cfg, o, base, cm, c, base', cm', ha, hmb, hma, ho, hx, hs, h, hbR, hcm => by
      simp only [GOK] at hx
      rw [alloc_condNot_raw] at h
      cases hw : controlWire ⟨base, cm⟩ cs with
      | none => simp [hw] at h
      | some w =>
        simp only [hw, Option.bind_some, Option.map_eq_some_iff] at h
        obtain ⟨⟨cb, b2, cm2⟩, hb, heq⟩ := h
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl, rfl⟩ := heq
        obtain ⟨c1, i1⟩ := alloc_circOK hD hA hR hM b cfg o base cm cb b2 cm2 ha hmb hma ho hx.2
          hs hb hbR hcm
        have hwd : w.eval [] ae < dim :=
          controlWire_lt hw (fun hr ↦ by have := hx.1 hr; omega) hcm
        exact ⟨by simp only [circOKB, c1, hwd, Nat.zero_add, decide_true, Bool.and_self], i1⟩
  | .prepAutoCcz a, cfg, o, base, cm, c, base', cm', ha, hmb, hma, ho, hx, _, h, hbR, hcm => by
      simp only [GOK] at hx
      have h0 := h
      simp only [allocCircAt, Option.some.injEq, Prod.mk.injEq] at h0
      obtain ⟨-, rfl, rfl⟩ := h0
      simp only [nexpr_eval] at hbR
      have h8 := hx 8 (by omega)
      have hok := progOKB_prepAutoCcz (dim := dim) cfg ⟨base, cm⟩ ae [] a
        (by simp only [nexpr_eval]; omega) (by simp only [nexpr_eval]; omega)
      exact ⟨progOKB_circ hok h, hcm⟩
  | .embed e b, cfg, o, base, cm, c, base', cm', ha, hmb, hma, ho, hx, hs, h, hbR, hcm => by
      simp only [GOK] at hx
      obtain ⟨n, rfl, hb⟩ := hx
      exact alloc_circOK hD hA hR hM b { cfg with dataOff := .add cfg.dataOff (.lit n) } (o + n)
        base cm c base' cm' ha hmb hma (by simp only [nexpr_eval]; omega) hb hs h hbR hcm
  | .ppmRot _ _ _ _ _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, hs, _, _, _ => by
      simp [locShape, isLeaf] at hs
  | .gate _, _, _, _, _, _, _, _, _, _, _, _, hx, _, _, _, _ => by simp [GOK] at hx
  | .rot _, _, _, _, _, _, _, _, _, _, _, _, hx, _, _, _, _ => by simp [GOK] at hx
  | .ite _ _ _, _, _, _, _, _, _, _, _, _, _, _, hx, _, _, _, _ => by simp [GOK] at hx
  | .forRange _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, hx, _, _, _, _ => by simp [GOK] at hx
  | .forRangeH _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, hx, _, _, _, _ => by simp [GOK] at hx
  | .forRangeDown _ _ _, _, _, _, _, _, _, _, _, _, _, _, hx, _, _, _, _ => by simp [GOK] at hx
  | .call _ _ _, _, _, _, _, _, _, _, _, _, _, _, hx, _, _, _, _ => by simp [GOK] at hx
  | .frameC _, _, _, _, _, _, _, _, _, _, _, _, hx, _, _, _, _ => by simp [GOK] at hx

/-! ## The checker, from the data condition -/

/-- **The checker holds for a fitted program with the data condition.**  With the layout
(data below `D ≤ ab`, `Bmax` sites, `Rmax` records, the parity workspace on the device), a policy
whose blocks keep the data condition, and the footprint within the layout, the instantiated
program's data condition gives `groundOKB`. -/
theorem groundOKB_of_data {policy : Synthesis.Policy} {genv : PPMGadgetEnv} {f F : Nat}
    {ae : ArrEnv} {dim D Bmax Rmax ab mb ma : Nat} {env : VarEnv} {p : QParamPPMAST} {b r : Nat}
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim)
    (hpol : PolicyOK ae D policy)
    (hfit : groundFit policy genv f F ae ab mb ma env p = some (b, r)) (hb : b ≤ Bmax)
    (hr : r ≤ Rmax)
    (hdata : ∀ G, inst genv ae f env p = some G → ∀ x ∈ G, DOK ae D 0 x) :
    groundOKB policy genv f F ae dim ab mb ma env p = true := by
  obtain ⟨Gp, G', outs, bx, am', circ, next, cm, hi, hv, hs, ha, hbx, hnext⟩ :=
    groundFit_some hfit
  have h1 := rsv_GOK hpol 0 Gp G' hv (hdata Gp hi)
  obtain ⟨h2, -, -⟩ := scopeL_GOK genv F 0 G' (.lit 0) [] outs bx am' hs h1 (by simp)
  have h3 : GOK ae D (· < Bmax) 0 (QParamPPMAST.seqAll outs) :=
    GOK_seqAll outs (fun x hx ↦ GOK.mono (fun n hn ↦ by omega) _ _ (h2 x hx).1)
  have hshape := locShape_seqAll outs (fun x hx ↦ (h2 x hx).2)
  obtain ⟨hc, -⟩ := alloc_circOK hD hA hR hM (QParamPPMAST.seqAll outs) (rootCfg ab mb ma) 0
    (.lit 0) [] circ next cm rfl rfl rfl rfl h3 hshape ha (by omega) (by simp)
  simp only [groundOKB, hi, hv, hs]
  exact (progOKB_iff _ _ _ _ _ _).mpr ⟨hshape, circ, next, cm, ha, hc⟩

#verify_clean inlineAt_GOK
#verify_clean alloc_circOK
#verify_clean groundOKB_of_data

/-! ## The data condition of the pass chain's output

`W`: the compiled fragment instantiates, and every instruction of its instantiation has the data
condition.  It is proved by the induction of `level_sound`/`item_sound`, over the same admission
(`AdmitL`), for the synthesised runs `SynthOK` admits and any call rule (`CallW`), which the call
depth discharges (`callW`). -/

section Chain

open FormalRV.QParamSpecPPM.DJTransport (measNorm)
open FormalRV.QParamSpecPPM.ScopedCheckedRun (merged)
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)
open FormalRV.QParamSpecPPM.SymbolicPauliExchange (DataAxis wire)

/-- A rotation axis on the data below `D`, at offset `off`, read at `env`. -/
def AxisOK (ae : ArrEnv) (D : Nat) (env : VarEnv) (off : Nat) (P : List PFactorS) : Prop :=
  ∀ f ∈ P, f.reg = .q ∧ off + f.qubit.eval env ae < D

theorem axisOK_fac {ae : ArrEnv} {D off : Nat} {P : List PFactorS} (h : AxisOK ae D [] off P) :
    ∀ f ∈ P, FacOK ae D (fun _ ↦ True) off f := by
  intro f hf
  simp only [FacOK, (h f hf).1]
  exact (h f hf).2

theorem fac_anc (ae : ArrEnv) (D off : Nat) (s : GExpr) (k : FormalRV.PPM.Prog.PKind) :
    FacOK ae D (fun _ ↦ True) off ⟨s, k, .anc⟩ := by
  simp [FacOK]

theorem quarter_DOK {ae : ArrEnv} {D off : Nat} (site m0 m1 : GExpr) (r : RotSym)
    (h : AxisOK ae D [] off r.axis) :
    ∀ x ∈ NamedQuarterAllocation.instructions site m0 m1 r, DOK ae D off x := by
  have hax := axisOK_fac h
  intro x hx
  simp only [NamedQuarterAllocation.instructions, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with (rfl | rfl | rfl | rfl | rfl) | hx
  · simp [GOK]
  · simp only [GOK]
    refine ⟨fun f hf ↦ ?_, by simp⟩
    rcases List.mem_append.mp hf with hf | hf
    · exact hax f hf
    · simp only [List.mem_singleton] at hf
      subst hf
      exact fac_anc ae D off _ _
  · simp only [GOK]
    refine ⟨fun f hf ↦ ?_, by simp⟩
    simp only [List.mem_singleton] at hf
    subst hf
    exact fac_anc ae D off _ _
  · simp only [GOK]
    exact ⟨by simp, hax⟩
  · simp only [GOK]
    exact ⟨by simp, hax⟩
  · split at hx
    · simp only [List.mem_singleton] at hx
      subst hx
      simp only [GOK]
      exact hax
    · simp at hx

theorem T_DOK {ae : ArrEnv} {D off : Nat} (a b c m0 m1 m2 m3 m4 m5 : GExpr) (r : RotSym)
    (h : AxisOK ae D [] off r.axis) :
    ∀ x ∈ NamedTAllocation.instructions a b c m0 m1 m2 m3 m4 m5 r, DOK ae D off x := by
  have hax := axisOK_fac h
  intro x hx
  simp only [NamedTAllocation.instructions, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with (rfl | rfl | rfl | rfl | rfl) | hx
  · simp [GOK]
  · simp only [GOK]
    refine ⟨fun f hf ↦ ?_, by simp⟩
    rcases List.mem_append.mp hf with hf | hf
    · exact hax f hf
    · simp only [List.mem_singleton] at hf
      subst hf
      exact fac_anc ae D off _ _
  · simp only [GOK]
    refine ⟨fun f hf ↦ ?_, by simp⟩
    simp only [List.mem_singleton] at hf
    subst hf
    exact fac_anc ae D off _ _
  · simp only [GOK]
    exact ⟨by simp, hax⟩
  · simp only [GOK]
    exact ⟨by simp, GOK_seqAll _ (quarter_DOK b m2 m3 ⟨false, .lit 2, r.axis⟩ h)⟩
  · split at hx
    · exact quarter_DOK c m4 m5 ⟨true, .lit 2, r.axis⟩ h x hx
    · simp at hx

theorem tmplList_DOK {ae : ArrEnv} {D off : Nat} (a b c : GExpr) (m : Nat → GExpr) (r : RotSym)
    (h : AxisOK ae D [] off r.axis) : ∀ x ∈ tmplList a b c m r, DOK ae D off x := by
  unfold tmplList
  split
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    simp only [GOK]
    exact axisOK_fac h
  · exact quarter_DOK _ _ _ _ h
  · exact T_DOK _ _ _ _ _ _ _ _ _ _ h
  · intro x hx
    simp at hx

theorem axisOK_groundRot {ae : ArrEnv} {D : Nat} {env : VarEnv} {off : Nat} {r : RotSym}
    (h : AxisOK ae D env off r.axis) : AxisOK ae D [] off (groundRot env ae r).axis := by
  intro f hf
  simp only [groundRot, List.mem_map] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  simpa [litF, litE, nexpr_eval] using h g hg

/-- **A P6 block at a parameter point has the data condition**, when its rotations' axes are
on the data. -/
theorem groundBlock_DOK {ae : ArrEnv} {D off : Nat} (env : VarEnv) (σ : Cursor) :
    ∀ (rs : List RotSym) (n mn : Nat), (∀ r ∈ rs, AxisOK ae D env off r.axis) →
      ∀ x ∈ groundBlock env ae σ n mn rs, DOK ae D off x
  | [], _, _, _ => by simp [groundBlock]
  | r :: rs, n, mn, h => by
      intro x hx
      simp only [groundBlock, List.mem_append] at hx
      rcases hx with hx | hx
      · exact tmplList_DOK _ _ _ _ _ (axisOK_groundRot (h r (by simp))) x hx
      · exact groundBlock_DOK env σ rs _ _ (fun y hy ↦ h y (by simp [hy])) x hx

/-- The run check puts every merged rotation's axis on the data. -/
theorem check_axes {ae : ArrEnv} {D : Nat} {env : VarEnv} {off : Nat} {c : Circ}
    (hc : check D env ae off c = true) : ∀ r ∈ merged c, AxisOK ae D env off r.axis := by
  intro r hr f hf
  have h := ScopedCheckedRunIntervals.merged_axes D env ae off c hc r hr
  have hq := h.quantum f hf
  have hb := h.bounded f hf
  simp only [wire, hq, PReg.offset] at hb
  exact ⟨hq, hb⟩

/-- **The claim for one compiled fragment** at a parameter point and data offset: it
instantiates, and every instruction of the instantiation has the data condition. -/
def W (genv : PPMGadgetEnv) (ae : ArrEnv) (D : Nat) (env : VarEnv) (off : Nat)
    (out : QParamPPMAST) : Prop :=
  ∃ G, Inst genv ae env out G ∧ ∀ x ∈ G, DOK ae D off x

variable {genv : PPMGadgetEnv} {ae : ArrEnv} {D : Nat}

theorem W.seq {env : VarEnv} {off : Nat} {a b : QParamPPMAST} (h1 : W genv ae D env off a)
    (h2 : W genv ae D env off b) : W genv ae D env off (.app a b) := by
  obtain ⟨G1, i1, d1⟩ := h1
  obtain ⟨G2, i2, d2⟩ := h2
  refine ⟨G1 ++ G2, i1.app i2, fun x hx ↦ ?_⟩
  rcases List.mem_append.mp hx with h | h
  · exact d1 x h
  · exact d2 x h

theorem W.seqAll {env : VarEnv} {off : Nat} {A B : List QParamPPMAST}
    (h1 : W genv ae D env off (QParamPPMAST.seqAll A))
    (h2 : W genv ae D env off (QParamPPMAST.seqAll B)) :
    W genv ae D env off (QParamPPMAST.seqAll (A ++ B)) := by
  obtain ⟨G1, i1, d1⟩ := h1
  obtain ⟨G2, i2, d2⟩ := h2
  refine ⟨G1 ++ G2, Inst.seqAll_append i1 i2, fun x hx ↦ ?_⟩
  rcases List.mem_append.mp hx with h | h
  · exact d1 x h
  · exact d2 x h

theorem W.skip (env : VarEnv) (off : Nat) : W genv ae D env off .nop :=
  ⟨[], ⟨1, rfl⟩, by simp⟩

theorem W.block (env : VarEnv) (off : Nat) (σ : Cursor) (rs : List RotSym) (n mn : Nat)
    (hp : ∀ r ∈ rs, closedE r.exp = true ∧ PrimitiveRotation.depth r ≤ 3)
    (hax : ∀ r ∈ rs, AxisOK ae D env off r.axis) :
    W genv ae D env off (QParamPPMAST.seqAll (blockList σ n mn (rs.map select))) :=
  ⟨_, inst_block env ae genv σ rs n mn hp, groundBlock_DOK env σ rs n mn hax⟩

theorem W.synth (env : VarEnv) (off : Nat) (σ : Cursor) (n mn : Nat) (rs : List RotSym)
    (hsyn : ∀ r ∈ rs, select r = .synth r) (hax : ∀ r ∈ rs, AxisOK ae D env off r.axis) :
    W genv ae D env off (QParamPPMAST.seqAll (blockList σ n mn (rs.map select))) := by
  rw [blockList_synth σ _ n mn hsyn]
  refine ⟨_, inst_synthList genv ae env rs, fun x hx ↦ ?_⟩
  simp only [List.mem_map] at hx
  obtain ⟨r, hr, rfl⟩ := hx
  simp only [Synthesis.Request.ast, groundReq, GOK]
  intro f hf
  simp only [List.mem_map] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  simpa [litF, litE, nexpr_eval] using hax r hr g hg

/-- One pending run, exact or synthesised. -/
theorem pend1_W (env : VarEnv) (off : Nat) (σ : Cursor) (r : Run) (n mn : Nat)
    (h : RunOK D env ae off r.src ∨ SynthOK D ae r.src env off) :
    W genv ae D env off
      (QParamPPMAST.seqAll (blockList σ n mn ((merged r.src).map select))) := by
  rcases h with h | h
  · exact W.block env off σ _ n mn (ScopedCheckedRunIntervals.backend_checked r.src h.2)
      (check_axes h.1)
  · exact W.synth env off σ n mn _ h.2 (check_axes h.1)

/-- Pending runs, each exact or synthesised. -/
theorem pendL_W (env : VarEnv) (off : Nat) (σ : Cursor) :
    ∀ (ps : List Run) (n mn : Nat),
      (∀ r ∈ ps, RunOK D env ae off r.src ∨ SynthOK D ae r.src env off) →
      W genv ae D env off
        (QParamPPMAST.seqAll (blockList σ n mn ((rotsOf ps).map select)))
  | [], _, _, _ => by
      simpa [rotsOf, blockList, QParamPPMAST.seqAll] using W.skip (genv := genv) (ae := ae)
        (D := D) env off
  | [r], n, mn, hok => by
      simpa [rotsOf] using pend1_W (genv := genv) env off σ r n mn (hok r (by simp))
  | r :: r' :: ps, n, mn, hok => by
      have h := W.seqAll (pend1_W (genv := genv) env off σ r n mn (hok r (by simp)))
        (pendL_W env off σ (r' :: ps) (n + ancOf (merged r.src)) (mn + recsOf (merged r.src))
          (fun x hx ↦ hok x (List.mem_cons_of_mem _ hx)))
      rw [← blockList_append] at h
      simpa [rotsOf] using h

theorem W.meas {env : VarEnv} {off : Nat} {q k : GExpr} (hq : off + q.eval env ae < D)
    (hk : k.eval env ae < D) : W genv ae D env off (.meas q k) := by
  refine ⟨[.meas (litE env ae q) (litE env ae k)], ⟨1, rfl⟩, fun x hx ↦ ?_⟩
  simp only [List.mem_singleton] at hx
  subst hx
  simpa [GOK, litE, nexpr_eval] using And.intro hq hk

theorem W.embed {env : VarEnv} {off : Nat} {o : GExpr} {ob : QParamPPMAST}
    (h : W genv ae D env (off + o.eval env ae) ob) : W genv ae D env off (.embed o ob) := by
  obtain ⟨G, hi, hd⟩ := h
  refine ⟨_, hi.embed, fun x hx ↦ ?_⟩
  simp only [List.mem_singleton] at hx
  subst hx
  simp only [GOK]
  exact ⟨o.eval env ae, rfl, GOK_seqAll G hd⟩

theorem W.cond {env : VarEnv} {off : Nat} {s : CSite} {ob : QParamPPMAST}
    (hr : s.idx.eval env ae < D) (h : W genv ae D env off ob) :
    W genv ae D env off (.cond s ob) := by
  obtain ⟨G, hi, hd⟩ := h
  refine ⟨_, hi.cond, fun x hx ↦ ?_⟩
  simp only [List.mem_singleton] at hx
  subst hx
  simp only [GOK]
  exact ⟨fun _ ↦ by simpa [litC, litE, nexpr_eval] using hr, GOK_seqAll G hd⟩

theorem W.ite {env : VarEnv} {off : Nat} {p : GPred} {ox oy : QParamPPMAST}
    (h : W genv ae D env off (if p.eval env ae then ox else oy)) :
    W genv ae D env off (.ite p ox oy) := by
  obtain ⟨G, hi, hd⟩ := h
  exact ⟨G, Inst.ite hi, hd⟩

theorem W.forRange {env : VarEnv} {off : Nat} {v : String} {lo hi : GExpr} {ob : QParamPPMAST}
    (h : ∀ k < hi.eval env ae - lo.eval env ae,
      W genv ae D ((v, lo.eval env ae + k) :: env) off ob) :
    W genv ae D env off (.forRange v lo hi ob) := by
  obtain ⟨L, hL⟩ := choose_fn (P := fun k (G : List QParamPPMAST) ↦
    Inst genv ae ((v, lo.eval env ae + k) :: env) ob G ∧ ∀ x ∈ G, DOK ae D off x) h
  refine ⟨_, Inst.forRange (fun k hk ↦ (hL k hk).1), fun x hx ↦ ?_⟩
  simp only [List.mem_flatMap, List.mem_range] at hx
  obtain ⟨k, hk, hx⟩ := hx
  exact (hL k hk).2 x hx

theorem W.forRangeH {env : VarEnv} {off : Nat} {v : String} {lo hi : GExpr} {ob : QParamPPMAST}
    (h : ∀ k < hi.eval env ae - lo.eval env ae,
      W genv ae D ((v, lo.eval env ae + k) :: env) off ob) :
    W genv ae D env off (.forRangeH v lo hi ob) := by
  obtain ⟨L, hL⟩ := choose_fn (P := fun k (G : List QParamPPMAST) ↦
    Inst genv ae ((v, lo.eval env ae + k) :: env) ob G ∧ ∀ x ∈ G, DOK ae D off x) h
  refine ⟨_, Inst.forRangeH (fun k hk ↦ (hL k hk).1), fun x hx ↦ ?_⟩
  simp only [List.mem_flatMap, List.mem_range] at hx
  obtain ⟨k, hk, hx⟩ := hx
  exact (hL k hk).2 x hx

theorem W.forRangeDown {env : VarEnv} {off : Nat} {v : String} {hi : GExpr} {ob : QParamPPMAST}
    (h : ∀ k < hi.eval env ae, W genv ae D ((v, k) :: env) off ob) :
    W genv ae D env off (.forRangeDown v hi ob) := by
  obtain ⟨L, hL⟩ := choose_fn (P := fun k (G : List QParamPPMAST) ↦
    Inst genv ae ((v, k) :: env) ob G ∧ ∀ x ∈ G, DOK ae D off x) h
  refine ⟨_, Inst.forRangeDown (fun k hk ↦ (hL k hk).1), fun x hx ↦ ?_⟩
  simp only [List.mem_flatMap, List.mem_reverse, List.mem_range] at hx
  obtain ⟨k, hk, hx⟩ := hx
  exact (hL k hk).2 x hx

theorem W.condPar {env : VarEnv} {off : Nat} (v : String) (n k : GExpr) (q : GPred) (dst : CSite)
    (hdst : dst.reg = .m) (ob : QParamPPMAST)
    (hrs : ∀ r ∈ paritySel env ae v n ⟨k, .c⟩ q, r < D) (h : W genv ae D env off ob) :
    W genv ae D env off (.app (.parityC v n ⟨k, .c⟩ q dst) (.cond dst ob)) := by
  obtain ⟨Gb, hib, hdb⟩ := h
  have hinstP : Inst genv ae env (.parityC v n ⟨k, .c⟩ q dst)
      [.parityC v (.lit (paritySel env ae v n ⟨k, .c⟩ q).length)
        ⟨litTable v 0 (paritySel env ae v n ⟨k, .c⟩ q), .c⟩ (.nonzero (.lit 1))
        (litC env ae dst)] := ⟨1, rfl⟩
  refine ⟨_, hinstP.app hib.cond, fun x hx ↦ ?_⟩
  simp only [List.mem_append, List.mem_singleton] at hx
  rcases hx with rfl | rfl
  · show ∃ len, _ = GExpr.lit len ∧ _ ∧ _ ∧ ∀ k < len, _
    refine ⟨_, rfl, rfl, by simp [litC, hdst], fun j hj ↦ ?_⟩
    have ht := litTable_eval v ae [] (paritySel env ae v n ⟨k, .c⟩ q) 0 j hj
    have hs : ((litTable v 0 (paritySel env ae v n ⟨k, .c⟩ q)).subst
        [(v, GExpr.lit j)]).eval [] ae = (paritySel env ae v n ⟨k, .c⟩ q).getD j 0 := by
      rw [FormalRV.Contract.CircIR.eval_subst, ← ht]
      simp [nexpr_eval]
    show ((litTable v 0 (paritySel env ae v n ⟨k, .c⟩ q)).subst
      [(v, GExpr.lit j)]).eval [] ae < D
    rw [hs]
    have hm : (paritySel env ae v n ⟨k, .c⟩ q).getD j 0 ∈ paritySel env ae v n ⟨k, .c⟩ q := by
      rw [List.getD_eq_getElem _ _ hj]
      exact List.getElem_mem hj
    exact hrs _ hm
  · simp only [GOK]
    exact ⟨by simp [litC, hdst], GOK_seqAll _ hdb⟩

/-- **The call rule, as a hypothesis**: every admitted call site has the claim. -/
def CallW (genv : PPMGadgetEnv) (ae : ArrEnv) (D : Nat)
    (admC : String → List GExpr → MapExpr → VarEnv → Nat → Prop) : Prop :=
  ∀ (g : String) (as : List GExpr) (m : MapExpr) (env : VarEnv) (off : Nat),
    admC g as m env off → W genv ae D env off (.call g as m)

/-- One barrier item after pending runs, then the rest of the body. -/
theorem barrier_W (σ : Cursor) (ps : List Run) (it : Item Run) (rest : List (Item Run))
    (out : QParamPPMAST) (σ' : Cursor) (hnl : ∀ ts, it.mapLeaves tir ≠ .leaf ts)
    (halloc : allocL σ ((rotsOf ps).map select)
      (it.mapLeaves tir :: Item.mapLeavesList tir rest) = some (out, σ'))
    (env : VarEnv) (off : Nat)
    (hps : ∀ r ∈ ps, RunOK D env ae off r.src ∨ SynthOK D ae r.src env off)
    (hit : ∀ out₁ σ₁, allocI (blockAt σ ((rotsOf ps).map select)).2 (it.mapLeaves tir) =
        some (out₁, σ₁) → W genv ae D env off out₁)
    (hrest : ∀ σ₁ out₂ σ₂, allocL σ₁ [] (Item.mapLeavesList tir rest) = some (out₂, σ₂) →
        W genv ae D env off out₂) :
    W genv ae D env off out := by
  rw [allocL_barrier _ _ _ _ hnl] at halloc
  split at halloc
  · simp at halloc
  · rename_i r₁ h₁
    obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp halloc
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact W.seq (pendL_W env off σ ps 0 0 hps)
      (W.seq (hit r₁.1 r₁.2 h₁) (hrest r₁.2 r.1 r.2 hr))

variable {admC : String → List GExpr → MapExpr → VarEnv → Nat → Prop}
variable (hcall : CallW genv ae D admC)
include hcall

set_option linter.unusedSectionVars false in -- the other half of the pair uses it
mutual
/-- **The compiled body has the data condition at every admitted parameter point** (list
form, with pending runs). -/
theorem level_W :
    ∀ (is : List (Item Run)) (σ : Cursor) (ps : List Run) (out : QParamPPMAST) (σ' : Cursor),
      (∀ r ∈ ps, r.Faithful) → (∀ r ∈ leavesL is, r.Faithful) →
      allocL σ ((rotsOf ps).map select) (Item.mapLeavesList tir is) = some (out, σ') →
      ∀ (env : VarEnv) (off : Nat),
        (∀ r ∈ ps, RunOK D env ae off r.src ∨ SynthOK D ae r.src env off) →
        AdmitL admC (SynthOK D ae) D ae env off is → W genv ae D env off out
  | [], σ, ps, out, σ', _, _, halloc, env, off, hps, _ => by
      simp only [Item.mapLeavesList_nil, allocL, Option.some.injEq] at halloc
      have hout : out = (blockAt σ ((rotsOf ps).map select)).1 := by rw [halloc]
      subst hout
      exact pendL_W env off σ ps 0 0 hps
  | .leaf r :: rest, σ, ps, out, σ', hfp, hfi, halloc, env, off, hps, hadm => by
      have hr : r.Faithful := hfi r (by simp [leavesL, leavesI])
      have h' : allocL σ ((rotsOf (ps ++ [r])).map select) (Item.mapLeavesList tir rest) =
          some (out, σ') := by
        simpa [allocL, Item.mapLeaves, tir_faithful hr, rotsOf_append, rotsOf] using halloc
      exact level_W rest σ (ps ++ [r]) out σ'
        (fun x hx ↦ by
          rcases List.mem_append.mp hx with hx | hx
          · exact hfp x hx
          · simp at hx; subst hx; exact hr)
        (fun x hx ↦ hfi x (by simp [leavesL, hx]))
        h' env off
        (fun x hx ↦ by
          rcases List.mem_append.mp hx with hx | hx
          · exact hps x hx
          · simp at hx; subst hx; exact hadm.1)
        hadm.2
  | .meas q k :: rest, σ, ps, out, σ', _, hfi, halloc, env, off, hps, hadm =>
      barrier_W σ ps (.meas q k) rest out σ' (fun _ h ↦ by cases h) halloc env off hps
        (fun out₁ σ₁ h ↦ item_W (.meas q k) _ out₁ σ₁ (by simp [leavesI]) h env off hadm.1)
        (fun σ₁ out₂ σ₂ h ↦ level_W rest σ₁ [] out₂ σ₂ (by simp)
          (fun x hx ↦ hfi x (by simp [leavesL, leavesI, hx])) (by simpa [rotsOf] using h)
          env off (by simp) hadm.2)
  | .embed o b :: rest, σ, ps, out, σ', _, hfi, halloc, env, off, hps, hadm =>
      barrier_W σ ps (.embed o b) rest out σ' (fun _ h ↦ by cases h) halloc env off hps
        (fun out₁ σ₁ h ↦ item_W (.embed o b) _ out₁ σ₁
          (fun x hx ↦ hfi x (by simp [leavesL, leavesI] at hx ⊢; exact Or.inl hx)) h env off
          hadm.1)
        (fun σ₁ out₂ σ₂ h ↦ level_W rest σ₁ [] out₂ σ₂ (by simp)
          (fun x hx ↦ hfi x (by simp [leavesL, leavesI, hx])) (by simpa [rotsOf] using h)
          env off (by simp) hadm.2)
  | .loop κ v lo hi b :: rest, σ, ps, out, σ', _, hfi, halloc, env, off, hps, hadm =>
      barrier_W σ ps (.loop κ v lo hi b) rest out σ' (fun _ h ↦ by cases h) halloc env off hps
        (fun out₁ σ₁ h ↦ item_W (.loop κ v lo hi b) _ out₁ σ₁
          (fun x hx ↦ hfi x (by simp [leavesL, leavesI] at hx ⊢; exact Or.inl hx)) h env off
          hadm.1)
        (fun σ₁ out₂ σ₂ h ↦ level_W rest σ₁ [] out₂ σ₂ (by simp)
          (fun x hx ↦ hfi x (by simp [leavesL, leavesI, hx])) (by simpa [rotsOf] using h)
          env off (by simp) hadm.2)
  | .ite p x y :: rest, σ, ps, out, σ', _, hfi, halloc, env, off, hps, hadm =>
      barrier_W σ ps (.ite p x y) rest out σ' (fun _ h ↦ by cases h) halloc env off hps
        (fun out₁ σ₁ h ↦ item_W (.ite p x y) _ out₁ σ₁
          (fun z hz ↦ hfi z (by simp [leavesL, leavesI] at hz ⊢; tauto)) h env off hadm.1)
        (fun σ₁ out₂ σ₂ h ↦ level_W rest σ₁ [] out₂ σ₂ (by simp)
          (fun z hz ↦ hfi z (by simp [leavesL, leavesI, hz])) (by simpa [rotsOf] using h)
          env off (by simp) hadm.2)
  | .cond s b :: rest, σ, ps, out, σ', _, hfi, halloc, env, off, hps, hadm =>
      barrier_W σ ps (.cond s b) rest out σ' (fun _ h ↦ by cases h) halloc env off hps
        (fun out₁ σ₁ h ↦ item_W (.cond s b) _ out₁ σ₁
          (fun x hx ↦ hfi x (by simp [leavesL, leavesI] at hx ⊢; exact Or.inl hx)) h env off
          hadm.1)
        (fun σ₁ out₂ σ₂ h ↦ level_W rest σ₁ [] out₂ σ₂ (by simp)
          (fun x hx ↦ hfi x (by simp [leavesL, leavesI, hx])) (by simpa [rotsOf] using h)
          env off (by simp) hadm.2)
  | .condPar v n s q b :: rest, σ, ps, out, σ', _, hfi, halloc, env, off, hps, hadm =>
      barrier_W σ ps (.condPar v n s q b) rest out σ' (fun _ h ↦ by cases h) halloc env off hps
        (fun out₁ σ₁ h ↦ item_W (.condPar v n s q b) _ out₁ σ₁
          (fun x hx ↦ hfi x (by simp [leavesL, leavesI] at hx ⊢; exact Or.inl hx)) h env off
          hadm.1)
        (fun σ₁ out₂ σ₂ h ↦ level_W rest σ₁ [] out₂ σ₂ (by simp)
          (fun x hx ↦ hfi x (by simp [leavesL, leavesI, hx])) (by simpa [rotsOf] using h)
          env off (by simp) hadm.2)
  | .call g as m :: rest, σ, ps, out, σ', _, hfi, halloc, env, off, hps, hadm =>
      barrier_W σ ps (.call g as m) rest out σ' (fun _ h ↦ by cases h) halloc env off hps
        (fun out₁ σ₁ h ↦ item_W (.call g as m) _ out₁ σ₁ (by simp [leavesI]) h env off hadm.1)
        (fun σ₁ out₂ σ₂ h ↦ level_W rest σ₁ [] out₂ σ₂ (by simp)
          (fun x hx ↦ hfi x (by simp [leavesL, leavesI, hx])) (by simpa [rotsOf] using h)
          env off (by simp) hadm.2)

/-- **The compiled item has the data condition at every admitted parameter point.** -/
theorem item_W :
    ∀ (it : Item Run) (σ : Cursor) (out : QParamPPMAST) (σ' : Cursor),
      (∀ r ∈ leavesI it, r.Faithful) →
      allocI σ (it.mapLeaves tir) = some (out, σ') →
      ∀ (env : VarEnv) (off : Nat),
        AdmitI admC (SynthOK D ae) D ae env off it → W genv ae D env off out
  | .leaf _, _, _, _, _, halloc, _, _, _ => by
      simp [Item.mapLeaves, allocI] at halloc
  | .meas q k, σ, out, σ', _, halloc, env, off, hadm => by
      simp only [Item.mapLeaves, allocI, Option.some.injEq, Prod.mk.injEq] at halloc
      obtain ⟨rfl, rfl⟩ := halloc
      exact W.meas hadm.1 hadm.2.1
  | .cond s b, σ, out, σ', hf, halloc, env, off, hadm => by
      simp only [Item.mapLeaves, allocI, Option.map_eq_some_iff] at halloc
      obtain ⟨rb, hrb, he⟩ := halloc
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hb := level_W b σ [] rb.1 rb.2 (by simp)
        (fun x hx ↦ hf x (by simpa [leavesI] using hx)) (by simpa [rotsOf] using hrb) env off
        (by simp) hadm.2.2
      exact W.cond hadm.2.1 hb
  | .call g as m, σ, out, σ', _, halloc, env, off, hadm => by
      simp only [Item.mapLeaves, allocI, Option.some.injEq, Prod.mk.injEq] at halloc
      obtain ⟨rfl, rfl⟩ := halloc
      exact hcall g as m env off hadm
  | .condPar v n s q b, σ, out, σ', hf, halloc, env, off, hadm => by
      simp only [Item.mapLeaves, allocI, Option.map_eq_some_iff] at halloc
      obtain ⟨rb, hrb, he⟩ := halloc
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨hsc, hrs, hpb, hbadm⟩ := hadm
      obtain ⟨k, reg⟩ := s
      simp only at hsc
      subst hsc
      exact W.condPar v n k q (mAt σ.recd 0) rfl rb.1 hrs
        (level_W b ⟨σ.anc, .add σ.recd (.lit 1)⟩ [] rb.1 rb.2 (by simp)
          (fun x hx ↦ hf x (by simpa [leavesI] using hx)) (by simpa [rotsOf] using hrb) env off
          (by simp) hbadm)
  | .embed o b, σ, out, σ', hf, halloc, env, off, hadm => by
      simp only [Item.mapLeaves, allocI, Option.map_eq_some_iff] at halloc
      obtain ⟨rb, hrb, he⟩ := halloc
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hb := level_W b σ [] rb.1 rb.2 (by simp)
        (fun x hx ↦ hf x (by simpa [leavesI] using hx)) (by simpa [rotsOf] using hrb) env
        (off + o.eval env ae) (by simp) (by simpa [AdmitI] using hadm)
      exact W.embed hb
  | .ite p x y, σ, out, σ', hf, halloc, env, off, hadm => by
      simp only [Item.mapLeaves, allocI] at halloc
      split at halloc
      · rename_i rx ry hx hy
        simp only [Option.some.injEq, Prod.mk.injEq] at halloc
        obtain ⟨rfl, rfl⟩ := halloc
        apply W.ite
        cases hp : p.eval env ae
        · simpa [hp] using level_W y σ [] ry.1 ry.2 (by simp)
            (fun z hz ↦ hf z (by simp [leavesI, hz])) (by simpa [rotsOf] using hy)
            env off (by simp) (hadm.2 hp)
        · simpa [hp] using level_W x σ [] rx.1 rx.2 (by simp)
            (fun z hz ↦ hf z (by simp [leavesI, hz])) (by simpa [rotsOf] using hx)
            env off (by simp) (hadm.1 hp)
      · simp at halloc
  | .loop κ v lo hi b, σ, out, σ', hf, halloc, env, off, hadm => by
      simp only [Item.mapLeaves, allocI] at halloc
      split at halloc
      · simp at halloc
      · rename_i rf _
        split at halloc
        · rename_i Wa Wm _ _
          split at halloc
          · obtain ⟨rb, hrb, he⟩ := Option.map_eq_some_iff.mp halloc
            simp only [Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            have trip := fun (e : VarEnv)
                (hadm' : AdmitL admC (SynthOK D ae) D ae e off b) ↦
              level_W b (σ.trip v lo Wa Wm) [] rb.1 rb.2 (by simp)
                (fun x hx ↦ hf x (by simpa [leavesI] using hx)) (by simpa [rotsOf] using hrb)
                e off (by simp) hadm'
            cases κ with
            | asc => exact W.forRange (fun k hk ↦ trip _ (hadm k hk))
            | head => exact W.forRangeH (fun k hk ↦ trip _ (hadm k hk))
            | desc => exact W.forRangeDown (fun k hk ↦ trip _ (hadm k hk))
          · simp at halloc
        · simp at halloc
end

/-- **A compiled body has the data condition** at every parameter point where its IR is
admitted. -/
theorem compile_W_at (c : Circ) (T : QParamPPMAST) (hT : compileK c = some T) (env : VarEnv)
    (off : Nat) (hadm : ∀ R, dict c = some R → AdmitL admC (SynthOK D ae) D ae env off R) :
    W genv ae D env off T := by
  simp only [compileK, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hT
  obtain ⟨R, hR, ⟨T', σ'⟩, ha, rfl⟩ := hT
  have hD' := Dict_of_dict hR
  rw [selectIR_merge] at ha
  exact level_W hcall R origin [] T' σ' (by simp) (dict_faithful hD')
    (by simpa [rotsOf] using ha) env off (by simp) (hadm R hR)

omit hcall

/-- **The call rule, discharged**: to every call depth, every admitted call site has the
claim, for a library compiled gadget by gadget. -/
theorem callW {gs : GadgetEnv} {genvC : PPMGadgetEnv} (hlib : LibCompiled gs genvC) :
    ∀ n, CallW genvC ae D (AdmitCall gs (SynthOK D ae) D ae n)
  | 0 => fun _ _ _ _ _ h ↦ h.elim
  | n + 1 => by
      intro g as m env off hadm
      obtain ⟨d, hd, hr, har, hcase⟩ := hadm
      obtain ⟨pg, hpg, hpar, hcomp, hshift⟩ := hlib g d hd
      have ih := callW hlib n
      have hpl : groundPlace env ae MapExpr.idM = some none := by
        simp [groundPlace, MapExpr.idM]
      rcases hcase with ⟨rfl, hR⟩ | ⟨o, ho, hR⟩
      · obtain ⟨G, hG, hd'⟩ := compile_W_at ih d.body pg.body hcomp _ off hR
        have hi := Inst.call (s := none) hpg (by rw [hpar]; exact har) hpl
          (by rw [hpar]; exact hG)
        exact ⟨G, by simpa using hi, hd'⟩
      · obtain ⟨G, hG, hd'⟩ := compile_W_at ih d.body pg.body hcomp _ (off + o.eval env ae) hR
        have hi := Inst.call (s := none) hpg (by rw [hpar]; exact har) hpl
          (by rw [hpar]; exact hG)
        have hin : W genvC ae D env (off + o.eval env ae) (.call g as .idM) :=
          ⟨G, by simpa using hi, hd'⟩
        obtain ⟨G2, hG2, hd2⟩ := W.embed (o := o) hin
        refine ⟨G2, ?_, hd2⟩
        obtain ⟨f, hf⟩ := hG2
        cases f with
        | zero => simp [inst] at hf
        | succ f =>
          cases f with
          | zero => simp [inst] at hf
          | succ f =>
            rw [inst_placed genvC ae f env g as m o ho] at hf
            exact ⟨f + 1, hf⟩

/-! ## The printed artifact, and the Clifford+T policy -/

theorem DOK_measNorm {ae : ArrEnv} {D : Nat} :
    ∀ (x : QParamPPMAST) (off : Nat), DOK ae D off x → DOK ae D off (measNorm x)
  | .meas q c, off, h => by
      simp only [GOK] at h
      simp only [measNorm, GOK]
      refine ⟨fun f hf ↦ ?_, fun _ ↦ h.2⟩
      simp only [List.mem_singleton] at hf
      subst hf
      simpa [FacOK] using h.1
  | .app a b, off, h => by
      simp only [GOK] at h
      simp only [measNorm, GOK]
      exact ⟨DOK_measNorm a off h.1, DOK_measNorm b off h.2⟩
  | .cond c b, off, h => by
      simp only [GOK] at h
      simp only [measNorm, GOK]
      exact ⟨h.1, DOK_measNorm b off h.2⟩
  | .condNot c b, off, h => by
      simp only [GOK] at h
      simp only [measNorm, GOK]
      exact ⟨h.1, DOK_measNorm b off h.2⟩
  | .embed o b, off, h => by
      simp only [GOK] at h
      simp only [measNorm, GOK]
      obtain ⟨n, hn, hb⟩ := h
      exact ⟨n, hn, DOK_measNorm b _ hb⟩
  | .nop, _, h => h
  | .measP _ _, _, h => h
  | .frameP _, _, h => h
  | .prepMagic _ _, _, h => h
  | .parityC _ _ _ _ _, _, h => h
  | .prepAutoCcz _, _, h => h
  | .ppmRot _ _ _ _ _ _ _ _, _, h => h
  | .gate _, _, h => by simp [GOK] at h
  | .rot _, _, h => by simp [GOK] at h
  | .ite _ _ _, _, h => by simp [GOK] at h
  | .forRange _ _ _ _, _, h => by simp [GOK] at h
  | .forRangeH _ _ _ _, _, h => by simp [GOK] at h
  | .forRangeDown _ _ _, _, h => by simp [GOK] at h
  | .call _ _ _, _, h => by simp [GOK] at h
  | .frameC _, _, h => by simp [GOK] at h

/-- **The Clifford+T policy's blocks keep the data condition**: every block acts on the
request's own data wires and on fresh ancilla sites. -/
theorem ctPolicy_ok (ae : ArrEnv) (D : Nat) : PolicyOK ae D (CliffordT.ctPolicy ae) := by
  intro q b off h hax
  unfold CliffordT.ctPolicy at h
  split at h <;> simp only [Option.some.injEq] at h <;> subst h
  · simp only [GOK]
  · exact GOK_seqAll _ (groundBlock_DOK [] blockOrigin [reqRot q] 0 0 (fun r hr ↦ by
      simp only [List.mem_singleton] at hr
      subst hr
      exact hax))
  · rename_i w f rest hm
    obtain ⟨e, -, -, hq⟩ := CliffordT.mode_word hm
    refine GOK_seqAll _ (groundBlock_DOK [] blockOrigin _ 0 0 (fun r hr ↦ ?_))
    simp only [CliffordT.wordRots, List.mem_map] at hr
    obtain ⟨it, -, rfl⟩ := hr
    rw [hq] at hax
    have hf := hax f (by simp)
    intro g hg
    simp only [CliffordT.itemRot] at hg
    cases hax' : it.ax <;>
      simp only [hax', CliffordT.itemAxis, List.mem_cons, List.not_mem_nil, or_false] at hg
    · rcases hg with rfl | hg
      · exact hf
      · exact hax g (by simp [hg])
    · subst hg
      exact hf
    · rcases hg with rfl | hg
      · exact hf
      · exact hax g (by simp [hg])
  · simp only [GOK]

/-! ## The checker, from the admission -/

/-- **The checker holds for every admitted, fitted artifact.**  Under the hypotheses of
the pass chain's endpoint with the Clifford+T policy — the library compiled gadget by gadget, the
body compiled, the layout, the admission of the body's IR to a call depth — the printed artifact
passes `groundOKB` at every fuel where its footprint fits the layout. -/
theorem groundOKB_of_admitted (gs : GadgetEnv) (genvC : PPMGadgetEnv) (ae : ArrEnv)
    (dim D Bmax Rmax ab mb ma : Nat) (env : VarEnv) (c : Circ) (T : QParamPPMAST)
    (hlibC : LibCompiled gs genvC) (hT : compileK c = some T)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim) (n : Nat)
    (hadm : ∀ R, dict c = some R →
      AdmitL (AdmitCall gs (SynthOK D ae) D ae n) (SynthOK D ae) D ae env 0 R)
    (f F b r : Nat)
    (hfit : groundFit (CliffordT.ctPolicy ae) (printedLib genvC) f F ae ab mb ma env (printed T) =
      some (b, r)) (hb : b ≤ Bmax) (hr : r ≤ Rmax) :
    groundOKB (CliffordT.ctPolicy ae) (printedLib genvC) f F ae dim ab mb ma env (printed T) =
      true := by
  obtain ⟨G, hG, hd⟩ := compile_W_at (callW hlibC n) c T hT env 0 hadm
  have hp := inst_printed genvC ae env T G hG
  refine groundOKB_of_data hD hA hR hM (ctPolicy_ok ae D) hfit hb hr (fun G0 hG0 x hx ↦ ?_)
  have e : G0 = G.map measNorm := Inst.unique ⟨f, hG0⟩ hp
  subst e
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact DOK_measNorm y 0 (hd y hy)

/-- **For an admitted, fitted artifact the located noise model is satisfiable and trace
preserving**, with no per-point hypothesis: the artifact has a meaning, its ideal run is a located
realisation with no idle location and preserves trace, and it passes the checker — so every
located realisation of it preserves trace (`locatedGround_trace_eq`). -/
theorem located_ideal_of_admitted {rs : LocRates} (hrs : rs.Nonneg) (gs : GadgetEnv)
    (genvC : PPMGadgetEnv) (ae : ArrEnv) (dim D Bmax Rmax ab mb ma : Nat) (env : VarEnv)
    (c : Circ) (T : QParamPPMAST) (hgs : GadgetsOK gs) (hlibC : LibCompiled gs genvC)
    (hT : compileK c = some T) (hshift : rawShiftFree c = true)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim) (n : Nat)
    (hadm : ∀ R, dict c = some R →
      AdmitL (AdmitCall gs (SynthOK D ae) D ae n) (SynthOK D ae) D ae env 0 R)
    (f F b r : Nat)
    (hfit : groundFit (CliffordT.ctPolicy ae) (printedLib genvC) f F ae ab mb ma env (printed T) =
      some (b, r)) (hb : b ≤ Bmax) (hr : r ≤ Rmax) :
    groundOKB (CliffordT.ctPolicy ae) (printedLib genvC) f F ae dim ab mb ma env (printed T) =
        true ∧
      ∃ actual : BaseCom dim,
        groundDenote (CliffordT.ctPolicy ae) (printedLib genvC) f F ae dim ab mb ma env
          (printed T) = some actual ∧
        LocatedGround rs (CliffordT.ctPolicy ae) (printedLib genvC) f F ae dim ab mb ma env
          (printed T) (c_eval actual) 0 ∧
        ∀ ρ : Square dim, (c_eval actual ρ).trace = ρ.trace := by
  have hok := groundOKB_of_admitted gs genvC ae dim D Bmax Rmax ab mb ma env c T hlibC hT hD hA
    hR hM n hadm f F b r hfit hb hr
  obtain ⟨-, hall⟩ := CliffordT.ground_endpoint_ct gs genvC ae dim D Bmax Rmax ab mb ma env c T
    hgs hlibC hT hshift hD hA hR hM n hadm
  obtain ⟨actual, Cs, ε, Gp, hden, -, -, -, -⟩ := hall f F b r hfit hb hr
  obtain ⟨hLG, htr⟩ := locatedGround_ideal hrs hden hok
  exact ⟨hok, actual, hden, hLG, htr⟩

end Chain

#verify_clean groundBlock_DOK
#verify_clean level_W
#verify_clean item_W
#verify_clean compile_W_at
#verify_clean callW
#verify_clean ctPolicy_ok
#verify_clean groundOKB_of_admitted
#verify_clean located_ideal_of_admitted

end FormalRV.Descent.Passes
