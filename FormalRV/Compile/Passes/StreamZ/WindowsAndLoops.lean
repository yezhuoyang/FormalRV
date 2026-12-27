import FormalRV.Compile.Passes.StreamZ.SeveralPairs

/-!
# Any split and erase windows, the loops of the call-level pass, and a model

The theorem for any split window and erase window whose Kraus branches have the shape the proof
uses (`Protocol`, `stream_sound_abs`); the loops the call-level pass emits (`KRelN`,
`loop_protocol`, `stream_sound_loop`, `stream_sound_call_loop`); and the two-qubit model
`exampleWires`, which shows the hypotheses satisfiable (`example_relations`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open scoped Matrix

namespace FormalRV.Compile.Passes.StreamZ

open FormalRV.PauliRotation

/-! ## §8. The theorem for any split and erase windows

`stream_sound_core` is about the windows `splitAst` and `eraseAst` of one pair.  The same proof
holds for any split window `Spl` and erase window `Ers` whose Kraus branches have the shape the
proof uses (`Protocol`): the sum of the split's branches is a channel `σ` independent of the
records, the split writes only the fresh slots, and the erase is a channel `ε` that writes only
the slots traced out.  The contract relation `KR` between the original and the rewritten Kraus
branches is any relation closed under sequencing with `ε ∘ K' ∘ σ = R ∘ K`. -/

section Abstract

open FormalRV.QParamPPM FormalRV.QParamPPM.Instrument FormalRV.Shor.Program.GateLang
open Classical

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem allAtoms_winL : ∀ (p : QParamPPMAST), AllAtoms (fun _ => True) p → WinL p
  | .nop, _ => trivial
  | .app a b, ⟨ha, hb⟩ => ⟨allAtoms_winL a ha, allAtoms_winL b hb⟩
  | .cond _ b, hb => allAtoms_winL b hb
  | .embed _ _, hp => hp.elim
  | .ite _ _ _, hp => hp.elim
  | .forRange _ _ _ _, hp => hp.elim
  | .forRangeH _ _ _ _, hp => hp.elim
  | .forRangeDown _ _ _, hp => hp.elim
  | .gate _g, _ => trivial
  | .rot _r, _ => trivial
  | .meas _q _c, _ => trivial
  | .measP _P _dst, _ => trivial
  | .frameP _P, _ => trivial
  | .call _nm _args _m, _ => trivial
  | .prepMagic _sp _dst, _ => trivial
  | .ppmRot _neg _ps _e _m _al _ah _cl _ch, _ => trivial
  | .frameC _r, _ => trivial
  | .parityC _v _n _src _q _dst, _ => trivial
  | .prepAutoCcz _dst, _ => trivial
  | .condNot _ b, hb => allAtoms_winL b hb

/-- The window `U'` rewrites the window `U` up to the contract relation `KR`. -/
inductive RewritesR (KR : Recs × Matrix d d ℂ → Recs × Matrix d d ℂ → Prop) (K : AtomK d)
    (ctx ctx' : Context) : QParamPPMAST → QParamPPMAST → Prop
  | nop : RewritesR KR K ctx ctx' .nop .nop
  | app {a a' b b' : QParamPPMAST} : RewritesR KR K ctx ctx' a a' → RewritesR KR K ctx ctx' b b' →
      RewritesR KR K ctx ctx' (.app a b) (.app a' b')
  | cond {c : CSite} {b b' : QParamPPMAST} : ctx.index c.idx = ctx'.index c.idx →
      RewritesR KR K ctx ctx' b b' → RewritesR KR K ctx ctx' (.cond c b) (.cond c b')
  | condNot {c : CSite} {b b' : QParamPPMAST} : ctx.index c.idx = ctx'.index c.idx →
      RewritesR KR K ctx ctx' b b' → RewritesR KR K ctx ctx' (.condNot c b) (.condNot c b')
  | atom {p p' : QParamPPMAST} : IsAtom p → IsAtom p' →
      (∀ r, List.Forall₂ KR (K ctx p r) (K ctx' p' r)) → RewritesR KR K ctx ctx' p p'

theorem RewritesR.window {KR : Recs × Matrix d d ℂ → Recs × Matrix d d ℂ → Prop} {K : AtomK d}
    {ctx ctx' : Context} {U U' : QParamPPMAST} (h : RewritesR KR K ctx ctx' U U') :
    AllAtoms (fun _ => True) U ∧ AllAtoms (fun _ => True) U' := by
  induction h with
  | nop => exact ⟨trivial, trivial⟩
  | app _ _ iha ihb => exact ⟨⟨iha.1, ihb.1⟩, ⟨iha.2, ihb.2⟩⟩
  | cond _ _ ih => exact ih
  | condNot _ _ ih => exact ih
  | atom hp hp' _ => exact ⟨allAtoms_of_atom _ hp, allAtoms_of_atom _ hp'⟩

/-- The contract relation is closed under sequencing and keeps the records. -/
structure RelOK (KR : Recs × Matrix d d ℂ → Recs × Matrix d d ℂ → Prop) : Prop where
  recs : ∀ x y, KR x y → x.1 = y.1
  one : ∀ r, KR (r, 1) (r, 1)
  mul : ∀ x y x' y', KR x y → KR x' y' → KR (x'.1, x'.2 * x.2) (y'.1, y'.2 * y.2)

theorem kraus_relR {KR : Recs × Matrix d d ℂ → Recs × Matrix d d ℂ → Prop} (hKR : RelOK KR)
    {K : AtomK d} {ctx ctx' : Context} {U U' : QParamPPMAST}
    (h : RewritesR KR K ctx ctx' U U') (r : Recs) :
    List.Forall₂ KR (kraus K ctx U r) (kraus K ctx' U' r) := by
  induction h generalizing r with
  | nop => exact List.Forall₂.cons (hKR.one r) List.Forall₂.nil
  | @app a a' b b' ha hb iha ihb =>
      simp only [kraus]
      refine forall₂_flatMap (iha r) ?_
      intro q q' hq
      rw [← hKR.recs q q' hq]
      exact forall₂_map (ihb q.1) fun x y hxy => hKR.mul q q' x y hq hxy
  | @cond c b b' hc hb ih =>
      simp only [kraus, ← hc]
      split
      · exact ih r
      · exact List.Forall₂.cons (hKR.one r) List.Forall₂.nil
  | @condNot c b b' hc hb ih =>
      simp only [kraus, ← hc]
      split
      · exact List.Forall₂.cons (hKR.one r) List.Forall₂.nil
      · exact ih r
  | atom hp hp' hat =>
      rw [kraus_atom K ctx _ hp, kraus_atom K ctx' _ hp']
      exact hat r

/-- A scratch protocol: the split window, the erase window, their channels `σ`, `ε`, the reset
`R`, and the contract relation `KR`, for the records `slot` (traced out in `FS`). -/
structure Protocol (K : AtomK d) (ctx : Context) (slot FS : CReg → Nat → Prop)
    (Spl Ers : QParamPPMAST) (σ ε R : Matrix d d ℂ → Matrix d d ℂ)
    (KR : Recs × Matrix d d ℂ → Recs × Matrix d d ℂ → Prop) : Prop where
  spl_win : WinL Spl
  ers_win : WinL Ers
  spl_sum : ∀ r Y, ((kraus K ctx Spl r).map fun q => sand q.2 Y).sum = σ Y
  spl_same : ∀ r, ∀ q ∈ kraus K ctx Spl r, Same slot r q.1
  ers_osum : ∀ r2 Y rec, osum FS (kraus K ctx Ers r2) Y rec = if Same FS r2 rec then ε Y else 0
  ε_add : ∀ X Y, ε (X + Y) = ε X + ε Y
  R_add : ∀ X Y, R (X + Y) = R X + R Y
  R_zero : R 0 = 0
  rel : RelOK KR
  core : ∀ x y, KR x y → ∀ ρ, ε (sand y.2 (σ ρ)) = R (sand x.2 ρ)

section ProtocolFacts

variable {K : AtomK d} {ctx : Context} {slot FS : CReg → Nat → Prop} {Spl Ers : QParamPPMAST}
  {σ ε R : Matrix d d ℂ → Matrix d d ℂ} {KR : Recs × Matrix d d ℂ → Recs × Matrix d d ℂ → Prop}

theorem Protocol.ε_zero (P : Protocol K ctx slot FS Spl Ers σ ε R KR) : ε 0 = 0 := by
  have h := P.ε_add 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

theorem Protocol.R_listSum (P : Protocol K ctx slot FS Spl Ers σ ε R KR)
    (l : List (Matrix d d ℂ)) : R l.sum = (l.map R).sum := by
  induction l with
  | nil => simp [P.R_zero]
  | cons x xs ih => simp [P.R_add, ih]

theorem Protocol.R_ite (P : Protocol K ctx slot FS Spl Ers σ ε R KR) (p : Prop) [Decidable p]
    (X : Matrix d d ℂ) : R (if p then X else 0) = if p then R X else 0 := by
  split_ifs <;> simp [P.R_zero]

end ProtocolFacts

theorem sum_map_additive (T : Matrix d d ℂ → Matrix d d ℂ) (hadd : ∀ X Y, T (X + Y) = T X + T Y)
    (hzero : T 0 = 0) {α : Type*} (l : List α) (f : α → Matrix d d ℂ) :
    (l.map fun x => T (f x)).sum = T (l.map f).sum := by
  induction l with
  | nil => simp [hzero]
  | cons x xs ih => simp [hadd, ih]

theorem mid_osum_abs {K : AtomK d} {ctx : Context} {slot FS : CReg → Nat → Prop}
    {Spl Ers : QParamPPMAST} {σ ε R : Matrix d d ℂ → Matrix d d ℂ}
    {KR : Recs × Matrix d d ℂ → Recs × Matrix d d ℂ → Prop}
    (P : Protocol K ctx slot FS Spl Ers σ ε R KR) (hFS : ∀ reg i, slot reg i → FS reg i)
    {U' : QParamPPMAST} (hobl : Obl slot K ctx U') (r R' : Recs) (hR : Same slot r R')
    (ρ1 : Matrix d d ℂ) (rec : Recs) :
    osum FS (kraus K ctx (.app U' Ers) R') ρ1 rec
      = ((kraus K ctx U' r).map fun q => if Same FS q.1 rec then ε (sand q.2 ρ1) else 0).sum := by
  rw [osum_app, kraus_oblivious hobl r R' hR, List.map_map]
  congr 1
  apply List.map_congr_left
  intro q _
  simp only [Function.comp, P.ers_osum, same_ovr_iff hFS]

/-- **The theorem for a protocol.** -/
theorem stream_sound_abs {K : AtomK d} {ctx : Context} {slot FS : CReg → Nat → Prop}
    {Spl Ers : QParamPPMAST} {σ ε R : Matrix d d ℂ → Matrix d d ℂ}
    {KR : Recs × Matrix d d ℂ → Recs × Matrix d d ℂ → Prop}
    (P : Protocol K ctx slot FS Spl Ers σ ε R KR) (hFS : ∀ reg i, slot reg i → FS reg i)
    {U U' : QParamPPMAST} (hrew : RewritesR KR K ctx ctx U U') (hobl : Obl slot K ctx U')
    (s : State (Density d)) (rec : Recs) :
    obs FS (evalBody (krausAlg K) (krausCall K) ctx (.app Spl (.app U' Ers)) s) rec
      = R (obs FS (evalBody (krausAlg K) (krausCall K) ctx U s) rec) := by
  obtain ⟨hU, hU'⟩ := hrew.window
  have hcomp : WinL (.app Spl (.app U' Ers)) :=
    ⟨P.spl_win, allAtoms_winL _ hU', P.ers_win⟩
  rw [evalBody_krausL K _ hcomp ctx s, evalBody_krausL K U (allAtoms_winL _ hU) ctx s,
    obs_applyK, obs_applyK]
  generalize s.records = r
  generalize s.quantum = ρ
  set T : Matrix d d ℂ → Matrix d d ℂ := fun ρ1 =>
    ((kraus K ctx U' r).map fun q =>
      if Same FS q.1 rec then ε (sand q.2 ρ1) else 0).sum with hT
  have hTadd : ∀ X Y, T (X + Y) = T X + T Y := by
    intro X Y
    simp only [hT, ← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro q _
    split_ifs
    · simp [sand_add, P.ε_add]
    · simp
  have hTzero : T 0 = 0 := by
    simp only [hT, sand_zero, P.ε_zero]
    simp
  rw [osum_app]
  have hstep : ((kraus K ctx Spl r).map fun q =>
        osum FS (kraus K ctx (.app U' Ers) q.1) (sand q.2 ρ) rec)
      = (kraus K ctx Spl r).map fun q => T (sand q.2 ρ) := by
    apply List.map_congr_left
    intro q hq
    exact mid_osum_abs P hFS hobl r q.1 (P.spl_same r q hq) _ rec
  rw [hstep, sum_map_additive T hTadd hTzero, P.spl_sum]
  have hrel := kraus_relR P.rel hrew r
  rw [osum, P.R_listSum, List.map_map]
  simp only [Function.comp_def, P.R_ite]
  refine forall₂_sum_map hrel ?_
  intro p q hpq
  rw [← P.rel.recs p q hpq]
  split_ifs
  · exact P.core p q hpq ρ
  · rfl

end Abstract


/-! ## §9. The loops of the call-level pass

A call window of the pass is `for z < n: splitZ (c_z → h_z) ;; call' ;; for z < n: eraseZ (c_z ← h_z)`:
the pairs `(c_z, h_z)` are on distinct wires, so they are independent (`Family`); the contract of the
call is relative to all of them at once (`KRelN`): it commutes with every pair, and the emitted
call agrees with the original on the intersection of the supports. -/

section Loops

open FormalRV.QParamPPM FormalRV.QParamPPM.Instrument FormalRV.Shor.Program.GateLang
open Classical

variable {d : Type*} [Fintype d] [DecidableEq d] {W : Nat → Wires d}

theorem sigmaRun_add : ∀ (is : List Nat) (X Y : Matrix d d ℂ),
    sigmaRun W is (X + Y) = sigmaRun W is X + sigmaRun W is Y
  | [], X, Y => by rw [sigmaRun_nil, sigmaRun_nil, sigmaRun_nil]
  | i :: is, X, Y => by
      rw [sigmaRun_cons, sigmaRun_cons, sigmaRun_cons, (W i).sigma_add, sigmaRun_add is]

theorem sigmaRun_zero : ∀ (is : List Nat), sigmaRun W is (0 : Matrix d d ℂ) = 0
  | [] => by rw [sigmaRun_nil]
  | i :: is => by rw [sigmaRun_cons, (W i).sigma_zero, sigmaRun_zero is]

theorem epsRun_add : ∀ (is : List Nat) (X Y : Matrix d d ℂ),
    epsRun W is (X + Y) = epsRun W is X + epsRun W is Y
  | [], X, Y => by rw [epsRun_nil, epsRun_nil, epsRun_nil]
  | i :: is, X, Y => by
      rw [epsRun_cons, epsRun_cons, epsRun_cons, (W i).eps_add, epsRun_add is]

theorem epsRun_zero : ∀ (is : List Nat), epsRun W is (0 : Matrix d d ℂ) = 0
  | [] => by rw [epsRun_nil]
  | i :: is => by rw [epsRun_cons, (W i).eps_zero, epsRun_zero is]

theorem resetRun_add : ∀ (is : List Nat) (X Y : Matrix d d ℂ),
    resetRun W is (X + Y) = resetRun W is X + resetRun W is Y
  | [], X, Y => by rw [resetRun_nil, resetRun_nil, resetRun_nil]
  | i :: is, X, Y => by
      rw [resetRun_cons, resetRun_cons, resetRun_cons, (W i).reset_add, resetRun_add is]

theorem resetRun_zero : ∀ (is : List Nat), resetRun W is (0 : Matrix d d ℂ) = 0
  | [] => by rw [resetRun_nil]
  | i :: is => by rw [resetRun_cons, (W i).reset_zero, resetRun_zero is]

/-- The sum over a Kraus list of the quadratic maps. -/
noncomputable def ksum (L : KList d) (Y : Matrix d d ℂ) : Matrix d d ℂ :=
  (L.map fun q => sand q.2 Y).sum

theorem ksum_flatMap {α : Type*} (l : List α) (f : α → KList d) (Y : Matrix d d ℂ) :
    ksum (l.flatMap f) Y = (l.map fun x => ksum (f x) Y).sum := by
  induction l with
  | nil => simp [ksum]
  | cons x xs ih => simp [List.flatMap_cons, ksum, List.map_append] at ih ⊢; rw [ih]

theorem ksum_comp (q : Recs × Matrix d d ℂ) (M : KList d) (Y : Matrix d d ℂ) :
    ksum (M.map fun q' => (q'.1, q'.2 * q.2)) Y = ksum M (sand q.2 Y) := by
  simp [ksum, List.map_map, Function.comp_def, sand_mul]

theorem krausRun_sum {f : Nat → Recs → KList d} :
    ∀ (is : List Nat), (∀ i ∈ is, ∀ r Z, ksum (f i r) Z = (W i).sigma Z) →
      ∀ (r : Recs) (Y : Matrix d d ℂ), ksum (krausRun f is r) Y = sigmaRun W is Y
  | [], _, r, Y => by simp [krausRun, ksum, sigmaRun_nil, sand_one]
  | i :: is, hf, r, Y => by
      rw [sigmaRun_cons]
      have e : krausRun f (i :: is) r
          = (f i r).flatMap fun q => (krausRun f is q.1).map fun q' => (q'.1, q'.2 * q.2) := rfl
      rw [e, ksum_flatMap]
      simp only [ksum_comp]
      have ih : ∀ q : Recs × Matrix d d ℂ, ksum (krausRun f is q.1) (sand q.2 Y)
          = sigmaRun W is (sand q.2 Y) :=
        fun q => krausRun_sum is (fun j hj => hf j (List.mem_cons_of_mem _ hj)) q.1 _
      simp only [ih]
      have h := sum_map_additive (sigmaRun W is) (sigmaRun_add is) (sigmaRun_zero is) (f i r)
        (fun q => sand q.2 Y)
      rw [h]
      congr 1
      exact hf i List.mem_cons_self r Y

theorem krausRun_same {slot : CReg → Nat → Prop} {f : Nat → Recs → KList d} :
    ∀ (is : List Nat), (∀ i ∈ is, ∀ r, ∀ q ∈ f i r, Same slot r q.1) →
      ∀ (r : Recs), ∀ q ∈ krausRun f is r, Same slot r q.1
  | [], _, r, q, hq => by
      simp only [krausRun, List.mem_singleton] at hq
      subst hq; exact same_refl _ _
  | i :: is, hf, r, q, hq => by
      have e : krausRun f (i :: is) r
          = (f i r).flatMap fun q => (krausRun f is q.1).map fun q' => (q'.1, q'.2 * q.2) := rfl
      rw [e] at hq
      obtain ⟨q0, hq0, hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨q1, hq1, rfl⟩ := List.mem_map.mp hq
      exact same_trans (hf i List.mem_cons_self r q0 hq0)
        (krausRun_same is (fun j hj => hf j (List.mem_cons_of_mem _ hj)) q0.1 q1 hq1)

theorem osum_krausRun {FS : CReg → Nat → Prop} {f : Nat → Recs → KList d} :
    ∀ (is : List Nat),
      (∀ i ∈ is, ∀ r Z rec, osum FS (f i r) Z rec = if Same FS r rec then (W i).eps Z else 0) →
      (∀ i ∈ is, ∀ r, ∀ q ∈ f i r, ∀ rec, Same FS q.1 rec ↔ Same FS r rec) →
      (∀ i ∈ is, ∀ r Z, ksum (f i r) Z = (W i).eps Z) →
      ∀ (r : Recs) (Y : Matrix d d ℂ) (rec : Recs),
        osum FS (krausRun f is r) Y rec = if Same FS r rec then epsRun W is Y else 0
  | [], _, _, _, r, Y, rec => by
      simp [krausRun, osum, epsRun_nil, sand]
  | i :: is, ho, hs, hk, r, Y, rec => by
      have e : krausRun f (i :: is) r
          = (f i r).flatMap fun q => (krausRun f is q.1).map fun q' => (q'.1, q'.2 * q.2) := rfl
      rw [e, osum_flatMap]
      simp only [osum_comp]
      have ih : ∀ q ∈ f i r, osum FS (krausRun f is q.1) (sand q.2 Y) rec
          = if Same FS r rec then epsRun W is (sand q.2 Y) else 0 := by
        intro q hq
        rw [osum_krausRun is (fun j hj => ho j (List.mem_cons_of_mem _ hj))
          (fun j hj => hs j (List.mem_cons_of_mem _ hj)) (fun j hj => hk j (List.mem_cons_of_mem _ hj))
          q.1 _ rec]
        simp only [hs i List.mem_cons_self r q hq rec]
      rw [List.map_congr_left ih, epsRun_cons]
      by_cases hr : Same FS r rec
      · simp only [hr, ite_true]
        have h := sum_map_additive (epsRun W is) (epsRun_add is) (epsRun_zero is) (f i r)
          (fun q => sand q.2 Y)
        rw [h]
        congr 1
        exact hk i List.mem_cons_self r Y
      · simp [hr]

/-- The contract relation of a call against `n` pairs at once. -/
structure KRelN (W : Nat → Wires d) (is : List Nat) (x y : Recs × Matrix d d ℂ) : Prop where
  recs : x.1 = y.1
  comm : ∀ i ∈ is, x.2 * (W i).Z = (W i).Z * x.2 ∧ x.2 * (W i).A = (W i).A * x.2 ∧
    x.2 * (W i).B = (W i).B * x.2
  agree : y.2 * pallRun W is = x.2 * pallRun W is

theorem KRelN.relOK (is : List Nat) : RelOK (KRelN W is) where
  recs := fun x y h => h.recs
  one := fun r => ⟨rfl, fun i _ => ⟨by simp, by simp, by simp⟩, rfl⟩
  mul := fun x y x' y' h h' => by
    have hxP : x.2 * pallRun W is = pallRun W is * x.2 :=
      (commute_pallRun (fun j hj => (W j).commute_P_of (h.comm j hj).1 (h.comm j hj).2.1)).eq
    refine ⟨h'.recs, fun i hi => ?_, ?_⟩
    · obtain ⟨hZ, hA, hB⟩ := h.comm i hi
      obtain ⟨hZ', hA', hB'⟩ := h'.comm i hi
      refine ⟨?_, ?_, ?_⟩
      · show x'.2 * x.2 * (W i).Z = (W i).Z * (x'.2 * x.2)
        rw [mul_assoc, hZ, ← mul_assoc, hZ', mul_assoc]
      · show x'.2 * x.2 * (W i).A = (W i).A * (x'.2 * x.2)
        rw [mul_assoc, hA, ← mul_assoc, hA', mul_assoc]
      · show x'.2 * x.2 * (W i).B = (W i).B * (x'.2 * x.2)
        rw [mul_assoc, hB, ← mul_assoc, hB', mul_assoc]
    · show y'.2 * y.2 * pallRun W is = x'.2 * x.2 * pallRun W is
      calc y'.2 * y.2 * pallRun W is = y'.2 * (y.2 * pallRun W is) := by rw [mul_assoc]
        _ = y'.2 * (x.2 * pallRun W is) := by rw [h.agree]
        _ = y'.2 * (pallRun W is * x.2) := by rw [hxP]
        _ = (y'.2 * pallRun W is) * x.2 := by rw [mul_assoc]
        _ = (x'.2 * pallRun W is) * x.2 := by rw [h'.agree]
        _ = x'.2 * (pallRun W is * x.2) := by rw [mul_assoc]
        _ = x'.2 * (x.2 * pallRun W is) := by rw [hxP]
        _ = x'.2 * x.2 * pallRun W is := by rw [mul_assoc]

/-- The context of trip `i` of a loop. -/
def tripCtx (ctx : Context) (v : String) (lo : GExpr) (i : Nat) : Context :=
  { ctx with env := (v, ctx.index lo + i) :: ctx.env }

/-- The fresh records of a loop of `n = hi - lo` trips: `c[x0]`, `c[x1]`, `c[x2]` of each trip. -/
def slotLoop (ctx : Context) (v : String) (lo hi x0 x1 x2 : GExpr) : CReg → Nat → Prop :=
  fun reg j => reg = .c ∧ ∃ i, i < ctx.index hi - ctx.index lo ∧
    (j = (tripCtx ctx v lo i).index x0 ∨ j = (tripCtx ctx v lo i).index x1 ∨
      j = (tripCtx ctx v lo i).index x2)

theorem kraus_forRange (K : AtomK d) (ctx : Context) (v : String) (lo hi : GExpr)
    (b : QParamPPMAST) (r : Recs) :
    kraus K ctx (.forRange v lo hi b) r
      = krausRun (fun i => kraus K (tripCtx ctx v lo i) b) (List.range (ctx.index hi - ctx.index lo)) r :=
  rfl

end Loops


section LoopTheorem

open FormalRV.QParamPPM FormalRV.QParamPPM.Instrument FormalRV.Shor.Program.GateLang
open Classical

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem splitAst_win (c h x0 x1 : GExpr) : WinL (splitAst c h x0 x1) :=
  allAtoms_winL _ (by simp [splitAst, AllAtoms])

theorem eraseAst_win (c h x2 : GExpr) : WinL (eraseAst c h x2) :=
  allAtoms_winL _ (by simp [eraseAst, AllAtoms])

/-- The loops of the pass form a protocol for the pairs of their trips. -/
theorem loop_protocol {W : Nat → Wires d} {K : AtomK d} {ctx : Context} {v : String}
    {lo hi c h x0 x1 x2 : GExpr}
    (hP : ∀ i < ctx.index hi - ctx.index lo,
      PairAtoms (W i) K (tripCtx ctx v lo i) c h x0 x1 x2)
    (hF : Family W (List.range (ctx.index hi - ctx.index lo)))
    {FS : CReg → Nat → Prop} (hFS : ∀ reg j, slotLoop ctx v lo hi x0 x1 x2 reg j → FS reg j) :
    Protocol K ctx (slotLoop ctx v lo hi x0 x1 x2) FS
      (.forRange v lo hi (splitAst c h x0 x1)) (.forRange v lo hi (eraseAst c h x2))
      (sigmaRun W (List.range (ctx.index hi - ctx.index lo)))
      (epsRun W (List.range (ctx.index hi - ctx.index lo)))
      (resetRun W (List.range (ctx.index hi - ctx.index lo)))
      (KRelN W (List.range (ctx.index hi - ctx.index lo))) := by
  have hslot : ∀ i, i < ctx.index hi - ctx.index lo → ∀ k : Fin 3,
      slotLoop ctx v lo hi x0 x1 x2 .c
        (match k with
          | 0 => (tripCtx ctx v lo i).index x0
          | 1 => (tripCtx ctx v lo i).index x1
          | 2 => (tripCtx ctx v lo i).index x2) := by
    intro i hi' k
    refine ⟨rfl, i, hi', ?_⟩
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have s0 : ∀ i, i < ctx.index hi - ctx.index lo →
      slotLoop ctx v lo hi x0 x1 x2 .c ((tripCtx ctx v lo i).index x0) := fun i h' => hslot i h' 0
  have s1 : ∀ i, i < ctx.index hi - ctx.index lo →
      slotLoop ctx v lo hi x0 x1 x2 .c ((tripCtx ctx v lo i).index x1) := fun i h' => hslot i h' 1
  have s2 : ∀ i, i < ctx.index hi - ctx.index lo →
      slotLoop ctx v lo hi x0 x1 x2 .c ((tripCtx ctx v lo i).index x2) := fun i h' => hslot i h' 2
  have hsum_split : ∀ i ∈ List.range (ctx.index hi - ctx.index lo), ∀ r Z,
      ksum (kraus K (tripCtx ctx v lo i) (splitAst c h x0 x1) r) Z = (W i).sigma Z := by
    intro i hi' r Z
    rw [kraus_split (hP i (List.mem_range.mp hi')) r]
    simp only [ksum, Wires.sigma, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Fintype.sum_bool]
    abel
  have hsum_erase : ∀ i ∈ List.range (ctx.index hi - ctx.index lo), ∀ r Z,
      ksum (kraus K (tripCtx ctx v lo i) (eraseAst c h x2) r) Z = (W i).eps Z := by
    intro i hi' r Z
    rw [kraus_erase (hP i (List.mem_range.mp hi')) r]
    simp only [ksum, Wires.eps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Fintype.sum_bool]
    abel
  exact
  { spl_win := by
      show WinL (splitAst c h x0 x1)
      exact splitAst_win c h x0 x1
    ers_win := by
      show WinL (eraseAst c h x2)
      exact eraseAst_win c h x2
    spl_sum := fun r Y => krausRun_sum _ hsum_split r Y
    spl_same := by
      intro r
      refine krausRun_same _ ?_ r
      intro i hi' r' q hq
      have hi'' := List.mem_range.mp hi'
      have hq' : q ∈ kraus K (tripCtx ctx v lo i) (splitAst c h x0 x1) r' := hq
      rw [kraus_split (hP i hi'') r'] at hq'
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl <;>
        exact same_trans (same_write _ r' .c _ _ (s0 i hi''))
          (same_write _ _ .c _ _ (s1 i hi''))
    ers_osum := by
      intro r2 Y rec
      refine osum_krausRun _ ?_ ?_ hsum_erase r2 Y rec
      · intro i hi' r Z rec'
        exact osum_erase (hP i (List.mem_range.mp hi')) (hFS _ _ (s2 i (List.mem_range.mp hi'))) r Z rec'
      · intro i hi' r q hq rec'
        have hi'' := List.mem_range.mp hi'
        have hq' : q ∈ kraus K (tripCtx ctx v lo i) (eraseAst c h x2) r := hq
        rw [kraus_erase (hP i hi'') r] at hq'
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl <;>
          exact same_write_iff (hFS _ _ (s2 i hi'')) r _ rec'
    ε_add := epsRun_add _
    R_add := resetRun_add _
    R_zero := resetRun_zero _
    rel := KRelN.relOK _
    core := fun x y hxy ρ => coreN hF x.2 y.2 ρ hxy.comm hxy.agree }

/-- **`stream_sound_loop`.**  The pass's call window with `n` cold wires: the loop of `n` splits,
the rewritten middle `U'` (the call with the scratch arguments), the loop of `n` erases.  The
pairs `(c_z, h_z)` are independent (distinct wires: `Family`).  The middle is related to the
original `U` by the contract `KRelN`: its Kraus operators commute with every pair, and the rewritten
one agrees with them on the intersection of the supports `Z_c Z_h = +1`; `U'` neither reads nor
writes the fresh records.  Then, with those records traced out, the composite is `U` followed by the
`n` resets. -/
theorem stream_sound_loop {W : Nat → Wires d} {K : AtomK d} {ctx : Context} {v : String}
    {lo hi c h x0 x1 x2 : GExpr}
    (hP : ∀ i < ctx.index hi - ctx.index lo,
      PairAtoms (W i) K (tripCtx ctx v lo i) c h x0 x1 x2)
    (hF : Family W (List.range (ctx.index hi - ctx.index lo)))
    {U U' : QParamPPMAST}
    (hrew : RewritesR (KRelN W (List.range (ctx.index hi - ctx.index lo))) K ctx ctx U U')
    {FS : CReg → Nat → Prop} (hFS : ∀ reg j, slotLoop ctx v lo hi x0 x1 x2 reg j → FS reg j)
    (hobl : Obl (slotLoop ctx v lo hi x0 x1 x2) K ctx U')
    (s : State (Density d)) (rec : Recs) :
    obs FS (evalBody (krausAlg K) (krausCall K) ctx
        (.app (.forRange v lo hi (splitAst c h x0 x1))
          (.app U' (.forRange v lo hi (eraseAst c h x2)))) s) rec
      = resetRun W (List.range (ctx.index hi - ctx.index lo))
          (obs FS (evalBody (krausAlg K) (krausCall K) ctx U s) rec) :=
  stream_sound_abs (loop_protocol hP hF hFS) hFS hrew hobl s rec

/-- **`stream_sound_call_loop`.**  A gadget call `g(args) @ m`, taken through its contract against
the `n` pairs (it reads the `n` cold wires only as `Z`, so its Kraus operators commute with every
pair; the emitted call `g(args') @ m'` agrees with it where the `n` cold wires equal their scratch
copies), is streamed through the `n` scratch wires by the loops of the pass. -/
theorem stream_sound_call_loop {W : Nat → Wires d} {K : AtomK d} {ctx : Context} {v : String}
    {lo hi c h x0 x1 x2 : GExpr}
    (hP : ∀ i < ctx.index hi - ctx.index lo,
      PairAtoms (W i) K (tripCtx ctx v lo i) c h x0 x1 x2)
    (hF : Family W (List.range (ctx.index hi - ctx.index lo)))
    (name : String) (args args' : List GExpr) (m m' : MapExpr)
    (hspec : ∀ r, List.Forall₂ (KRelN W (List.range (ctx.index hi - ctx.index lo)))
      (K ctx (.call name args m) r) (K ctx (.call name args' m') r))
    (hobl : Oblivious (slotLoop ctx v lo hi x0 x1 x2) (K ctx (.call name args' m')))
    {FS : CReg → Nat → Prop} (hFS : ∀ reg j, slotLoop ctx v lo hi x0 x1 x2 reg j → FS reg j)
    (s : State (Density d)) (rec : Recs) :
    obs FS (evalBody (krausAlg K) (krausCall K) ctx
        (.app (.forRange v lo hi (splitAst c h x0 x1))
          (.app (.call name args' m') (.forRange v lo hi (eraseAst c h x2)))) s) rec
      = resetRun W (List.range (ctx.index hi - ctx.index lo))
          (obs FS (evalBody (krausAlg K) (krausCall K) ctx (.call name args m) s) rec) :=
  stream_sound_loop hP hF
    (RewritesR.atom (p := QParamPPMAST.call name args m) (p' := QParamPPMAST.call name args' m')
      trivial trivial hspec)
    hFS (Obl.atom (p := QParamPPMAST.call name args' m') trivial hobl) s rec

end LoopTheorem


/-! ## §6. The hypotheses are satisfiable

Two qubits, `c` and `h`: `Z_c = Z ⊗ I`, `Z_h = I ⊗ Z`, `X_h = I ⊗ X` on `Bool × Bool`, as explicit
matrices.  `exampleWires` is a `Wires` (the operators of the scratch pair satisfy every relation
`stream_sound` uses), so the theorems are not about an empty class of models. -/

section Example

/-- `Z_c`: the sign of the first bit. -/
noncomputable def exZ : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.diagonal fun p => if p.1 then -1 else 1

/-- `Z_h`: the sign of the second bit. -/
noncomputable def exA : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.diagonal fun p => if p.2 then -1 else 1

/-- `X_h`: flips the second bit. -/
noncomputable def exB : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.2 ≠ q.2 then 1 else 0

theorem example_relations :
    exZᴴ = exZ ∧ exAᴴ = exA ∧ exBᴴ = exB ∧ exZ * exZ = 1 ∧ exA * exA = 1 ∧ exB * exB = 1 ∧
    exZ * exA = exA * exZ ∧ exZ * exB = exB * exZ ∧ exA * exB = -(exB * exA) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext ⟨a, b⟩ ⟨a', b'⟩
    cases a <;> cases b <;> cases a' <;> cases b' <;>
      simp [exZ, exA, exB, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        Fintype.sum_prod_type, Fintype.sum_bool, Matrix.one_apply]

/-- A concrete pair of scratch operators. -/
noncomputable def exampleWires : Wires (Bool × Bool) where
  Z := exZ
  A := exA
  B := exB
  herm_Z := example_relations.1
  herm_A := example_relations.2.1
  herm_B := example_relations.2.2.1
  sq_Z := example_relations.2.2.2.1
  sq_A := example_relations.2.2.2.2.1
  sq_B := example_relations.2.2.2.2.2.1
  comm_ZA := example_relations.2.2.2.2.2.2.1
  comm_ZB := example_relations.2.2.2.2.2.2.2.1
  anti_AB := example_relations.2.2.2.2.2.2.2.2

end Example

end FormalRV.Compile.Passes.StreamZ

open FormalRV.Compile.Passes.StreamZ in
#verify_clean kraus_relR
open FormalRV.Compile.Passes.StreamZ in
#verify_clean stream_sound_abs
open FormalRV.Compile.Passes.StreamZ in
#verify_clean loop_protocol
open FormalRV.Compile.Passes.StreamZ in
#verify_clean stream_sound_loop
open FormalRV.Compile.Passes.StreamZ in
#verify_clean stream_sound_call_loop
open FormalRV.Compile.Passes.StreamZ in
#verify_clean example_relations
