import FormalRV.Descent.Passes.Observable.ObsCapsule
import FormalRV.Descent.Passes.Ground.GroundSource
import FormalRV.QParamSpec.Hoare.Semantic
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent

/-!
# Specifications transport through an observable capsule

A parsed source specification (`SemanticAt`: valid inputs meeting `assumes` run to states meeting
`ensures` and `outcomes`) transports to any command that an observable capsule relates to the
source: the command's output is within `ε`, for every observable on the data, of a state meeting
the source's postcondition (`ApproxSemanticAt`).  The capsule may be against another command that
has the source's channel on the inputs the contract reads (`transport_on`); `transport` is the case
of the source itself.

Its outcome columns follow with the error `ε` itself.  A `Pr[…]` line reads records through a
0/1 diagonal projector (`eventProj`), which is an observable on the data when its record window
lies below `D`.  So every probability the source bounds is, in the compiled program, within `ε`
of a value meeting the same bound (`outcomes_transport`).  The existing operator-norm route
(`OutcomeBudget`) charges `2^(2*dim)·ε` for the same step.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.QParam
open FormalRV.QParamPPM.GenericQuarterChannel (CommutesAt commutesAt_one)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.BasisReadoutEvent (bandProj_eq_diagonal window_pattern_iff)
open Matrix
open scoped ComplexOrder

variable {dim : Nat}

/-! ## Band and event projectors are observables on the data -/

theorem commutesAt_foldl_proj {w : Nat} :
    ∀ (L : List (Nat × Nat)) (bitAt : Nat → Bool) (P : Square dim), (∀ p ∈ L, p.1 ≠ w) →
      CommutesAt P w →
      CommutesAt (L.foldl (fun P p ↦ P * BaseUCom.proj p.1 dim (bitAt p.2)) P) w
  | [], _, _, _, hP => hP
  | p :: L, bitAt, P, hL, hP =>
      commutesAt_foldl_proj L bitAt _ (fun q hq ↦ hL q (by simp [hq]))
        (commutesAt_mul hP (commutesAt_proj _ (hL p (by simp))))

theorem mem_of_mem_zipIdx {ws : List Nat} {p : Nat × Nat} (hp : p ∈ ws.zipIdx) : p.1 ∈ ws := by
  have hl := List.snd_lt_of_mem_zipIdx hp
  have hv := List.fst_eq_of_mem_zipIdx hp
  rw [hv]
  exact List.getElem_mem _

/-- A band projector commutes at every wire outside its band. -/
theorem commutesAt_bandProj {ws : List Nat} {w : Nat} (bitAt : Nat → Bool) (hw : w ∉ ws) :
    CommutesAt (bandProj dim ws bitAt) w :=
  commutesAt_foldl_proj _ bitAt 1
    (fun p hp h ↦ hw (by rw [← h]; exact mem_of_mem_zipIdx hp)) (commutesAt_one w)

/-- A diagonal matrix with entries in `[0, 1]` is an observable. -/
theorem obs_diagonal (d : Fin (2 ^ dim) → ℂ) (h : ∀ i, d i = 0 ∨ d i = 1) :
    Obs (Matrix.diagonal d) := by
  have e1 : (1 : Square dim) - Matrix.diagonal d = Matrix.diagonal (fun i ↦ 1 - d i) := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
  have e2 : (1 : Square dim) + Matrix.diagonal d = Matrix.diagonal (fun i ↦ 1 + d i) := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_add]
  refine ⟨e1 ▸ PosSemidef.diagonal (fun i ↦ ?_), e2 ▸ PosSemidef.diagonal (fun i ↦ ?_)⟩ <;>
    rcases h i with h | h <;> rw [h] <;> norm_num

theorem obs_bandProj (ws : List Nat) (bitAt : Nat → Bool) (hw : ∀ w ∈ ws, w < dim) :
    Obs (bandProj dim ws bitAt) := by
  rw [bandProj_eq_diagonal dim ws bitAt hw]
  exact obs_diagonal _ (fun i ↦ by split_ifs <;> simp)

/-- A band projector on data wires is an observable on the data. -/
theorem dObs_bandProj {D : Nat} (ws : List Nat) (bitAt : Nat → Bool) (hD : ∀ w ∈ ws, w < D)
    (hdim : D ≤ dim) : DObs D (bandProj dim ws bitAt) :=
  ⟨obs_bandProj ws bitAt (fun w hw ↦ by have := hD w hw; omega),
    fun w hw ↦ commutesAt_bandProj bitAt (fun h ↦ by have := hD w h; omega)⟩

/-- The projector a `Pr[pr]` line measures, on a record window of width `w`. -/
noncomputable def eventProj (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (pr : SProp')
    (w : Nat) : Square dim :=
  open Classical in
  ((List.range (2 ^ w)).map (fun v ↦
    if SProp'.holds de fuel { c with regs := fun k ↦ Nat.testBit v k } pr
    then bandProj dim ((List.range w).map (fun j ↦ c.recBase + j)) (fun j ↦ Nat.testBit v j)
    else 0)).sum

theorem trace_listSum_mul {α : Type} (L : List α) (f : α → Square dim) (ρ : Square dim) :
    (((L.map f).sum) * ρ).trace = (L.map (fun a ↦ (f a * ρ).trace)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [Matrix.add_mul, Matrix.trace_add, ih]

/-- `Pr[pr]` is the Born weight of `eventProj`. -/
theorem eventProbAtWidth_eq_trace (de : DefEnv) (fuel : Nat) (c : Ctx) (ρ : DensityMat dim)
    (pr : SProp') (w : Nat) :
    eventProbAtWidth de fuel c dim ρ pr w = (eventProj de fuel c dim pr w * ρ).trace := by
  classical
  unfold eventProbAtWidth eventProj
  rw [trace_listSum_mul]
  congr 1
  apply List.map_congr_left
  intro v _
  split_ifs <;> simp [bandReadsProb]

theorem commutesAt_eventProj (de : DefEnv) (fuel : Nat) (c : Ctx) (pr : SProp') (w x : Nat)
    (hx : ∀ j < w, c.recBase + j ≠ x) : CommutesAt (eventProj de fuel c dim pr w) x := by
  classical
  unfold eventProj
  induction (List.range (2 ^ w)) with
  | nil => exact fun V ↦ by simp
  | cons v L ih =>
    rw [List.map_cons, List.sum_cons]
    refine commutesAt_add ?_ ih
    split_ifs
    · refine commutesAt_bandProj _ (fun h ↦ ?_)
      obtain ⟨j, hj, hjx⟩ := List.mem_map.mp h
      exact hx j (List.mem_range.mp hj) hjx
    · exact fun V ↦ by simp

/-- Two readings of one window are equal. -/
theorem window_unique (base w : Nat) (f : Nat → Bool) (v u : Nat) (hv : v < 2 ^ w)
    (hu : u < 2 ^ w) (hpv : ∀ j, j < w → f (base + j) = Nat.testBit v j)
    (hpu : ∀ j, j < w → f (base + j) = Nat.testBit u j) : v = u := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < w
  · exact (hpv j hj).symm.trans (hpu j hj)
  · have hwj : 2 ^ w ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (hv.trans_le hwj), Nat.testBit_lt_two_pow (hu.trans_le hwj)]

theorem listSum_diagonal {α : Type} (L : List α) (f : α → Fin (2 ^ dim) → ℂ) :
    (L.map (fun a ↦ Matrix.diagonal (f a))).sum =
      Matrix.diagonal (fun i ↦ (L.map (fun a ↦ f a i)).sum) := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.map_cons, List.sum_cons, ih, Matrix.diagonal_add]; simp

theorem obs_eventProj (de : DefEnv) (fuel : Nat) (c : Ctx) (pr : SProp') (w : Nat)
    (hw : c.recBase + w ≤ dim) : Obs (eventProj de fuel c dim pr w) := by
  classical
  have hws : ∀ q ∈ (List.range w).map (fun j ↦ c.recBase + j), q < dim := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    have := List.mem_range.mp hj
    omega
  let match_ (i : Fin (2 ^ dim)) (v : Nat) : Prop :=
    ∀ j, j < w → nat_to_funbool dim i.val (c.recBase + j) = Nat.testBit v j
  let acc (v : Nat) : Prop := SProp'.holds de fuel { c with regs := fun k ↦ Nat.testBit v k } pr
  have he : eventProj de fuel c dim pr w = Matrix.diagonal (fun i ↦
      ((List.range (2 ^ w)).map (fun v ↦ if acc v ∧ match_ i v then (1 : ℂ) else 0)).sum) := by
    unfold eventProj
    rw [← listSum_diagonal]
    congr 1
    apply List.map_congr_left
    intro v _
    rw [bandProj_eq_diagonal dim _ _ hws]
    by_cases ha : acc v
    · rw [ite_eq_left ha]
      congr 1
      funext i
      simp only [window_pattern_iff, match_, ha, true_and]
    · rw [ite_eq_right ha]
      simp [ha]
  rw [he]
  refine obs_diagonal _ (fun i ↦ ?_)
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  by_cases hex : ∃ v, v < 2 ^ w ∧ acc v ∧ match_ i v
  · obtain ⟨v, hv, hav, hmv⟩ := hex
    right
    rw [Finset.sum_eq_single v]
    · rw [ite_eq_left ⟨hav, hmv⟩]
    · intro u hu huv
      rw [ite_eq_right]
      rintro ⟨-, hmu⟩
      exact huv (window_unique _ _ _ u v (Finset.mem_range.mp hu) hv hmu hmv)
    · exact fun h ↦ absurd (Finset.mem_range.mpr hv) h
  · left
    apply Finset.sum_eq_zero
    intro v hv
    rw [ite_eq_right]
    rintro ⟨hav, hmv⟩
    exact hex ⟨v, Finset.mem_range.mp hv, hav, hmv⟩

/-- An event on a record window below `D` is an observable on the data. -/
theorem dObs_eventProj {D : Nat} (de : DefEnv) (fuel : Nat) (c : Ctx) (pr : SProp') (w : Nat)
    (hw : c.recBase + w ≤ D) (hdim : D ≤ dim) : DObs D (eventProj de fuel c dim pr w) :=
  ⟨obs_eventProj de fuel c pr w (by omega),
    fun x hx ↦ commutesAt_eventProj de fuel c pr w x (fun j hj ↦ by omega)⟩

/-! ## Probabilities move by at most `ε` -/

/-- States that no observable on the data distinguishes by more than `ε`. -/
def DClose (D : Nat) (ε : ℝ) (X Y : Square dim) : Prop :=
  ∀ O : Square dim, DObs D O → ‖(O * (X - Y)).trace‖ ≤ ε

theorem DClose.born {D : Nat} {ε : ℝ} {X Y P : Square dim} (h : DClose D ε X Y)
    (hP : DObs D P) : |(P * X).trace.re - (P * Y).trace.re| ≤ ε := by
  have := h P hP
  rw [Matrix.mul_sub, Matrix.trace_sub] at this
  calc |(P * X).trace.re - (P * Y).trace.re| = |((P * X).trace - (P * Y).trace).re| := by
        rw [Complex.sub_re]
    _ ≤ ‖(P * X).trace - (P * Y).trace‖ := Complex.abs_re_le_norm _
    _ ≤ ε := this

/-- The outcome columns hold up to `ε`: every probability is within `ε` of one meeting its bound. -/
noncomputable def outcomesWithin (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (ε : ℝ)
    (ρ : DensityMat dim) : Outcomes → Prop
  | .none => True
  | .prCmp band val op bound =>
      ∃ p : ℝ, CmpOp.relR op p (SExpr.evalF de fuel c bound).re ∧
        |(bandReadsProb dim (band.wires de fuel c) (toN (SExpr.evalF de fuel c val)) ρ).re - p| ≤ ε
  | .prPred pr op bound =>
      ∃ p : ℝ, CmpOp.relR op p (SExpr.evalF de fuel c bound).re ∧
        |(eventProb de fuel c dim ρ pr).re - p| ≤ ε
  | .and l r => outcomesWithin de fuel c dim ε ρ l ∧ outcomesWithin de fuel c dim ε ρ r

theorem outcomesWithin_mono {de : DefEnv} {fuel : Nat} {c : Ctx} {ε ε' : ℝ} (h : ε ≤ ε')
    (ρ : DensityMat dim) :
    ∀ o : Outcomes, outcomesWithin de fuel c dim ε ρ o → outcomesWithin de fuel c dim ε' ρ o
  | .none, _ => trivial
  | .prCmp _ _ _ _, ⟨p, hp, hle⟩ => ⟨p, hp, hle.trans h⟩
  | .prPred _ _ _, ⟨p, hp, hle⟩ => ⟨p, hp, hle.trans h⟩
  | .and l r, hlr => ⟨outcomesWithin_mono h ρ l hlr.1, outcomesWithin_mono h ρ r hlr.2⟩

/-- Every record an outcome line reads is a data wire. -/
noncomputable def OutcomesOnData (de : DefEnv) (fuel : Nat) (c : Ctx) (D : Nat) :
    Outcomes → Prop
  | .none => True
  | .prCmp band _ _ _ => ∀ w ∈ band.wires de fuel c, w < D
  | .prPred pr _ _ => c.recBase + eventWidth de fuel c pr ≤ D
  | .and l r => OutcomesOnData de fuel c D l ∧ OutcomesOnData de fuel c D r

/-- **The outcome columns transport with the error `ε` itself.** -/
theorem outcomes_transport {D : Nat} {ε : ℝ} (de : DefEnv) (fuel : Nat) (c : Ctx)
    {ρ σ : DensityMat dim} (hdim : D ≤ dim) (hclose : DClose D ε ρ σ) :
    ∀ o : Outcomes, OutcomesOnData de fuel c D o → outcomesHolds de fuel c dim σ o →
      outcomesWithin de fuel c dim ε ρ o
  | .none, _, _ => trivial
  | .prCmp band val op bound, hd, h => by
      refine ⟨_, h, ?_⟩
      exact hclose.born (dObs_bandProj _ _ hd hdim)
  | .prPred pr op bound, hd, h => by
      refine ⟨_, h, ?_⟩
      unfold eventProb
      rw [eventProbAtWidth_eq_trace, eventProbAtWidth_eq_trace]
      exact hclose.born (dObs_eventProj de fuel c pr _ hd hdim)
  | .and l r, hd, h =>
      ⟨outcomes_transport de fuel c hdim hclose l hd.1 h.1,
        outcomes_transport de fuel c hdim hclose r hd.2 h.2⟩

/-! ## The approximate contract -/

/-- **The approximate semantic contract of a compiled program.**  Every valid input that meets
`assumes` and is clean on the resource pool runs to a state that no observable on the data tells
apart, by more than `ε`, from a valid state meeting the source's `ensures` and `outcomes`. -/
def ApproxSemanticAt (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim D : Nat)
    (pool : List Nat) (ε : ℝ) (C : BaseCom dim) : Prop :=
  ExactAssertion b.assumes ∧ ExactAssertion b.ensures ∧
    ∀ ρ : DensityMat dim, ValidState ρ → StateAssertionHolds de fuel c dim b.assumes ρ →
      FormalRV.QParamSpecPPM.Junk.CleanOn dim pool ρ →
      ∃ σ : DensityMat dim, ValidState σ ∧ SemanticPost b de fuel c dim σ ∧
        DClose D ε (c_eval C ρ) σ

/-- **Specification transport through a capsule for another command.**  A source contract for
`Cs`, a command `Ci` with `Cs`'s channel on every valid input that meets `assumes` and is clean on
the pool, and an observable capsule from `Ci` to a command give the command the approximate
contract, with the capsule's error. -/
theorem transport_on {b : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx} {D M lo hi : Nat}
    {Cs Ci Cp : BaseCom dim} {ε : ℝ} (hs : SemanticAt b de fuel c dim Cs)
    (heq : ∀ ρ : DensityMat dim, ValidState ρ → StateAssertionHolds de fuel c dim b.assumes ρ →
      FormalRV.QParamSpecPPM.Junk.CleanOn dim
        (FormalRV.QParamSpecPPM.RegionComposition.pool M lo hi) ρ →
      c_eval Ci ρ = c_eval Cs ρ)
    (hcap : OCapsule dim D M lo hi Cp (c_eval Ci) ε) :
    ApproxSemanticAt b de fuel c dim D (FormalRV.QParamSpecPPM.RegionComposition.pool M lo hi)
      ε Cp := by
  refine ⟨hs.1, hs.2.1, fun ρ hv ha hcl ↦ ?_⟩
  obtain ⟨hv', hpost⟩ := hs.2.2 ρ ⟨hv, ha⟩
  refine ⟨c_eval Cs ρ, hv', hpost, fun O hO ↦ ?_⟩
  have h := hcap.lowering ρ hcl hv.1 O hO
  rwa [hv.2, Complex.one_re, mul_one, heq ρ hv ha hcl] at h

/-- **Specification transport.**  A source contract and an observable capsule from the
source to a command give the command the approximate contract, with the capsule's error. -/
theorem transport {b : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx} {D M lo hi : Nat}
    {Cs Cp : BaseCom dim} {ε : ℝ} (hs : SemanticAt b de fuel c dim Cs)
    (hcap : OCapsule dim D M lo hi Cp (c_eval Cs) ε) :
    ApproxSemanticAt b de fuel c dim D (FormalRV.QParamSpecPPM.RegionComposition.pool M lo hi)
      ε Cp :=
  transport_on hs (fun _ _ _ _ ↦ rfl) hcap

/-- A larger error bound is still met. -/
theorem ApproxSemanticAt.mono {b : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx} {D : Nat}
    {pool : List Nat} {ε ε' : ℝ} {C : BaseCom dim} (h : ApproxSemanticAt b de fuel c dim D pool ε C)
    (hε : ε ≤ ε') : ApproxSemanticAt b de fuel c dim D pool ε' C := by
  refine ⟨h.1, h.2.1, fun ρ hv ha hcl ↦ ?_⟩
  obtain ⟨σ, hσ, hpost, hclose⟩ := h.2.2 ρ hv ha hcl
  exact ⟨σ, hσ, hpost, fun O hO ↦ (hclose O hO).trans hε⟩

/-- **The compiled program's outcomes**: each probability the source bounds is within `ε`
of a value meeting the bound, when the outcome reads data records. -/
theorem ApproxSemanticAt.outcomes {b : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    {D : Nat} {pool : List Nat} {ε : ℝ} {C : BaseCom dim}
    (h : ApproxSemanticAt b de fuel c dim D pool ε C) (hdim : D ≤ dim)
    (hd : OutcomesOnData de fuel c D b.outcomes) (ρ : DensityMat dim) (hv : ValidState ρ)
    (ha : StateAssertionHolds de fuel c dim b.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn dim pool ρ) :
    outcomesWithin de fuel c dim ε (c_eval C ρ) b.outcomes := by
  obtain ⟨σ, -, hpost, hclose⟩ := h.2.2 ρ hv ha hcl
  exact outcomes_transport de fuel c hdim hclose _ hd hpost.2

/-- A source contract stated at the elaborated source, read at its eventual execution. -/
theorem semanticAt_of_gAt {gs : GadgetEnv} {ae : ArrEnv} {env : VarEnv} {p : Circ} {k : Nat}
    {b : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx} {reader : VarEnv} {Cs : BaseCom dim}
    (hsrc : ∀ f, ∃ B : BaseCom dim,
      (elabAt gs ae (f + k) env p).toBaseCom ae dim reader 0 = some B ∧
      SemanticAt b de fuel c dim B)
    (hg : GAt gs ae dim env 0 p Cs) : SemanticAt b de fuel c dim Cs := by
  obtain ⟨f, hf⟩ := hg
  obtain ⟨B, hB, hsem⟩ := hsrc f
  have := hf (f + k) (by omega) reader
  rw [hB, Option.some.injEq] at this
  exact this ▸ hsem

#verify_clean outcomes_transport
#verify_clean transport_on
#verify_clean transport
#verify_clean ApproxSemanticAt.outcomes
#verify_clean semanticAt_of_gAt

end FormalRV.Descent.Passes
