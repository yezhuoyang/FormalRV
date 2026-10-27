import FormalRV.QParamSpec.Hoare.Coherent.CoherentPairs
import FormalRV.QParamSpec.Hoare.Basis.BasisToCoherent
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.HoareIQFTFamily
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.HoareLookupAddWriters
import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings.Bindings
import FormalRV.Arithmetic.BitReverseVal
import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.CopyWindow
import FormalRV.QPE.ControlledGates
import FormalRV.QParamSpec.Hoare.Coherent.CoherentFrame
import FormalRV.QParamSpec.Hoare.PairSupport
import FormalRV.QParamSpec.Hoare.Measure.ExpMeasure
import FormalRV.QParamSpec.Hoare.MarginalComposition
import FormalRV.QParamSpec.Triple.SpecTripleSeqBasisWriter
import FormalRV.Arithmetic.Correctness
import FormalRV.QParamSpec.QParam.QParamFromProg
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Adders.HoareSharedRelocChains
import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.CopyWindow
import FormalRV.QParamSpec.Congr.DefEnvCongr
import FormalRV.QParamSpec.Basis.Arithmetic.CarryAddBridge
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Multiplication.MulConst
import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.HoareCoherentPrepRows
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Contracts.SmallRows
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.MaskedPhaseFlips
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.HoarePowerProductCoh
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.HoarePPReleaseCoh
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.ChainUnlookup
import FormalRV.QParamSpec.Congr.DefEnvHoldsCongr
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.HoarePhaseTableSource
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.SegCohTransport
import FormalRV.Shor.MeasuredANDUncompute
import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareLoadedStateValue
import FormalRV.QParamSpec.Hoare.Basis.BasisOutcome
import FormalRV.QParamSpec.Basis.Readout.ExpMeasureReadout
import FormalRV.QParamSpec.Hoare.Readout.ReadoutContract

/-! Whole-machine contracts, consumed only through their parsed pre/post conditions.

A full-state source row reads `Σ z < 2^dim . α(z) * |P⟩_q[0, dim)` before and
`Σ z < 2^dim . α(z) * |Q⟩_q[0, dim)` after. It names every wire, so its universal `Block` pins the
exact action of the command on the span of the admitted words. `pairAction_of_block` extracts that
action from the parsed row alone, by polarization; `block_of_pairAction` states a proved action
as the parsed row. Composition (`PairAction.seq`, `PairAction.range`) never looks inside a
callee. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace GEWordContract

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open Matrix

abbrev Vec (dim : Nat) := Matrix (Fin (2 ^ dim)) (Fin 1) ℂ

/-- the machine word `n`, as a basis state on `[0, dim)` -/
noncomputable def word (dim n : Nat) : Vec dim := f_to_vec dim (Nat.testBit n)

/-- The action of a command on every pair of admitted machine words. -/
def PairAction {dim : Nat} (C : BaseCom dim) (inp : Nat → Nat) (out : Nat → Vec dim) : Prop :=
  ∀ z z', z < 2 ^ dim → z' < 2 ^ dim →
    c_eval C (word dim (inp z) * (word dim (inp z'))ᴴ) = out z * (out z')ᴴ

theorem PairAction.seq {dim : Nat} {C₁ C₂ : BaseCom dim} {inp₁ inp₂ : Nat → Nat}
    {out₂ : Nat → Vec dim} (g : Nat → Nat)
    (h₁ : PairAction C₁ inp₁ (fun z ↦ word dim (inp₂ (g z))))
    (h₂ : PairAction C₂ inp₂ out₂) (hg : ∀ z, z < 2 ^ dim → g z < 2 ^ dim) :
    PairAction (Com.useq C₁ C₂) inp₁ (fun z ↦ out₂ (g z)) := by
  intro z z' hz hz'
  show c_eval C₂ (c_eval C₁ _) = _
  rw [h₁ z z' hz hz', h₂ _ _ (hg z hz) (hg z' hz')]

/-- ★ two rows in sequence, the first's output map being the second's input map
(CainXu2026 `Carry1.part.lean`, moved here) -/
theorem PairAction.then {dim : Nat} {C₁ C₂ : BaseCom dim} {i m : Nat → Nat} {out : Nat → Vec dim}
    (h₁ : PairAction C₁ i (fun z ↦ word dim (m z))) (h₂ : PairAction C₂ m out) :
    PairAction (Com.useq C₁ C₂) i out :=
  PairAction.seq (inp₂ := m) id h₁ h₂ (fun _ hz ↦ hz)

theorem PairAction.pre {dim : Nat} {C : BaseCom dim} {out : Nat → Vec dim} (p : Nat → Nat)
    (h : PairAction C id out) (hp : ∀ z, z < 2 ^ dim → p z < 2 ^ dim) :
    PairAction C p (fun z ↦ out (p z)) :=
  fun z z' hz hz' ↦ h _ _ (hp z hz) (hp z' hz')

/-- a row read along a relabelling of its words -/
theorem PairAction.precomp {dim : Nat} {C : BaseCom dim} {inp : Nat → Nat} {out : Nat → Vec dim}
    (h : PairAction C inp out) (g : Nat → Nat) (hg : ∀ z, z < 2 ^ dim → g z < 2 ^ dim) :
    PairAction C (fun z ↦ inp (g z)) (fun z ↦ out (g z)) :=
  fun z z' hz hz' ↦ h _ _ (hg z hz) (hg z' hz')

theorem PairAction.skip (dim : Nat) : PairAction (Com.cskip : BaseCom dim) id (word dim) :=
  fun _ _ _ _ ↦ rfl

theorem smul_sum_outer {dim : Nat} (s : ℂ) (M : Nat) (u v : Nat → Vec dim) :
    (s • ∑ e ∈ Finset.range M, u e) * (s • ∑ e ∈ Finset.range M, v e)ᴴ =
      (s * star s) • ∑ e ∈ Finset.range M, ∑ e' ∈ Finset.range M, u e * (v e')ᴴ := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.conjTranspose_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl (fun e _ ↦ ?_)
  rw [Matrix.mul_sum]

/-- ★ sequencing after a command whose outputs are uniform superpositions of words: the second
command acts on each branch, by linearity of the channel. -/
theorem PairAction.seqSum {dim : Nat} {C₁ C₂ : BaseCom dim} {inp₁ inp₂ : Nat → Nat}
    {out₂ : Nat → Vec dim} (s : ℂ) (M : Nat) (g : Nat → Nat → Nat)
    (h₁ : PairAction C₁ inp₁ (fun z ↦ s • ∑ e ∈ Finset.range M, word dim (inp₂ (g z e))))
    (h₂ : PairAction C₂ inp₂ out₂) (hg : ∀ z e, z < 2 ^ dim → e < M → g z e < 2 ^ dim) :
    PairAction (Com.useq C₁ C₂) inp₁ (fun z ↦ s • ∑ e ∈ Finset.range M, out₂ (g z e)) := by
  intro z z' hz hz'
  show c_eval C₂ (c_eval C₁ _) = _
  rw [h₁ z z' hz hz']
  beta_reduce
  rw [smul_sum_outer, smul_sum_outer, c_eval_smul, c_eval_finset_sum]
  congr 1
  refine Finset.sum_congr rfl (fun e he ↦ ?_)
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun e' he' ↦ ?_)
  exact h₂ _ _ (hg z e hz (Finset.mem_range.mp he)) (hg z' e' hz' (Finset.mem_range.mp he'))

/-- the composed word map of the first `n` trips -/
def foldWord (step : Nat → Nat → Nat) (n z : Nat) : Nat :=
  (List.range n).foldl (fun w k ↦ step k w) z

theorem foldWord_succ (step : Nat → Nat → Nat) (n z : Nat) :
    foldWord step (n + 1) z = step n (foldWord step n z) := by
  simp only [foldWord, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem foldWord_lt {dim : Nat} (step : Nat → Nat → Nat) (n : Nat)
    (hs : ∀ k z, k < n → z < 2 ^ dim → step k z < 2 ^ dim) (z : Nat) (hz : z < 2 ^ dim) :
    foldWord step n z < 2 ^ dim := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [foldWord_succ]
    exact hs n _ (by omega) (ih (fun k w hk hw ↦ hs k w (by omega) hw))

/-- A loop of whole-machine cells acts as the fold of the cells' word maps. -/
theorem PairAction.range {dim : Nat} (cell : Nat → BaseCom dim) (step : Nat → Nat → Nat)
    (n : Nat) (h : ∀ k, k < n → PairAction (cell k) id (fun z ↦ word dim (step k z)))
    (hs : ∀ k z, k < n → z < 2 ^ dim → step k z < 2 ^ dim) :
    PairAction ((List.range n).foldl (fun acc k ↦ Com.useq acc (cell k)) Com.cskip) id
      (fun z ↦ word dim (foldWord step n z)) := by
  induction n with
  | zero => exact PairAction.skip dim
  | succ n ih =>
    have hprev := ih (fun k hk ↦ h k (by omega)) (fun k z hk hz ↦ hs k z (by omega) hz)
    have hstep := PairAction.seq (inp₁ := id) (inp₂ := id) (foldWord step n) hprev
      (h n (by omega)) (foldWord_lt step n (fun k z hk hz ↦ hs k z (by omega) hz))
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    intro z z' hz hz'
    rw [hstep z z' hz hz']
    simp only [foldWord_succ]

/-- the output map matters only on admitted words -/
theorem PairAction.congr {dim : Nat} {C : BaseCom dim} {inp : Nat → Nat}
    {out out' : Nat → Vec dim} (h : PairAction C inp out)
    (he : ∀ z, z < 2 ^ dim → out z = out' z) : PairAction C inp out' := by
  intro z z' hz hz'
  rw [← he z hz, ← he z' hz']
  exact h z z' hz hz'

/-- the input map matters only on admitted words -/
theorem PairAction.congr_inp {dim : Nat} {C : BaseCom dim} {inp inp' : Nat → Nat}
    {out : Nat → Vec dim} (h : PairAction C inp out)
    (he : ∀ z, z < 2 ^ dim → inp z = inp' z) : PairAction C inp' out := by
  intro z z' hz hz'
  rw [← he z hz, ← he z' hz']
  exact h z z' hz hz'

theorem foldWord_clean (step : Nat → Nat → Nat) (p : Nat → Nat) (n : Nat)
    (hclean : ∀ k z, k < n → p z = z → p (step k z) = step k z) (w : Nat) (hw : p w = w) :
    p (foldWord step n w) = foldWord step n w := by
  induction n with
  | zero => exact hw
  | succ n ih =>
    rw [foldWord_succ]
    exact hclean n _ (by omega) (ih (fun k z hk hz ↦ hclean k z (by omega) hz))

/-- A loop of cells whose rows admit only the clean words `p w = w` (a zeroed work band), each
trip keeping a clean word clean, acts as the fold of the cells' word maps on the clean words. -/
theorem PairAction.rangeOn {dim : Nat} (cell : Nat → BaseCom dim) (step : Nat → Nat → Nat)
    (p : Nat → Nat) (n : Nat)
    (h : ∀ k, k < n → PairAction (cell k) p (fun z ↦ word dim (step k (p z))))
    (hp : ∀ z, z < 2 ^ dim → p z < 2 ^ dim) (hpp : ∀ z, p (p z) = p z)
    (hs : ∀ k z, k < n → z < 2 ^ dim → step k z < 2 ^ dim)
    (hclean : ∀ k z, k < n → p z = z → p (step k z) = step k z) :
    PairAction ((List.range n).foldl (fun acc k ↦ Com.useq acc (cell k)) Com.cskip) p
      (fun z ↦ word dim (foldWord step n (p z))) := by
  induction n with
  | zero => exact fun _ _ _ _ ↦ rfl
  | succ n ih =>
    have hprev := ih (fun k hk ↦ h k (by omega)) (fun k z hk hz ↦ hs k z (by omega) hz)
      (fun k z hk hz ↦ hclean k z (by omega) hz)
    have hfc : ∀ z, p (foldWord step n (p z)) = foldWord step n (p z) := fun z ↦
      foldWord_clean step p n (fun k w hk hw ↦ hclean k w (by omega) hw) (p z) (hpp z)
    have h1 : PairAction ((List.range n).foldl (fun acc k ↦ Com.useq acc (cell k)) Com.cskip) p
        (fun z ↦ word dim (p (foldWord step n (p z)))) :=
      hprev.congr (fun z _ ↦ by rw [hfc z])
    have hstep := PairAction.seq (inp₁ := p) (inp₂ := p) (fun z ↦ foldWord step n (p z)) h1
      (h n (by omega))
      (fun z hz ↦ foldWord_lt step n (fun k w hk hw ↦ hs k w (by omega) hw) _ (hp z hz))
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    intro z z' hz hz'
    rw [hstep z z' hz hz']
    simp only [foldWord_succ, hfc]

/-- ★ A fold of cells over any index list acts as the fold of the cells' word maps
(CainXu2026 `Rounds1.part.lean`, moved here). -/
theorem PairAction.foldList {dim : Nat} (cell : Nat → BaseCom dim) (step : Nat → Nat → Nat) :
    ∀ (ks : List Nat) (C0 : BaseCom dim) (w0 : Nat → Nat),
      PairAction C0 id (fun z ↦ word dim (w0 z)) → (∀ z, z < 2 ^ dim → w0 z < 2 ^ dim) →
      (∀ k ∈ ks, PairAction (cell k) id (fun z ↦ word dim (step k z))) →
      (∀ k ∈ ks, ∀ z, z < 2 ^ dim → step k z < 2 ^ dim) →
      PairAction (ks.foldl (fun acc k ↦ Com.useq acc (cell k)) C0) id
        (fun z ↦ word dim (ks.foldl (fun w k ↦ step k w) (w0 z)))
  | [], _, _, h0, _, _, _ => h0
  | k :: ks, C0, w0, h0, hw0, hc, hs => by
    simp only [List.foldl_cons]
    exact PairAction.foldList cell step ks _ (fun z ↦ step k (w0 z))
      (PairAction.seq (inp₂ := id) w0 h0 (hc k (List.mem_cons_self ..)) hw0)
      (fun z hz ↦ hs k (List.mem_cons_self ..) _ (hw0 z hz))
      (fun k' hk' ↦ hc k' (List.mem_cons_of_mem _ hk'))
      (fun k' hk' ↦ hs k' (List.mem_cons_of_mem _ hk'))

/-! ## Parsed full-state columns -/

/-- the parsed column `Σ z < 2^dim . α(z) * |E⟩_q[0, dim)` -/
def fullKet (E : SExpr) : Ket :=
  .sum "z" ((SExpr.lit 2).pow (.var "dim"))
    (.smul (.amp "α" (.var "z")) (.w (.ketE E (.range .q (.lit 0) (.var "dim")))))

theorem fullKet_toVec (de : DefEnv) (fuel dim : Nat) (c : Ctx) (E : SExpr) (e : Nat → Nat)
    (hd : c.lookupVar "dim" = (dim : ℂ))
    (hE : ∀ z : Nat, SExpr.evalF de fuel (c.withVar "z" (z : ℂ)) E = (e z : ℂ)) :
    Ket.toVec de fuel c dim (fullKet E) =
      ∑ z ∈ Finset.range (2 ^ dim), c.lookupAmp "α" z • word dim (e z) := by
  rw [fullKet, toVec_sum_amp _ _ _ _ _ _ _ _ rfl,
    valN_toN (valN_pow de fuel c _ _ 2 dim (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hd)),
    ← finset_range_sum_eq_list]
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  apply FormalRV.Audit.GidneyEkera2021.HoareIQFTFamily.f_to_vec_congr_below
  intro q hq
  have hd' : (c.withVar "z" (z : ℂ)).lookupVar "dim" = (dim : ℂ) := by
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hd
  rw [FormalRV.Audit.GidneyEkera2021.HoareLookupAddWriters.rangeValue_at de fuel _ E
    (.lit 0) (.var "dim") (e z) 0 dim q _ (hE z) (valN_lit _ _ _ _)
    (valN_var _ _ _ _ _ hd'), if_pos (by omega), Nat.sub_zero]

theorem fullKet_wires (de : DefEnv) (fuel dim : Nat) (c : Ctx) (E : SExpr)
    (hd : c.lookupVar "dim" = (dim : ℂ)) :
    restWires dim (Ket.wires de fuel c (fullKet E)) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  simp only [restWires, List.mem_filter, List.mem_range, decide_eq_true_eq] at hq
  apply hq.2
  have hd' : (c.withVar "z" (0 : ℂ)).lookupVar "dim" = (dim : ℂ) := by
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hd
  have hb := valN_pow de fuel c (.lit 2) (.var "dim") 2 dim (valN_lit _ _ _ _)
    (valN_var _ _ _ _ _ hd)
  simp only [fullKet, Ket.wires, List.mem_flatMap]
  refine ⟨(0 : ℂ), ?_, ?_⟩
  · simp only [valN_toN hb, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
      List.mem_range, List.mem_singleton]
    exact ⟨0, Nat.two_pow_pos _, by simp⟩
  · simp only [Writer.wires, wires_range_q de fuel _ _ _ 0 dim (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ hd'), Nat.sub_zero, strideWires, List.mem_map, List.mem_range]
    exact ⟨q, hq.1, by simp⟩

/-- the vector of an output column, linear in the amplitude table: `a ↦ Σ z a z • out z` -/
noncomputable def outKet (dim : Nat) (out : Nat → Vec dim) : (Nat → ℂ) →ₗ[ℂ] Vec dim where
  toFun a := ∑ z ∈ Finset.range (2 ^ dim), a z • out z
  map_add' a b := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r a := by simp only [Pi.smul_apply, smul_eq_mul, SemigroupAction.mul_smul,
    Finset.smul_sum, RingHom.id_apply]

theorem outKet_single (dim : Nat) (out : Nat → Vec dim) (z : Nat) (hz : z < 2 ^ dim) :
    outKet dim out (fun w ↦ if w = z then 1 else 0) = out z := by
  show ∑ w ∈ Finset.range (2 ^ dim), (if w = z then (1 : ℂ) else 0) • out w = _
  rw [Finset.sum_eq_single z (fun w _ hw ↦ by rw [if_neg hw, zero_smul])
    (fun hz' ↦ absurd (Finset.mem_range.mpr hz) hz'), if_pos rfl, one_smul]

/-- the amplitude-weighted word vector -/
noncomputable abbrev wordKet (dim : Nat) (e : Nat → Nat) : (Nat → ℂ) →ₗ[ℂ] Vec dim :=
  outKet dim (fun z ↦ word dim (e z))

/-- the binder context of one amplitude table -/
def ampCtx (c : Ctx) (a : Nat → ℂ) : Ctx := { c with amps := ("α", a) :: c.amps }

theorem ampCtx_amp (c : Ctx) (a : Nat → ℂ) (z : Nat) : (ampCtx c a).lookupAmp "α" z = a z := by
  simp [ampCtx, Ctx.lookupAmp]

/-- ★ The parsed row, and nothing else, determines the pair action of the command. The pre and
post values are needed only where the row's `requires` holds, and the output column is any
`Σ z < 2^dim . body` whose vector is `Σ z α(z) • out z`. -/
theorem pairAction_of_blockR (b : SpecBlock) (de : DefEnv) (fuel dim : Nat) (c : Ctx)
    (C : BaseCom dim) (P : SExpr) (body : Ket) (p : Nat → Nat) (out : Nat → Vec dim)
    (hbind : b.binders = [("α", none)])
    (hA : b.assumes = some { ket := fullKet P })
    (hE : b.ensures = some { ket := .sum "z" ((SExpr.lit 2).pow (.var "dim")) body })
    (hd : c.lookupVar "dim" = (dim : ℂ))
    (hP : ∀ (a : Nat → ℂ), SProp'.holds de fuel (ampCtx c a) b.requires → ∀ (z : Nat),
      SExpr.evalF de fuel ((ampCtx c a).withVar "z" (z : ℂ)) P = (p z : ℂ))
    (hQ : ∀ a, SProp'.holds de fuel (ampCtx c a) b.requires → Ket.toVec de fuel (ampCtx c a) dim
      (.sum "z" ((SExpr.lit 2).pow (.var "dim")) body) = outKet dim out a)
    (hQw : ∀ a, SProp'.holds de fuel (ampCtx c a) b.requires → restWires dim
      (Ket.wires de fuel (ampCtx c a) (.sum "z" ((SExpr.lit 2).pow (.var "dim")) body)) = [])
    (hreq : ∀ a, SProp'.holds de fuel (ampCtx c a) b.requires)
    (hblock : Block b de fuel c dim C) :
    PairAction C p out := by
  have hd' : ∀ a, (ampCtx c a).lookupVar "dim" = (dim : ℂ) := fun _ ↦ hd
  have hrow : ∀ a, BlockAt b de fuel (ampCtx c a) dim C := by
    intro a
    have hb := hblock
    unfold Block at hb
    rw [hbind] at hb
    exact hb a (hreq a)
  have hin : ∀ a, Ket.toVec de fuel (ampCtx c a) dim (fullKet P) = wordKet dim p a := by
    intro a
    rw [fullKet_toVec de fuel dim _ P p (hd' a) (hP a (hreq a))]
    exact Finset.sum_congr rfl (fun z _ ↦ by rw [ampCtx_amp])
  intro z z' hz hz'
  have h := BlockAt.pair_of_linear_kets b de fuel dim (ampCtx c) C
    { ket := fullKet P } { ket := .sum "z" ((SExpr.lit 2).pow (.var "dim")) body } [] hA hE rfl
    rfl (wordKet dim p) (outKet dim out) hin (fun a ↦ hQ a (hreq a))
    (fun a ↦ hQw a (hreq a)) hrow
    (fun w ↦ if w = z then 1 else 0) (fun w ↦ if w = z' then 1 else 0)
  rw [outKet_single dim _ z hz, outKet_single dim _ z' hz', outKet_single dim out z hz,
    outKet_single dim out z' hz'] at h
  simpa only [forgetRest_nil] using h

/-- ★ A proved pair action is the parsed row, for any output column `Σ z < 2^dim . body`
whose vector is `Σ z α(z) • out z`. -/
theorem block_of_pairActionR (b : SpecBlock) (de : DefEnv) (fuel dim : Nat) (c : Ctx)
    (C : BaseCom dim) (P : SExpr) (body : Ket) (p : Nat → Nat) (out : Nat → Vec dim)
    (hbind : b.binders = [("α", none)])
    (hA : b.assumes = some { ket := fullKet P })
    (hE : b.ensures = some { ket := .sum "z" ((SExpr.lit 2).pow (.var "dim")) body })
    (hd : c.lookupVar "dim" = (dim : ℂ))
    (hP : ∀ (a : Nat → ℂ), SProp'.holds de fuel (ampCtx c a) b.requires → ∀ (z : Nat),
      SExpr.evalF de fuel ((ampCtx c a).withVar "z" (z : ℂ)) P = (p z : ℂ))
    (hQ : ∀ a, SProp'.holds de fuel (ampCtx c a) b.requires → Ket.toVec de fuel (ampCtx c a) dim
      (.sum "z" ((SExpr.lit 2).pow (.var "dim")) body) = outKet dim out a)
    (hQw : ∀ a, SProp'.holds de fuel (ampCtx c a) b.requires → restWires dim
      (Ket.wires de fuel (ampCtx c a) (.sum "z" ((SExpr.lit 2).pow (.var "dim")) body)) = [])
    (hact : ∀ a, SProp'.holds de fuel (ampCtx c a) b.requires → PairAction C p out) :
    Block b de fuel c dim C := by
  unfold Block
  rw [hbind]
  intro a hreq ρ hρ
  have hd' : (ampCtx c a).lookupVar "dim" = (dim : ℂ) := hd
  have hin := fullKet_toVec de fuel dim (ampCtx c a) P p hd' (hP a hreq)
  simp only [ampCtx_amp] at hin
  have hs : satisfiesKetStab de fuel (ampCtx c a) dim (fullKet P) ρ := by
    have h := hρ
    unfold AssertionHolds at h
    rw [hA] at h
    exact h
  have hρ' := (satisfiesKetStab_eq_full de fuel _ dim _ ρ (fullKet_wires de fuel dim _ P hd')).mp hs
  show postHolds de fuel (ampCtx c a) dim b.ensures b.ensures (c_eval C ρ)
  rw [hE]
  change satisfiesKetStab de fuel (ampCtx c a) dim
    (.sum "z" ((SExpr.lit 2).pow (.var "dim")) body) (c_eval C ρ)
  apply (satisfiesKetStab_eq_full de fuel _ dim _ _ (hQw a hreq)).mpr
  rw [hρ', hin, hQ a hreq]
  show _ = (∑ z ∈ Finset.range (2 ^ dim), a z • out z) *
    (∑ z ∈ Finset.range (2 ^ dim), a z • out z)ᴴ
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, c_eval_finset_sum, c_eval_smul]
  refine Finset.sum_congr rfl (fun z hz ↦ ?_)
  congr 1
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  rw [hact a hreq x z (Finset.mem_range.mp hx) (Finset.mem_range.mp hz)]

/-- the pair action of a parsed row whose values need no `requires` -/
theorem pairAction_of_blockK (b : SpecBlock) (de : DefEnv) (fuel dim : Nat) (c : Ctx)
    (C : BaseCom dim) (P : SExpr) (body : Ket) (p : Nat → Nat) (out : Nat → Vec dim)
    (hbind : b.binders = [("α", none)])
    (hA : b.assumes = some { ket := fullKet P })
    (hE : b.ensures = some { ket := .sum "z" ((SExpr.lit 2).pow (.var "dim")) body })
    (hd : c.lookupVar "dim" = (dim : ℂ))
    (hP : ∀ (a : Nat → ℂ) (z : Nat),
      SExpr.evalF de fuel ((ampCtx c a).withVar "z" (z : ℂ)) P = (p z : ℂ))
    (hQ : ∀ a, Ket.toVec de fuel (ampCtx c a) dim
      (.sum "z" ((SExpr.lit 2).pow (.var "dim")) body) = outKet dim out a)
    (hQw : ∀ a, restWires dim
      (Ket.wires de fuel (ampCtx c a) (.sum "z" ((SExpr.lit 2).pow (.var "dim")) body)) = [])
    (hreq : ∀ a, SProp'.holds de fuel (ampCtx c a) b.requires)
    (hblock : Block b de fuel c dim C) :
    PairAction C p out :=
  pairAction_of_blockR b de fuel dim c C P body p out hbind hA hE hd (fun a _ ↦ hP a)
    (fun a _ ↦ hQ a) (fun a _ ↦ hQw a) hreq hblock

/-- the parsed row of a proved pair action, for values that need no `requires` -/
theorem block_of_pairActionK (b : SpecBlock) (de : DefEnv) (fuel dim : Nat) (c : Ctx)
    (C : BaseCom dim) (P : SExpr) (body : Ket) (p : Nat → Nat) (out : Nat → Vec dim)
    (hbind : b.binders = [("α", none)])
    (hA : b.assumes = some { ket := fullKet P })
    (hE : b.ensures = some { ket := .sum "z" ((SExpr.lit 2).pow (.var "dim")) body })
    (hd : c.lookupVar "dim" = (dim : ℂ))
    (hP : ∀ (a : Nat → ℂ) (z : Nat),
      SExpr.evalF de fuel ((ampCtx c a).withVar "z" (z : ℂ)) P = (p z : ℂ))
    (hQ : ∀ a, Ket.toVec de fuel (ampCtx c a) dim
      (.sum "z" ((SExpr.lit 2).pow (.var "dim")) body) = outKet dim out a)
    (hQw : ∀ a, restWires dim
      (Ket.wires de fuel (ampCtx c a) (.sum "z" ((SExpr.lit 2).pow (.var "dim")) body)) = [])
    (hact : ∀ a, SProp'.holds de fuel (ampCtx c a) b.requires → PairAction C p out) :
    Block b de fuel c dim C :=
  block_of_pairActionR b de fuel dim c C P body p out hbind hA hE hd (fun a _ ↦ hP a)
    (fun a _ ↦ hQ a) (fun a _ ↦ hQw a) hact

theorem fullKet_out1 (de : DefEnv) (fuel dim : Nat) (c : Ctx) (Q : SExpr) (q : Nat → Nat)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (a : Nat → ℂ)
    (hQa : ∀ z : Nat, SExpr.evalF de fuel ((ampCtx c a).withVar "z" (z : ℂ)) Q = (q z : ℂ)) :
    Ket.toVec de fuel (ampCtx c a) dim (fullKet Q) = wordKet dim q a := by
  rw [fullKet_toVec de fuel dim (ampCtx c a) Q q hd hQa]
  exact Finset.sum_congr rfl (fun z _ ↦ by rw [ampCtx_amp])

theorem fullKet_out (de : DefEnv) (fuel dim : Nat) (c : Ctx) (Q : SExpr) (q : Nat → Nat)
    (hd : c.lookupVar "dim" = (dim : ℂ))
    (hQ : ∀ (a : Nat → ℂ) (z : Nat),
      SExpr.evalF de fuel ((ampCtx c a).withVar "z" (z : ℂ)) Q = (q z : ℂ)) (a : Nat → ℂ) :
    Ket.toVec de fuel (ampCtx c a) dim (fullKet Q) = wordKet dim q a :=
  fullKet_out1 de fuel dim c Q q hd a (hQ a)

/-- ★ The parsed row, and nothing else, determines the pair action of the command. -/
theorem pairAction_of_block (b : SpecBlock) (de : DefEnv) (fuel dim : Nat) (c : Ctx)
    (C : BaseCom dim) (P Q : SExpr) (p q : Nat → Nat)
    (hbind : b.binders = [("α", none)])
    (hA : b.assumes = some { ket := fullKet P })
    (hE : b.ensures = some { ket := fullKet Q })
    (hd : c.lookupVar "dim" = (dim : ℂ))
    (hP : ∀ (a : Nat → ℂ) (z : Nat),
      SExpr.evalF de fuel ((ampCtx c a).withVar "z" (z : ℂ)) P = (p z : ℂ))
    (hQ : ∀ (a : Nat → ℂ) (z : Nat),
      SExpr.evalF de fuel ((ampCtx c a).withVar "z" (z : ℂ)) Q = (q z : ℂ))
    (hreq : ∀ a, SProp'.holds de fuel (ampCtx c a) b.requires)
    (hblock : Block b de fuel c dim C) :
    PairAction C p (fun z ↦ word dim (q z)) :=
  pairAction_of_blockK b de fuel dim c C P _ p _ hbind hA hE hd hP
    (fullKet_out de fuel dim c Q q hd hQ) (fun _ ↦ fullKet_wires de fuel dim _ Q hd) hreq hblock

/-- ★ A proved pair action is the parsed row. -/
theorem block_of_pairAction (b : SpecBlock) (de : DefEnv) (fuel dim : Nat) (c : Ctx)
    (C : BaseCom dim) (P Q : SExpr) (p q : Nat → Nat)
    (hbind : b.binders = [("α", none)])
    (hA : b.assumes = some { ket := fullKet P })
    (hE : b.ensures = some { ket := fullKet Q })
    (hd : c.lookupVar "dim" = (dim : ℂ))
    (hP : ∀ (a : Nat → ℂ) (z : Nat),
      SExpr.evalF de fuel ((ampCtx c a).withVar "z" (z : ℂ)) P = (p z : ℂ))
    (hQ : ∀ (a : Nat → ℂ) (z : Nat),
      SExpr.evalF de fuel ((ampCtx c a).withVar "z" (z : ℂ)) Q = (q z : ℂ))
    (hact : ∀ a, SProp'.holds de fuel (ampCtx c a) b.requires →
      PairAction C p (fun z ↦ word dim (q z))) :
    Block b de fuel c dim C :=
  block_of_pairActionK b de fuel dim c C P _ p _ hbind hA hE hd hP
    (fullKet_out de fuel dim c Q q hd hQ) (fun _ ↦ fullKet_wires de fuel dim _ Q hd) hact

/-! ## Leaves' gates, register words, and parameter contexts

Shared by every paper's full-state rows: the word action of a leaf's own gate tree, the
register words `getRegN`/`setRegN` with their laws, the values of the `getReg`/`setReg`/`xorReg`
defines under any define table that has them, and parameter contexts. -/

section Words

open FormalRV.Shor.Program.GateLang FormalRV.BQAlgo

theorem conj_pair {dim : Nat} (U : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) (v v' : Vec dim) :
    U * (v * v'ᴴ) * Uᴴ = (U * v) * (U * v')ᴴ := by
  rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

/-- ★ A leaf's own well-typed gate tree carries every word pair to the pair of the word map
its bit action names. Only leaves use this; a parent sees its callees' rows. -/
theorem gate_pairAction (dim : Nat) (g : Gate) (hwt : Gate.WellTyped dim g) (e : Nat → Nat)
    (he : ∀ z q, q < dim → Gate.applyNat g (Nat.testBit z) q = (e z).testBit q) :
    PairAction (gateCom dim g) id (fun z ↦ word dim (e z)) := by
  have hvec : ∀ z, uc_eval (Gate.toUCom dim g) * word dim z = word dim (e z) := by
    intro z
    rw [word, uc_eval_toUCom_acts_on_basis dim _ hwt]
    apply FormalRV.Audit.GidneyEkera2021.HoareIQFTFamily.f_to_vec_congr_below
    intro q hq
    exact he z q hq
  intro z z' _ _
  rw [c_eval_gateCom_conj _ hwt, conj_pair, hvec, hvec]
  rfl

def getRegN (z base n : Nat) : Nat := (z >>> base) % 2 ^ n
def setRegN (z base n v : Nat) : Nat :=
  z % 2 ^ base + 2 ^ base * (v % 2 ^ n) + 2 ^ (base + n) * (z >>> (base + n))
theorem testBit_getRegN (z base n j : Nat) :
    (getRegN z base n).testBit j = (decide (j < n) && z.testBit (base + j)) := by
  unfold getRegN
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem getRegN_lt (z b n : Nat) : getRegN z b n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)

/-- a register read in two consecutive parts -/
theorem getRegN_split (z b m n : Nat) :
    getRegN z b (m + n) = getRegN z b m + 2 ^ m * getRegN z (b + m) n := by
  unfold getRegN
  rw [pow_add, Nat.mod_mul, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow (z >>> b) m]

theorem testBit_setRegN (z base n v q : Nat) :
    (setRegN z base n v).testBit q =
      if base ≤ q ∧ q < base + n then v.testBit (q - base) else z.testBit q := by
  have hg : setRegN z base n v =
      2 ^ base * (2 ^ n * (z >>> (base + n)) + v % 2 ^ n) + z % 2 ^ base := by
    unfold setRegN; rw [pow_add]; ring
  rw [hg, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt z (Nat.two_pow_pos base)) q]
  by_cases hq : q < base
  · rw [if_pos hq, Nat.testBit_mod_two_pow, if_neg (by omega)]; simp [hq]
  · rw [if_neg hq, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt v (Nat.two_pow_pos n))]
    by_cases hn : q - base < n
    · rw [if_pos hn, Nat.testBit_mod_two_pow, if_pos (by omega)]; simp [hn]
    · rw [if_neg hn, if_neg (by omega), Nat.testBit_shiftRight]
      congr 1; omega

theorem lt_of_bits {dim w : Nat} (h : ∀ q, dim ≤ q → w.testBit q = false) : w < 2 ^ dim := by
  apply Nat.lt_pow_two_of_testBit
  intro q hq
  exact h q hq

theorem setRegN_lt {dim z base n v : Nat} (hz : z < 2 ^ dim) (hb : base + n ≤ dim) :
    setRegN z base n v < 2 ^ dim := by
  apply lt_of_bits
  intro q hq
  rw [testBit_setRegN, if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (hz.trans_le (Nat.pow_le_pow_right (by decide) hq))

theorem testBit_natXor (a b i : Nat) :
    (Nat.xor a b).testBit i = xor (a.testBit i) (b.testBit i) :=
  Nat.testBit_xor a b i

theorem natXor_zero (v : Nat) : Nat.xor 0 v = v := Nat.zero_xor v

theorem setRegN_bits_eq {z b n v v' : Nat} (h : v % 2 ^ n = v' % 2 ^ n) :
    setRegN z b n v = setRegN z b n v' := by
  unfold setRegN; rw [h]

theorem setRegN_setRegN_same (z b n v u : Nat) :
    setRegN (setRegN z b n v) b n u = setRegN z b n u := by
  apply Nat.eq_of_testBit_eq; intro q
  simp only [testBit_setRegN]
  split_ifs <;> rfl

theorem setRegN_setRegN_sub {z b n v m u : Nat} (h : n ≤ m) :
    setRegN (setRegN z b n v) b m u = setRegN z b m u := by
  apply Nat.eq_of_testBit_eq; intro q
  simp only [testBit_setRegN]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- two adjacent register writes are one write of the concatenated value -/
theorem setRegN_append (z b n u m v : Nat) :
    setRegN (setRegN z b n u) (b + n) m v =
      setRegN z b (n + m) (u % 2 ^ n + v % 2 ^ m * 2 ^ n) := by
  apply Nat.eq_of_testBit_eq; intro q
  simp only [testBit_setRegN]
  have hsplit : u % 2 ^ n + v % 2 ^ m * 2 ^ n = 2 ^ n * (v % 2 ^ m) + u % 2 ^ n := by ring
  rw [hsplit]
  by_cases h2 : b + n ≤ q ∧ q < b + n + m
  · rw [if_pos h2, if_pos (show b ≤ q ∧ q < b + (n + m) by omega),
      Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos n)),
      if_neg (show ¬(q - b < n) by omega), Nat.testBit_mod_two_pow,
      decide_eq_true (show q - b - n < m by omega), Bool.true_and,
      show q - (b + n) = q - b - n by omega]
  · rw [if_neg h2]
    by_cases h1 : b ≤ q ∧ q < b + n
    · rw [if_pos h1, if_pos (show b ≤ q ∧ q < b + (n + m) by omega),
        Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos n)),
        if_pos (show q - b < n by omega), Nat.testBit_mod_two_pow,
        decide_eq_true (show q - b < n by omega), Bool.true_and]
    · rw [if_neg h1, if_neg (show ¬(b ≤ q ∧ q < b + (n + m)) by omega)]

theorem setRegN_comm {z b n v b' n' v' : Nat} (h : b + n ≤ b' ∨ b' + n' ≤ b) :
    setRegN (setRegN z b n v) b' n' v' = setRegN (setRegN z b' n' v') b n v := by
  apply Nat.eq_of_testBit_eq; intro q
  simp only [testBit_setRegN]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem setRegN_eq_self {z b n v : Nat} (h : getRegN z b n = v % 2 ^ n) :
    setRegN z b n v = z := by
  apply Nat.eq_of_testBit_eq; intro q
  rw [testBit_setRegN]
  split_ifs with hq
  · have := congrArg (fun w ↦ Nat.testBit w (q - b)) h
    simp only [testBit_getRegN, Nat.testBit_mod_two_pow,
      decide_eq_true (show q - b < n by omega), Bool.true_and,
      show b + (q - b) = q by omega] at this
    exact this.symm
  · rfl

theorem getRegN_setRegN_off {z b n v b' n' : Nat} (h : b' + n' ≤ b ∨ b + n ≤ b') :
    getRegN (setRegN z b n v) b' n' = getRegN z b' n' := by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [testBit_getRegN, testBit_setRegN]
  by_cases hj : j < n'
  · rw [if_neg (show ¬(b ≤ b' + j ∧ b' + j < b + n) by omega)]
  · simp [hj]

theorem getRegN_setRegN_same (z b n v : Nat) : getRegN (setRegN z b n v) b n = v % 2 ^ n := by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [testBit_getRegN, testBit_setRegN, Nat.testBit_mod_two_pow]
  by_cases hj : j < n
  · rw [if_pos (show b ≤ b + j ∧ b + j < b + n by omega), Nat.add_sub_cancel_left]
  · simp [hj]

theorem getRegN_setRegN_zero_sub {z b n b' n' : Nat} (h : b ≤ b' ∧ b' + n' ≤ b + n) :
    getRegN (setRegN z b n 0) b' n' = 0 := by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [testBit_getRegN, testBit_setRegN, Nat.zero_testBit]
  by_cases hj : j < n'
  · rw [if_pos (show b ≤ b' + j ∧ b' + j < b + n by omega)]; simp
  · simp [hj]

theorem bitN_setRegN_off {z b n v q : Nat} (h : q < b ∨ b + n ≤ q) :
    bitN (setRegN z b n v) q = bitN z q := by
  unfold bitN; rw [testBit_setRegN, if_neg (show ¬(b ≤ q ∧ q < b + n) by omega)]

theorem xor_mod_self (v n : Nat) : Nat.xor (v % 2 ^ n) v % 2 ^ n = 0 := by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [Nat.testBit_mod_two_pow, testBit_natXor, Nat.zero_testBit]
  by_cases hj : j < n <;> simp [hj]

/-- the xor of a value into a register -/
def xorRegN (z base n v : Nat) : Nat := setRegN z base n (Nat.xor (getRegN z base n) v)

theorem testBit_xorRegN (z base n v q : Nat) :
    (xorRegN z base n v).testBit q =
      if base ≤ q ∧ q < base + n then xor (z.testBit q) (v.testBit (q - base))
      else z.testBit q := by
  unfold xorRegN
  rw [testBit_setRegN]
  split_ifs with h
  · rw [testBit_natXor, testBit_getRegN, decide_eq_true (show q - base < n by omega),
      Bool.true_and, show base + (q - base) = q by omega]
  · rfl

/-- the addition of a value into a register -/
def addConstN (bits v accBase z : Nat) : Nat :=
  setRegN z accBase bits (getRegN z accBase bits + v)

/-! ### Parameter contexts -/

/-- the context binds each listed parameter to its value -/
def Binds (c : Ctx) (xs : List (String × Nat)) : Prop :=
  ∀ p ∈ xs, c.lookupVar p.1 = (p.2 : ℂ)

theorem Binds.get {c : Ctx} {xs : List (String × Nat)} (h : Binds c xs) (s : String) (v : Nat)
    (hm : (s, v) ∈ xs := by simp) : c.lookupVar s = (v : ℂ) :=
  h (s, v) hm

theorem Binds.amp {c : Ctx} {xs : List (String × Nat)} (h : Binds c xs) (g : Nat → ℂ) :
    Binds (ampCtx c g) xs := h

theorem Binds.word {c : Ctx} {xs : List (String × Nat)} (h : Binds c xs)
    (hz : ∀ p ∈ xs, p.1 ≠ "z") (g : Nat → ℂ) (z : Nat) :
    Binds ((ampCtx c g).withVar "z" (z : ℂ)) xs := by
  intro p hp
  rw [lookupVar_withVar_ne' _ _ _ _ (Ne.symm (hz p hp))]
  exact h p hp

theorem Binds.bind {c : Ctx} {xs : List (String × Nat)} (h : Binds c xs) (v : String)
    (hv : ∀ p ∈ xs, p.1 ≠ v) (x : ℂ) : Binds (c.withVar v x) xs := by
  intro p hp
  rw [lookupVar_withVar_ne' _ _ _ _ (Ne.symm (hv p hp))]
  exact h p hp

/-- the affine wire `x + y*v` as a value -/
theorem aff_value (de : DefEnv) (fuel : Nat) (c : Ctx) (x y v : String) (X Y V : Nat)
    (hx : c.lookupVar x = (X : ℂ)) (hy : c.lookupVar y = (Y : ℂ)) (hv : c.lookupVar v = (V : ℂ)) :
    SExpr.evalF de fuel c ((SExpr.var x).add ((SExpr.var y).mul (SExpr.var v))) =
      ((X + Y * V : Nat) : ℂ) :=
  valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hx)
    (valN_mul _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hy) (valN_var _ _ _ _ _ hv))

/-- the argument context of a call: the callee's parameters, bound in front of `c` -/
def bindCtx (c : Ctx) (xs : List (String × Nat)) : Ctx :=
  { c with vars := xs.map (fun p ↦ (p.1, (p.2 : ℂ))) ++ c.vars }

theorem wordVar (c : Ctx) (g : Nat → ℂ) (z : Nat) :
    ((ampCtx c g).withVar "z" (z : ℂ)).lookupVar "z" = (z : ℂ) := by
  simp [ampCtx, Ctx.withVar, Ctx.lookupVar]

def setRegBody : SExpr :=
  SExpr.add
    (SExpr.add (SExpr.mod (.var "z") (SExpr.pow (.lit 2) (.var "base")))
      (SExpr.mul (SExpr.pow (.lit 2) (.var "base"))
        (SExpr.mod (.var "v") (SExpr.pow (.lit 2) (.var "n")))))
    (SExpr.mul (SExpr.pow (.lit 2) (SExpr.add (.var "base") (.var "n")))
      (SExpr.shr (.var "z") (SExpr.add (.var "base") (.var "n"))))

def getRegBody : SExpr :=
  SExpr.mod (SExpr.shr (.var "z") (.var "base")) (SExpr.pow (.lit 2) (.var "n"))

def xorRegBody : SExpr :=
  SExpr.app "setReg" [.var "z", .var "base", .var "n",
    SExpr.xor (SExpr.app "getReg" [.var "z", .var "base", .var "n"]) (.var "v")]

theorem setReg_value (de : DefEnv)
    (hl : de.find? (fun p => p.1 == "setReg") =
      some ("setReg", { params := ["z", "base", "n", "v"], body := setRegBody }))
    (F : Nat) (c : Ctx) (Ze Be Ne Ve : SExpr) (z base n v : Nat)
    (hZ : SExpr.evalF de F c Ze = (z : ℂ)) (hB : SExpr.evalF de F c Be = (base : ℂ))
    (hN : SExpr.evalF de F c Ne = (n : ℂ)) (hV : SExpr.evalF de F c Ve = (v : ℂ)) :
    SExpr.evalF de (F + 1) c (.app "setReg" [Ze, Be, Ne, Ve]) = (setRegN z base n v : ℂ) := by
  rw [evalF_app_any de F c "setReg" "setReg" _ _ hl]
  simp only [List.map_cons, List.map_nil, hZ, hB, hN, hV, List.zip_cons_cons, List.zip_nil_right,
    List.cons_append, List.nil_append]
  set c' : Ctx := { c with vars := ("z", (z : ℂ)) :: ("base", (base : ℂ)) :: ("n", (n : ℂ)) ::
    ("v", (v : ℂ)) :: c.vars }
  have vz : SExpr.evalF de F c' (.var "z") = (z : ℂ) := valN_var _ _ _ _ _ rfl
  have vb : SExpr.evalF de F c' (.var "base") = (base : ℂ) := valN_var _ _ _ _ _ rfl
  have vn : SExpr.evalF de F c' (.var "n") = (n : ℂ) := valN_var _ _ _ _ _ rfl
  have vv : SExpr.evalF de F c' (.var "v") = (v : ℂ) := valN_var _ _ _ _ _ rfl
  have pb := valN_pow de F c' (.lit 2) (.var "base") 2 base (valN_lit _ _ _ _) vb
  have pn := valN_pow de F c' (.lit 2) (.var "n") 2 n (valN_lit _ _ _ _) vn
  have pbn := valN_pow de F c' (.lit 2) (SExpr.add (.var "base") (.var "n")) 2 (base + n)
    (valN_lit _ _ _ _) (valN_add _ _ _ _ _ _ _ vb vn)
  have hsh : SExpr.evalF de F c' (SExpr.shr (.var "z") (SExpr.add (.var "base") (.var "n")))
      = ((z >>> (base + n) : Nat) : ℂ) := by
    rw [valN_shr _ _ _ _ _ z (base + n) vz (valN_add _ _ _ _ _ _ _ vb vn),
      Nat.shiftRight_eq_div_pow]
  unfold setRegBody
  exact valN_add _ _ _ _ _ _ _
    (valN_add _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _ vz pb (Nat.two_pow_pos _))
      (valN_mul _ _ _ _ _ _ _ pb (valN_mod _ _ _ _ _ _ _ vv pn (Nat.two_pow_pos _))))
    (valN_mul _ _ _ _ _ _ _ pbn hsh)

theorem getReg_value (de : DefEnv)
    (hl : de.find? (fun p => p.1 == "getReg") =
      some ("getReg", { params := ["z", "base", "n"], body := getRegBody }))
    (F : Nat) (c : Ctx) (Ze Be Ne : SExpr) (z base n : Nat)
    (hZ : SExpr.evalF de F c Ze = (z : ℂ)) (hB : SExpr.evalF de F c Be = (base : ℂ))
    (hN : SExpr.evalF de F c Ne = (n : ℂ)) :
    SExpr.evalF de (F + 1) c (.app "getReg" [Ze, Be, Ne]) = (getRegN z base n : ℂ) := by
  rw [evalF_app_any de F c "getReg" "getReg" _ _ hl]
  simp only [List.map_cons, List.map_nil, hZ, hB, hN, List.zip_cons_cons, List.zip_nil_right,
    List.cons_append, List.nil_append]
  set c' : Ctx := { c with vars := ("z", (z : ℂ)) :: ("base", (base : ℂ)) :: ("n", (n : ℂ)) ::
    c.vars }
  have vz : SExpr.evalF de F c' (.var "z") = (z : ℂ) := valN_var _ _ _ _ _ rfl
  have vb : SExpr.evalF de F c' (.var "base") = (base : ℂ) := valN_var _ _ _ _ _ rfl
  have vn : SExpr.evalF de F c' (.var "n") = (n : ℂ) := valN_var _ _ _ _ _ rfl
  have hsh : SExpr.evalF de F c' (SExpr.shr (.var "z") (.var "base")) =
      ((z >>> base : Nat) : ℂ) := by
    rw [valN_shr _ _ _ _ _ z base vz vb, Nat.shiftRight_eq_div_pow]
  unfold getRegBody
  exact valN_mod _ _ _ _ _ _ _ hsh (valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _) vn)
    (Nat.two_pow_pos _)

theorem xorReg_value (de : DefEnv)
    (hx : de.find? (fun p => p.1 == "xorReg") =
      some ("xorReg", { params := ["z", "base", "n", "v"], body := xorRegBody }))
    (hs : de.find? (fun p => p.1 == "setReg") =
      some ("setReg", { params := ["z", "base", "n", "v"], body := setRegBody }))
    (hg : de.find? (fun p => p.1 == "getReg") =
      some ("getReg", { params := ["z", "base", "n"], body := getRegBody }))
    (F : Nat) (c : Ctx) (Ze Be Ne Ve : SExpr) (z base n v : Nat)
    (hZ : SExpr.evalF de (F + 2) c Ze = (z : ℂ))
    (hB : SExpr.evalF de (F + 2) c Be = (base : ℂ))
    (hN : SExpr.evalF de (F + 2) c Ne = (n : ℂ))
    (hV : SExpr.evalF de (F + 2) c Ve = (v : ℂ)) :
    SExpr.evalF de (F + 3) c (.app "xorReg" [Ze, Be, Ne, Ve]) =
      (xorRegN z base n v : ℂ) := by
  rw [evalF_app_any de (F + 2) c "xorReg" "xorReg" _ _ hx]
  simp only [List.map_cons, List.map_nil, hZ, hB, hN, hV, List.zip_cons_cons, List.zip_nil_right,
    List.cons_append, List.nil_append]
  set c' : Ctx := { c with vars := ("z", (z : ℂ)) :: ("base", (base : ℂ)) :: ("n", (n : ℂ)) ::
    ("v", (v : ℂ)) :: c.vars }
  have vz : ∀ fu, SExpr.evalF de fu c' (.var "z") = (z : ℂ) := fun _ ↦ valN_var _ _ _ _ _ rfl
  have vb : ∀ fu, SExpr.evalF de fu c' (.var "base") = (base : ℂ) :=
    fun _ ↦ valN_var _ _ _ _ _ rfl
  have vn : ∀ fu, SExpr.evalF de fu c' (.var "n") = (n : ℂ) := fun _ ↦ valN_var _ _ _ _ _ rfl
  have vv : ∀ fu, SExpr.evalF de fu c' (.var "v") = (v : ℂ) := fun _ ↦ valN_var _ _ _ _ _ rfl
  unfold xorRegBody
  exact setReg_value de hs (F + 1) c' _ _ _ _ z base n _ (vz _) (vb _) (vn _)
    (valN_xor _ _ _ _ _ _ _ (getReg_value de hg F c' _ _ _ z base n (vz _) (vb _) (vn _)) (vv _))

def addN (n accBase addBase z : Nat) : Nat :=
  setRegN z accBase n (getRegN z accBase n + getRegN z addBase n)

def addBody : SExpr :=
  SExpr.app "setReg"
    [.var "z", .var "accBase", .var "n",
      SExpr.add (SExpr.app "getReg" [.var "z", .var "accBase", .var "n"])
        (SExpr.app "getReg" [.var "z", .var "addBase", .var "n"])]

theorem addBody_value (de : DefEnv)
    (hs : de.find? (fun p => p.1 == "setReg") =
      some ("setReg", { params := ["z", "base", "n", "v"], body := setRegBody }))
    (hg : de.find? (fun p => p.1 == "getReg") =
      some ("getReg", { params := ["z", "base", "n"], body := getRegBody }))
    (F : Nat) (c' : Ctx) (n accBase addBase w : Nat)
    (hn : c'.lookupVar "n" = (n : ℂ)) (ha : c'.lookupVar "accBase" = (accBase : ℂ))
    (hd : c'.lookupVar "addBase" = (addBase : ℂ)) (hz : c'.lookupVar "z" = (w : ℂ)) :
    SExpr.evalF de (F + 2) c' addBody = (addN n accBase addBase w : ℂ) := by
  have vn := fun fu ↦ valN_var de fu c' _ _ hn
  have va := fun fu ↦ valN_var de fu c' _ _ ha
  have vd := fun fu ↦ valN_var de fu c' _ _ hd
  have vz := fun fu ↦ valN_var de fu c' _ _ hz
  exact setReg_value de hs (F + 1) c' _ _ _ _ w accBase n _
    (vz _) (va _) (vn _)
    (valN_add _ _ _ _ _ _ _
      (getReg_value de hg F c' _ _ _ w accBase n (vz _) (va _) (vn _))
      (getReg_value de hg F c' _ _ _ w addBase n (vz _) (vd _) (vn _)))

def addConstBody : SExpr :=
  SExpr.app "setReg" [.var "z", .var "accBase", .var "bits",
    SExpr.add (SExpr.app "getReg" [.var "z", .var "accBase", .var "bits"]) (.var "cst")]

theorem addConst_value (de : DefEnv)
    (ha : de.find? (fun p => p.1 == "addConstWord") =
      some ("addConstWord", { params := ["bits", "cst", "accBase", "z"], body := addConstBody }))
    (hs : de.find? (fun p => p.1 == "setReg") =
      some ("setReg", { params := ["z", "base", "n", "v"], body := setRegBody }))
    (hg : de.find? (fun p => p.1 == "getReg") =
      some ("getReg", { params := ["z", "base", "n"], body := getRegBody }))
    (F : Nat) (c : Ctx) (Be Ce Ae Ze : SExpr) (bits v acc z : Nat)
    (hB : SExpr.evalF de (F + 2) c Be = (bits : ℂ)) (hC : SExpr.evalF de (F + 2) c Ce = (v : ℂ))
    (hA : SExpr.evalF de (F + 2) c Ae = (acc : ℂ)) (hZ : SExpr.evalF de (F + 2) c Ze = (z : ℂ)) :
    SExpr.evalF de (F + 3) c (.app "addConstWord" [Be, Ce, Ae, Ze]) =
      (addConstN bits v acc z : ℂ) := by
  rw [evalF_app_any de (F + 2) c "addConstWord" "addConstWord" _ _ ha]
  simp only [List.map_cons, List.map_nil, hB, hC, hA, hZ, List.zip_cons_cons, List.zip_nil_right,
    List.cons_append, List.nil_append]
  set c' : Ctx := { c with vars := ("bits", (bits : ℂ)) :: ("cst", (v : ℂ)) ::
    ("accBase", (acc : ℂ)) :: ("z", (z : ℂ)) :: c.vars }
  have vb : ∀ fu, SExpr.evalF de fu c' (.var "bits") = (bits : ℂ) := fun _ ↦ valN_var _ _ _ _ _ rfl
  have vc : ∀ fu, SExpr.evalF de fu c' (.var "cst") = (v : ℂ) := fun _ ↦ valN_var _ _ _ _ _ rfl
  have va : ∀ fu, SExpr.evalF de fu c' (.var "accBase") = (acc : ℂ) :=
    fun _ ↦ valN_var _ _ _ _ _ rfl
  have vz : ∀ fu, SExpr.evalF de fu c' (.var "z") = (z : ℂ) := fun _ ↦ valN_var _ _ _ _ _ rfl
  unfold addConstBody
  exact setReg_value de hs (F + 1) c' _ _ _ _ z acc bits _ (vz _) (va _) (vb _)
    (valN_add _ _ _ _ _ _ _ (getReg_value de hg F c' _ _ _ z acc bits (vz _) (va _) (vb _))
      (vc _))

theorem getRegN_zero (z b : Nat) : getRegN z b 0 = 0 := by
  unfold getRegN; rw [Nat.pow_zero, Nat.mod_one]

theorem getRegN_succ (z b k : Nat) :
    getRegN z b (k + 1) = getRegN z b k + bitN z (b + k) * 2 ^ k := by
  unfold getRegN
  rw [mod_two_pow_succ, Nat.testBit_shiftRight]
  unfold bitN
  split_ifs <;> simp

theorem addConstN_zero {bits acc w : Nat} : addConstN bits 0 acc w = w := by
  unfold addConstN
  exact setRegN_eq_self (by
    rw [Nat.add_zero]; exact (Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))).symm)

theorem addConstN_congr {bits acc w v v' : Nat} (h : v % 2 ^ bits = v' % 2 ^ bits) :
    addConstN bits v acc w = addConstN bits v' acc w := by
  unfold addConstN
  exact setRegN_bits_eq (by rw [Nat.add_mod, h, ← Nat.add_mod])

theorem addConstN_addConstN (bits acc w u v : Nat) :
    addConstN bits v acc (addConstN bits u acc w) = addConstN bits (u + v) acc w := by
  unfold addConstN
  rw [getRegN_setRegN_same, setRegN_setRegN_same]
  exact setRegN_bits_eq (by rw [Nat.mod_add_mod, Nat.add_assoc])

theorem bitN_addConstN_off {bits acc w v q : Nat} (h : q < acc ∨ acc + bits ≤ q) :
    bitN (addConstN bits v acc w) q = bitN w q :=
  bitN_setRegN_off h

/-- ★ The constant-add composite, as register arithmetic: xor `m` into the zeroed work register,
add the work register into the accumulator (with the carry wire clear), and xor `m` out again. -/
theorem const_add_word {bits acc add : Nat} (hsep : acc + bits ≤ add) (P m : Nat)
    (h0 : getRegN P add bits = 0) (hc : getRegN P (add + bits) 1 = 0) :
    xorRegN (addN bits acc add (setRegN (xorRegN P add bits m) (add + bits) 1 0)) add bits m =
      addConstN bits m acc P := by
  have hW1 : xorRegN P add bits m = setRegN P add bits m := by
    unfold xorRegN; rw [h0, natXor_zero]
  have hS : setRegN (setRegN P add bits m) (add + bits) 1 0 = setRegN P add bits m := by
    apply setRegN_eq_self
    rw [getRegN_setRegN_off (Or.inr le_rfl), hc]
    exact (Nat.zero_mod _).symm
  have hx : getRegN (setRegN P add bits m) acc bits = getRegN P acc bits :=
    getRegN_setRegN_off (Or.inl hsep)
  have hy : getRegN (setRegN P add bits m) add bits = m % 2 ^ bits := getRegN_setRegN_same _ _ _ _
  rw [hW1, hS]
  unfold addN xorRegN addConstN
  rw [hx, hy, getRegN_setRegN_off (Or.inr hsep), hy, setRegN_comm (Or.inl hsep),
    setRegN_setRegN_same, setRegN_eq_self (h0.trans (xor_mod_self m bits).symm)]
  exact setRegN_bits_eq (Nat.add_mod_mod _ _ _)

/-! ### Strided registers

`maskN` and its lemmas are CainXu2026's (`cainxu-fullstate-20260924/LevelWords.part.lean`), moved
here verbatim so both papers share one copy. -/

theorem lk_ne {c : Ctx} {v s : String} {y : ℂ} (x : ℂ) (hne : v ≠ s) (h : c.lookupVar s = y) :
    (c.withVar v x).lookupVar s = y := by
  rw [lookupVar_withVar_ne' _ _ _ _ hne]; exact h

theorem lk_top (c : Ctx) (v : String) (x : ℂ) : (c.withVar v x).lookupVar v = x := by
  simp [Ctx.withVar, Ctx.lookupVar]

/-- the source's `Σ k < m . b(k) * 2^(ta + ts*k)`, as `evalF_sum_nat` reads it -/
def maskN (m ta ts : Nat) (b : Nat → Nat) : Nat :=
  ((List.range m).map (fun k ↦ b k * 2 ^ (ta + ts * k))).sum

theorem maskN_succ (m ta ts : Nat) (b : Nat → Nat) :
    maskN (m + 1) ta ts b = 2 ^ (ta + ts * m) * b m + maskN m ta ts b := by
  simp only [maskN, List.range_succ, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  ring

theorem maskN_lt (m ta ts : Nat) (b : Nat → Nat) (hts : 0 < ts) (hb : ∀ k, b k < 2) :
    maskN m ta ts b < 2 ^ (ta + ts * m) := by
  induction m with
  | zero => simp only [maskN, List.range_zero, List.map_nil, List.sum_nil]; exact Nat.two_pow_pos _
  | succ m ih =>
    rw [maskN_succ]
    have hle : 2 ^ (ta + ts * m) * 2 ≤ 2 ^ (ta + ts * (m + 1)) := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_succ]; omega)
    have hbm : 2 ^ (ta + ts * m) * b m ≤ 2 ^ (ta + ts * m) := by
      have := hb m
      interval_cases hv : b m <;> simp
    generalize 2 ^ (ta + ts * m) * b m = X at hbm ⊢
    omega

/-- ★ bit `q` of the mask is set exactly at a target whose weight is one -/
theorem testBit_maskN (m ta ts : Nat) (b : Nat → Nat) (hts : 0 < ts) (hb : ∀ k, b k < 2)
    (q : Nat) :
    (maskN m ta ts b).testBit q = true ↔ ∃ k, k < m ∧ q = ta + ts * k ∧ b k = 1 := by
  induction m with
  | zero => simp [maskN]
  | succ m ih =>
    rw [maskN_succ, Nat.testBit_two_pow_mul_add _ (maskN_lt m ta ts b hts hb)]
    have hlt : ∀ k, k < m → ta + ts * k < ta + ts * m := fun k hk ↦ by
      have := Nat.mul_lt_mul_of_pos_left hk hts; omega
    by_cases hq : q < ta + ts * m
    · rw [if_pos hq, ih]
      constructor
      · rintro ⟨k, hk, h1, h2⟩; exact ⟨k, by omega, h1, h2⟩
      · rintro ⟨k, hk, h1, h2⟩
        refine ⟨k, ?_, h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
        · exact h
        · subst h; omega
    · rw [if_neg hq]
      have hbm := hb m
      constructor
      · intro h
        have hbm1 : b m = 1 := by
          interval_cases hv : b m
          · simp at h
          · rfl
        rw [hbm1, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
        exact ⟨m, by omega, by omega, hbm1⟩
      · rintro ⟨k, hk, h1, h2⟩
        have hkm : k = m := by
          by_contra hne
          have := hlt k (by omega); omega
        subst hkm
        rw [h2, h1, Nat.sub_self]
        exact Nat.testBit_one_zero

theorem testBit_maskN_at (m ta ts : Nat) (b : Nat → Nat) (hts : 0 < ts) (hb : ∀ k, b k < 2)
    (i : Nat) (hi : i < m) :
    (maskN m ta ts b).testBit (ta + ts * i) = decide (b i = 1) := by
  apply Bool.eq_iff_iff.mpr
  rw [testBit_maskN m ta ts b hts hb, decide_eq_true_iff]
  constructor
  · rintro ⟨k, _, he, hk⟩
    have : k = i := Nat.eq_of_mul_eq_mul_left hts (by omega)
    subst this; exact hk
  · intro h; exact ⟨i, hi, rfl, h⟩

theorem testBit_maskN_off (m ta ts : Nat) (b : Nat → Nat) (hts : 0 < ts) (hb : ∀ k, b k < 2)
    (q : Nat) (hq : ∀ k, k < m → q ≠ ta + ts * k) :
    (maskN m ta ts b).testBit q = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨k, hk, he, _⟩ := (testBit_maskN m ta ts b hts hb q).mp h
  exact hq k hk he

theorem bitN_mul_lt (x p q : Nat) : bitN x p * bitN x q < 2 := by
  unfold bitN; split <;> split <;> decide

theorem bitN_mul_eq_one (x p q : Nat) :
    decide (bitN x p * bitN x q = 1) = (x.testBit p && x.testBit q) := by
  unfold bitN; split <;> split <;> simp_all

theorem bitN_eq_one (x p : Nat) : decide (bitN x p = 1) = x.testBit p := by
  unfold bitN; split <;> simp_all

/-- `getRegS(z, base, stride, n) = Σ i < n . bit(z, base + stride*i)*2^i` -/
def getRegSN (z base stride n : Nat) : Nat := maskN n 0 1 (fun i ↦ bitN z (base + stride * i))

theorem testBit_getRegSN (z base stride n i : Nat) :
    (getRegSN z base stride n).testBit i = (decide (i < n) && z.testBit (base + stride * i)) := by
  have hb : ∀ k, bitN z (base + stride * k) < 2 := fun k ↦ bitN_lt_two _ _
  apply Bool.eq_iff_iff.mpr
  rw [getRegSN, testBit_maskN _ _ _ _ Nat.one_pos hb, Bool.and_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨k, hk, rfl, h⟩
    rw [zero_add, one_mul] at *
    refine ⟨hk, ?_⟩
    have := bitN_eq_one z (base + stride * k)
    rw [h] at this
    simpa using this
  · rintro ⟨hi, h⟩
    refine ⟨i, hi, by ring, ?_⟩
    have := bitN_eq_one z (base + stride * i)
    rw [h] at this
    simpa using this

/-- `xorRegS(z, base, stride, n, v) = z ⊕ Σ i < n . bit(v, i)*2^(base + stride*i)` -/
def xorRegSN (z base stride n v : Nat) : Nat := Nat.xor z (maskN n base stride (fun i ↦ bitN v i))

theorem xorRegSN_at {z base stride n v i : Nat} (hs : 0 < stride) (hi : i < n) :
    (xorRegSN z base stride n v).testBit (base + stride * i) =
      xor (z.testBit (base + stride * i)) (v.testBit i) := by
  unfold xorRegSN
  rw [testBit_natXor, testBit_maskN_at n base stride _ hs (fun k ↦ bitN_lt_two v k) i hi,
    bitN_eq_one]

theorem xorRegSN_off {z base stride n v q : Nat} (hs : 0 < stride)
    (hq : ∀ i, i < n → q ≠ base + stride * i) :
    (xorRegSN z base stride n v).testBit q = z.testBit q := by
  unfold xorRegSN
  rw [testBit_natXor, testBit_maskN_off n base stride _ hs (fun k ↦ bitN_lt_two v k) q hq,
    Bool.xor_false]

theorem xorRegSN_lt {dim w base stride n v : Nat} (hs : 0 < stride) (hw : w < 2 ^ dim)
    (hfit : ∀ i, i < n → base + stride * i < dim) : xorRegSN w base stride n v < 2 ^ dim :=
  lt_of_bits (fun q hq ↦ by
    rw [xorRegSN_off hs (fun i hi he ↦ by have := hfit i hi; omega)]
    exact Nat.testBit_lt_two_pow (hw.trans_le (Nat.pow_le_pow_right (by decide) hq)))

theorem getRegSN_one (w b n : Nat) : getRegSN w b 1 n = getRegN w b n :=
  Nat.eq_of_testBit_eq fun i ↦ by rw [testBit_getRegSN, testBit_getRegN, Nat.one_mul]

theorem xorRegSN_one (w b n v : Nat) : xorRegSN w b 1 n v = xorRegN w b n v := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [testBit_xorRegN]
  split_ifs with h
  · obtain ⟨i, rfl⟩ : ∃ i, q = b + 1 * i := ⟨q - b, by omega⟩
    rw [xorRegSN_at Nat.one_pos (by omega), show b + 1 * i - b = i by omega]
  · exact xorRegSN_off Nat.one_pos (fun i hi he ↦ h ⟨by omega, by omega⟩)

/-- the body of the `bit` define -/
def bitBodyW : SExpr := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2)

def getRegSBody : SExpr :=
  .sum "i" (.var "n") ((SExpr.app "bit" [.var "z", (SExpr.var "base").add
    ((SExpr.var "stride").mul (.var "i"))]).mul ((SExpr.lit 2).pow (.var "i")))

def xorRegSBody : SExpr :=
  SExpr.xor (.var "z") (.sum "i" (.var "n") ((SExpr.app "bit" [.var "v", .var "i"]).mul
    ((SExpr.lit 2).pow ((SExpr.var "base").add ((SExpr.var "stride").mul (.var "i"))))))

theorem getRegS_value (de : DefEnv)
    (hbit : de.find? (fun p => p.1 == "bit") =
      some ("bit", { params := ["e", "k"], body := bitBodyW }))
    (hl : de.find? (fun p => p.1 == "getRegS") =
      some ("getRegS", { params := ["z", "base", "stride", "n"], body := getRegSBody }))
    (F : Nat) (c : Ctx) (Ze Be Se Ne : SExpr) (z base stride n : Nat)
    (hZ : SExpr.evalF de (F + 1) c Ze = (z : ℂ)) (hB : SExpr.evalF de (F + 1) c Be = (base : ℂ))
    (hS : SExpr.evalF de (F + 1) c Se = (stride : ℂ))
    (hN : SExpr.evalF de (F + 1) c Ne = (n : ℂ)) :
    SExpr.evalF de (F + 2) c (.app "getRegS" [Ze, Be, Se, Ne]) =
      (getRegSN z base stride n : ℂ) := by
  rw [evalF_app_any de (F + 1) c "getRegS" "getRegS" _ _ hl]
  simp only [List.map_cons, List.map_nil, hZ, hB, hS, hN, List.zip_cons_cons,
    List.zip_nil_right, List.cons_append, List.nil_append]
  set c' : Ctx := { c with vars := ("z", (z : ℂ)) :: ("base", (base : ℂ)) ::
    ("stride", (stride : ℂ)) :: ("n", (n : ℂ)) :: c.vars }
  refine (evalF_sum_nat de (F + 1) c' "i" (.var "n") _ n
    (fun i ↦ bitN z (base + stride * i) * 2 ^ i) (by rw [evalF_var_any]; exact toN_cast n)
    (fun i _ ↦ ?_)).trans ?_
  · exact valN_mul _ _ _ _ _ _ _
      (bit_value_gen de hbit F _ _ _ z (base + stride * i)
        (valN_var _ _ _ _ _ (lk_ne _ (by decide) rfl))
        (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (lk_ne _ (by decide) rfl))
          (valN_mul _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (lk_ne _ (by decide) rfl))
            (valN_var _ _ _ _ _ (lk_top _ _ _)))))
      (valN_pow _ _ _ _ _ 2 i (valN_lit _ _ _ _) (valN_var _ _ _ _ _ (lk_top _ _ _)))
  · congr 2
    apply List.map_congr_left
    intro i _
    simp

theorem xorRegS_value (de : DefEnv)
    (hbit : de.find? (fun p => p.1 == "bit") =
      some ("bit", { params := ["e", "k"], body := bitBodyW }))
    (hl : de.find? (fun p => p.1 == "xorRegS") =
      some ("xorRegS", { params := ["z", "base", "stride", "n", "v"], body := xorRegSBody }))
    (F : Nat) (c : Ctx) (Ze Be Se Ne Ve : SExpr) (z base stride n v : Nat)
    (hZ : SExpr.evalF de (F + 1) c Ze = (z : ℂ)) (hB : SExpr.evalF de (F + 1) c Be = (base : ℂ))
    (hS : SExpr.evalF de (F + 1) c Se = (stride : ℂ))
    (hN : SExpr.evalF de (F + 1) c Ne = (n : ℂ)) (hV : SExpr.evalF de (F + 1) c Ve = (v : ℂ)) :
    SExpr.evalF de (F + 2) c (.app "xorRegS" [Ze, Be, Se, Ne, Ve]) =
      (xorRegSN z base stride n v : ℂ) := by
  rw [evalF_app_any de (F + 1) c "xorRegS" "xorRegS" _ _ hl]
  simp only [List.map_cons, List.map_nil, hZ, hB, hS, hN, hV, List.zip_cons_cons,
    List.zip_nil_right, List.cons_append, List.nil_append]
  set c' : Ctx := { c with vars := ("z", (z : ℂ)) :: ("base", (base : ℂ)) ::
    ("stride", (stride : ℂ)) :: ("n", (n : ℂ)) :: ("v", (v : ℂ)) :: c.vars }
  refine valN_xor _ _ _ _ _ z _ (valN_var _ _ _ _ _ rfl) ?_
  refine (evalF_sum_nat de (F + 1) c' "i" (.var "n") _ n
    (fun i ↦ bitN v i * 2 ^ (base + stride * i)) (by rw [evalF_var_any]; exact toN_cast n)
    (fun i _ ↦ ?_)).trans rfl
  exact valN_mul _ _ _ _ _ _ _
    (bit_value_gen de hbit F _ _ _ v i (valN_var _ _ _ _ _ (lk_ne _ (by decide) rfl))
      (valN_var _ _ _ _ _ (lk_top _ _ _)))
    (valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _)
      (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (lk_ne _ (by decide) rfl))
        (valN_mul _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (lk_ne _ (by decide) rfl))
          (valN_var _ _ _ _ _ (lk_top _ _ _)))))

/-- `setRegS(z, base, stride, n, v) = xorRegS(z, base, stride, n, getRegS(z, base, stride, n) ⊕ v)`
(proposed by CainXu2026 for strided in-place writes) -/
def setRegSN (z base stride n v : Nat) : Nat :=
  xorRegSN z base stride n (Nat.xor (getRegSN z base stride n) v)

theorem setRegSN_at {z base stride n v i : Nat} (hs : 0 < stride) (hi : i < n) :
    (setRegSN z base stride n v).testBit (base + stride * i) = v.testBit i := by
  unfold setRegSN
  rw [xorRegSN_at hs hi, testBit_natXor, testBit_getRegSN, decide_eq_true hi, Bool.true_and]
  cases z.testBit (base + stride * i) <;> cases v.testBit i <;> rfl

theorem setRegSN_off {z base stride n v q : Nat} (hs : 0 < stride)
    (hq : ∀ i, i < n → q ≠ base + stride * i) :
    (setRegSN z base stride n v).testBit q = z.testBit q :=
  xorRegSN_off hs hq

theorem setRegSN_idem (z base stride n v : Nat) (hs : 0 < stride) :
    setRegSN (setRegSN z base stride n v) base stride n v = setRegSN z base stride n v := by
  apply Nat.eq_of_testBit_eq; intro q
  by_cases h : ∃ i, i < n ∧ q = base + stride * i
  · obtain ⟨i, hi, rfl⟩ := h
    rw [setRegSN_at hs hi, setRegSN_at hs hi]
  · push_neg at h
    rw [setRegSN_off hs h, setRegSN_off hs h]

/-- a strided write and a register write on disjoint wires commute -/
theorem setRegSN_setRegN_comm {z base stride n v b m u : Nat} (hs : 0 < stride)
    (hd : ∀ i, i < n → base + stride * i < b ∨ b + m ≤ base + stride * i) :
    setRegSN (setRegN z b m u) base stride n v = setRegN (setRegSN z base stride n v) b m u := by
  apply Nat.eq_of_testBit_eq; intro q
  by_cases h : ∃ i, i < n ∧ q = base + stride * i
  · obtain ⟨i, hi, rfl⟩ := h
    rw [setRegSN_at hs hi, testBit_setRegN,
      if_neg (by rcases hd i hi with h | h <;> omega), setRegSN_at hs hi]
  · push_neg at h
    rw [setRegSN_off hs h, testBit_setRegN, testBit_setRegN, setRegSN_off hs h]

def setRegSBody : SExpr :=
  .app "xorRegS" [.var "z", .var "base", .var "stride", .var "n",
    SExpr.xor (.app "getRegS" [.var "z", .var "base", .var "stride", .var "n"]) (.var "v")]

theorem setRegS_value (de : DefEnv)
    (hbit : de.find? (fun p => p.1 == "bit") =
      some ("bit", { params := ["e", "k"], body := bitBodyW }))
    (hx : de.find? (fun p => p.1 == "xorRegS") =
      some ("xorRegS", { params := ["z", "base", "stride", "n", "v"], body := xorRegSBody }))
    (hg : de.find? (fun p => p.1 == "getRegS") =
      some ("getRegS", { params := ["z", "base", "stride", "n"], body := getRegSBody }))
    (hl : de.find? (fun p => p.1 == "setRegS") =
      some ("setRegS", { params := ["z", "base", "stride", "n", "v"], body := setRegSBody }))
    (F : Nat) (c : Ctx) (Ze Be Se Ne Ve : SExpr) (z base stride n v : Nat)
    (hZ : SExpr.evalF de (F + 3) c Ze = (z : ℂ)) (hB : SExpr.evalF de (F + 3) c Be = (base : ℂ))
    (hS : SExpr.evalF de (F + 3) c Se = (stride : ℂ))
    (hN : SExpr.evalF de (F + 3) c Ne = (n : ℂ)) (hV : SExpr.evalF de (F + 3) c Ve = (v : ℂ)) :
    SExpr.evalF de (F + 4) c (.app "setRegS" [Ze, Be, Se, Ne, Ve]) =
      (setRegSN z base stride n v : ℂ) := by
  rw [evalF_app_any de (F + 3) c "setRegS" "setRegS" _ _ hl]
  simp only [List.map_cons, List.map_nil, hZ, hB, hS, hN, hV, List.zip_cons_cons,
    List.zip_nil_right, List.cons_append, List.nil_append]
  set c' : Ctx := { c with vars := ("z", (z : ℂ)) :: ("base", (base : ℂ)) ::
    ("stride", (stride : ℂ)) :: ("n", (n : ℂ)) :: ("v", (v : ℂ)) :: c.vars }
  have vz : ∀ fu, SExpr.evalF de fu c' (.var "z") = (z : ℂ) := fun _ ↦ valN_var _ _ _ _ _ rfl
  have vb : ∀ fu, SExpr.evalF de fu c' (.var "base") = (base : ℂ) :=
    fun _ ↦ valN_var _ _ _ _ _ rfl
  have vs : ∀ fu, SExpr.evalF de fu c' (.var "stride") = (stride : ℂ) :=
    fun _ ↦ valN_var _ _ _ _ _ rfl
  have vn : ∀ fu, SExpr.evalF de fu c' (.var "n") = (n : ℂ) := fun _ ↦ valN_var _ _ _ _ _ rfl
  have vv : ∀ fu, SExpr.evalF de fu c' (.var "v") = (v : ℂ) := fun _ ↦ valN_var _ _ _ _ _ rfl
  unfold setRegSBody
  exact xorRegS_value de hbit hx (F + 1) c' _ _ _ _ _ z base stride n _ (vz _) (vb _) (vs _)
    (vn _) (valN_xor _ _ _ _ _ _ _
      (getRegS_value de hbit hg F c' _ _ _ _ z base stride n (vz _) (vb _) (vs _) (vn _)) (vv _))

/-! ### Runway sums

Piece `k` of a runway adds its addend slot `[ob + k*(L+1), +L)` into its accumulator band
`[rb + k*L, +L)`, for an addend area `ob` at or after the accumulators. GE2021's `gRunwayAdd` reads
its addends from the shared lookup-output area; CainXu2026's `qclaRunwayAddC` from the area right
after its accumulators, `ob = rb + P*L` (`rwTerm`, `rwSumS`, `rwSumN`, `rwStep`). -/

/-- piece `k`'s sum, placed at its offset -/
def rwTermO (L rb ob w k : Nat) : Nat :=
  (getRegN w (rb + k * L) L + getRegN w (ob + k * (L + 1)) L) % 2 ^ L * 2 ^ (k * L)

def rwSumSO (L rb ob w m : Nat) : Nat := ((List.range m).map (rwTermO L rb ob w)).sum

/-- the runway prefix holding every piece's sum -/
def rwSumNO (P L rb ob w : Nat) : Nat := setRegN w rb (P * L) (rwSumSO L rb ob w P)

/-- trip `k`: piece `k`'s adder -/
def rwStepO (L rb ob k w : Nat) : Nat := addN L (rb + k * L) (ob + k * (L + 1)) w

theorem rwSumSO_succ (L rb ob w m : Nat) :
    rwSumSO L rb ob w (m + 1) = rwSumSO L rb ob w m + rwTermO L rb ob w m := by
  simp only [rwSumSO, List.range_succ, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]

theorem rwSumSO_lt (L rb ob w : Nat) : ∀ m, rwSumSO L rb ob w m < 2 ^ (m * L) := by
  intro m
  induction m with
  | zero => simp [rwSumSO]
  | succ m ih =>
    rw [rwSumSO_succ]
    unfold rwTermO
    have ht : (getRegN w (rb + m * L) L + getRegN w (ob + m * (L + 1)) L) % 2 ^ L <
        2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos L)
    generalize (getRegN w (rb + m * L) L + getRegN w (ob + m * (L + 1)) L) % 2 ^ L = t
      at ht ⊢
    have h1 : (t + 1) * 2 ^ (m * L) ≤ 2 ^ L * 2 ^ (m * L) := Nat.mul_le_mul_right _ ht
    have h2 : 2 ^ ((m + 1) * L) = 2 ^ L * 2 ^ (m * L) := by rw [← pow_add]; congr 1; ring
    have h3 : (t + 1) * 2 ^ (m * L) = t * 2 ^ (m * L) + 2 ^ (m * L) := by ring
    rw [h2]
    omega

/-- ★ the first `m` piece adders leave the first `m` piece sums in the runway prefix -/
theorem rw_foldO {P L rb ob : Nat} (hob : rb + P * L ≤ ob) (w0 : Nat) : ∀ m, m ≤ P →
    foldWord (rwStepO L rb ob) m w0 = setRegN w0 rb (m * L) (rwSumSO L rb ob w0 m) := by
  intro m
  induction m with
  | zero =>
    intro _
    show w0 = _
    rw [Nat.zero_mul, setRegN_eq_self (by rw [getRegN_zero, pow_zero, Nat.mod_one])]
  | succ m ih =>
    intro hm
    have hmP : m * L ≤ P * L := Nat.mul_le_mul_right L (by omega)
    rw [foldWord_succ, ih (by omega), rwStepO]
    unfold addN
    rw [getRegN_setRegN_off (show rb + m * L + L ≤ rb ∨ rb + m * L ≤ rb + m * L from
        Or.inr le_rfl),
      getRegN_setRegN_off (show ob + m * (L + 1) + L ≤ rb ∨
        rb + m * L ≤ ob + m * (L + 1) by omega),
      setRegN_append, rwSumSO_succ, Nat.succ_mul, Nat.mod_eq_of_lt (rwSumSO_lt L rb ob w0 m)]
    rfl

/-- piece `k`'s sum, its addend right after the accumulators (the `ob = rb + P*L` instance) -/
def rwTerm (P L rb w k : Nat) : Nat :=
  (getRegN w (rb + k * L) L + getRegN w (rb + P * L + k * (L + 1)) L) % 2 ^ L * 2 ^ (k * L)

def rwSumS (P L rb w m : Nat) : Nat := ((List.range m).map (rwTerm P L rb w)).sum

/-- the runway prefix holding every piece's sum -/
def rwSumN (P L rb w : Nat) : Nat := setRegN w rb (P * L) (rwSumS P L rb w P)

/-- trip `k`: piece `k`'s adder -/
def rwStep (P L rb k w : Nat) : Nat := addN L (rb + k * L) (rb + P * L + k * (L + 1)) w

theorem rw_fold {P L rb : Nat} (w0 : Nat) : ∀ m, m ≤ P →
    foldWord (rwStep P L rb) m w0 = setRegN w0 rb (m * L) (rwSumS P L rb w0 m) :=
  rw_foldO (ob := rb + P * L) le_rfl w0

open FormalRV.Audit.GidneyEkera2021.SemanticProof (geCeilDivBody gePieceCountBody geRegWidthBody
  geSlotWidthBody)

theorem ceilDiv_value (de : DefEnv)
    (hl : de.find? (fun p => p.1 == "ceilDiv") =
      some ("ceilDiv", { params := ["x", "y"], body := geCeilDivBody }))
    (F : Nat) (c : Ctx) (Xe Ye : SExpr) (x y : Nat)
    (hX : SExpr.evalF de F c Xe = (x : ℂ)) (hY : SExpr.evalF de F c Ye = (y : ℂ)) (hy : 0 < y) :
    SExpr.evalF de (F + 1) c (.app "ceilDiv" [Xe, Ye]) = (((x + y - 1) / y : Nat) : ℂ) := by
  rw [evalF_app_any de F c "ceilDiv" "ceilDiv" _ _ hl]
  simp only [List.map_cons, List.map_nil, hX, hY, List.zip_cons_cons, List.zip_nil_right,
    List.cons_append, List.nil_append]
  unfold geCeilDivBody
  exact valN_fdiv _ _ _ _ _ (x + y - 1) y
    (valN_sub _ _ _ _ _ (x + y) 1
      (valN_add _ _ _ _ _ x y (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
      (valN_lit _ _ _ _) (by omega))
    (valN_var _ _ _ _ _ rfl) hy

theorem pieceCount_value (de : DefEnv)
    (hpc : de.find? (fun p => p.1 == "pieceCount") =
      some ("pieceCount", { params := ["bits", "gSep"], body := gePieceCountBody }))
    (hcd : de.find? (fun p => p.1 == "ceilDiv") =
      some ("ceilDiv", { params := ["x", "y"], body := geCeilDivBody }))
    (F : Nat) (c : Ctx) (Be Ge : SExpr) (bits gSep : Nat)
    (hB : SExpr.evalF de (F + 1) c Be = (bits : ℂ))
    (hG : SExpr.evalF de (F + 1) c Ge = (gSep : ℂ)) (hg : 0 < gSep) :
    SExpr.evalF de (F + 2) c (.app "pieceCount" [Be, Ge]) =
      (((bits + gSep - 1) / gSep : Nat) : ℂ) := by
  rw [evalF_app_any de (F + 1) c "pieceCount" "pieceCount" _ _ hpc]
  simp only [List.map_cons, List.map_nil, hB, hG, List.zip_cons_cons, List.zip_nil_right,
    List.cons_append, List.nil_append]
  unfold gePieceCountBody
  exact ceilDiv_value de hcd F _ _ _ bits gSep (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) hg

theorem regWidth_value (de : DefEnv)
    (hrw : de.find? (fun p => p.1 == "regWidth") =
      some ("regWidth", { params := ["bits", "gSep", "pieceLen"], body := geRegWidthBody }))
    (hpc : de.find? (fun p => p.1 == "pieceCount") =
      some ("pieceCount", { params := ["bits", "gSep"], body := gePieceCountBody }))
    (hcd : de.find? (fun p => p.1 == "ceilDiv") =
      some ("ceilDiv", { params := ["x", "y"], body := geCeilDivBody }))
    (F : Nat) (c : Ctx) (Be Ge Le : SExpr) (bits gSep L : Nat)
    (hB : SExpr.evalF de (F + 2) c Be = (bits : ℂ))
    (hG : SExpr.evalF de (F + 2) c Ge = (gSep : ℂ))
    (hL : SExpr.evalF de (F + 2) c Le = (L : ℂ)) (hg : 0 < gSep) :
    SExpr.evalF de (F + 3) c (.app "regWidth" [Be, Ge, Le]) =
      (((bits + gSep - 1) / gSep * (2 * L + 1) : Nat) : ℂ) := by
  rw [evalF_app_any de (F + 2) c "regWidth" "regWidth" _ _ hrw]
  simp only [List.map_cons, List.map_nil, hB, hG, hL, List.zip_cons_cons, List.zip_nil_right,
    List.cons_append, List.nil_append]
  unfold geRegWidthBody
  exact valN_mul _ _ _ _ _ _ _
    (pieceCount_value de hpc hcd F _ _ _ bits gSep (valN_var _ _ _ _ _ rfl)
      (valN_var _ _ _ _ _ rfl) hg)
    (valN_add _ _ _ _ _ (2 * L) 1
      (valN_mul _ _ _ _ _ 2 L (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl)) (valN_lit _ _ _ _))

/-- `regWidth` or `outWidth` of the runway source: `pieceCount(bits, gSep)*(pieceLen + 1)` -/
theorem slotWidth_value (de : DefEnv) (name : String)
    (hw : de.find? (fun p => p.1 == name) =
      some (name, { params := ["bits", "gSep", "pieceLen"], body := geSlotWidthBody }))
    (hpc : de.find? (fun p => p.1 == "pieceCount") =
      some ("pieceCount", { params := ["bits", "gSep"], body := gePieceCountBody }))
    (hcd : de.find? (fun p => p.1 == "ceilDiv") =
      some ("ceilDiv", { params := ["x", "y"], body := geCeilDivBody }))
    (F : Nat) (c : Ctx) (Be Ge Le : SExpr) (bits gSep L : Nat)
    (hB : SExpr.evalF de (F + 2) c Be = (bits : ℂ))
    (hG : SExpr.evalF de (F + 2) c Ge = (gSep : ℂ))
    (hL : SExpr.evalF de (F + 2) c Le = (L : ℂ)) (hg : 0 < gSep) :
    SExpr.evalF de (F + 3) c (.app name [Be, Ge, Le]) =
      (((bits + gSep - 1) / gSep * (L + 1) : Nat) : ℂ) := by
  rw [evalF_app_any de (F + 2) c name name _ _ hw]
  simp only [List.map_cons, List.map_nil, hB, hG, hL, List.zip_cons_cons, List.zip_nil_right,
    List.cons_append, List.nil_append]
  unfold geSlotWidthBody
  exact valN_mul _ _ _ _ _ _ _
    (pieceCount_value de hpc hcd F _ _ _ bits gSep (valN_var _ _ _ _ _ rfl)
      (valN_var _ _ _ _ _ rfl) hg)
    (valN_add _ _ _ _ _ L 1 (valN_var _ _ _ _ _ rfl) (valN_lit _ _ _ _))

/-- `pieceCount(bits, gSep)` -/
def pieceCountE : SExpr := .app "pieceCount" [.var "bits", .var "gSep"]

/-- piece `p`'s term of `runwaySumWord` -/
def runwayTermBody : SExpr :=
  (((SExpr.app "getReg" [.var "z", (SExpr.var "runBase").add
        ((SExpr.var "p").mul (.var "pieceLen")), .var "pieceLen"]).add
      (SExpr.app "getReg" [.var "z", ((SExpr.var "runBase").add
        (pieceCountE.mul (.var "pieceLen"))).add ((SExpr.var "p").mul
          ((SExpr.var "pieceLen").add (.lit 1))), .var "pieceLen"])).mod
    ((SExpr.lit 2).pow (.var "pieceLen"))).mul
    ((SExpr.lit 2).pow ((SExpr.var "p").mul (.var "pieceLen")))

/-- the body of `runwaySumWord(bits, gSep, pieceLen, runBase, z)` -/
def runwaySumBody : SExpr :=
  .app "setReg" [.var "z", .var "runBase", pieceCountE.mul (.var "pieceLen"),
    .sum "p" pieceCountE runwayTermBody]

theorem runwaySumBody_value (de : DefEnv)
    (hset : de.find? (fun p => p.1 == "setReg") =
      some ("setReg", { params := ["z", "base", "n", "v"], body := setRegBody }))
    (hget : de.find? (fun p => p.1 == "getReg") =
      some ("getReg", { params := ["z", "base", "n"], body := getRegBody }))
    (hpc : de.find? (fun p => p.1 == "pieceCount") =
      some ("pieceCount", { params := ["bits", "gSep"], body := gePieceCountBody }))
    (hcd : de.find? (fun p => p.1 == "ceilDiv") =
      some ("ceilDiv", { params := ["x", "y"], body := geCeilDivBody }))
    (F : Nat) (c : Ctx) {bits gSep L rb z : Nat}
    (hb : c.lookupVar "bits" = (bits : ℂ)) (hg : c.lookupVar "gSep" = (gSep : ℂ))
    (hl : c.lookupVar "pieceLen" = (L : ℂ)) (hr : c.lookupVar "runBase" = (rb : ℂ))
    (hz : c.lookupVar "z" = (z : ℂ)) (hpos : 0 < gSep) :
    SExpr.evalF de (F + 4) c runwaySumBody =
      (rwSumN ((bits + gSep - 1) / gSep) L rb z : ℂ) := by
  have pc : SExpr.evalF de (F + 3) c pieceCountE = (((bits + gSep - 1) / gSep : Nat) : ℂ) :=
    pieceCount_value de hpc hcd (F + 1) c _ _ bits gSep (valN_var _ _ _ _ _ hb)
      (valN_var _ _ _ _ _ hg) hpos
  have hsum : SExpr.evalF de (F + 3) c (.sum "p" pieceCountE runwayTermBody) =
      (rwSumS ((bits + gSep - 1) / gSep) L rb z ((bits + gSep - 1) / gSep) : ℂ) := by
    refine (evalF_sum_nat de (F + 3) c "p" pieceCountE _ ((bits + gSep - 1) / gSep)
      (rwTerm ((bits + gSep - 1) / gSep) L rb z) (by rw [pc]; exact toN_cast _)
      (fun k _ ↦ ?_)).trans rfl
    have vp := fun (s : String) (x : Nat) (hs : (c.withVar "p" (k : ℂ)).lookupVar s = (x : ℂ))
      (fu : Nat) ↦ valN_var de fu _ s x hs
    have hk : (c.withVar "p" (k : ℂ)).lookupVar "p" = (k : ℂ) := lk_top _ _ _
    have hb' := lk_ne (k : ℂ) (show "p" ≠ "bits" by decide) hb
    have hg' := lk_ne (k : ℂ) (show "p" ≠ "gSep" by decide) hg
    have hl' := lk_ne (k : ℂ) (show "p" ≠ "pieceLen" by decide) hl
    have hr' := lk_ne (k : ℂ) (show "p" ≠ "runBase" by decide) hr
    have hz' := lk_ne (k : ℂ) (show "p" ≠ "z" by decide) hz
    exact valN_mul _ _ _ _ _ _ _
      (valN_mod _ _ _ _ _ _ _
        (valN_add _ _ _ _ _ _ _
          (getReg_value de hget (F + 2) _ _ _ _ z (rb + k * L) L (vp _ _ hz' _)
            (valN_add _ _ _ _ _ _ _ (vp _ _ hr' _)
              (valN_mul _ _ _ _ _ _ _ (vp _ _ hk _) (vp _ _ hl' _))) (vp _ _ hl' _))
          (getReg_value de hget (F + 2) _ _ _ _ z
            (rb + (bits + gSep - 1) / gSep * L + k * (L + 1)) L (vp _ _ hz' _)
            (valN_add _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (vp _ _ hr' _)
              (valN_mul _ _ _ _ _ _ _
                (pieceCount_value de hpc hcd F _ _ _ bits gSep (vp _ _ hb' _) (vp _ _ hg' _) hpos)
                (vp _ _ hl' _)))
              (valN_mul _ _ _ _ _ _ _ (vp _ _ hk _)
                (valN_add _ _ _ _ _ _ _ (vp _ _ hl' _) (valN_lit _ _ _ _))))
            (vp _ _ hl' _)))
        (valN_pow _ _ _ _ _ 2 L (valN_lit _ _ _ _) (vp _ _ hl' _)) (Nat.two_pow_pos _))
      (valN_pow _ _ _ _ _ 2 (k * L) (valN_lit _ _ _ _)
        (valN_mul _ _ _ _ _ _ _ (vp _ _ hk _) (vp _ _ hl' _)))
  exact setReg_value de hset (F + 3) c _ _ _ _ z rb _ _ (valN_var _ _ _ _ _ hz)
    (valN_var _ _ _ _ _ hr) (valN_mul _ _ _ _ _ _ _ pc (valN_var _ _ _ _ _ hl)) hsum

def runwaySumParams : List String := ["bits", "gSep", "pieceLen", "runBase", "z"]

/-- ★ `runwaySumWord(bits, gSep, pieceLen, runBase, z)` under any define table that has it -/
theorem runwaySum_value (de : DefEnv)
    (hsw : de.find? (fun p => p.1 == "runwaySumWord") =
      some ("runwaySumWord", { params := runwaySumParams, body := runwaySumBody }))
    (hset : de.find? (fun p => p.1 == "setReg") =
      some ("setReg", { params := ["z", "base", "n", "v"], body := setRegBody }))
    (hget : de.find? (fun p => p.1 == "getReg") =
      some ("getReg", { params := ["z", "base", "n"], body := getRegBody }))
    (hpc : de.find? (fun p => p.1 == "pieceCount") =
      some ("pieceCount", { params := ["bits", "gSep"], body := gePieceCountBody }))
    (hcd : de.find? (fun p => p.1 == "ceilDiv") =
      some ("ceilDiv", { params := ["x", "y"], body := geCeilDivBody }))
    (F : Nat) (c : Ctx) (Be Ge Le Re Ze : SExpr) (bits gSep L rb z : Nat)
    (hB : SExpr.evalF de (F + 4) c Be = (bits : ℂ))
    (hG : SExpr.evalF de (F + 4) c Ge = (gSep : ℂ))
    (hL : SExpr.evalF de (F + 4) c Le = (L : ℂ))
    (hR : SExpr.evalF de (F + 4) c Re = (rb : ℂ))
    (hZ : SExpr.evalF de (F + 4) c Ze = (z : ℂ)) (hpos : 0 < gSep) :
    SExpr.evalF de (F + 5) c (.app "runwaySumWord" [Be, Ge, Le, Re, Ze]) =
      (rwSumN ((bits + gSep - 1) / gSep) L rb z : ℂ) := by
  rw [evalF_app_any de (F + 4) c "runwaySumWord" "runwaySumWord" _ _ hsw]
  simp only [List.map_cons, List.map_nil, hB, hG, hL, hR, hZ, List.zip_cons_cons,
    List.zip_nil_right, List.cons_append, List.nil_append]
  exact runwaySumBody_value de hset hget hpc hcd F _ rfl rfl rfl rfl rfl hpos

/-- piece `p`'s term of `runwaySumWord(bits, gSep, pieceLen, runBase, outBase, z)` -/
def runwayTermOBody : SExpr :=
  (((SExpr.app "getReg" [.var "z", (SExpr.var "runBase").add
        ((SExpr.var "p").mul (.var "pieceLen")), .var "pieceLen"]).add
      (SExpr.app "getReg" [.var "z", (SExpr.var "outBase").add ((SExpr.var "p").mul
          ((SExpr.var "pieceLen").add (.lit 1))), .var "pieceLen"])).mod
    ((SExpr.lit 2).pow (.var "pieceLen"))).mul
    ((SExpr.lit 2).pow ((SExpr.var "p").mul (.var "pieceLen")))

/-- the body of `runwaySumWord(bits, gSep, pieceLen, runBase, outBase, z)` -/
def runwaySumOBody : SExpr :=
  .app "setReg" [.var "z", .var "runBase", pieceCountE.mul (.var "pieceLen"),
    .sum "p" pieceCountE runwayTermOBody]

def runwaySumOParams : List String := ["bits", "gSep", "pieceLen", "runBase", "outBase", "z"]

/-- ★ `runwaySumWord(bits, gSep, pieceLen, runBase, outBase, z)` under any define table that has
it: every piece sum of the accumulators at `runBase` and the addends at `outBase` -/
theorem runwaySumO_value (de : DefEnv)
    (hsw : de.find? (fun p => p.1 == "runwaySumWord") =
      some ("runwaySumWord", { params := runwaySumOParams, body := runwaySumOBody }))
    (hset : de.find? (fun p => p.1 == "setReg") =
      some ("setReg", { params := ["z", "base", "n", "v"], body := setRegBody }))
    (hget : de.find? (fun p => p.1 == "getReg") =
      some ("getReg", { params := ["z", "base", "n"], body := getRegBody }))
    (hpc : de.find? (fun p => p.1 == "pieceCount") =
      some ("pieceCount", { params := ["bits", "gSep"], body := gePieceCountBody }))
    (hcd : de.find? (fun p => p.1 == "ceilDiv") =
      some ("ceilDiv", { params := ["x", "y"], body := geCeilDivBody }))
    (F : Nat) (c : Ctx) (Be Ge Le Re Oe Ze : SExpr) (bits gSep L rb ob z : Nat)
    (hB : SExpr.evalF de (F + 4) c Be = (bits : ℂ))
    (hG : SExpr.evalF de (F + 4) c Ge = (gSep : ℂ))
    (hL : SExpr.evalF de (F + 4) c Le = (L : ℂ))
    (hR : SExpr.evalF de (F + 4) c Re = (rb : ℂ))
    (hO : SExpr.evalF de (F + 4) c Oe = (ob : ℂ))
    (hZ : SExpr.evalF de (F + 4) c Ze = (z : ℂ)) (hpos : 0 < gSep) :
    SExpr.evalF de (F + 5) c (.app "runwaySumWord" [Be, Ge, Le, Re, Oe, Ze]) =
      (rwSumNO ((bits + gSep - 1) / gSep) L rb ob z : ℂ) := by
  rw [evalF_app_any de (F + 4) c "runwaySumWord" "runwaySumWord" _ _ hsw]
  simp only [List.map_cons, List.map_nil, hB, hG, hL, hR, hO, hZ]
  set c' : Ctx := { c with vars := [("bits", (bits : ℂ)), ("gSep", (gSep : ℂ)),
    ("pieceLen", (L : ℂ)), ("runBase", (rb : ℂ)), ("outBase", (ob : ℂ)), ("z", (z : ℂ))] ++
    c.vars }
  have hb : c'.lookupVar "bits" = (bits : ℂ) := rfl
  have hg : c'.lookupVar "gSep" = (gSep : ℂ) := rfl
  have hl : c'.lookupVar "pieceLen" = (L : ℂ) := rfl
  have hr : c'.lookupVar "runBase" = (rb : ℂ) := rfl
  have ho : c'.lookupVar "outBase" = (ob : ℂ) := rfl
  have hz : c'.lookupVar "z" = (z : ℂ) := rfl
  have pc : SExpr.evalF de (F + 3) c' pieceCountE = (((bits + gSep - 1) / gSep : Nat) : ℂ) :=
    pieceCount_value de hpc hcd (F + 1) c' _ _ bits gSep (valN_var _ _ _ _ _ hb)
      (valN_var _ _ _ _ _ hg) hpos
  have hsum : SExpr.evalF de (F + 3) c' (.sum "p" pieceCountE runwayTermOBody) =
      (rwSumSO L rb ob z ((bits + gSep - 1) / gSep) : ℂ) := by
    refine (evalF_sum_nat de (F + 3) c' "p" pieceCountE _ ((bits + gSep - 1) / gSep)
      (rwTermO L rb ob z) (by rw [pc]; exact toN_cast _) (fun k _ ↦ ?_)).trans rfl
    have vp := fun (s : String) (x : Nat) (hs : (c'.withVar "p" (k : ℂ)).lookupVar s = (x : ℂ))
      (fu : Nat) ↦ valN_var de fu _ s x hs
    have hk : (c'.withVar "p" (k : ℂ)).lookupVar "p" = (k : ℂ) := lk_top _ _ _
    have hl' := lk_ne (k : ℂ) (show "p" ≠ "pieceLen" by decide) hl
    have hr' := lk_ne (k : ℂ) (show "p" ≠ "runBase" by decide) hr
    have ho' := lk_ne (k : ℂ) (show "p" ≠ "outBase" by decide) ho
    have hz' := lk_ne (k : ℂ) (show "p" ≠ "z" by decide) hz
    exact valN_mul _ _ _ _ _ _ _
      (valN_mod _ _ _ _ _ _ _
        (valN_add _ _ _ _ _ _ _
          (getReg_value de hget (F + 2) _ _ _ _ z (rb + k * L) L (vp _ _ hz' _)
            (valN_add _ _ _ _ _ _ _ (vp _ _ hr' _)
              (valN_mul _ _ _ _ _ _ _ (vp _ _ hk _) (vp _ _ hl' _))) (vp _ _ hl' _))
          (getReg_value de hget (F + 2) _ _ _ _ z (ob + k * (L + 1)) L (vp _ _ hz' _)
            (valN_add _ _ _ _ _ _ _ (vp _ _ ho' _)
              (valN_mul _ _ _ _ _ _ _ (vp _ _ hk _)
                (valN_add _ _ _ _ _ _ _ (vp _ _ hl' _) (valN_lit _ _ _ _))))
            (vp _ _ hl' _)))
        (valN_pow _ _ _ _ _ 2 L (valN_lit _ _ _ _) (vp _ _ hl' _)) (Nat.two_pow_pos _))
      (valN_pow _ _ _ _ _ 2 (k * L) (valN_lit _ _ _ _)
        (valN_mul _ _ _ _ _ _ _ (vp _ _ hk _) (vp _ _ hl' _)))
  exact setReg_value de hset (F + 3) c' _ _ _ _ z rb _ _ (valN_var _ _ _ _ _ hz)
    (valN_var _ _ _ _ _ hr) (valN_mul _ _ _ _ _ _ _ pc (valN_var _ _ _ _ _ hl)) hsum

/-! ### Position registers

A segmented register of `n` bits sits on the wires `posWire(posBase, posStride, segLen,
segStride, i)`. `posXor` flips them by a value's bits one wire at a time, as `copyWindow` does;
`posGet` reads them and `posSet` overwrites them. -/

section Pos

/-- wire `i` of a segmented position register -/
def posWireN (pb ps sl ss i : Nat) : Nat := pb + ss * (i / sl) + ps * (i % sl)

/-- flip the position wires by `v`'s low `n` bits -/
def posXorN (pb ps sl ss z v : Nat) : Nat → Nat
  | 0 => z
  | n + 1 => FormalRV.Audit.GidneyEkera2021.SemanticProof.xorBitAtN (posXorN pb ps sl ss z v n)
      (posWireN pb ps sl ss n) (bitN v n)

/-- read the position register -/
def posGetN (pb ps sl ss z n : Nat) : Nat := maskN n 0 1 (fun i ↦ bitN z (posWireN pb ps sl ss i))

/-- overwrite the position register with `v` -/
def posSetN (pb ps sl ss z n v : Nat) : Nat :=
  posXorN pb ps sl ss z (Nat.xor (posGetN pb ps sl ss z n) v) n

/-- the position wires below `n` are distinct -/
def PosInj (pb ps sl ss n : Nat) : Prop :=
  ∀ i j, i < n → j < n → i ≠ j → posWireN pb ps sl ss i ≠ posWireN pb ps sl ss j

theorem testBit_posXorN_off (pb ps sl ss z v : Nat) : ∀ (n q : Nat),
    (∀ i, i < n → q ≠ posWireN pb ps sl ss i) →
      (posXorN pb ps sl ss z v n).testBit q = z.testBit q := by
  intro n
  induction n with
  | zero => intro q _; rfl
  | succ m ih =>
    intro q hq
    show (FormalRV.Audit.GidneyEkera2021.SemanticProof.xorBitAtN (posXorN pb ps sl ss z v m)
      (posWireN pb ps sl ss m) (bitN v m)).testBit q = _
    rw [FormalRV.Audit.GidneyEkera2021.SemanticProof.testBit_xorBitAtN_off _ _ _ _
      (bitN_lt_two v m) (hq m (by omega))]
    exact ih q (fun i hi ↦ hq i (by omega))

theorem testBit_posXorN_at (pb ps sl ss z v : Nat) : ∀ (n i : Nat), PosInj pb ps sl ss n →
    i < n → (posXorN pb ps sl ss z v n).testBit (posWireN pb ps sl ss i) =
      xor (z.testBit (posWireN pb ps sl ss i)) (v.testBit i) := by
  intro n
  induction n with
  | zero => intro i _ hi; omega
  | succ m ih =>
    intro i hinj hi
    show (FormalRV.Audit.GidneyEkera2021.SemanticProof.xorBitAtN (posXorN pb ps sl ss z v m)
      (posWireN pb ps sl ss m) (bitN v m)).testBit (posWireN pb ps sl ss i) = _
    by_cases him : i = m
    · subst him
      rw [FormalRV.Audit.GidneyEkera2021.SemanticProof.testBit_xorBitAtN_at _ _ _
          (bitN_lt_two v i),
        testBit_posXorN_off pb ps sl ss z v i _
          (fun j hj ↦ hinj i j (by omega) (by omega) (by omega)), bitN_eq_one]
    · rw [FormalRV.Audit.GidneyEkera2021.SemanticProof.testBit_xorBitAtN_off _ _ _ _
          (bitN_lt_two v m) (hinj i m (by omega) (by omega) him),
        ih i (fun a b ha hb hab ↦ hinj a b (by omega) (by omega) hab) (by omega)]

theorem testBit_posGetN (pb ps sl ss z n i : Nat) :
    (posGetN pb ps sl ss z n).testBit i =
      (decide (i < n) && z.testBit (posWireN pb ps sl ss i)) := by
  unfold posGetN
  by_cases hi : i < n
  · have h := testBit_maskN_at n 0 1 (fun i ↦ bitN z (posWireN pb ps sl ss i)) (by decide)
      (fun k ↦ bitN_lt_two _ _) i hi
    rw [Nat.zero_add, Nat.one_mul] at h
    rw [h, bitN_eq_one, decide_eq_true hi, Bool.true_and]
  · rw [testBit_maskN_off n 0 1 _ (by decide) (fun k ↦ bitN_lt_two _ _) i
      (fun k hk he ↦ hi (by omega)), decide_eq_false hi, Bool.false_and]

theorem testBit_posSetN_at (pb ps sl ss z n v i : Nat) (hinj : PosInj pb ps sl ss n)
    (hi : i < n) : (posSetN pb ps sl ss z n v).testBit (posWireN pb ps sl ss i) = v.testBit i := by
  unfold posSetN
  rw [testBit_posXorN_at _ _ _ _ _ _ n i hinj hi, testBit_natXor, testBit_posGetN,
    decide_eq_true hi, Bool.true_and]
  cases z.testBit (posWireN pb ps sl ss i) <;> cases v.testBit i <;> rfl

theorem testBit_posSetN_off (pb ps sl ss z n v q : Nat)
    (hq : ∀ i, i < n → q ≠ posWireN pb ps sl ss i) :
    (posSetN pb ps sl ss z n v).testBit q = z.testBit q :=
  testBit_posXorN_off _ _ _ _ _ _ n q hq

theorem posXorN_lt {dim pb ps sl ss z v n : Nat} (hz : z < 2 ^ dim)
    (hw : ∀ i, i < n → posWireN pb ps sl ss i < dim) : posXorN pb ps sl ss z v n < 2 ^ dim :=
  lt_of_bits (fun q hq ↦ by
    rw [testBit_posXorN_off _ _ _ _ _ _ n q (fun i hi he ↦ by have := hw i hi; omega)]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by omega) hq)))

theorem posSetN_lt {dim pb ps sl ss z n v : Nat} (hz : z < 2 ^ dim)
    (hw : ∀ i, i < n → posWireN pb ps sl ss i < dim) : posSetN pb ps sl ss z n v < 2 ^ dim :=
  posXorN_lt hz hw

end Pos

end Words

#verify_clean PairAction.seq
#verify_clean PairAction.range
#verify_clean fullKet_toVec
#verify_clean fullKet_wires
#verify_clean pairAction_of_block
#verify_clean block_of_pairAction
#verify_clean pairAction_of_blockK
#verify_clean pairAction_of_blockR
#verify_clean block_of_pairActionR
#verify_clean PairAction.seqSum
#verify_clean block_of_pairActionK
#verify_clean gate_pairAction
#verify_clean setReg_value
#verify_clean xorReg_value
#verify_clean setRegN_comm
#verify_clean const_add_word
#verify_clean getRegS_value
#verify_clean xorRegS_value
#verify_clean setRegS_value
#verify_clean PairAction.foldList
#verify_clean testBit_getRegSN
#verify_clean rw_fold
#verify_clean runwaySum_value
#verify_clean testBit_posSetN_at
#verify_clean testBit_posXorN_at
#verify_clean regWidth_value

end GEWordContract

/-! ## Measuring rows

A measuring row's `ensures` omits its record wires `R`; after the row they hold a classical
mixture, and the parsed row fixes the state only once they are forgotten. `MargAction` is that
fact on admitted word pairs. A parent sequences such rows on positive states: forgetting the
earlier records commutes with the next row, because the state is supported on the next row's
admitted words (`satCells_of_forgetRest`), where that row's own pair action is known. -/

namespace GEWordContract

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter (cellsProj cellsInd labelOf expand_outerOf
  conj_outerOf_of_scalarAction cellsProj_mul_f_to_vec cellsInd_eq_one_iff
  cellsInd_eq_zero_of_ne_one)
open FormalRV.QParamSpec.CallFrame (satCells)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)
open Matrix
open scoped ComplexOrder

/-- clear the wires of `rs`, head first, as `forgetRest` resets them -/
def clrN (rs : List Nat) (x : Nat) : Nat := rs.foldl (fun y w ↦ setRegN y w 1 0) x

theorem testBit_setRegN_one (x w q : Nat) :
    (setRegN x w 1 0).testBit q = if q = w then false else x.testBit q := by
  rw [testBit_setRegN]
  by_cases h : q = w
  · subst h; rw [if_pos ⟨le_rfl, by omega⟩, if_pos rfl, Nat.zero_testBit]
  · rw [if_neg (by omega), if_neg h]

theorem testBit_clrN : ∀ (rs : List Nat) (x q : Nat),
    (clrN rs x).testBit q = if q ∈ rs then false else x.testBit q
  | [], x, q => by simp [clrN]
  | w :: t, x, q => by
    show (clrN t (setRegN x w 1 0)).testBit q = _
    rw [testBit_clrN t, testBit_setRegN_one]
    by_cases h1 : q ∈ t
    · simp [h1]
    · by_cases h2 : q = w
      · simp [h2]
      · simp [h1, h2]

theorem clrN_lt {dim : Nat} (rs : List Nat) {x : Nat} (hx : x < 2 ^ dim) :
    clrN rs x < 2 ^ dim :=
  lt_of_bits (fun q hq ↦ by
    rw [testBit_clrN]
    split
    · rfl
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hq)))

theorem clrN_eq_self (rs : List Nat) {x : Nat} (h : ∀ w ∈ rs, x.testBit w = false) :
    clrN rs x = x := by
  apply Nat.eq_of_testBit_eq; intro q
  rw [testBit_clrN]
  split
  · next hq => exact (h q hq).symm
  · rfl

/-! ### Forgetting, on basis pairs -/

theorem forgetRest_smul' (dim : Nat) (rs : List Nat) (k : ℂ) (ρ : DensityMat dim) :
    forgetRest dim rs (k • ρ) = k • forgetRest dim rs ρ :=
  c_eval_smul _ _ _

theorem forgetRest_zero (dim : Nat) (rs : List Nat) :
    forgetRest dim rs (0 : DensityMat dim) = 0 := by
  have h := forgetRest_smul' dim rs 0 0
  rwa [zero_smul, zero_smul] at h

theorem forgetRest_sum' {ι : Type} (dim : Nat) (rs : List Nat) (s : Finset ι)
    (f : ι → DensityMat dim) :
    forgetRest dim rs (∑ i ∈ s, f i) = ∑ i ∈ s, forgetRest dim rs (f i) :=
  c_eval_finset_sum _ _ _

theorem c_eval_zero' {dim : Nat} (C : BaseCom dim) : c_eval C (0 : DensityMat dim) = 0 := by
  have h := c_eval_smul C 0 (0 : DensityMat dim)
  rwa [zero_smul, zero_smul] at h

/-- the word pair as the framework's basis pair -/
theorem word_outer (dim x x' : Nat) :
    word dim x * (word dim x')ᴴ = outerOf dim (Nat.testBit x) (Nat.testBit x') := rfl

/-- ★ one reset on a pair of words -/
theorem resetAt_word_pair (dim w : Nat) (hw : w < dim) (x x' : Nat) :
    c_eval (resetAt dim w) (word dim x * (word dim x')ᴴ) =
      (if x.testBit w = x'.testBit w then (1 : ℂ) else 0) •
        (word dim (setRegN x w 1 0) * (word dim (setRegN x' w 1 0))ᴴ) := by
  have hflip : ∀ y : Nat, (if y.testBit w then update (Nat.testBit y) w (!y.testBit w)
      else Nat.testBit y) = Nat.testBit (setRegN y w 1 0) := by
    intro y
    funext q
    rw [testBit_setRegN_one]
    by_cases hy : y.testBit w
    · rw [if_pos hy]
      by_cases hq : q = w
      · subst hq; simp [update, hy]
      · simp [update, hq]
    · rw [if_neg hy]
      by_cases hq : q = w
      · subst hq; simp only [if_true]; simpa using hy
      · rw [if_neg hq]
  show c_eval (writeCell dim w w) (outerOf dim (Nat.testBit x) (Nat.testBit x')) = _
  rw [writeCell_pair_channel dim w w hw hw, hflip x, hflip x']
  rfl

/-- ★ forgetting a list of wires on a pair of words -/
theorem forgetRest_word_pair (dim : Nat) : ∀ (rs : List Nat), (∀ w ∈ rs, w < dim) →
    ∀ x x' : Nat, forgetRest dim rs (word dim x * (word dim x')ᴴ) =
      (if ∀ w ∈ rs, x.testBit w = x'.testBit w then (1 : ℂ) else 0) •
        (word dim (clrN rs x) * (word dim (clrN rs x'))ᴴ)
  | [], _, x, x' => by
    rw [if_pos (fun w hw ↦ absurd hw List.not_mem_nil), one_smul]
    rfl
  | w :: t, h, x, x' => by
    rw [forgetRest_cons, resetAt_word_pair dim w (h w List.mem_cons_self), forgetRest_smul',
      forgetRest_word_pair dim t (fun v hv ↦ h v (List.mem_cons_of_mem _ hv)), smul_smul]
    show _ = _ • (word dim (clrN t (setRegN x w 1 0)) * (word dim (clrN t (setRegN x' w 1 0)))ᴴ)
    congr 1
    by_cases hw : x.testBit w = x'.testBit w
    · have hiff : (∀ v ∈ t, (setRegN x w 1 0).testBit v = (setRegN x' w 1 0).testBit v) ↔
          (∀ v ∈ w :: t, x.testBit v = x'.testBit v) := by
        constructor
        · intro ht v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact hw
          · have := ht v hv
            rw [testBit_setRegN_one, testBit_setRegN_one] at this
            by_cases hvw : v = w
            · subst hvw; exact hw
            · rwa [if_neg hvw, if_neg hvw] at this
        · intro ht v hv
          rw [testBit_setRegN_one, testBit_setRegN_one]
          split
          · rfl
          · exact ht v (List.mem_cons_of_mem _ hv)
      rw [if_pos hw, one_mul]
      by_cases hall : ∀ v ∈ w :: t, x.testBit v = x'.testBit v
      · rw [if_pos (hiff.mpr hall), if_pos hall]
      · rw [if_neg (fun h' ↦ hall (hiff.mp h')), if_neg hall]
    · rw [if_neg hw, zero_mul, if_neg (fun h' ↦ hw (h' w List.mem_cons_self))]

theorem forgetRest_word_pair_clean (dim : Nat) (rs : List Nat) (hrs : ∀ w ∈ rs, w < dim)
    {x x' : Nat} (hx : ∀ w ∈ rs, x.testBit w = false) (hx' : ∀ w ∈ rs, x'.testBit w = false) :
    forgetRest dim rs (word dim x * (word dim x')ᴴ) = word dim x * (word dim x')ᴴ := by
  rw [forgetRest_word_pair dim rs hrs, if_pos (fun w hw ↦ by rw [hx w hw, hx' w hw]), one_smul,
    clrN_eq_self rs hx, clrN_eq_self rs hx']

/-! ### Order of forgetting -/

theorem resetAt_forgetRest_comm (dim w : Nat) : ∀ (ys : List Nat) (ρ : DensityMat dim),
    c_eval (resetAt dim w) (forgetRest dim ys ρ) =
      forgetRest dim ys (c_eval (resetAt dim w) ρ)
  | [], _ => rfl
  | y :: t, ρ => by
    rw [forgetRest_cons, forgetRest_cons, resetAt_forgetRest_comm dim w t, resetAt_comm]

theorem forgetRest_comm (dim : Nat) : ∀ (xs ys : List Nat) (ρ : DensityMat dim),
    forgetRest dim xs (forgetRest dim ys ρ) = forgetRest dim ys (forgetRest dim xs ρ)
  | [], _, _ => rfl
  | x :: t, ys, ρ => by
    rw [forgetRest_cons, forgetRest_cons, resetAt_forgetRest_comm, forgetRest_comm dim t]

theorem forgetRest_perm (dim : Nat) {xs ys : List Nat} (h : xs.Perm ys) (ρ : DensityMat dim) :
    forgetRest dim xs ρ = forgetRest dim ys ρ := by
  induction h generalizing ρ with
  | nil => rfl
  | cons x _ ih => rw [forgetRest_cons, forgetRest_cons, ih]
  | swap x y l => rw [forgetRest_cons, forgetRest_cons, forgetRest_cons, forgetRest_cons,
      resetAt_comm]
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

/-! ### The contract -/

/-- the cells a word meets -/
def Cells (L : List (Nat × Bool)) (x : Nat) : Prop := ∀ p ∈ L, x.testBit p.1 = p.2

/-- ★ The action of a measuring command on admitted word pairs, once its record wires `R` are
forgotten. -/
def MargAction {dim : Nat} (C : BaseCom dim) (inp : Nat → Nat) (R : List Nat)
    (out : Nat → Nat) : Prop :=
  ∀ z z', z < 2 ^ dim → z' < 2 ^ dim →
    forgetRest dim R (c_eval C (word dim (inp z) * (word dim (inp z'))ᴴ)) =
      forgetRest dim R (word dim (out z) * (word dim (out z'))ᴴ)

/-- a pair action is a measuring action with no records -/
theorem MargAction.of_pair {dim : Nat} {C : BaseCom dim} {inp g : Nat → Nat}
    (h : PairAction C inp (fun z ↦ word dim (g z))) : MargAction C inp [] g :=
  fun z z' hz hz' ↦ h z z' hz hz'

theorem c_eval_posSemidef {dim : Nat} (C : BaseCom dim) {ρ : DensityMat dim}
    (hρ : ρ.PosSemidef) : (c_eval C ρ).PosSemidef := by
  rw [c_eval_eq_krausApply]
  exact krausApply_posSemidef _ hρ

/-! ### Supports on admitted word sets

The next row may admit words no cell list describes: a band fixed by another band, or a bit equal
to a parity. The support step needs only a diagonal projector onto the admitted words that commutes
with the `X` and projector pads on each forgotten wire, which holds when the set ignores those
wires. -/

theorem word_testBit_ne {dim x y : Nat} (hx : x < 2 ^ dim) (hy : y < 2 ^ dim) (hne : x ≠ y) :
    ∃ q, q < dim ∧ x.testBit q ≠ y.testBit q := by
  by_contra h
  push_neg at h
  apply hne
  apply Nat.eq_of_testBit_eq
  intro q
  by_cases hq : q < dim
  · exact h q hq
  · have hp : 2 ^ dim ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

/-- the machine words below `2^dim` are orthonormal -/
theorem word_inner (dim : Nat) {x y : Nat} (hx : x < 2 ^ dim) (hy : y < 2 ^ dim) :
    (word dim x)ᴴ * word dim y = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst h
    rw [if_pos rfl]
    ext i j
    fin_cases i; fin_cases j
    rw [Matrix.mul_apply, Finset.sum_eq_single
      (⟨funbool_to_nat dim (Nat.testBit x), funbool_to_nat_lt dim _⟩ : Fin (2 ^ dim))]
    · simp [word, Matrix.conjTranspose_apply, f_to_vec_apply]
    · intro b _ hb
      have : b.val ≠ funbool_to_nat dim (Nat.testBit x) := fun h' ↦ hb (Fin.ext h')
      simp [word, Matrix.conjTranspose_apply, f_to_vec_apply, this]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [if_neg h]
    obtain ⟨q, hq, hb⟩ := word_testBit_ne hx hy h
    have hidx : funbool_to_nat dim (Nat.testBit x) ≠ funbool_to_nat dim (Nat.testBit y) := by
      intro he
      apply hb
      have h2 := congrArg (fun n ↦ n.testBit (dim - 1 - q)) he
      simp only at h2
      rw [FormalRV.Framework.funbool_to_nat_testBit dim _ _ (by omega),
        FormalRV.Framework.funbool_to_nat_testBit dim _ _ (by omega),
        show dim - 1 - (dim - 1 - q) = q by omega] at h2
      exact h2
    ext i j
    fin_cases i; fin_cases j
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero (fun b _ ↦ ?_)
    simp only [word, Matrix.conjTranspose_apply, f_to_vec_apply]
    by_cases hx' : b.val = funbool_to_nat dim (Nat.testBit x)
    · have hy' : ¬ (b.val = funbool_to_nat dim (Nat.testBit y)) := by rw [hx']; exact hidx
      simp [hy']
    · simp [hx']

open Classical in
/-- ★ the projector onto the admitted machine words -/
noncomputable def setProj (dim : Nat) (adm : Nat → Prop) : Square dim :=
  ∑ x ∈ (Finset.range (2 ^ dim)).filter adm, word dim x * (word dim x)ᴴ

open Classical in
theorem setProj_word (dim : Nat) (adm : Nat → Prop) {y : Nat} (hy : y < 2 ^ dim) :
    setProj dim adm * word dim y = (if adm y then (1 : ℂ) else 0) • word dim y := by
  unfold setProj
  rw [Matrix.sum_mul]
  have hterm : ∀ x ∈ (Finset.range (2 ^ dim)).filter adm,
      word dim x * (word dim x)ᴴ * word dim y = if x = y then word dim y else 0 := by
    intro x hx
    rw [Matrix.mul_assoc, word_inner dim (Finset.mem_range.mp (Finset.mem_filter.mp hx).1) hy]
    split_ifs with h
    · subst h; rw [Matrix.mul_one]
    · rw [Matrix.mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases h : adm y
  · rw [if_pos (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy, h⟩), if_pos h, one_smul]
  · rw [if_neg (fun hm ↦ h (Finset.mem_filter.mp hm).2), if_neg h, zero_smul]

open Classical in
theorem setProj_f (dim : Nat) (adm : Nat → Prop) (f : Nat → Bool) :
    setProj dim adm * f_to_vec dim f =
      (if adm (bitWord f dim) then (1 : ℂ) else 0) • f_to_vec dim f := by
  have hc : f_to_vec dim f = word dim (bitWord f dim) :=
    FormalRV.Audit.GidneyEkera2021.HoareIQFTFamily.f_to_vec_congr_below dim _ _
      (fun q hq ↦ (testBit_bitWord f dim q hq).symm)
  rw [hc, setProj_word dim adm (bitWord_lt f dim)]

theorem setProj_conjTranspose (dim : Nat) (adm : Nat → Prop) :
    (setProj dim adm)ᴴ = setProj dim adm := by
  unfold setProj
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

theorem setProj_mul_self (dim : Nat) (adm : Nat → Prop) :
    setProj dim adm * setProj dim adm = setProj dim adm := by
  apply FormalRV.SQIRPort.matrix_eq_of_f_to_vec_action
  intro f
  rw [Matrix.mul_assoc, setProj_f, Matrix.mul_smul, setProj_f, smul_smul]
  congr 1
  split_ifs <;> simp

theorem setProj_proj_comm (dim : Nat) (adm : Nat → Prop) {w : Nat} (hw : w < dim) (b : Bool) :
    setProj dim adm * BaseUCom.proj w dim b = BaseUCom.proj w dim b * setProj dim adm := by
  apply FormalRV.SQIRPort.matrix_eq_of_f_to_vec_action
  intro f
  rw [Matrix.mul_assoc, f_to_vec_proj dim w hw b f, Matrix.mul_smul, setProj_f,
    Matrix.mul_assoc, setProj_f, Matrix.mul_smul, f_to_vec_proj dim w hw b f, smul_smul,
    smul_smul, mul_comm]

/-- `adm` ignores bit `w` -/
def SetFrame (adm : Nat → Prop) (w : Nat) : Prop :=
  ∀ x y, (∀ q, q ≠ w → x.testBit q = y.testBit q) → (adm x ↔ adm y)

theorem SetFrame.cells {L : List (Nat × Bool)} {w : Nat} (h : ∀ p ∈ L, p.1 ≠ w) :
    SetFrame (Cells L) w := by
  intro x y hxy
  constructor
  · intro hx p hp; rw [← hxy p.1 (h p hp)]; exact hx p hp
  · intro hy p hp; rw [hxy p.1 (h p hp)]; exact hy p hp

theorem SetFrame.clrN_adm {adm : Nat → Prop} : ∀ (B : List Nat), (∀ w ∈ B, SetFrame adm w) →
    ∀ x, adm x → adm (clrN B x)
  | [], _, _, hx => hx
  | w :: t, h, x, hx => by
    show adm (clrN t (setRegN x w 1 0))
    apply SetFrame.clrN_adm t (fun v hv ↦ h v (List.mem_cons_of_mem _ hv))
    exact (h w List.mem_cons_self x _ (fun q hq ↦ by rw [testBit_setRegN_one, if_neg hq])).mp hx

theorem setProj_X_comm (dim : Nat) (adm : Nat → Prop) {w : Nat} (hw : w < dim)
    (hs : SetFrame adm w) :
    setProj dim adm * pad_u dim w σx = pad_u dim w σx * setProj dim adm := by
  apply FormalRV.SQIRPort.matrix_eq_of_f_to_vec_action
  intro f
  rw [Matrix.mul_assoc, pad_u_σx_on_f_to_vec dim w hw f, setProj_f, Matrix.mul_assoc, setProj_f,
    Matrix.mul_smul, pad_u_σx_on_f_to_vec dim w hw f]
  have hiff : adm (bitWord (update f w (!f w)) dim) ↔ adm (bitWord f dim) :=
    hs _ _ (fun q hq ↦ by
      by_cases hqd : q < dim
      · rw [testBit_bitWord _ dim q hqd, testBit_bitWord _ dim q hqd, update_neq _ _ _ _ hq]
      · rw [testBit_bitWord_high _ dim q (by omega), testBit_bitWord_high _ dim q (by omega)])
  by_cases h : adm (bitWord f dim)
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' ↦ h (hiff.mp h')), if_neg h]

theorem c_eval_resetAt_shape' (dim w : Nat) (ρ : DensityMat dim) :
    c_eval (resetAt dim w) ρ
      = pad_u dim w σx * (BaseUCom.proj w dim true * ρ * (BaseUCom.proj w dim true)ᴴ)
          * (pad_u dim w σx)ᴴ
        + BaseUCom.proj w dim false * ρ * (BaseUCom.proj w dim false)ᴴ := by
  show uc_eval (BaseUCom.X w : BaseUCom dim)
        * (BaseUCom.proj w dim true * ρ * (BaseUCom.proj w dim true)ᴴ)
        * (uc_eval (BaseUCom.X w : BaseUCom dim))ᴴ
      + BaseUCom.proj w dim false * ρ * (BaseUCom.proj w dim false)ᴴ = _
  rw [FormalRV.Examples.Lookup.ListDriver.uc_eval_X_eq]

theorem trace_mul_pad_conj_herm {dim w : Nat} {P : Square dim} (N : Matrix (Fin 2) (Fin 2) ℂ)
    (hN : Nᴴ = N) (hP : P * pad_u dim w N = pad_u dim w N * P) (σ : DensityMat dim) :
    Matrix.trace (P * (pad_u dim w N * σ * (pad_u dim w N)ᴴ))
      = Matrix.trace (P * (pad_u dim w (Nᴴ * N) * σ)) := by
  calc Matrix.trace (P * (pad_u dim w N * σ * (pad_u dim w N)ᴴ))
      = Matrix.trace ((P * pad_u dim w N * σ) * (pad_u dim w N)ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((pad_u dim w N)ᴴ * (P * pad_u dim w N * σ)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (((pad_u dim w Nᴴ * P) * pad_u dim w N) * σ) := by
        rw [pad_u_conjTranspose]; simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((P * (pad_u dim w Nᴴ * pad_u dim w N)) * σ) := by
        rw [hN, ← hP]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [pad_u_mul_pad_u, Matrix.mul_assoc]

theorem trace_mul_resetAt_eq_set {dim w : Nat} (P : Square dim) (hw : w < dim)
    (hX : P * pad_u dim w σx = pad_u dim w σx * P)
    (hb : ∀ b : Bool, P * BaseUCom.proj w dim b = BaseUCom.proj w dim b * P)
    (ρ : DensityMat dim) :
    Matrix.trace (P * c_eval (resetAt dim w) ρ) = Matrix.trace (P * ρ) := by
  rw [c_eval_resetAt_shape', Matrix.mul_add, Matrix.trace_add,
    trace_mul_pad_conj_herm σx FormalRV.Examples.Lookup.ListDriver.σx_conjTranspose hX,
    FormalRV.Examples.Lookup.ListDriver.σx_conjTranspose, σx_mul_σx, pad_u_id hw,
    Matrix.one_mul]
  change Matrix.trace (P * (pad_u dim w (BaseUCom.bool_to_matrix true) * ρ
      * (pad_u dim w (BaseUCom.bool_to_matrix true))ᴴ))
    + Matrix.trace (P * (pad_u dim w (BaseUCom.bool_to_matrix false) * ρ
      * (pad_u dim w (BaseUCom.bool_to_matrix false))ᴴ)) = _
  rw [trace_mul_pad_conj_herm _ (BaseUCom.bool_to_matrix_conjTranspose true) (hb true),
    trace_mul_pad_conj_herm _ (BaseUCom.bool_to_matrix_conjTranspose false) (hb false),
    BaseUCom.bool_to_matrix_conjTranspose, BaseUCom.bool_to_matrix_conjTranspose,
    BaseUCom.bool_to_matrix_true, BaseUCom.bool_to_matrix_false, proj1_mul_proj1,
    proj0_mul_proj0, ← Matrix.trace_add, ← Matrix.mul_add, ← Matrix.add_mul, ← pad_u_add,
    add_comm proj1 proj0, proj0_add_proj1_eq_id, pad_u_id hw, Matrix.one_mul]

theorem trace_mul_forgetRest_eq_set {dim : Nat} (P : Square dim) (rs : List Nat)
    (hw : ∀ w ∈ rs, w < dim) (hX : ∀ w ∈ rs, P * pad_u dim w σx = pad_u dim w σx * P)
    (hb : ∀ w ∈ rs, ∀ b : Bool, P * BaseUCom.proj w dim b = BaseUCom.proj w dim b * P)
    (ρ : DensityMat dim) :
    Matrix.trace (P * forgetRest dim rs ρ) = Matrix.trace (P * ρ) := by
  induction rs generalizing ρ with
  | nil => rfl
  | cons w t ih =>
    rw [forgetRest_cons, ih (fun v hv ↦ hw v (List.mem_cons_of_mem _ hv))
      (fun v hv ↦ hX v (List.mem_cons_of_mem _ hv)) (fun v hv ↦ hb v (List.mem_cons_of_mem _ hv)),
      trace_mul_resetAt_eq_set P (hw w List.mem_cons_self) (hX w List.mem_cons_self)
        (hb w List.mem_cons_self)]

/-- ★★ **Support on an admitted word set transports back through forgetting**, for a positive
state, when the set ignores every forgotten wire. -/
theorem setSupport_of_forgetRest {dim : Nat} (adm : Nat → Prop) (rs : List Nat)
    (hw : ∀ w ∈ rs, w < dim) (hs : ∀ w ∈ rs, SetFrame adm w) (ρ : DensityMat dim)
    (hρ : ρ.PosSemidef)
    (h : setProj dim adm * forgetRest dim rs ρ * (setProj dim adm)ᴴ = forgetRest dim rs ρ) :
    setProj dim adm * ρ * (setProj dim adm)ᴴ = ρ := by
  have hPH : (setProj dim adm)ᴴ = setProj dim adm := setProj_conjTranspose dim adm
  have hPP : setProj dim adm * setProj dim adm = setProj dim adm := setProj_mul_self dim adm
  set Q : Square dim := 1 - setProj dim adm with hQ
  have hQH : Qᴴ = Q := by
    rw [hQ, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPH]
  have hQQ : Q * Q = Q := by
    rw [hQ, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self,
      sub_zero]
  have hQX : ∀ w ∈ rs, Q * pad_u dim w σx = pad_u dim w σx * Q := fun w hw' ↦ by
    rw [hQ, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      setProj_X_comm dim adm (hw w hw') (hs w hw')]
  have hQb : ∀ w ∈ rs, ∀ b : Bool, Q * BaseUCom.proj w dim b = BaseUCom.proj w dim b * Q :=
    fun w hw' b ↦ by
      rw [hQ, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        setProj_proj_comm dim adm (hw w hw') b]
  have hPF : setProj dim adm * forgetRest dim rs ρ = forgetRest dim rs ρ := by
    calc setProj dim adm * forgetRest dim rs ρ
        = setProj dim adm * (setProj dim adm * forgetRest dim rs ρ * (setProj dim adm)ᴴ) := by
          rw [h]
      _ = (setProj dim adm * setProj dim adm) * forgetRest dim rs ρ * (setProj dim adm)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = forgetRest dim rs ρ := by rw [hPP, h]
  have htr : Matrix.trace (Q * ρ) = 0 := by
    rw [← trace_mul_forgetRest_eq_set Q rs hw hQX hQb ρ, hQ, Matrix.sub_mul, Matrix.one_mul, hPF,
      sub_self, Matrix.trace_zero]
  have hS : (Q * ρ * Qᴴ).PosSemidef := hρ.mul_mul_conjTranspose_same Q
  have htrS : (Q * ρ * Qᴴ).trace = 0 := by
    rw [hQH, Matrix.trace_mul_cycle, hQQ, htr]
  have hS0 : Q * ρ * Q = 0 := by
    have h0 := hS.trace_eq_zero_iff.mp htrS
    rwa [hQH] at h0
  have hvec : ∀ x : Fin (2 ^ dim) → ℂ, (ρ * Q) *ᵥ x = 0 := by
    intro x
    rw [← Matrix.mulVec_mulVec]
    apply (hρ.dotProduct_mulVec_zero_iff (Q *ᵥ x)).mp
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hQH, hS0, Matrix.vecMul_zero,
      zero_dotProduct]
  have hρQ : ρ * Q = 0 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, hvec x, Matrix.zero_mulVec]
  have hρP : ρ * setProj dim adm = ρ := by
    have : ρ * (1 - setProj dim adm) = 0 := hρQ
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at this
    exact this.symm
  have hρH : ρᴴ = ρ := hρ.1
  have hPρ : setProj dim adm * ρ = ρ := by
    have h2 := congrArg Matrix.conjTranspose hρP
    rwa [Matrix.conjTranspose_mul, hρH, hPH] at h2
  exact stabilises_of_support (setProj dim adm) ρ hPH hρH hPρ

theorem setProj_wordKet {dim : Nat} (adm : Nat → Prop) (u : Nat → Nat) (β : Nat → ℂ)
    (hu : ∀ z, z < 2 ^ dim → u z < 2 ^ dim ∧ adm (u z)) :
    setProj dim adm * (wordKet dim u β * (wordKet dim u β)ᴴ) * (setProj dim adm)ᴴ =
      wordKet dim u β * (wordKet dim u β)ᴴ := by
  classical
  have hP : setProj dim adm * wordKet dim u β = wordKet dim u β := by
    show setProj dim adm * ∑ z ∈ Finset.range (2 ^ dim), β z • word dim (u z) =
      ∑ z ∈ Finset.range (2 ^ dim), β z • word dim (u z)
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl (fun z hz ↦ ?_)
    have h := hu z (Finset.mem_range.mp hz)
    rw [Matrix.mul_smul, setProj_word dim adm h.1, if_pos h.2, one_smul]
  rw [← Matrix.mul_assoc, hP, Matrix.mul_assoc, ← Matrix.conjTranspose_mul, hP]

open Classical in
/-- a state fixed by the admitted-set projector is a combination of admitted basis pairs -/
theorem expand_set {dim : Nat} (adm : Nat → Prop) (ρ : DensityMat dim)
    (hs : setProj dim adm * ρ * (setProj dim adm)ᴴ = ρ) :
    ρ = ∑ i, ∑ j, (ρ i j * ((if adm (bitWord (labelOf dim i) dim) then (1 : ℂ) else 0) *
      star (if adm (bitWord (labelOf dim j) dim) then (1 : ℂ) else 0))) •
      outerOf dim (labelOf dim i) (labelOf dim j) := by
  calc ρ = setProj dim adm * ρ * (setProj dim adm)ᴴ := hs.symm
    _ = setProj dim adm * (∑ i, ∑ j, ρ i j • outerOf dim (labelOf dim i) (labelOf dim j)) *
          (setProj dim adm)ᴴ := by rw [← expand_outerOf dim ρ]
    _ = _ := by
      simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        conj_outerOf_of_scalarAction dim _ _ (setProj_f dim adm), smul_smul]

/-- the basis pair of two labels, as a pair of words -/
theorem outer_label_word (dim : Nat) (f g : Nat → Bool) :
    outerOf dim f g = word dim (bitWord f dim) * (word dim (bitWord g dim))ᴴ := by
  have hc : ∀ h : Nat → Bool, f_to_vec dim h = word dim (bitWord h dim) := fun h ↦
    FormalRV.Audit.GidneyEkera2021.HoareIQFTFamily.f_to_vec_congr_below dim _ _
      (fun q hq ↦ (testBit_bitWord h dim q hq).symm)
  show f_to_vec dim f * (f_to_vec dim g)ᴴ = _
  rw [hc f, hc g]

/-- ★ on one admitted pair, forgetting earlier wires `B` commutes with the row -/
theorem MargAction.forget_pair {dim : Nat} {C : BaseCom dim} {inp g : Nat → Nat}
    {R : List Nat} (hC : MargAction C inp R g) (B : List Nat) (hB : ∀ w ∈ B, w < dim)
    (adm : Nat → Prop) (hsB : ∀ w ∈ B, SetFrame adm w)
    (hinp : ∀ x, x < 2 ^ dim → adm x → inp x = x)
    (hgB : ∀ x, x < 2 ^ dim → adm x → ∀ w ∈ B, (g x).testBit w = x.testBit w)
    (hgclr : ∀ x, x < 2 ^ dim → adm x → g (clrN B x) = clrN B (g x))
    {x x' : Nat} (hx : x < 2 ^ dim) (hx' : x' < 2 ^ dim) (ha : adm x) (ha' : adm x') :
    forgetRest dim B (forgetRest dim R (c_eval C (word dim x * (word dim x')ᴴ))) =
      forgetRest dim R (c_eval C (forgetRest dim B (word dim x * (word dim x')ᴴ))) := by
  have hcl : ∀ y, adm y → adm (clrN B y) := SetFrame.clrN_adm B hsB
  have h1 := hC x x' hx hx'
  rw [hinp x hx ha, hinp x' hx' ha'] at h1
  have h2 := hC (clrN B x) (clrN B x') (clrN_lt B hx) (clrN_lt B hx')
  rw [hinp _ (clrN_lt B hx) (hcl x ha), hinp _ (clrN_lt B hx') (hcl x' ha'),
    hgclr x hx ha, hgclr x' hx' ha'] at h2
  rw [h1, forgetRest_comm, forgetRest_word_pair dim B hB, forgetRest_word_pair dim B hB,
    c_eval_smul, forgetRest_smul', forgetRest_smul', h2]
  congr 1
  by_cases hall : ∀ w ∈ B, x.testBit w = x'.testBit w
  · have hg' : ∀ w ∈ B, (g x).testBit w = (g x').testBit w := fun w hw ↦ by
      rw [hgB x hx ha w hw, hgB x' hx' ha' w hw]; exact hall w hw
    rw [if_pos hall, if_pos hg']
  · rw [if_neg hall, if_neg (fun h' ↦ hall (fun w hw ↦ by
      rw [← hgB x hx ha w hw, ← hgB x' hx' ha' w hw]; exact h' w hw))]

open Classical in
/-- ★★ On a positive state whose retained part is supported on the row's admitted words,
forgetting the earlier wires `B` commutes with the row. -/
theorem MargAction.forget_comm {dim : Nat} {C : BaseCom dim} {inp g : Nat → Nat}
    {R : List Nat} (hC : MargAction C inp R g) (B : List Nat) (hB : ∀ w ∈ B, w < dim)
    (adm : Nat → Prop) (hsB : ∀ w ∈ B, SetFrame adm w)
    (hinp : ∀ x, x < 2 ^ dim → adm x → inp x = x)
    (hgB : ∀ x, x < 2 ^ dim → adm x → ∀ w ∈ B, (g x).testBit w = x.testBit w)
    (hgclr : ∀ x, x < 2 ^ dim → adm x → g (clrN B x) = clrN B (g x))
    (ρ : DensityMat dim) (hρ : ρ.PosSemidef)
    (hsat : setProj dim adm * forgetRest dim B ρ * (setProj dim adm)ᴴ = forgetRest dim B ρ) :
    forgetRest dim B (forgetRest dim R (c_eval C ρ)) =
      forgetRest dim R (c_eval C (forgetRest dim B ρ)) := by
  have hs := setSupport_of_forgetRest adm B hB hsB ρ hρ hsat
  rw [expand_set adm ρ hs]
  simp only [forgetRest_sum', c_eval_finset_sum, forgetRest_smul', c_eval_smul]
  refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ ?_))
  by_cases hij : adm (bitWord (labelOf dim i) dim) ∧ adm (bitWord (labelOf dim j) dim)
  · congr 1
    rw [outer_label_word]
    exact hC.forget_pair B hB adm hsB hinp hgB hgclr (bitWord_lt _ dim) (bitWord_lt _ dim)
      hij.1 hij.2
  · have h0 : (if adm (bitWord (labelOf dim i) dim) then (1 : ℂ) else 0) *
        star (if adm (bitWord (labelOf dim j) dim) then (1 : ℂ) else 0) = 0 := by
      rcases not_and_or.mp hij with h | h
      · rw [if_neg h, zero_mul]
      · rw [if_neg h, star_zero, mul_zero]
    rw [h0, mul_zero, zero_smul, zero_smul]

/-- the retained state of a superposition of words, through a row's pair marginals -/
theorem MargAction.on_wordKet {dim : Nat} {C : BaseCom dim} {inp g : Nat → Nat}
    {R : List Nat} (hC : MargAction C inp R g) (hR : ∀ w ∈ R, w < dim)
    (u : Nat → Nat) (β : Nat → ℂ) (hu : ∀ z, z < 2 ^ dim → u z < 2 ^ dim ∧ inp (u z) = u z)
    (hgR : ∀ z, z < 2 ^ dim → ∀ w ∈ R, (g (u z)).testBit w = false) :
    forgetRest dim R (c_eval C (wordKet dim u β * (wordKet dim u β)ᴴ)) =
      wordKet dim (fun z ↦ g (u z)) β * (wordKet dim (fun z ↦ g (u z)) β)ᴴ := by
  show forgetRest dim R (c_eval C ((∑ z ∈ Finset.range (2 ^ dim), β z • word dim (u z)) *
      (∑ z ∈ Finset.range (2 ^ dim), β z • word dim (u z))ᴴ)) =
    (∑ z ∈ Finset.range (2 ^ dim), β z • word dim (g (u z))) *
      (∑ z ∈ Finset.range (2 ^ dim), β z • word dim (g (u z)))ᴴ
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, c_eval_finset_sum, c_eval_smul,
    forgetRest_sum', forgetRest_smul']
  refine Finset.sum_congr rfl (fun z hz ↦ ?_)
  congr 1
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  congr 1
  have hz0 := hu z (Finset.mem_range.mp hz)
  have hx0 := hu x (Finset.mem_range.mp hx)
  have h := hC (u x) (u z) hx0.1 hz0.1
  rw [hx0.2, hz0.2] at h
  rw [h, forgetRest_word_pair_clean dim R hR (hgR x (Finset.mem_range.mp hx))
    (hgR z (Finset.mem_range.mp hz))]

/-- ★★ **The sequencing step.** A positive state whose retained part (earlier records `B`
forgotten) is a superposition of the row's admitted words; after the row, forgetting `R` and
`B` leaves the superposition of the row's output words. The admitted set ignores `B`. -/
theorem MargAction.afterS {dim : Nat} {C : BaseCom dim} {inp g : Nat → Nat} {R B : List Nat}
    (adm : Nat → Prop) (hC : MargAction C inp R g)
    (hR : ∀ w ∈ R, w < dim) (hB : ∀ w ∈ B, w < dim) (hsB : ∀ w ∈ B, SetFrame adm w)
    (hinp : ∀ x, x < 2 ^ dim → adm x → inp x = x)
    (hgB : ∀ x, x < 2 ^ dim → adm x → ∀ w ∈ B, (g x).testBit w = x.testBit w)
    (hgclr : ∀ x, x < 2 ^ dim → adm x → g (clrN B x) = clrN B (g x))
    (hgR : ∀ x, x < 2 ^ dim → adm x → ∀ w ∈ R, (g x).testBit w = false)
    (ρ : DensityMat dim) (hρ : ρ.PosSemidef) (β : Nat → ℂ) (u : Nat → Nat)
    (hu : ∀ z, z < 2 ^ dim → u z < 2 ^ dim ∧ adm (u z))
    (hret : forgetRest dim B ρ = wordKet dim u β * (wordKet dim u β)ᴴ) :
    forgetRest dim (R ++ B) (c_eval C ρ) =
      wordKet dim (fun z ↦ g (u z)) β * (wordKet dim (fun z ↦ g (u z)) β)ᴴ := by
  have hsat : setProj dim adm * forgetRest dim B ρ * (setProj dim adm)ᴴ =
      forgetRest dim B ρ := by
    rw [hret]; exact setProj_wordKet adm u β hu
  rw [forgetRest_append, hC.forget_comm B hB adm hsB hinp hgB hgclr ρ hρ hsat, hret]
  exact hC.on_wordKet hR u β (fun z hz ↦ ⟨(hu z hz).1, hinp _ (hu z hz).1 (hu z hz).2⟩)
    (fun z hz ↦ hgR _ (hu z hz).1 (hu z hz).2)

/-- the sequencing step for a row whose admitted words are a cell list -/
theorem MargAction.after {dim : Nat} {C : BaseCom dim} {inp g : Nat → Nat} {R B : List Nat}
    {L : List (Nat × Bool)} (hC : MargAction C inp R g)
    (hR : ∀ w ∈ R, w < dim) (hB : ∀ w ∈ B, w < dim) (_hL : ∀ p ∈ L, p.1 < dim)
    (hLB : ∀ p ∈ L, ∀ w ∈ B, p.1 ≠ w)
    (hinp : ∀ x, x < 2 ^ dim → Cells L x → inp x = x)
    (hgB : ∀ x, x < 2 ^ dim → Cells L x → ∀ w ∈ B, (g x).testBit w = x.testBit w)
    (hgclr : ∀ x, x < 2 ^ dim → Cells L x → g (clrN B x) = clrN B (g x))
    (hgR : ∀ x, x < 2 ^ dim → Cells L x → ∀ w ∈ R, (g x).testBit w = false)
    (ρ : DensityMat dim) (hρ : ρ.PosSemidef) (β : Nat → ℂ) (u : Nat → Nat)
    (hu : ∀ z, z < 2 ^ dim → u z < 2 ^ dim ∧ Cells L (u z))
    (hret : forgetRest dim B ρ = wordKet dim u β * (wordKet dim u β)ᴴ) :
    forgetRest dim (R ++ B) (c_eval C ρ) =
      wordKet dim (fun z ↦ g (u z)) β * (wordKet dim (fun z ↦ g (u z)) β)ᴴ :=
  hC.afterS (Cells L) hR hB (fun w hw ↦ SetFrame.cells (fun p hp ↦ hLB p hp w hw)) hinp hgB
    hgclr hgR ρ hρ β u hu hret

/-! ### Parsed measuring columns -/

/-- ★ the parsed column `Σ z < 2^dim . α(z) * (|E⟩_q[0, LO) ⊗ |E >> HI⟩_q[HI, dim))`: every
wire but the record band `[LO, HI)` -/
def gapKet (LO HI E : SExpr) : Ket :=
  .sum "z" ((SExpr.lit 2).pow (.var "dim"))
    (.smul (.amp "α" (.var "z")) (.w (.tensor (.ketE E (.range .q (.lit 0) LO))
      (.ketE (SExpr.shr E HI) (.range .q HI (.var "dim"))))))

/-- the wires a gap column names -/
def gapWires (dim lo hi : Nat) : List Nat :=
  (List.range (2 ^ dim)).flatMap (fun _ ↦ strideWires 0 1 lo ++ strideWires hi 1 (dim - hi))

theorem mem_stride1 (a n w : Nat) : w ∈ strideWires a 1 n ↔ a ≤ w ∧ w < a + n := by
  simp only [strideWires, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; omega
  · intro h; exact ⟨w - a, by omega, by omega⟩

theorem mem_gapRest {dim lo hi : Nat} (hhd : hi ≤ dim) (w : Nat) :
    w ∈ restWires dim (gapWires dim lo hi) ↔ lo ≤ w ∧ w < hi := by
  simp only [restWires, List.mem_filter, List.mem_range, decide_eq_true_eq, gapWires,
    List.mem_flatMap, List.mem_append, mem_stride1]
  constructor
  · rintro ⟨hw, hn⟩
    refine ⟨Nat.le_of_not_lt (fun h ↦ hn ⟨0, Nat.two_pow_pos _, Or.inl ⟨by omega, by omega⟩⟩),
      Nat.lt_of_not_le (fun h ↦ hn ⟨0, Nat.two_pow_pos _, Or.inr ⟨h, by omega⟩⟩)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, fun ⟨_, _, h⟩ ↦ by omega⟩

theorem gapRest_nodup (dim lo hi : Nat) : (restWires dim (gapWires dim lo hi)).Nodup :=
  (List.nodup_range).filter _

theorem gapRest_lt {dim lo hi : Nat} (hhd : hi ≤ dim) :
    ∀ w ∈ restWires dim (gapWires dim lo hi), w < dim :=
  fun w hw ↦ by have := (mem_gapRest hhd w).mp hw; omega

theorem gapKet_mem (de : DefEnv) (fuel dim : Nat) (c : Ctx) (LO HI E : SExpr) (lo hi : Nat)
    (hd : c.lookupVar "dim" = (dim : ℂ))
    (hLO : ∀ z : Nat, SExpr.evalF de fuel (c.withVar "z" (z : ℂ)) LO = (lo : ℂ))
    (hHI : ∀ z : Nat, SExpr.evalF de fuel (c.withVar "z" (z : ℂ)) HI = (hi : ℂ)) (w : Nat) :
    w ∈ Ket.wires de fuel c (gapKet LO HI E) ↔ w ∈ gapWires dim lo hi := by
  have hb := valN_pow de fuel c (.lit 2) (.var "dim") 2 dim (valN_lit _ _ _ _)
    (valN_var _ _ _ _ _ hd)
  have hW : ∀ j : Nat, Ket.wires de fuel (c.withVar "z" (j : ℂ))
      (.smul (.amp "α" (.var "z")) (.w (.tensor (.ketE E (.range .q (.lit 0) LO))
        (.ketE (SExpr.shr E HI) (.range .q HI (.var "dim")))))) =
      strideWires 0 1 lo ++ strideWires hi 1 (dim - hi) := by
    intro j
    have hd' : (c.withVar "z" (j : ℂ)).lookupVar "dim" = (dim : ℂ) := by
      rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hd
    rw [Ket.wires, Ket.wires, Writer.wires, Writer.wires, Writer.wires,
      wires_range_q de fuel _ _ _ 0 lo (valN_lit _ _ _ _) (hLO j),
      wires_range_q de fuel _ _ _ hi dim (hHI j) (valN_var _ _ _ _ _ hd'), Nat.sub_zero]
  rw [gapKet, Ket.wires, List.mem_flatMap]
  simp only [valN_toN hb, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap, List.mem_range,
    List.mem_singleton]
  unfold gapWires
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a, ⟨j, hj, rfl⟩, hw⟩
    exact ⟨j, List.mem_range.mpr hj, by rw [hW j] at hw; exact hw⟩
  · rintro ⟨j, hj, hw⟩
    exact ⟨(j : ℂ), ⟨j, List.mem_range.mp hj, rfl⟩, by rw [hW j]; exact hw⟩

theorem gapKet_rest (de : DefEnv) (fuel dim : Nat) (c : Ctx) (LO HI E : SExpr) (lo hi : Nat)
    (hd : c.lookupVar "dim" = (dim : ℂ))
    (hLO : ∀ z : Nat, SExpr.evalF de fuel (c.withVar "z" (z : ℂ)) LO = (lo : ℂ))
    (hHI : ∀ z : Nat, SExpr.evalF de fuel (c.withVar "z" (z : ℂ)) HI = (hi : ℂ)) :
    restWires dim (Ket.wires de fuel c (gapKet LO HI E)) = restWires dim (gapWires dim lo hi) :=
  restWires_congr (gapKet_mem de fuel dim c LO HI E lo hi hd hLO hHI)

theorem gapKet_toVec (de : DefEnv) (fuel dim : Nat) (c : Ctx) (LO HI E : SExpr) (lo hi : Nat)
    (e : Nat → Nat) (hd : c.lookupVar "dim" = (dim : ℂ)) (hlh : lo ≤ hi) (hhd : hi ≤ dim)
    (hLO : ∀ z : Nat, SExpr.evalF de fuel (c.withVar "z" (z : ℂ)) LO = (lo : ℂ))
    (hHI : ∀ z : Nat, SExpr.evalF de fuel (c.withVar "z" (z : ℂ)) HI = (hi : ℂ))
    (hE : ∀ z : Nat, SExpr.evalF de fuel (c.withVar "z" (z : ℂ)) E = (e z : ℂ)) :
    Ket.toVec de fuel c dim (gapKet LO HI E) =
      ∑ z ∈ Finset.range (2 ^ dim),
        c.lookupAmp "α" z • word dim (setRegN (e z) lo (hi - lo) 0) := by
  rw [gapKet, toVec_sum_amp _ _ _ _ _ _ _ _ rfl,
    valN_toN (valN_pow de fuel c _ _ 2 dim (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hd)),
    ← finset_range_sum_eq_list]
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  apply FormalRV.Audit.GidneyEkera2021.HoareIQFTFamily.f_to_vec_congr_below
  intro q hq
  have hd' : (c.withVar "z" (z : ℂ)).lookupVar "dim" = (dim : ℂ) := by
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hd
  show basisOf de fuel _ (.ketE (SExpr.shr E HI) (.range .q HI (.var "dim")))
    (basisOf de fuel _ (.ketE E (.range .q (.lit 0) LO)) (fun _ ↦ false)) q = _
  rw [FormalRV.Audit.GidneyEkera2021.HoareLookupAddWriters.rangeValue_at de fuel _
      (SExpr.shr E HI) HI (.var "dim") (e z / 2 ^ hi) hi dim q _
      (valN_shr _ _ _ _ _ _ _ (hE z) (hHI z)) (hHI z) (valN_var _ _ _ _ _ hd'),
    FormalRV.Audit.GidneyEkera2021.HoareLookupAddWriters.rangeValue_at de fuel _ E (.lit 0) LO
      (e z) 0 lo q _ (hE z) (valN_lit _ _ _ _) (hLO z), testBit_setRegN, Nat.zero_testBit]
  by_cases h1 : hi ≤ q ∧ q < dim
  · rw [if_pos h1, if_neg (by omega), ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
      show hi + (q - hi) = q by omega]
  · rw [if_neg h1]
    by_cases h2 : 0 ≤ q ∧ q < lo
    · rw [if_pos h2, if_neg (by omega), Nat.sub_zero]
    · rw [if_neg h2, if_pos (by omega)]

theorem forgetRest_wordKet_clean {dim : Nat} (rs : List Nat) (hrs : ∀ w ∈ rs, w < dim)
    (u : Nat → Nat) (a : Nat → ℂ) (hu : ∀ z, z < 2 ^ dim → ∀ w ∈ rs, (u z).testBit w = false) :
    forgetRest dim rs (wordKet dim u a * (wordKet dim u a)ᴴ) =
      wordKet dim u a * (wordKet dim u a)ᴴ := by
  show forgetRest dim rs ((∑ z ∈ Finset.range (2 ^ dim), a z • word dim (u z)) *
      (∑ z ∈ Finset.range (2 ^ dim), a z • word dim (u z))ᴴ) =
    (∑ z ∈ Finset.range (2 ^ dim), a z • word dim (u z)) *
      (∑ z ∈ Finset.range (2 ^ dim), a z • word dim (u z))ᴴ
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, forgetRest_sum', forgetRest_smul']
  refine Finset.sum_congr rfl (fun z hz ↦ ?_)
  congr 1
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  congr 1
  exact forgetRest_word_pair_clean dim rs hrs (hu x (Finset.mem_range.mp hx))
    (hu z (Finset.mem_range.mp hz))

theorem wordKet_posSemidef (dim : Nat) (u : Nat → Nat) (a : Nat → ℂ) :
    (wordKet dim u a * (wordKet dim u a)ᴴ).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

/-- ★ The parsed measuring row, and nothing else, determines the command's marginal pair
action. -/
theorem margAction_of_gapBlock (b : SpecBlock) (de : DefEnv) (fuel dim : Nat) (c : Ctx)
    (C : BaseCom dim) (P LO HI Q : SExpr) (p q : Nat → Nat) (lo hi : Nat)
    (hbind : b.binders = [("α", none)])
    (hA : b.assumes = some { ket := fullKet P })
    (hE : b.ensures = some { ket := gapKet LO HI Q })
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hlh : lo ≤ hi) (hhd : hi ≤ dim)
    (hP : ∀ (a : Nat → ℂ), SProp'.holds de fuel (ampCtx c a) b.requires → ∀ (z : Nat),
      SExpr.evalF de fuel ((ampCtx c a).withVar "z" (z : ℂ)) P = (p z : ℂ))
    (hQ : ∀ (a : Nat → ℂ), SProp'.holds de fuel (ampCtx c a) b.requires → ∀ (z : Nat),
      SExpr.evalF de fuel ((ampCtx c a).withVar "z" (z : ℂ)) Q = (q z : ℂ))
    (hLO : ∀ (a : Nat → ℂ), SProp'.holds de fuel (ampCtx c a) b.requires → ∀ (z : Nat),
      SExpr.evalF de fuel ((ampCtx c a).withVar "z" (z : ℂ)) LO = (lo : ℂ))
    (hHI : ∀ (a : Nat → ℂ), SProp'.holds de fuel (ampCtx c a) b.requires → ∀ (z : Nat),
      SExpr.evalF de fuel ((ampCtx c a).withVar "z" (z : ℂ)) HI = (hi : ℂ))
    (hreq : ∀ a, SProp'.holds de fuel (ampCtx c a) b.requires)
    (hblock : Block b de fuel c dim C) :
    MargAction C p (restWires dim (gapWires dim lo hi))
      (fun z ↦ setRegN (q z) lo (hi - lo) 0) := by
  have hd' : ∀ a, (ampCtx c a).lookupVar "dim" = (dim : ℂ) := fun _ ↦ hd
  have hrow : ∀ a, BlockAt b de fuel (ampCtx c a) dim C := by
    intro a
    have hb := hblock
    unfold Block at hb
    rw [hbind] at hb
    exact hb a (hreq a)
  have hin : ∀ a, Ket.toVec de fuel (ampCtx c a) dim (fullKet P) = wordKet dim p a := by
    intro a
    rw [fullKet_toVec de fuel dim _ P p (hd' a) (hP a (hreq a))]
    exact Finset.sum_congr rfl (fun z _ ↦ by rw [ampCtx_amp])
  have hout : ∀ a, Ket.toVec de fuel (ampCtx c a) dim (gapKet LO HI Q) =
      wordKet dim (fun z ↦ setRegN (q z) lo (hi - lo) 0) a := by
    intro a
    rw [gapKet_toVec de fuel dim _ LO HI Q lo hi q (hd' a) hlh hhd (hLO a (hreq a))
      (hHI a (hreq a)) (hQ a (hreq a))]
    exact Finset.sum_congr rfl (fun z _ ↦ by rw [ampCtx_amp])
  intro z z' hz hz'
  have h := BlockAt.pair_of_linear_kets b de fuel dim (ampCtx c) C
    { ket := fullKet P } { ket := gapKet LO HI Q } (restWires dim (gapWires dim lo hi)) hA hE
    rfl rfl (wordKet dim p) (wordKet dim (fun z ↦ setRegN (q z) lo (hi - lo) 0)) hin hout
    (fun a ↦ gapKet_rest de fuel dim _ LO HI Q lo hi (hd' a) (hLO a (hreq a))
      (hHI a (hreq a))) hrow
    (fun w ↦ if w = z then 1 else 0) (fun w ↦ if w = z' then 1 else 0)
  rw [outKet_single dim _ z hz, outKet_single dim _ z' hz', outKet_single dim _ z hz,
    outKet_single dim _ z' hz'] at h
  exact h

/-- ★ A measuring parent's row, from the retained state of its command on every admitted
superposition. -/
theorem block_of_gapState (b : SpecBlock) (de : DefEnv) (fuel dim : Nat) (c : Ctx)
    (C : BaseCom dim) (P LO HI Q : SExpr) (p q : Nat → Nat) (lo hi : Nat)
    (hbind : b.binders = [("α", none)])
    (hA : b.assumes = some { ket := fullKet P })
    (hE : b.ensures = some { ket := gapKet LO HI Q })
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hlh : lo ≤ hi) (hhd : hi ≤ dim)
    (hP : ∀ (a : Nat → ℂ), SProp'.holds de fuel (ampCtx c a) b.requires → ∀ (z : Nat),
      SExpr.evalF de fuel ((ampCtx c a).withVar "z" (z : ℂ)) P = (p z : ℂ))
    (hQ : ∀ (a : Nat → ℂ), SProp'.holds de fuel (ampCtx c a) b.requires → ∀ (z : Nat),
      SExpr.evalF de fuel ((ampCtx c a).withVar "z" (z : ℂ)) Q = (q z : ℂ))
    (hLO : ∀ (a : Nat → ℂ), SProp'.holds de fuel (ampCtx c a) b.requires → ∀ (z : Nat),
      SExpr.evalF de fuel ((ampCtx c a).withVar "z" (z : ℂ)) LO = (lo : ℂ))
    (hHI : ∀ (a : Nat → ℂ), SProp'.holds de fuel (ampCtx c a) b.requires → ∀ (z : Nat),
      SExpr.evalF de fuel ((ampCtx c a).withVar "z" (z : ℂ)) HI = (hi : ℂ))
    (hstate : ∀ a, SProp'.holds de fuel (ampCtx c a) b.requires →
      forgetRest dim (restWires dim (gapWires dim lo hi))
        (c_eval C (wordKet dim p a * (wordKet dim p a)ᴴ)) =
      wordKet dim (fun z ↦ setRegN (q z) lo (hi - lo) 0) a *
        (wordKet dim (fun z ↦ setRegN (q z) lo (hi - lo) 0) a)ᴴ) :
    Block b de fuel c dim C := by
  unfold Block
  rw [hbind]
  intro a hreq ρ hρ
  have hd' : (ampCtx c a).lookupVar "dim" = (dim : ℂ) := hd
  have hin := fullKet_toVec de fuel dim (ampCtx c a) P p hd' (hP a hreq)
  simp only [ampCtx_amp] at hin
  have hs : satisfiesKetStab de fuel (ampCtx c a) dim (fullKet P) ρ := by
    have h := hρ
    unfold AssertionHolds at h
    rw [hA] at h
    exact h
  have hρ' :=
    (satisfiesKetStab_eq_full de fuel _ dim _ ρ (fullKet_wires de fuel dim _ P hd')).mp hs
  have hout := gapKet_toVec de fuel dim (ampCtx c a) LO HI Q lo hi q hd' hlh hhd (hLO a hreq)
    (hHI a hreq) (hQ a hreq)
  simp only [ampCtx_amp] at hout
  show postHolds de fuel (ampCtx c a) dim b.ensures b.ensures (c_eval C ρ)
  rw [hE]
  change forgetRest dim (restWires dim (Ket.wires de fuel (ampCtx c a) (gapKet LO HI Q)))
      (c_eval C ρ) =
    forgetRest dim (restWires dim (Ket.wires de fuel (ampCtx c a) (gapKet LO HI Q)))
      (Ket.toVec de fuel (ampCtx c a) dim (gapKet LO HI Q) *
        (Ket.toVec de fuel (ampCtx c a) dim (gapKet LO HI Q))ᴴ)
  rw [gapKet_rest de fuel dim _ LO HI Q lo hi hd' (hLO a hreq) (hHI a hreq), hρ', hin, hout]
  have hst := hstate a hreq
  have hcl := forgetRest_wordKet_clean (restWires dim (gapWires dim lo hi)) (gapRest_lt hhd)
    (fun z ↦ setRegN (q z) lo (hi - lo) 0) a (fun z _ w hw ↦ by
      have := (mem_gapRest hhd w).mp hw
      rw [testBit_setRegN, if_pos ⟨this.1, by omega⟩, Nat.zero_testBit])
  exact hst.trans hcl.symm

/-! ### Parsed phase columns -/

/-- ★ the parsed column `Σ z < 2^dim . α(z) * (S * |E⟩_q[0, dim))`: a word with a phase -/
def phaseKet (S E : SExpr) : Ket :=
  .sum "z" ((SExpr.lit 2).pow (.var "dim"))
    (.smul (.amp "α" (.var "z")) (.smul S (.w (.ketE E (.range .q (.lit 0) (.var "dim"))))))

theorem phaseKet_toVec (de : DefEnv) (fuel dim : Nat) (c : Ctx) (S E : SExpr) (s : Nat → ℂ)
    (e : Nat → Nat) (hd : c.lookupVar "dim" = (dim : ℂ))
    (hS : ∀ z : Nat, SExpr.evalF de fuel (c.withVar "z" (z : ℂ)) S = s z)
    (hE : ∀ z : Nat, SExpr.evalF de fuel (c.withVar "z" (z : ℂ)) E = (e z : ℂ)) :
    Ket.toVec de fuel c dim (phaseKet S E) =
      ∑ z ∈ Finset.range (2 ^ dim), c.lookupAmp "α" z • (s z • word dim (e z)) := by
  rw [phaseKet, toVec_sum]
  have hcast : (do let j ← List.range (toN (SExpr.evalF de fuel c
        ((SExpr.lit 2).pow (.var "dim")))); pure ((j : Nat) : ℂ) : List ℂ) =
      (List.range (toN (SExpr.evalF de fuel c ((SExpr.lit 2).pow (.var "dim"))))).map
        (fun j : Nat ↦ ((j : Nat) : ℂ)) :=
    List.flatMap_pure_eq_map _ _
  rw [hcast, List.map_map,
    valN_toN (valN_pow de fuel c _ _ 2 dim (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hd)),
    ← finset_range_sum_eq_list]
  apply Finset.sum_congr rfl
  intro z _
  have hd' : (c.withVar "z" (z : ℂ)).lookupVar "dim" = (dim : ℂ) := by
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hd
  show Ket.toVec de fuel (c.withVar "z" (z : ℂ)) dim (.smul (.amp "α" (.var "z"))
    (.smul S (.w (.ketE E (.range .q (.lit 0) (.var "dim")))))) = _
  rw [toVec_smul, toVec_smul, toVec_of_isBasis de fuel _ dim _ rfl, evalF_amp,
    lookupAmp_withVar, valN_toN (valN_var _ _ _ _ _ (lookupVar_withVar_shadows c "z" (z : ℂ))),
    hS z]
  congr 2
  apply FormalRV.Audit.GidneyEkera2021.HoareIQFTFamily.f_to_vec_congr_below
  intro q hq
  rw [FormalRV.Audit.GidneyEkera2021.HoareLookupAddWriters.rangeValue_at de fuel _
    E (.lit 0) (.var "dim") (e z) 0 dim q _ (hE z) (valN_lit _ _ _ _)
    (valN_var _ _ _ _ _ hd'), if_pos (by omega), Nat.sub_zero]

theorem phaseKet_wires (de : DefEnv) (fuel dim : Nat) (c : Ctx) (S E : SExpr)
    (hd : c.lookupVar "dim" = (dim : ℂ)) :
    restWires dim (Ket.wires de fuel c (phaseKet S E)) = [] := by
  have hw : Ket.wires de fuel c (phaseKet S E) = Ket.wires de fuel c (fullKet E) := by
    simp only [phaseKet, fullKet, Ket.wires]
  rw [hw]
  exact fullKet_wires de fuel dim c E hd

/-- the retained state of an admitted superposition, from a row's pair marginals -/
theorem MargAction.on_input {dim : Nat} {C : BaseCom dim} {inp g : Nat → Nat} {R : List Nat}
    (hC : MargAction C inp R g) (hR : ∀ w ∈ R, w < dim)
    (hgR : ∀ z, z < 2 ^ dim → ∀ w ∈ R, (g z).testBit w = false) (a : Nat → ℂ) :
    forgetRest dim R (c_eval C (wordKet dim inp a * (wordKet dim inp a)ᴴ)) =
      wordKet dim g a * (wordKet dim g a)ᴴ := by
  show forgetRest dim R (c_eval C ((∑ z ∈ Finset.range (2 ^ dim), a z • word dim (inp z)) *
      (∑ z ∈ Finset.range (2 ^ dim), a z • word dim (inp z))ᴴ)) =
    (∑ z ∈ Finset.range (2 ^ dim), a z • word dim (g z)) *
      (∑ z ∈ Finset.range (2 ^ dim), a z • word dim (g z))ᴴ
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, c_eval_finset_sum, c_eval_smul,
    forgetRest_sum', forgetRest_smul']
  refine Finset.sum_congr rfl (fun z hz ↦ ?_)
  congr 1
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  congr 1
  rw [hC x z (Finset.mem_range.mp hx) (Finset.mem_range.mp hz),
    forgetRest_word_pair_clean dim R hR (hgR x (Finset.mem_range.mp hx))
      (hgR z (Finset.mem_range.mp hz))]

/-- a row whose `requires` never holds -/
theorem block_of_not_req (b : SpecBlock) (de : DefEnv) (fuel dim : Nat) (c : Ctx)
    (C : BaseCom dim) (hbind : b.binders = [("α", none)])
    (hno : ∀ a, SProp'.holds de fuel (ampCtx c a) b.requires → False) :
    Block b de fuel c dim C := by
  unfold Block
  rw [hbind]
  intro a hreq
  exact absurd hreq (hno a)

/-- ★ A measuring row from its pair marginals. -/
theorem block_of_margAction (b : SpecBlock) (de : DefEnv) (fuel dim : Nat) (c : Ctx)
    (C : BaseCom dim) (P LO HI Q : SExpr) (p q : Nat → Nat) (lo hi : Nat)
    (hbind : b.binders = [("α", none)])
    (hA : b.assumes = some { ket := fullKet P })
    (hE : b.ensures = some { ket := gapKet LO HI Q })
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hlh : lo ≤ hi) (hhd : hi ≤ dim)
    (hP : ∀ (a : Nat → ℂ), SProp'.holds de fuel (ampCtx c a) b.requires → ∀ (z : Nat),
      SExpr.evalF de fuel ((ampCtx c a).withVar "z" (z : ℂ)) P = (p z : ℂ))
    (hQ : ∀ (a : Nat → ℂ), SProp'.holds de fuel (ampCtx c a) b.requires → ∀ (z : Nat),
      SExpr.evalF de fuel ((ampCtx c a).withVar "z" (z : ℂ)) Q = (q z : ℂ))
    (hLO : ∀ (a : Nat → ℂ), SProp'.holds de fuel (ampCtx c a) b.requires → ∀ (z : Nat),
      SExpr.evalF de fuel ((ampCtx c a).withVar "z" (z : ℂ)) LO = (lo : ℂ))
    (hHI : ∀ (a : Nat → ℂ), SProp'.holds de fuel (ampCtx c a) b.requires → ∀ (z : Nat),
      SExpr.evalF de fuel ((ampCtx c a).withVar "z" (z : ℂ)) HI = (hi : ℂ))
    (hact : ∀ a, SProp'.holds de fuel (ampCtx c a) b.requires →
      MargAction C p (restWires dim (gapWires dim lo hi)) (fun z ↦ setRegN (q z) lo (hi - lo) 0)) :
    Block b de fuel c dim C :=
  block_of_gapState b de fuel dim c C P LO HI Q p q lo hi hbind hA hE hd hlh hhd hP hQ hLO hHI
    (fun a hr ↦ (hact a hr).on_input (gapRest_lt hhd) (fun z _ w hw ↦ by
      have := (mem_gapRest hhd w).mp hw
      rw [testBit_setRegN, if_pos ⟨this.1, by omega⟩, Nat.zero_testBit]) a)

#verify_clean MargAction.forget_comm
#verify_clean MargAction.afterS
#verify_clean setSupport_of_forgetRest
#verify_clean MargAction.after
#verify_clean forgetRest_perm
#verify_clean margAction_of_gapBlock
#verify_clean block_of_gapState
#verify_clean phaseKet_toVec
#verify_clean phaseKet_wires
#verify_clean block_of_margAction

end GEWordContract

/-! ## Phase-corrected release cells with opaque phase commands

A cell measures wire `q` in the `X` basis into the fresh record `r` and, on outcome `1`, applies
a diagonal phase command `P` and flips the wire back. Only the phase `ω` of `P` is used, as a
caller reads it from `P`'s row. When `ω` carries the sign of the measured bit, the cell removes
its bit coherently and leaves a fair record. -/

namespace GEWordContract

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter (labelOf expand_outerOf)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)
open FormalRV.Examples.Lookup.SegCohGeneric (mix mix_nil mix_append mix_smul XCov XCov_useq
  XCov_meas XCov_skip XCov_H XCov_X cEval_mix)
open FormalRV.Examples.Lookup.ListDriver (xConj)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (phAct phAct_off)
open Matrix

/-- one phase-corrected `X`-basis release of wire `q` into record `r` -/
noncomputable def relCell {dim : Nat} (P : BaseCom dim) (q r : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H q))
    (Com.useq (writeCell dim q r) (Com.meas r (Com.useq P (Com.embedU (BaseUCom.X q))) Com.cskip))

/-- ★ a phase command's row, as its action on every basis pair -/
theorem phase_outer_of_pair {dim : Nat} {P : BaseCom dim} {s : Nat → ℂ}
    (h : PairAction P id (fun z ↦ s z • word dim z)) (a b : Nat → Bool) :
    c_eval P (outerOf dim a b) =
      (s (bitWord a dim) * star (s (bitWord b dim))) • outerOf dim a b := by
  have h' := h (bitWord a dim) (bitWord b dim) (bitWord_lt a dim) (bitWord_lt b dim)
  simp only [id] at h'
  rw [outer_label_word, h', Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul]

/-- ★ one trip: the bit is removed coherently and the record becomes a fair bit -/
theorem relCell_pair {dim : Nat} {P : BaseCom dim} {ω : (Nat → Bool) → ℂ} {q r : Nat}
    (hq : q < dim) (hr : r < dim) (hqr : q ≠ r)
    (hP : ∀ a b, c_eval P (outerOf dim a b) = (ω a * star (ω b)) • outerOf dim a b)
    (hωq : ∀ a v, ω (update a q v) = ω a) (hωr : ∀ a v, ω (update a r v) = ω a)
    (f g : Nat → Bool) (hfr : f r = false) (hgr : g r = false)
    (hfv : ω f = if f q then -1 else 1) (hgv : ω g = if g q then -1 else 1) :
    c_eval (relCell P q r) (outerOf dim f g) =
      (1 / 2 : ℂ) • mix dim [r] (outerOf dim (update f q false) (update g q false)) := by
  have hc := FormalRV.QParamSpec.Hoare.phaseRelease_pair_cancel dim q r hq hr hqr P ω hP f g hfr hgr
    (by rw [hωr, hωq, hωr, hωq, hfv, hgv]
        cases f q <;> cases g q <;> norm_num)
  show c_eval (Com.useq (Com.embedU (BaseUCom.H q)) (Com.useq (writeCell dim q r)
    (Com.meas r (Com.useq P (Com.embedU (BaseUCom.X q))) Com.cskip))) (outerOf dim f g) = _
  rw [hc]
  exact FormalRV.QParamSpec.Hoare.fresh_record_pair_mix dim r hr _ _
    (by simpa only [update_neq _ _ _ _ (Ne.symm hqr)] using hfr)
    (by simpa only [update_neq _ _ _ _ (Ne.symm hqr)] using hgr)

#verify_clean phase_outer_of_pair

end GEWordContract

/-! ## Bit helpers shared by the measuring parents -/

namespace GEWordContract

open FormalRV.QParamSpec.QParamSpec.Meaning

theorem testBit_setRegN_out {x b n v q : Nat} (h : q < b ∨ b + n ≤ q) :
    (setRegN x b n v).testBit q = x.testBit q := by
  rw [testBit_setRegN, if_neg (by omega)]

theorem testBit_setRegN_in {x b n v q : Nat} (h1 : b ≤ q) (h2 : q < b + n) :
    (setRegN x b n v).testBit q = v.testBit (q - b) := by
  rw [testBit_setRegN, if_pos ⟨h1, h2⟩]

theorem out_of_ne {q b n : Nat} (h : ∀ S, S < n → q ≠ b + S) : q < b ∨ b + n ≤ q := by
  by_contra hc
  exact h (q - b) (by omega) (by omega)

/-- a band already holding `v` -/
theorem setRegN_self {x b n v : Nat} (h : ∀ S, S < n → x.testBit (b + S) = v.testBit S) :
    setRegN x b n v = x := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [testBit_setRegN]
  split_ifs with hq
  · rw [← h (q - b) (by omega), show b + (q - b) = q by omega]
  · rfl

theorem setRegN_zero_self {x b n : Nat} (h : ∀ S, S < n → x.testBit (b + S) = false) :
    setRegN x b n 0 = x :=
  setRegN_self (fun S hS ↦ by rw [h S hS, Nat.zero_testBit])

theorem getRegN_congr {x y ab k : Nat}
    (h : ∀ j, j < k → x.testBit (ab + j) = y.testBit (ab + j)) :
    getRegN x ab k = getRegN y ab k := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_getRegN, testBit_getRegN]
  by_cases hj : j < k
  · rw [h j hj]
  · simp [hj]

theorem clrN_setRegN_zero (B : List Nat) (x b n : Nat) :
    clrN B (setRegN x b n 0) = setRegN (clrN B x) b n 0 := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [testBit_clrN, testBit_setRegN, testBit_setRegN, testBit_clrN]
  split_ifs <;> simp

/-- the words a map fixes ignore a wire the map neither reads nor writes -/
theorem setFrame_fix {f : Nat → Nat} {w : Nat} (hw : ∀ x, (f x).testBit w = x.testBit w)
    (hdep : ∀ x y, (∀ q, q ≠ w → x.testBit q = y.testBit q) →
      ∀ q, q ≠ w → (f x).testBit q = (f y).testBit q) :
    SetFrame (fun x ↦ f x = x) w := by
  have key : ∀ x y, (∀ q, q ≠ w → x.testBit q = y.testBit q) → f x = x → f y = y := by
    intro x y hxy hx
    apply Nat.eq_of_testBit_eq
    intro q
    by_cases hq : q = w
    · subst hq; exact hw y
    · rw [← hdep x y hxy q hq, hx, hxy q hq]
  intro x y hxy
  exact ⟨key x y hxy, key y x (fun q hq ↦ (hxy q hq).symm)⟩

theorem gapRest_split3 {dim a b c d : Nat} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hd : d ≤ dim) :
    (restWires dim (gapWires dim a d)).Perm (restWires dim (gapWires dim c d) ++
      (restWires dim (gapWires dim b c) ++ restWires dim (gapWires dim a b))) := by
  have hc : c ≤ dim := by omega
  have hb : b ≤ dim := by omega
  have n2 : (restWires dim (gapWires dim b c) ++ restWires dim (gapWires dim a b)).Nodup :=
    List.nodup_append.mpr ⟨gapRest_nodup dim b c, gapRest_nodup dim a b, fun x hx y hy hxy ↦ by
      rw [mem_gapRest hc] at hx
      rw [mem_gapRest hb] at hy
      omega⟩
  have n3 := List.nodup_append.mpr ⟨gapRest_nodup dim c d, n2, fun x hx y hy hxy ↦ by
      rw [mem_gapRest hd] at hx
      rw [List.mem_append, mem_gapRest hc, mem_gapRest hb] at hy
      omega⟩
  rw [List.perm_ext_iff_of_nodup (gapRest_nodup dim a d) n3]
  intro x
  rw [List.mem_append, List.mem_append, mem_gapRest hd, mem_gapRest hd, mem_gapRest hc,
    mem_gapRest hb]
  omega

theorem getRegN_setRegN_out {x base n v b k : Nat} (h : b + k ≤ base ∨ base + n ≤ b) :
    getRegN (setRegN x base n v) b k = getRegN x b k :=
  getRegN_congr (fun j hj ↦ testBit_setRegN_out (by omega))

#verify_clean setFrame_fix
#verify_clean gapRest_split3

end GEWordContract
