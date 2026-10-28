import FormalRV.Arithmetic.BitReverseVal
import FormalRV.Audit.Semantic.Shared.Readout.Fourier.HoareIQFTFamily
import FormalRV.Examples.Lookup.LookupGeneric
import FormalRV.QParamSpec.Basis.Arithmetic.CarryAddBridge
import FormalRV.QParamSpec.Basis.Probability.MixedEventDistance
import FormalRV.QParamSpec.Basis.Readout.ExpMeasureReadout
import FormalRV.QParamSpec.Congr.DefEnvHoldsCongr
import FormalRV.QParamSpec.Hoare.Basis.BasisToCoherent
import FormalRV.QParamSpec.Hoare.Coherent.CoherentFrame
import FormalRV.QParamSpec.Hoare.Coherent.CoherentPairs
import FormalRV.QParamSpec.Hoare.MixAction
import FormalRV.QParamSpec.Hoare.Readout.ReadoutContract
import FormalRV.Shor.ProgramAdapters.Semantics.Pair.ParityGridPair

/-!
# Word contracts: pair actions, register words, forgetting records

A command's action on every pair of admitted machine words (`word`, `PairAction`, `PairAction.seq`),
read from a parsed full-state row by polarization and stated back as one (`pairAction_of_block`,
`block_of_pairAction` and their `K`/`R` forms, over the columns `fullKet`/`outKet`); the register
words `getRegN`/`setRegN`/`getRegSN`/`xorRegSN`/`maskN` with their bit laws and the `define` bodies
they evaluate (`getRegS_value`, `xorRegS_value`); `MargAction`, a measuring row's action once its
records are forgotten, with the forgetting and reset lemmas (`forgetRest_word_pair`,
`resetAt_word_pair`, `setProj`); the phase-corrected release cell (`relCell_pair`); and the range
writer's value (`HoareLookupAddWriters.rangeValue_at`). GidneyEkera2021's `FullState/Core/WordContract`
builds its rows on these; the shared readout, lookup and preparation proofs and Gidney2025's swap
rows use them directly.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.GidneyEkera2021.HoareLookupAddWriters

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisTransport
open FormalRV.Shor.ProgramAdapters.CircPairRail
open Matrix

private abbrev rangeValue (e lo hi : SExpr) : Writer := .ketE e (.range .q lo hi)

/-- Read a parsed contiguous value writer by the existing `writeBits` lemmas. -/
theorem rangeValue_at (de : DefEnv) (fuel : Nat) (c : Ctx)
    (value lo hi : SExpr) (v l h q : Nat) (f : BasisFn)
    (hv : SExpr.evalF de fuel c value = (v : ℂ))
    (hl : SExpr.evalF de fuel c lo = (l : ℂ))
    (hh : SExpr.evalF de fuel c hi = (h : ℂ)) :
    basisOf de fuel c (rangeValue value lo hi) f q =
      if l ≤ q ∧ q < h then v.testBit (q - l) else f q := by
  simp only [basisOf, wires_range_q de fuel c lo hi l h hl hh, valN_toN hv]
  by_cases hq : l ≤ q ∧ q < h
  · rw [if_pos hq]
    have hq' : l + 1 * (q - l) = q := by omega
    rw [← hq']
    simpa only [hq'] using writeBits_stride_at l 1 v (by decide) (h - l) f (q - l)
      (by omega)
  · rw [if_neg hq]
    exact writeBits_stride_off l 1 v (h - l) f q (by intro i hi; omega)

#verify_clean rangeValue_at

end FormalRV.Audit.GidneyEkera2021.HoareLookupAddWriters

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

/-- the output map matters only on admitted words -/
theorem PairAction.congr {dim : Nat} {C : BaseCom dim} {inp : Nat → Nat}
    {out out' : Nat → Vec dim} (h : PairAction C inp out)
    (he : ∀ z, z < 2 ^ dim → out z = out' z) : PairAction C inp out' := by
  intro z z' hz hz'
  rw [← he z hz, ← he z' hz']
  exact h z z' hz hz'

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

/-- The parsed row, and nothing else, determines the pair action of the command. The pre and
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

/-- A proved pair action is the parsed row, for any output column `Σ z < 2^dim . body`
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

/-- The parsed row, and nothing else, determines the pair action of the command. -/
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

/-- A proved pair action is the parsed row. -/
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

open FormalRV.Shor.Program.GateLang FormalRV.Arithmetic

def getRegN (z base n : Nat) : Nat := (z >>> base) % 2 ^ n
def setRegN (z base n v : Nat) : Nat :=
  z % 2 ^ base + 2 ^ base * (v % 2 ^ n) + 2 ^ (base + n) * (z >>> (base + n))
theorem testBit_getRegN (z base n j : Nat) :
    (getRegN z base n).testBit j = (decide (j < n) && z.testBit (base + j)) := by
  unfold getRegN
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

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

/-- bit `q` of the mask is set exactly at a target whose weight is one -/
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

theorem getRegSN_lt (z base st n : Nat) : getRegSN z base st n < 2 ^ n := by
  have := maskN_lt n 0 1 (fun i ↦ bitN z (base + st * i)) Nat.one_pos (fun _ ↦ bitN_lt_two _ _)
  simpa [getRegSN] using this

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

end Words

#verify_clean PairAction.seq
#verify_clean fullKet_toVec
#verify_clean fullKet_wires
#verify_clean pairAction_of_block
#verify_clean block_of_pairAction
#verify_clean pairAction_of_blockK
#verify_clean pairAction_of_blockR
#verify_clean block_of_pairActionR
#verify_clean block_of_pairActionK
#verify_clean getRegS_value
#verify_clean xorRegS_value
#verify_clean testBit_getRegSN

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

theorem forgetRest_sum' {ι : Type} (dim : Nat) (rs : List Nat) (s : Finset ι)
    (f : ι → DensityMat dim) :
    forgetRest dim rs (∑ i ∈ s, f i) = ∑ i ∈ s, forgetRest dim rs (f i) :=
  c_eval_finset_sum _ _ _

/-- one reset on a pair of words -/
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

/-- forgetting a list of wires on a pair of words -/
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

/-! ### The contract -/

/-- the cells a word meets -/
def Cells (L : List (Nat × Bool)) (x : Nat) : Prop := ∀ p ∈ L, x.testBit p.1 = p.2

/-- The action of a measuring command on admitted word pairs, once its record wires `R` are
forgotten. -/
def MargAction {dim : Nat} (C : BaseCom dim) (inp : Nat → Nat) (R : List Nat)
    (out : Nat → Nat) : Prop :=
  ∀ z z', z < 2 ^ dim → z' < 2 ^ dim →
    forgetRest dim R (c_eval C (word dim (inp z) * (word dim (inp z'))ᴴ)) =
      forgetRest dim R (word dim (out z) * (word dim (out z'))ᴴ)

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
/-- the projector onto the admitted machine words -/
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
  rw [FormalRV.QParamSpec.Basis.uc_eval_X_eq]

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
    trace_mul_pad_conj_herm σx FormalRV.QParamSpec.Basis.σx_conjTranspose hX,
    FormalRV.QParamSpec.Basis.σx_conjTranspose, σx_mul_σx, pad_u_id hw,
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

/-- **Support on an admitted word set transports back through forgetting**, for a positive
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

/-- on one admitted pair, forgetting earlier wires `B` commutes with the row -/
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
/-- On a positive state whose retained part is supported on the row's admitted words,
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

/-! ### Parsed measuring columns -/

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

theorem gapRest_lt {dim lo hi : Nat} (hhd : hi ≤ dim) :
    ∀ w ∈ restWires dim (gapWires dim lo hi), w < dim :=
  fun w hw ↦ by have := (mem_gapRest hhd w).mp hw; omega

#verify_clean MargAction.forget_comm
#verify_clean setSupport_of_forgetRest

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
open FormalRV.QParamSpec.Basis (mix mix_nil mix_append mix_smul XCov XCov_useq XCov_meas XCov_skip XCov_H XCov_X cEval_mix)
open FormalRV.QParamSpec.Basis (xConj)
open Matrix

/-- one phase-corrected `X`-basis release of wire `q` into record `r` -/
noncomputable def relCell {dim : Nat} (P : BaseCom dim) (q r : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H q))
    (Com.useq (writeCell dim q r) (Com.meas r (Com.useq P (Com.embedU (BaseUCom.X q))) Com.cskip))

/-- one trip: the bit is removed coherently and the record becomes a fair bit -/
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

end GEWordContract
