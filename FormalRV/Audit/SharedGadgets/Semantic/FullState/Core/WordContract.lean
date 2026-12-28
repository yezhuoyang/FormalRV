import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.WordContract.Words

/-!
# Whole-machine word contracts for the GE2021 full-state rows

This module states whole-machine contracts that callers consume only through their parsed pre- and
postconditions. A full-state source row reads `Σ z < 2^dim . α(z) * |P⟩_q[0, dim)` before and
`Σ z < 2^dim . α(z) * |Q⟩_q[0, dim)` after; it names every wire, so its universal `Block` pins the
exact action of the command on the span of the admitted words. `pairAction_of_block` extracts that
action from the parsed row alone, by polarization, and `block_of_pairAction` states a proved action
as the parsed row; composition (`PairAction.seq`, `PairAction.range`, `PairAction.rangeOn`) never
looks inside a callee. The module also pins the register words, parameter contexts and size defines
of `GE2021.prog` (`setReg_value`, `ceilDiv_value`, `runwaySum_value`), the measuring-row contract
`MargAction.of_pair`, and the bit helpers shared by the measuring parents.

`WordContract.Words` holds the first part of this development.
-/

set_option autoImplicit false

/-! ## Measuring rows

A measuring row's `ensures` omits its record wires `R`; after the row they hold a classical
mixture, and the parsed row fixes the state only once they are forgotten. `MargAction` is that
fact on admitted word pairs. A parent sequences such rows on positive states: forgetting the
earlier records commutes with the next row, because the state is supported on the next row's
admitted words (`satCells_of_forgetRest`), where that row's own pair action is known. -/

namespace FormalRV.Audit.SharedGadgets.WordContract

open FormalRV.Audit.Shared.WordContract
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter (cellsProj cellsInd labelOf expand_outerOf
  conj_outerOf_of_scalarAction cellsProj_mul_f_to_vec cellsInd_eq_one_iff
  cellsInd_eq_zero_of_ne_one)
open FormalRV.QParamSpec.CallFrame (satCells)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)
open Matrix
open scoped ComplexOrder

/-! ### Forgetting, on basis pairs -/

/-- the word pair as the framework's basis pair -/
theorem word_outer (dim x x' : Nat) :
    word dim x * (word dim x')ᴴ = outerOf dim (Nat.testBit x) (Nat.testBit x') := rfl

/-! ### Order of forgetting -/

theorem forgetRest_perm (dim : Nat) {xs ys : List Nat} (h : xs.Perm ys) (ρ : DensityMat dim) :
    forgetRest dim xs ρ = forgetRest dim ys ρ := by
  induction h generalizing ρ with
  | nil => rfl
  | cons x _ ih => rw [forgetRest_cons, forgetRest_cons, ih]
  | swap x y l => rw [forgetRest_cons, forgetRest_cons, forgetRest_cons, forgetRest_cons,
      resetAt_comm]
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

/-! ### The contract -/

/-- a pair action is a measuring action with no records -/
theorem _root_.FormalRV.Audit.Shared.WordContract.MargAction.of_pair {dim : Nat} {C : BaseCom dim}
    {inp g : Nat → Nat}
    (h : PairAction C inp (fun z ↦ word dim (g z))) : MargAction C inp [] g :=
  fun z z' hz hz' ↦ h z z' hz hz'

/-! ### Supports on admitted word sets

The next row may admit words no cell list describes: a band fixed by another band, or a bit equal
to a parity. The support step needs only a diagonal projector onto the admitted words that commutes
with the `X` and projector pads on each forgotten wire, which holds when the set ignores those
wires. -/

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
    rw [Matrix.mul_smul, setProj_word dim adm h.1, ite_eq_left h.2, one_smul]
  rw [← Matrix.mul_assoc, hP, Matrix.mul_assoc, ← Matrix.conjTranspose_mul, hP]

/-- the retained state of a superposition of words, through a row's pair marginals -/
theorem _root_.FormalRV.Audit.Shared.WordContract.MargAction.on_wordKet {dim : Nat}
    {C : BaseCom dim} {inp g : Nat → Nat}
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
    forgetRest_sum', forgetRest_smul]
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

/-- **The sequencing step.** A positive state whose retained part (earlier records `B`
forgotten) is a superposition of the row's admitted words; after the row, forgetting `R` and
`B` leaves the superposition of the row's output words. The admitted set ignores `B`. -/
theorem _root_.FormalRV.Audit.Shared.WordContract.MargAction.afterS {dim : Nat} {C : BaseCom dim}
    {inp g : Nat → Nat} {R B : List Nat}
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
theorem _root_.FormalRV.Audit.Shared.WordContract.MargAction.after {dim : Nat} {C : BaseCom dim}
    {inp g : Nat → Nat} {R B : List Nat}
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

/-- the parsed column `Σ z < 2^dim . α(z) * (|E⟩_q[0, LO) ⊗ |E >> HI⟩_q[HI, dim))`: every
wire but the record band `[LO, HI)` -/
def gapKet (LO HI E : SExpr) : Ket :=
  .sum "z" ((SExpr.lit 2).pow (.var "dim"))
    (.smul (.amp "α" (.var "z")) (.w (.tensor (.ketE E (.range .q (.lit 0) LO))
      (.ketE (SExpr.shr E HI) (.range .q HI (.var "dim"))))))

theorem gapRest_nodup (dim lo hi : Nat) : (restWires dim (gapWires dim lo hi)).Nodup :=
  (List.nodup_range).filter _

theorem gapKet_mem (de : DefEnv) (fuel dim : Nat) (c : Ctx) (LO HI E : SExpr) (lo hi : Nat)
    (hd : c.lookupVar "dim" = (dim : ℂ))
    (hLO : ∀ z : Nat, SExpr.evalF de fuel (c.withVar "z" (z : ℂ)) LO = (lo : ℂ))
    (hHI : ∀ z : Nat, SExpr.evalF de fuel (c.withVar "z" (z : ℂ)) HI = (hi : ℂ)) (w : Nat) :
    w ∈ Ket.wires de fuel c (gapKet LO HI E) ↔ w ∈ gapWires dim lo hi := by
  have hb := valN_pow de fuel c (.lit 2) (.var "dim") 2 dim (evalF_lit_any _ _ _ _)
    (valN_var _ _ _ _ _ hd)
  have hW : ∀ j : Nat, Ket.wires de fuel (c.withVar "z" (j : ℂ))
      (.smul (.amp "α" (.var "z")) (.w (.tensor (.ketE E (.range .q (.lit 0) LO))
        (.ketE (SExpr.shr E HI) (.range .q HI (.var "dim")))))) =
      strideWires 0 1 lo ++ strideWires hi 1 (dim - hi) := by
    intro j
    have hd' : (c.withVar "z" (j : ℂ)).lookupVar "dim" = (dim : ℂ) := by
      rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hd
    rw [Ket.wires, Ket.wires, Writer.wires, Writer.wires, Writer.wires,
      wires_range_q de fuel _ _ _ 0 lo (evalF_lit_any _ _ _ _) (hLO j),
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
    valN_toN (valN_pow de fuel c _ _ 2 dim (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hd)),
    ← finset_range_sum_eq_list]
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  apply f_to_vec_congr
  intro q hq
  have hd' : (c.withVar "z" (z : ℂ)).lookupVar "dim" = (dim : ℂ) := by
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hd
  show basisOf de fuel _ (.ketE (SExpr.shr E HI) (.range .q HI (.var "dim")))
    (basisOf de fuel _ (.ketE E (.range .q (.lit 0) LO)) (fun _ ↦ false)) q = _
  rw [FormalRV.Audit.Shared.HoareLookupAddWriters.rangeValue_at de fuel _
      (SExpr.shr E HI) HI (.var "dim") (e z / 2 ^ hi) hi dim q _
      (valN_shr _ _ _ _ _ _ _ (hE z) (hHI z)) (hHI z) (valN_var _ _ _ _ _ hd'),
    FormalRV.Audit.Shared.HoareLookupAddWriters.rangeValue_at de fuel _ E (.lit 0) LO
      (e z) 0 lo q _ (hE z) (evalF_lit_any _ _ _ _) (hLO z), testBit_setRegN, Nat.zero_testBit]
  by_cases h1 : hi ≤ q ∧ q < dim
  · rw [ite_eq_left h1, ite_eq_right (by omega), ← Nat.shiftRight_eq_div_pow,
      Nat.testBit_shiftRight, show hi + (q - hi) = q by omega]
  · rw [ite_eq_right h1]
    by_cases h2 : 0 ≤ q ∧ q < lo
    · rw [ite_eq_left h2, ite_eq_right (by omega), Nat.sub_zero]
    · rw [ite_eq_right h2, ite_eq_left (by omega)]

theorem forgetRest_wordKet_clean {dim : Nat} (rs : List Nat) (hrs : ∀ w ∈ rs, w < dim)
    (u : Nat → Nat) (a : Nat → ℂ) (hu : ∀ z, z < 2 ^ dim → ∀ w ∈ rs, (u z).testBit w = false) :
    forgetRest dim rs (wordKet dim u a * (wordKet dim u a)ᴴ) =
      wordKet dim u a * (wordKet dim u a)ᴴ := by
  show forgetRest dim rs ((∑ z ∈ Finset.range (2 ^ dim), a z • word dim (u z)) *
      (∑ z ∈ Finset.range (2 ^ dim), a z • word dim (u z))ᴴ) =
    (∑ z ∈ Finset.range (2 ^ dim), a z • word dim (u z)) *
      (∑ z ∈ Finset.range (2 ^ dim), a z • word dim (u z))ᴴ
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, forgetRest_sum', forgetRest_smul]
  refine Finset.sum_congr rfl (fun z hz ↦ ?_)
  congr 1
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  congr 1
  exact forgetRest_word_pair_clean dim rs hrs (hu x (Finset.mem_range.mp hx))
    (hu z (Finset.mem_range.mp hz))

theorem wordKet_posSemidef (dim : Nat) (u : Nat → Nat) (a : Nat → ℂ) :
    (wordKet dim u a * (wordKet dim u a)ᴴ).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

/-- The parsed measuring row, and nothing else, determines the command's marginal pair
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

/-- A measuring parent's row, from the retained state of its command on every admitted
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
      rw [testBit_setRegN, ite_eq_left ⟨this.1, by omega⟩, Nat.zero_testBit])
  exact hst.trans hcl.symm

/-! ### Parsed phase columns -/

/-- the parsed column `Σ z < 2^dim . α(z) * (S * |E⟩_q[0, dim))`: a word with a phase -/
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
    valN_toN (valN_pow de fuel c _ _ 2 dim (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hd)),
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
  apply f_to_vec_congr
  intro q hq
  rw [FormalRV.Audit.Shared.HoareLookupAddWriters.rangeValue_at de fuel _
    E (.lit 0) (.var "dim") (e z) 0 dim q _ (hE z) (evalF_lit_any _ _ _ _)
    (valN_var _ _ _ _ _ hd'), ite_eq_left (by omega), Nat.sub_zero]

theorem phaseKet_wires (de : DefEnv) (fuel dim : Nat) (c : Ctx) (S E : SExpr)
    (hd : c.lookupVar "dim" = (dim : ℂ)) :
    restWires dim (Ket.wires de fuel c (phaseKet S E)) = [] := by
  have hw : Ket.wires de fuel c (phaseKet S E) = Ket.wires de fuel c (fullKet E) := by
    simp only [phaseKet, fullKet, Ket.wires]
  rw [hw]
  exact fullKet_wires de fuel dim c E hd

/-- the retained state of an admitted superposition, from a row's pair marginals -/
theorem _root_.FormalRV.Audit.Shared.WordContract.MargAction.on_input {dim : Nat} {C : BaseCom dim}
    {inp g : Nat → Nat} {R : List Nat}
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
    forgetRest_sum', forgetRest_smul]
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

/-- A measuring row from its pair marginals. -/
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
      rw [testBit_setRegN, ite_eq_left ⟨this.1, by omega⟩, Nat.zero_testBit]) a)

#verify_clean MargAction.afterS
#verify_clean MargAction.after
#verify_clean forgetRest_perm
#verify_clean margAction_of_gapBlock
#verify_clean block_of_gapState
#verify_clean phaseKet_toVec
#verify_clean phaseKet_wires
#verify_clean block_of_margAction

end FormalRV.Audit.SharedGadgets.WordContract

/-! ## Phase-corrected release cells with opaque phase commands

A cell measures wire `q` in the `X` basis into the fresh record `r` and, on outcome `1`, applies
a diagonal phase command `P` and flips the wire back. Only the phase `ω` of `P` is used, as a
caller reads it from `P`'s row. When `ω` carries the sign of the measured bit, the cell removes
its bit coherently and leaves a fair record. -/

namespace FormalRV.Audit.SharedGadgets.WordContract

open FormalRV.Audit.Shared.WordContract
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter (labelOf expand_outerOf)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)
open FormalRV.QParamSpec.Basis
  (mix mix_nil mix_append mix_smul XCov XCov_useq XCov_meas XCov_skip XCov_H XCov_X cEval_mix)
open FormalRV.QParamSpec.Basis (xConj)
open FormalRV.Audit.Shared.SemanticProof (phAct phAct_off)
open Matrix

/-- a phase command's row, as its action on every basis pair -/
theorem phase_outer_of_pair {dim : Nat} {P : BaseCom dim} {s : Nat → ℂ}
    (h : PairAction P id (fun z ↦ s z • word dim z)) (a b : Nat → Bool) :
    c_eval P (outerOf dim a b) =
      (s (bitWord a dim) * star (s (bitWord b dim))) • outerOf dim a b := by
  have h' := h (bitWord a dim) (bitWord b dim) (bitWord_lt a dim) (bitWord_lt b dim)
  simp only [id] at h'
  rw [outer_label_word, h', Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul]

#verify_clean phase_outer_of_pair

end FormalRV.Audit.SharedGadgets.WordContract

/-! ## Bit helpers shared by the measuring parents -/

namespace FormalRV.Audit.SharedGadgets.WordContract

open FormalRV.Audit.Shared.WordContract
open FormalRV.QParamSpec.Meaning

theorem testBit_setRegN_out {x b n v q : Nat} (h : q < b ∨ b + n ≤ q) :
    (setRegN x b n v).testBit q = x.testBit q := by
  rw [testBit_setRegN, ite_eq_right (by omega)]

theorem testBit_setRegN_in {x b n v q : Nat} (h1 : b ≤ q) (h2 : q < b + n) :
    (setRegN x b n v).testBit q = v.testBit (q - b) := by
  rw [testBit_setRegN, ite_eq_left ⟨h1, h2⟩]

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

#verify_clean setFrame_fix
#verify_clean gapRest_split3

end FormalRV.Audit.SharedGadgets.WordContract
