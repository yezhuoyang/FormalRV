import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareConstAddCoherent
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.ModAddSub.HoareModAddSubPlacement

/-! # `gidneyModAddSub` as a coherent leaf row at its placement

The measured no-carry adder on two rails of the register placed at `base`: `spec gidneyModAddSub`
is `∀ base < dim . ∀α .` over `Σ z < 2^dim . Σ a < 2^(bits+1) . Σ b < 2^(bits+1) .
α(z + 2^dim*(a + 2^(bits+1)*b))` in absolute coordinates — every wire named (the spectator word
`z` on the slices around the register and the record band), the `ensures` forgetting the record
band only.  The row is proved from the lowered body (`addNoCarry_superposition`, the same channel
the constant adders and `gLoop2` rest on): this unit is an arithmetic primitive and its own
callee's row (`gidneyAddNoCarry`, a per-basis row) is the boundary of the coherent chain.

§1 the row;  §2 the labels and the adder's action on them;  §3 the channel;  §4 the family as a
density;  §5 the row at its placement (`placed`, `parsed_at`);  §6 the cells reading the
per-basis consumers take (`cells_of_placed`).  The shape and the recipe are
`HoareConstAddCoherent`'s, without its preparation gates. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareModAddSubCoherent

open scoped BigOperators ComplexOrder
open FormalRV.Framework FormalRV.Framework.BaseCom Matrix FormalRV.Arithmetic FormalRV.Arithmetic
open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf outerOf_self)
open FormalRV.QParamSpec.Basis (mix cEval_mix)
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (sum_toVec)
open FormalRV.QParamSpec.BasisMixedEventDistance (forgetRest_normalized_mix)
open FormalRV.QParamSpec.BasisForget (mem_restWires restWires_lt)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open ResourceProof (gDefs gGadgets)
open HoareAddNoCarryCoherent (recs mem_recs addNoCarry_superposition)
open HoareAddNoCarryLabels (addAct final_read final_target_sum final_carry final_rest)
open ConstAdders (addNoCarryComAt)
open HoareConstAddCoherent (PlacedRow placedRow_iff_block writeBits_ite1 writeBits_ite3 clear_ite1 clear_ite3 testBit_div_pow)

/-! ## §1 The row -/

qparmspec_def row from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gidneyModAddSub"

def baseE : SExpr := .var "base"
def widthE : SExpr := .add (.var "bits") (.lit 1)
def railEnd : SExpr := .add baseE (.mul (.lit 3) widthE)
def recStart : SExpr := .var "cb"
def recEnd : SExpr := .add (.var "cb") (.var "bits")

/-- rail `r` of the placed register, `|·⟩_q[base+r, base+3*(bits+1)+r : 3)` -/
def rail (r : Nat) : Band :=
  .strided .q (if r = 0 then baseE else .add baseE (.lit r))
    (if r = 0 then railEnd else .add railEnd (.lit r)) (.lit 3)

def resultExpr : SExpr := .mod (.add (.var "a") (.var "b")) (.pow (.lit 2) widthE)

def spectW (lo hi : SExpr) : Writer := .ketE ((SExpr.var "z").shr lo) (.range .q lo hi)
def spect0 : Writer := .ketE (.var "z") (.range .q (.lit 0) baseE)

/-- the writers common to both sides, up to the record band -/
def core (d : SExpr) : Writer :=
  (((spect0.tensor (.ketE (.var "a") (rail 0))).tensor (.ketE d (rail 1))).tensor
    (.ketConst false (rail 2))).tensor (spectW railEnd recStart)

def input : Writer :=
  ((core (.var "b")).tensor (.ketConst false (.range .q recStart recEnd))).tensor
    (spectW recEnd (.var "dim"))
def output : Writer := (core resultExpr).tensor (spectW recEnd (.var "dim"))

def ampIdx : SExpr :=
  .add (.var "z") (.mul (.pow (.lit 2) (.var "dim"))
    (.add (.var "a") (.mul (.pow (.lit 2) widthE) (.var "b"))))

def family (w : Writer) : Ket :=
  .sum "z" (.pow (.lit 2) (.var "dim"))
    (.sum "a" (.pow (.lit 2) widthE)
      (.sum "b" (.pow (.lit 2) widthE) (.smul (.amp "α" ampIdx) (.w w))))

theorem source_fields :
    row.assumes = some { ket := family input } ∧ row.ensures = some { ket := family output } :=
  ⟨rfl, rfl⟩

theorem binders_shape : row.binders = [("base", some (.var "dim")), ("α", none)] := rfl

theorem outcomes_shape : row.outcomes = Outcomes.none := rfl

/-- the row's geometry at its placement; `n = bits + 1` is the register width -/
structure LayoutAt (dim off bits cb : Nat) : Prop where
  width : 1 ≤ bits
  records_after : off + 3 * (bits + 1) ≤ cb
  records_fit : cb + bits ≤ dim

/-- the values a context carries; `z`, `a`, `b` are the family's own binders -/
structure Values (c : Ctx) (dim off bits cb : Nat) : Prop where
  hdim : c.lookupVar "dim" = (dim : ℂ)
  hbits : c.lookupVar "bits" = (bits : ℂ)
  hcb : c.lookupVar "cb" = (cb : ℂ)
  hbase : c.lookupVar "base" = (off : ℂ)

theorem width_value (F : Nat) (c : Ctx) (dim off bits cb : Nat) (hv : Values c dim off bits cb) :
    SExpr.evalF gDefs F c widthE = ((bits + 1 : Nat) : ℂ) :=
  evalF_add_nat _ _ _ _ _ bits 1 (valN_var _ _ _ _ _ hv.hbits) (evalF_lit_any _ _ _ _)

theorem layout_of_requires (F dim off bits cb : Nat) (c : Ctx) (hv : Values c dim off bits cb)
    (hr : SProp'.holds gDefs F c row.requires) : LayoutAt dim off bits cb := by
  have hn := le_of_holds _ _ _ _ _ 1 bits (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hv.hbits) hr.1
  have hs := le_of_holds _ _ _ _ _ (off + 3 * (bits + 1)) cb
    (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hv.hbase)
      (evalF_mul_nat _ _ _ _ _ 3 (bits + 1) (evalF_lit_any _ _ _ _) (width_value F c dim off bits cb hv)))
    (valN_var _ _ _ _ _ hv.hcb) hr.2.1
  have hfit := le_of_holds _ _ _ _ _ (cb + bits) dim
    (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hv.hcb) (valN_var _ _ _ _ _ hv.hbits))
    (valN_var _ _ _ _ _ hv.hdim) hr.2.2
  exact ⟨hn, hs, hfit⟩

/-- the row's `requires` from the geometry, at any context carrying the values -/
theorem requires_of_layout (F : Nat) (c : Ctx) (dim off bits cb : Nat)
    (hv : Values c dim off bits cb) (h : LayoutAt dim off bits cb) :
    SProp'.holds gDefs F c row.requires := by
  have vb := valN_var gDefs F c "bits" bits hv.hbits
  have vc := valN_var gDefs F c "cb" cb hv.hcb
  have vd := valN_var gDefs F c "dim" dim hv.hdim
  have vbase := valN_var gDefs F c "base" off hv.hbase
  have v3 := evalF_mul_nat gDefs F c (.lit 3) widthE 3 (bits + 1) (evalF_lit_any _ _ _ _)
    (width_value F c dim off bits cb hv)
  have vend := evalF_add_nat gDefs F c baseE _ off (3 * (bits + 1)) vbase v3
  have vrec := evalF_add_nat gDefs F c (.var "cb") (.var "bits") cb bits vc vb
  exact ⟨holds_le _ _ _ _ _ 1 bits (evalF_lit_any _ _ _ _) vb h.width,
    holds_le _ _ _ _ _ _ _ vend vc h.records_after, holds_le _ _ _ _ _ _ _ vrec vd h.records_fit⟩

/-! ## §2 The labels and the adder's action on them -/

/-- the family's label before the call: rails `a`/`b`/`0` at the placement, clean records, the
spectator word everywhere else -/
def labIn (off n cb z a b : Nat) (q : Nat) : Bool :=
  if off ≤ q ∧ q < off + 3 * n then
    (if (q - off) % 3 = 0 then a.testBit ((q - off) / 3)
     else if (q - off) % 3 = 1 then b.testBit ((q - off) / 3) else false)
  else if cb ≤ q ∧ q < cb + (n - 1) then false
  else z.testBit q

/-- … and after: the target rail holds the sum -/
def labOut (off n cb z a b : Nat) : Nat → Bool := labIn off n cb z a ((a + b) % 2 ^ n)

/-- the measured adder on the family's label: the target rail ends with the sum, everything
else comes back -/
theorem channel_label (off n cb z a b : Nat) (hn : 2 ≤ n) :
    addAct off (n - 2) (labIn off n cb z a b) = labOut off n cb z a b := by
  set g := labIn off n cb z a b with hg
  have hclean : ∀ j, j ≤ n - 2 + 1 → g (off + 3 * j + 2) = false := by
    intro j hj
    rw [hg]; unfold labIn
    rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hread : ∀ j, j ≤ n - 2 + 1 → g (off + 3 * j) = a.testBit j := by
    intro j hj
    rw [hg]; unfold labIn
    rw [ite_eq_left (by omega), ite_eq_left (by omega), show (off + 3 * j - off) / 3 = j by omega]
  have htarget : ∀ j, j ≤ n - 2 + 1 → g (off + 3 * j + 1) = b.testBit j := by
    intro j hj
    rw [hg]; unfold labIn
    rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show (off + 3 * j + 1 - off) / 3 = j by omega]
  funext q
  unfold labOut
  rcases (show q < off ∨ (off ≤ q ∧ q < off + 3 * n ∧ (q - off) % 3 = 0) ∨
      (off ≤ q ∧ q < off + 3 * n ∧ (q - off) % 3 = 1) ∨
      (off ≤ q ∧ q < off + 3 * n ∧ (q - off) % 3 = 2) ∨ off + 3 * n ≤ q by omega) with
    hq | hq | hq | hq | hq
  · rw [final_rest off (n - 2) g hclean q (fun j hj ↦ by omega), hg]
    unfold labIn
    simp only [ite_eq_right (show ¬ (off ≤ q ∧ q < off + 3 * n) by omega)]
  · obtain ⟨j, hj, rfl⟩ : ∃ j, j ≤ n - 2 + 1 ∧ q = off + 3 * j :=
      ⟨(q - off) / 3, by omega, by omega⟩
    rw [final_read off (n - 2) g hclean j hj, hread j hj]
    unfold labIn
    rw [ite_eq_left (by omega), ite_eq_left (by omega), show (off + 3 * j - off) / 3 = j by omega]
  · obtain ⟨j, hj, rfl⟩ : ∃ j, j ≤ n - 2 + 1 ∧ q = off + 3 * j + 1 :=
      ⟨(q - off) / 3, by omega, by omega⟩
    rw [final_target_sum off (n - 2) g hclean a b hread htarget j hj]
    unfold labIn
    rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show (off + 3 * j + 1 - off) / 3 = j by omega, Nat.testBit_mod_two_pow]
    simp [show j < n by omega]
  · obtain ⟨j, hj, rfl⟩ : ∃ j, j ≤ n - 2 + 1 ∧ q = off + 3 * j + 2 :=
      ⟨(q - off) / 3, by omega, by omega⟩
    rw [final_carry off (n - 2) g hclean j hj]
    unfold labIn
    rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [final_rest off (n - 2) g hclean q (fun j hj ↦ by omega), hg]
    unfold labIn
    simp only [ite_eq_right (show ¬ (off ≤ q ∧ q < off + 3 * n) by omega)]

/-! ## §3 The channel -/

/-- the placed body: the measured adder of width `bits + 1` at `off` -/
noncomputable abbrev commandAt (dim off bits cb : Nat) : BaseCom dim :=
  addNoCarryComAt dim off (bits + 1) cb

theorem channel {ι : Type} (dim off bits cb : Nat) (h : LayoutAt dim off bits cb)
    (S : Finset ι) (α : ι → ℂ) (z a b : ι → Nat) :
    c_eval (commandAt dim off bits cb)
        (superOf dim S α (fun i ↦ labIn off (bits + 1) cb (z i) (a i) (b i))) =
      (1 / 2 : ℂ) ^ bits • mix dim (recs cb bits)
        (superOf dim S α (fun i ↦ labOut off (bits + 1) cb (z i) (a i) (b i))) := by
  have hw := h.width; have hra := h.records_after; have hrf := h.records_fit
  obtain ⟨J, hJ⟩ : ∃ J, bits = J + 1 := ⟨bits - 1, by omega⟩
  subst hJ
  have hadd := addNoCarry_superposition dim off J cb (by omega) (by omega) S α
    (fun i ↦ labIn off (J + 1 + 1) cb (z i) (a i) (b i))
    (fun i _ j hj ↦ by
      dsimp only; unfold labIn
      rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])
    (fun i _ k hk ↦ by
      dsimp only; unfold labIn
      rw [ite_eq_right (by omega), ite_eq_left (by omega)])
  change c_eval (addNoCarryComAt dim off (J + 2) cb) _ = _
  rw [hadd]
  congr 2
  apply FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr
  intro i _
  have := channel_label off (J + 1 + 1) cb (z i) (a i) (b i) (by omega)
  simpa only [show J + 1 + 1 - 2 = J by omega] using! this

/-! ## §4 The family as a density -/

abbrev Index := Nat × Nat × Nat

def indices (dim bits : Nat) : Finset Index :=
  Finset.range (2 ^ dim) ×ˢ (Finset.range (2 ^ (bits + 1)) ×ˢ Finset.range (2 ^ (bits + 1)))

def encode (dim bits : Nat) (p : Index) : Nat :=
  p.1 + 2 ^ dim * (p.2.1 + 2 ^ (bits + 1) * p.2.2)

noncomputable def amplitude (c : Ctx) (dim bits : Nat) (p : Index) : ℂ :=
  c.lookupAmp "α" (encode dim bits p)

/-- the member context: the binders the family opens, in its own order -/
def contextI (c : Ctx) (p : Index) : Ctx :=
  ((c.withVar "z" (p.1 : ℂ)).withVar "a" (p.2.1 : ℂ)).withVar "b" (p.2.2 : ℂ)

theorem mem_indices (dim bits : Nat) (p : Index) :
    p ∈ indices dim bits ↔ p.1 < 2 ^ dim ∧ p.2.1 < 2 ^ (bits + 1) ∧ p.2.2 < 2 ^ (bits + 1) := by
  simp [indices, Finset.mem_product]

theorem encode_injective (dim bits : Nat) (p q : Index) (hp : p ∈ indices dim bits)
    (hq : q ∈ indices dim bits) (h : encode dim bits p = encode dim bits q) : p = q := by
  rw [mem_indices] at hp hq
  have h1 : p.1 = q.1 := by
    have := congrArg (· % 2 ^ dim) h
    simpa [encode, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1, Nat.mod_eq_of_lt hq.1]
      using! this
  have h2 : p.2.1 + 2 ^ (bits + 1) * p.2.2 = q.2.1 + 2 ^ (bits + 1) * q.2.2 := by
    have := congrArg (· / 2 ^ dim) h
    simpa [encode, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hp.1,
      Nat.div_eq_of_lt hq.1] using! this
  have h21 : p.2.1 = q.2.1 := by
    have := congrArg (· % 2 ^ (bits + 1)) h2
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.2.1, Nat.mod_eq_of_lt hq.2.1]
      using! this
  have h22 : p.2.2 = q.2.2 := by
    have := congrArg (· / 2 ^ (bits + 1)) h2
    simpa [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hp.2.1,
      Nat.div_eq_of_lt hq.2.1] using! this
  exact Prod.ext h1 (Prod.ext h21 h22)

theorem values_withVar (c : Ctx) (dim off bits cb : Nat) (hv : Values c dim off bits cb)
    (s : String) (h : s ≠ "dim" ∧ s ≠ "bits" ∧ s ≠ "cb" ∧ s ≠ "base") (v : ℂ) :
    Values (c.withVar s v) dim off bits cb := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by simpa [Ctx.withVar, Ctx.lookupVar, h1, Ne.symm h1] using! hv.hdim,
    by simpa [Ctx.withVar, Ctx.lookupVar, h2, Ne.symm h2] using! hv.hbits,
    by simpa [Ctx.withVar, Ctx.lookupVar, h3, Ne.symm h3] using! hv.hcb,
    by simpa [Ctx.withVar, Ctx.lookupVar, h4, Ne.symm h4] using! hv.hbase⟩

theorem contextI_values (c : Ctx) (dim off bits cb : Nat) (hv : Values c dim off bits cb)
    (p : Index) : Values (contextI c p) dim off bits cb :=
  values_withVar _ _ _ _ _ (values_withVar _ _ _ _ _
    (values_withVar _ _ _ _ _ hv "z" (by decide) _) "a" (by decide) _) "b" (by decide) _

theorem contextI_z (c : Ctx) (p : Index) : (contextI c p).lookupVar "z" = (p.1 : ℂ) := by
  simp [contextI, Ctx.withVar, Ctx.lookupVar]

theorem contextI_a (c : Ctx) (p : Index) : (contextI c p).lookupVar "a" = (p.2.1 : ℂ) := by
  simp [contextI, Ctx.withVar, Ctx.lookupVar]

theorem contextI_b (c : Ctx) (p : Index) : (contextI c p).lookupVar "b" = (p.2.2 : ℂ) := by
  simp [contextI, Ctx.withVar, Ctx.lookupVar]

theorem family_vector (F : Nat) (c : Ctx) (dim off bits cb : Nat)
    (hv : Values c dim off bits cb) (w : Writer) (hw : isBasisWriter w = true) :
    Ket.toVec gDefs F c dim (family w) =
      ∑ p ∈ indices dim bits, amplitude c dim bits p •
        f_to_vec dim (basisOf gDefs F (contextI c p) w (fun _ ↦ false)) := by
  rw [family, sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 dim (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hv.hdim))]
  simp only [indices, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro z _
  have hv1 := values_withVar c dim off bits cb hv "z" (by decide) (z : ℂ)
  rw [sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (bits + 1) (evalF_lit_any _ _ _ _) (width_value F _ dim off bits cb hv1))]
  apply Finset.sum_congr rfl
  intro a _
  have hv2 := values_withVar _ dim off bits cb hv1 "a" (by decide) (a : ℂ)
  rw [sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (bits + 1) (evalF_lit_any _ _ _ _) (width_value F _ dim off bits cb hv2))]
  apply Finset.sum_congr rfl
  intro b _
  rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ hw]
  congr 1
  have hv3 := values_withVar _ dim off bits cb hv2 "b" (by decide) (b : ℂ)
  have hindex : SExpr.evalF gDefs F (((c.withVar "z" (z : ℂ)).withVar "a" (a : ℂ)).withVar "b"
      (b : ℂ)) ampIdx = ((z + 2 ^ dim * (a + 2 ^ (bits + 1) * b) : Nat) : ℂ) := by
    apply evalF_add_nat
    · exact valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])
    · apply evalF_mul_nat
      · exact valN_pow _ _ _ _ _ 2 dim (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hv3.hdim)
      · apply evalF_add_nat
        · exact valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])
        · apply evalF_mul_nat
          · exact valN_pow _ _ _ _ _ 2 (bits + 1) (evalF_lit_any _ _ _ _)
              (width_value F _ dim off bits cb hv3)
          · exact valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])
  rw [SExpr.evalF, hindex, toN_natCast]
  rfl

theorem family_density (F : Nat) (c : Ctx) (dim off bits cb : Nat)
    (hv : Values c dim off bits cb) (w : Writer) (hw : isBasisWriter w = true) :
    PreparedState gDefs F c dim { ket := family w } =
      superOf dim (indices dim bits) (amplitude c dim bits)
        (fun p ↦ basisOf gDefs F (contextI c p) w (fun _ ↦ false)) := by
  change Ket.toVec _ _ _ _ _ * (Ket.toVec _ _ _ _ _)ᴴ = _
  rw [family_vector F c dim off bits cb hv w hw]
  exact (superOf_eq_ket _ _ _ _).symm

/-! ### the writers' wires -/

theorem rail_wires (F : Nat) (c : Ctx) (dim off bits cb : Nat)
    (hv : Values c dim off bits cb) (r : Nat) :
    Band.wires gDefs F c (rail r) = strideWires (off + r) 3 (bits + 1) := by
  have hlo : SExpr.evalF gDefs F c (if r = 0 then baseE else .add baseE (.lit r)) =
      ((off + r : Nat) : ℂ) := by
    by_cases hr : r = 0
    · subst hr; simpa using! valN_var gDefs F c "base" off hv.hbase
    · rw [ite_eq_right hr]; exact evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hv.hbase) (evalF_lit_any _ _ _ _)
  have hhi : SExpr.evalF gDefs F c (if r = 0 then railEnd else .add railEnd (.lit r)) =
      ((off + 3 * (bits + 1) + r : Nat) : ℂ) := by
    have he : SExpr.evalF gDefs F c railEnd = ((off + 3 * (bits + 1) : Nat) : ℂ) :=
      evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hv.hbase)
        (evalF_mul_nat _ _ _ _ _ 3 (bits + 1) (evalF_lit_any _ _ _ _) (width_value F c dim off bits cb hv))
    by_cases hr : r = 0
    · subst hr; simpa using! he
    · rw [ite_eq_right hr]; exact evalF_add_nat _ _ _ _ _ _ _ he (evalF_lit_any _ _ _ _)
  rw [rail, wires_strided_q _ _ _ _ _ _ (off + r) (off + 3 * (bits + 1) + r) 3 hlo hhi
    (evalF_lit_any _ _ _ _) (by decide),
    show off + 3 * (bits + 1) + r - (off + r) + 3 - 1 = 3 * (bits + 1) + 3 - 1 by omega,
    stride_cells (bits + 1) 3 (by decide)]

theorem ends_value (F : Nat) (c : Ctx) (dim off bits cb : Nat)
    (hv : Values c dim off bits cb) :
    SExpr.evalF gDefs F c baseE = (off : ℂ) ∧
    SExpr.evalF gDefs F c railEnd = ((off + 3 * (bits + 1) : Nat) : ℂ) ∧
    SExpr.evalF gDefs F c recStart = (cb : ℂ) ∧
    SExpr.evalF gDefs F c recEnd = ((cb + bits : Nat) : ℂ) := by
  have hb := valN_var gDefs F c "base" off hv.hbase
  exact ⟨hb, evalF_add_nat _ _ _ _ _ _ _ hb
      (evalF_mul_nat _ _ _ _ _ 3 (bits + 1) (evalF_lit_any _ _ _ _) (width_value F c dim off bits cb hv)),
    valN_var _ _ _ _ _ hv.hcb,
    evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hv.hcb) (valN_var _ _ _ _ _ hv.hbits)⟩

/-- the input writer's wires, in tensor order -/
def inputList (dim off bits cb : Nat) : List Nat :=
  (((((strideWires 0 1 off ++ strideWires (off + 0) 3 (bits + 1)) ++
    strideWires (off + 1) 3 (bits + 1)) ++ strideWires (off + 2) 3 (bits + 1)) ++
    strideWires (off + 3 * (bits + 1)) 1 (cb - (off + 3 * (bits + 1)))) ++
    strideWires cb 1 (cb + bits - cb)) ++ strideWires (cb + bits) 1 (dim - (cb + bits))

/-- the output writer's wires: the same without the record band -/
def outputList (dim off bits cb : Nat) : List Nat :=
  ((((strideWires 0 1 off ++ strideWires (off + 0) 3 (bits + 1)) ++
    strideWires (off + 1) 3 (bits + 1)) ++ strideWires (off + 2) 3 (bits + 1)) ++
    strideWires (off + 3 * (bits + 1)) 1 (cb - (off + 3 * (bits + 1)))) ++
    strideWires (cb + bits) 1 (dim - (cb + bits))

theorem core_wires (F : Nat) (c : Ctx) (dim off bits cb : Nat) (hv : Values c dim off bits cb)
    (e : SExpr) :
    Writer.wires gDefs F c (core e) =
      (((strideWires 0 1 off ++ strideWires (off + 0) 3 (bits + 1)) ++
        strideWires (off + 1) 3 (bits + 1)) ++ strideWires (off + 2) 3 (bits + 1)) ++
      strideWires (off + 3 * (bits + 1)) 1 (cb - (off + 3 * (bits + 1))) := by
  obtain ⟨hb, he, hc, _⟩ := ends_value F c dim off bits cb hv
  have s0 := wires_range_q gDefs F c (.lit 0) baseE 0 off (evalF_lit_any _ _ _ _) hb
  have s1 := wires_range_q gDefs F c railEnd recStart (off + 3 * (bits + 1)) cb he hc
  simp only [core, spect0, spectW, Writer.wires, rail_wires F c dim off bits cb hv, s0, s1,
    Nat.sub_zero, List.append_assoc]

theorem input_wires (F : Nat) (c : Ctx) (dim off bits cb : Nat)
    (hv : Values c dim off bits cb) :
    Writer.wires gDefs F c input = inputList dim off bits cb := by
  obtain ⟨_, _, hc, hce⟩ := ends_value F c dim off bits cb hv
  have sr := wires_range_q gDefs F c recStart recEnd cb (cb + bits) hc hce
  have st := wires_range_q gDefs F c recEnd (.var "dim") (cb + bits) dim hce
    (valN_var _ _ _ _ _ hv.hdim)
  simp only [input, spectW, Writer.wires, core_wires F c dim off bits cb hv, sr, st, inputList,
    List.append_assoc]

theorem output_wires (F : Nat) (c : Ctx) (dim off bits cb : Nat)
    (hv : Values c dim off bits cb) :
    Writer.wires gDefs F c output = outputList dim off bits cb := by
  obtain ⟨_, _, _, hce⟩ := ends_value F c dim off bits cb hv
  have st := wires_range_q gDefs F c recEnd (.var "dim") (cb + bits) dim hce
    (valN_var _ _ _ _ _ hv.hdim)
  simp only [output, spectW, Writer.wires, core_wires F c dim off bits cb hv, st, outputList,
    List.append_assoc]

/-- the `assumes` names every wire -/
theorem input_covers (dim off bits cb : Nat) (h : LayoutAt dim off bits cb) (q : Nat)
    (hq : q < dim) : q ∈ inputList dim off bits cb := by
  have := h.width; have := h.records_after; have := h.records_fit
  simp only [inputList, List.mem_append, FormalRV.QParamSpec.BasisRail.mem_stride1, mem_stride3]
  omega

/-- the `ensures` names every wire but the record band … -/
theorem output_covers (dim off bits cb : Nat) (h : LayoutAt dim off bits cb) (q : Nat)
    (hq : q < dim) (hrec : ¬ (cb ≤ q ∧ q < cb + bits)) : q ∈ outputList dim off bits cb := by
  have := h.width; have := h.records_after; have := h.records_fit
  simp only [outputList, List.mem_append, FormalRV.QParamSpec.BasisRail.mem_stride1, mem_stride3]
  omega

/-- … and no record wire -/
theorem output_no_record (dim off bits cb : Nat) (h : LayoutAt dim off bits cb) (q : Nat)
    (hq : q ∈ outputList dim off bits cb) : ¬ (cb ≤ q ∧ q < cb + bits) := by
  have := h.width; have := h.records_after; have := h.records_fit
  simp only [outputList, List.mem_append, FormalRV.QParamSpec.BasisRail.mem_stride1, mem_stride3] at hq
  omega

/-! ### the writers, pointwise -/

/-- the `assumes` writer on a clean background writes the channel's input label -/
theorem input_basis (F : Nat) (c : Ctx) (dim off bits cb : Nat) (hv : Values c dim off bits cb)
    (h : LayoutAt dim off bits cb) (z a b : Nat) (hz : c.lookupVar "z" = (z : ℂ))
    (ha : c.lookupVar "a" = (a : ℂ)) (hb : c.lookupVar "b" = (b : ℂ)) (hzlt : z < 2 ^ dim) :
    basisOf gDefs F c input (fun _ ↦ false) = labIn off (bits + 1) cb z a b := by
  have := h.width; have := h.records_after; have := h.records_fit
  obtain ⟨hbe, he, hc, hce⟩ := ends_value F c dim off bits cb hv
  have hR0 := rail_wires F c dim off bits cb hv 0
  have hR1 := rail_wires F c dim off bits cb hv 1
  have hR2 := rail_wires F c dim off bits cb hv 2
  have s0 := wires_range_q gDefs F c (.lit 0) baseE 0 off (evalF_lit_any _ _ _ _) hbe
  have s1 := wires_range_q gDefs F c railEnd recStart (off + 3 * (bits + 1)) cb he hc
  have sr := wires_range_q gDefs F c recStart recEnd cb (cb + bits) hc hce
  have st := wires_range_q gDefs F c recEnd (.var "dim") (cb + bits) dim hce
    (valN_var _ _ _ _ _ hv.hdim)
  have vz : toN (SExpr.evalF gDefs F c (.var "z")) = z := valN_toN (valN_var _ _ _ _ _ hz)
  have va : toN (SExpr.evalF gDefs F c (.var "a")) = a := valN_toN (valN_var _ _ _ _ _ ha)
  have vb : toN (SExpr.evalF gDefs F c (.var "b")) = b := valN_toN (valN_var _ _ _ _ _ hb)
  have vs (lo : SExpr) (l : Nat) (hl : SExpr.evalF gDefs F c lo = (l : ℂ)) :
      toN (SExpr.evalF gDefs F c ((SExpr.var "z").shr lo)) = z / 2 ^ l :=
    valN_toN (valN_shr _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hz) hl)
  have hhigh : ∀ q, dim ≤ q → z.testBit q = false := fun q hq ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hzlt (Nat.pow_le_pow_right (by norm_num) hq))
  funext q
  simp only [input, core, spect0, spectW, basisOf]
  simp only [hR0, hR1, hR2, s0, s1, sr, st, vz, va, vb, vs _ _ he, vs _ _ hce]
  simp only [writeBits_ite1, writeBits_ite3, clear_ite1, clear_ite3, testBit_div_pow]
  simp only [labIn]
  rcases (show q < off ∨ (off ≤ q ∧ q < off + 3 * (bits + 1) ∧ (q - off) % 3 = 0) ∨
      (off ≤ q ∧ q < off + 3 * (bits + 1) ∧ (q - off) % 3 = 1) ∨
      (off ≤ q ∧ q < off + 3 * (bits + 1) ∧ (q - off) % 3 = 2) ∨
      (off + 3 * (bits + 1) ≤ q ∧ q < cb) ∨ (cb ≤ q ∧ q < cb + bits) ∨
      (cb + bits ≤ q ∧ q < dim) ∨ dim ≤ q by omega) with
    h | h | h | h | h | h | h | h <;>
  simp (disch := omega) only [ite_eq_left, ite_eq_right] <;>
  first | rfl | (congr 1; omega) | (rw [hhigh q (by omega)])

theorem result_value (F : Nat) (c : Ctx) (dim off bits cb : Nat) (hv : Values c dim off bits cb)
    (a b : Nat) (ha : c.lookupVar "a" = (a : ℂ)) (hb : c.lookupVar "b" = (b : ℂ)) :
    SExpr.evalF gDefs F c resultExpr = (((a + b) % 2 ^ (bits + 1) : Nat) : ℂ) := by
  exact valN_mod _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ ha)
    (valN_var _ _ _ _ _ hb))
    (valN_pow _ _ _ _ _ 2 (bits + 1) (evalF_lit_any _ _ _ _) (width_value F c dim off bits cb hv))
    (Nat.two_pow_pos _)

/-- the `ensures` writer on a clean background writes the channel's output label -/
theorem output_basis (F : Nat) (c : Ctx) (dim off bits cb : Nat) (hv : Values c dim off bits cb)
    (h : LayoutAt dim off bits cb) (z a b : Nat) (hz : c.lookupVar "z" = (z : ℂ))
    (ha : c.lookupVar "a" = (a : ℂ)) (hb : c.lookupVar "b" = (b : ℂ)) (hzlt : z < 2 ^ dim) :
    basisOf gDefs F c output (fun _ ↦ false) = labOut off (bits + 1) cb z a b := by
  have := h.width; have := h.records_after; have := h.records_fit
  obtain ⟨hbe, he, hc, hce⟩ := ends_value F c dim off bits cb hv
  have hR0 := rail_wires F c dim off bits cb hv 0
  have hR1 := rail_wires F c dim off bits cb hv 1
  have hR2 := rail_wires F c dim off bits cb hv 2
  have s0 := wires_range_q gDefs F c (.lit 0) baseE 0 off (evalF_lit_any _ _ _ _) hbe
  have s1 := wires_range_q gDefs F c railEnd recStart (off + 3 * (bits + 1)) cb he hc
  have st := wires_range_q gDefs F c recEnd (.var "dim") (cb + bits) dim hce
    (valN_var _ _ _ _ _ hv.hdim)
  have vz : toN (SExpr.evalF gDefs F c (.var "z")) = z := valN_toN (valN_var _ _ _ _ _ hz)
  have va : toN (SExpr.evalF gDefs F c (.var "a")) = a := valN_toN (valN_var _ _ _ _ _ ha)
  have vr : toN (SExpr.evalF gDefs F c resultExpr) = (a + b) % 2 ^ (bits + 1) :=
    valN_toN (result_value F c dim off bits cb hv a b ha hb)
  have vs (lo : SExpr) (l : Nat) (hl : SExpr.evalF gDefs F c lo = (l : ℂ)) :
      toN (SExpr.evalF gDefs F c ((SExpr.var "z").shr lo)) = z / 2 ^ l :=
    valN_toN (valN_shr _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hz) hl)
  have hhigh : ∀ q, dim ≤ q → z.testBit q = false := fun q hq ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hzlt (Nat.pow_le_pow_right (by norm_num) hq))
  funext q
  simp only [output, core, spect0, spectW, basisOf]
  simp only [hR0, hR1, hR2, s0, s1, st, vz, va, vr, vs _ _ he, vs _ _ hce]
  simp only [writeBits_ite1, writeBits_ite3, clear_ite3, testBit_div_pow]
  simp only [labOut, labIn]
  rcases (show q < off ∨ (off ≤ q ∧ q < off + 3 * (bits + 1) ∧ (q - off) % 3 = 0) ∨
      (off ≤ q ∧ q < off + 3 * (bits + 1) ∧ (q - off) % 3 = 1) ∨
      (off ≤ q ∧ q < off + 3 * (bits + 1) ∧ (q - off) % 3 = 2) ∨
      (off + 3 * (bits + 1) ≤ q ∧ q < cb) ∨ (cb ≤ q ∧ q < cb + bits) ∨
      (cb + bits ≤ q ∧ q < dim) ∨ dim ≤ q by omega) with
    h | h | h | h | h | h | h | h <;>
  simp (disch := omega) only [ite_eq_left, ite_eq_right] <;>
  first | rfl | (congr 1; omega) | (rw [hhigh q (by omega)])

/-! ## §5 The row at its placement -/

/-- the member context at complex binder values (the family's sums iterate `↑j`) -/
def ctxC (c : Ctx) (x y w : ℂ) : Ctx := ((c.withVar "z" x).withVar "a" y).withVar "b" w

theorem ctxC_values (c : Ctx) (dim off bits cb : Nat) (hv : Values c dim off bits cb)
    (x y w : ℂ) : Values (ctxC c x y w) dim off bits cb :=
  values_withVar _ _ _ _ _ (values_withVar _ _ _ _ _
    (values_withVar _ _ _ _ _ hv "z" (by decide) _) "a" (by decide) _) "b" (by decide) _

theorem family_mem (F : Nat) (c : Ctx) (dim off bits cb : Nat) (hv : Values c dim off bits cb)
    (w : Writer) (L : List Nat)
    (hL : ∀ x y v : ℂ, Writer.wires gDefs F (ctxC c x y v) w = L) (q : Nat) :
    q ∈ Ket.wires gDefs F c (family w) ↔ q ∈ L := by
  have hdim := valN_pow gDefs F c (.lit 2) (.var "dim") 2 dim (evalF_lit_any _ _ _ _)
    (valN_var _ _ _ _ _ hv.hdim)
  have hw1 : ∀ x : ℂ, SExpr.evalF gDefs F (c.withVar "z" x) (.pow (.lit 2) widthE) =
      ((2 ^ (bits + 1) : Nat) : ℂ) := fun x ↦ valN_pow _ _ _ _ _ 2 (bits + 1) (evalF_lit_any _ _ _ _)
    (width_value F _ dim off bits cb (values_withVar c dim off bits cb hv "z" (by decide) x))
  have hw2 : ∀ x y : ℂ, SExpr.evalF gDefs F ((c.withVar "z" x).withVar "a" y)
      (.pow (.lit 2) widthE) = ((2 ^ (bits + 1) : Nat) : ℂ) := fun x y ↦
    valN_pow _ _ _ _ _ 2 (bits + 1) (evalF_lit_any _ _ _ _) (width_value F _ dim off bits cb
      (values_withVar _ dim off bits cb (values_withVar c dim off bits cb hv "z" (by decide) x)
        "a" (by decide) y))
  simp only [family, Ket.wires, List.mem_flatMap]
  constructor
  · rintro ⟨x, _, y, _, v, _, hq⟩
    rwa [show ((c.withVar "z" x).withVar "a" y).withVar "b" v = ctxC c x y v from rfl, hL] at hq
  · intro hq
    refine ⟨0, ?_, 0, ?_, 0, ?_, ?_⟩
    · simp only [valN_toN hdim, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
        List.mem_range, List.mem_singleton]
      exact ⟨0, Nat.two_pow_pos _, by simp⟩
    · simp only [valN_toN (hw1 0), List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
        List.mem_range, List.mem_singleton]
      exact ⟨0, Nat.two_pow_pos _, by simp⟩
    · simp only [valN_toN (hw2 0 0), List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
        List.mem_range, List.mem_singleton]
      exact ⟨0, Nat.two_pow_pos _, by simp⟩
    · rwa [show ((c.withVar "z" (0 : ℂ)).withVar "a" (0 : ℂ)).withVar "b" (0 : ℂ) =
        ctxC c 0 0 0 from rfl, hL]

/-- the `assumes` names every wire: nothing is forgotten on the input side -/
theorem input_names_all (F : Nat) (c : Ctx) (dim off bits cb : Nat)
    (hv : Values c dim off bits cb) (h : LayoutAt dim off bits cb) :
    restWires dim (Ket.wires gDefs F c (family input)) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  obtain ⟨hlt, hno⟩ := mem_restWires _ _ q hq
  apply hno
  rw [family_mem F c dim off bits cb hv _ _ (fun x y v ↦ input_wires F _ dim off bits cb
    (ctxC_values c dim off bits cb hv x y v))]
  exact input_covers dim off bits cb h q hlt

/-- the row's `ensures` names no record wire -/
theorem records_rest (F : Nat) (c : Ctx) (dim off bits cb : Nat)
    (hv : Values c dim off bits cb) (h : LayoutAt dim off bits cb) :
    ∀ q ∈ recs cb bits, q ∈ restWires dim (Ket.wires gDefs F c (family output)) := by
  have := h.width; have := h.records_after; have := h.records_fit
  intro q hq
  obtain ⟨k, hk, rfl⟩ := (mem_recs cb bits q).mp hq
  simp only [restWires, List.mem_filter, List.mem_range, decide_eq_true_eq]
  refine ⟨by omega, fun hw ↦ ?_⟩
  rw [family_mem F c dim off bits cb hv _ _ (fun x y v ↦ output_wires F _ dim off bits cb
    (ctxC_values c dim off bits cb hv x y v))] at hw
  exact output_no_record dim off bits cb h _ hw ⟨by omega, by omega⟩

/-- a wire the `ensures` forgets is a record wire -/
theorem rest_is_record (F : Nat) (c : Ctx) (dim off bits cb : Nat)
    (hv : Values c dim off bits cb) (h : LayoutAt dim off bits cb) (w : Nat)
    (hw : w ∈ restWires dim (Ket.wires gDefs F c (family output))) :
    cb ≤ w ∧ w < cb + bits := by
  obtain ⟨hlt, hno⟩ := mem_restWires _ _ w hw
  by_contra hc
  apply hno
  rw [family_mem F c dim off bits cb hv _ _ (fun x y v ↦ output_wires F _ dim off bits cb
    (ctxC_values c dim off bits cb hv x y v))]
  exact output_covers dim off bits cb h w hlt hc

/-- the channel on the parsed family: the prepared `assumes` goes to the prepared `ensures`
with the record band in the uniform mixture -/
theorem source_channel (F : Nat) (c : Ctx) (dim off bits cb : Nat)
    (hv : Values c dim off bits cb) (h : LayoutAt dim off bits cb) :
    c_eval (commandAt dim off bits cb) (PreparedState gDefs F c dim { ket := family input }) =
      (1 / 2 : ℂ) ^ bits • mix dim (recs cb bits)
        (PreparedState gDefs F c dim { ket := family output }) := by
  rw [family_density F c dim off bits cb hv input rfl, family_density F c dim off bits cb hv
    output rfl]
  have hin : ∀ p ∈ indices dim bits,
      basisOf gDefs F (contextI c p) input (fun _ ↦ false) =
        labIn off (bits + 1) cb p.1 p.2.1 p.2.2 := by
    intro p hp
    rw [mem_indices] at hp
    exact input_basis F (contextI c p) dim off bits cb (contextI_values c dim off bits cb hv p) h
      p.1 p.2.1 p.2.2 (contextI_z c p) (contextI_a c p) (contextI_b c p) hp.1
  have hout : ∀ p ∈ indices dim bits,
      basisOf gDefs F (contextI c p) output (fun _ ↦ false) =
        labOut off (bits + 1) cb p.1 p.2.1 p.2.2 := by
    intro p hp
    rw [mem_indices] at hp
    exact output_basis F (contextI c p) dim off bits cb (contextI_values c dim off bits cb hv p)
      h p.1 p.2.1 p.2.2 (contextI_z c p) (contextI_a c p) (contextI_b c p) hp.1
  rw [FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr dim _ _ _ _ hin, FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr dim _ _ _ _ hout]
  exact channel dim off bits cb h (indices dim bits) (amplitude c dim bits)
    (fun p ↦ p.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2)

theorem prepared (F : Nat) (c : Ctx) (dim off bits cb : Nat) (hv : Values c dim off bits cb)
    (h : LayoutAt dim off bits cb) :
    PreparedAt row gDefs F c dim (commandAt dim off bits cb) := by
  intro ρ hρ
  obtain ⟨a, ha, rfl⟩ := hρ
  rw [source_fields.1] at ha
  cases Option.some.inj ha
  rw [source_fields.1, source_fields.2]
  change satisfiesKetStab gDefs F c dim (family output) _
  unfold satisfiesKetStab
  rw [source_channel F c dim off bits cb hv h]
  have key := forgetRest_normalized_mix dim (recs cb bits) _
    (records_rest F c dim off bits cb hv h) (PreparedState gDefs F c dim { ket := family output })
  rw [FormalRV.Audit.Gidney2025.HoareAddNoCarryCoherent.recs_length] at key
  exact key

/-- the amplitude binder does not touch the numeric values -/
theorem values_amps (c : Ctx) (dim off bits cb : Nat) (hv : Values c dim off bits cb)
    (α : ℕ → ℂ) : Values { c with amps := ("α", α) :: c.amps } dim off bits cb :=
  ⟨hv.hdim, hv.hbits, hv.hcb, hv.hbase⟩

/-- the placement binder overrides `base` -/
theorem values_withBase (c : Ctx) (dim off0 bits cb : Nat) (hv : Values c dim off0 bits cb)
    (off : Nat) : Values (c.withVar "base" (off : ℂ)) dim off bits cb :=
  ⟨by simpa [Ctx.withVar, Ctx.lookupVar] using! hv.hdim,
    by simpa [Ctx.withVar, Ctx.lookupVar] using! hv.hbits,
    by simpa [Ctx.withVar, Ctx.lookupVar] using! hv.hcb,
    by simp [Ctx.withVar, Ctx.lookupVar]⟩

/-- The row's clause at one amplitude, proved from the lowered body -/
theorem block_clause (F : Nat) (c : Ctx) (dim off bits cb : Nat) (hv : Values c dim off bits cb)
    (α : ℕ → ℂ) (hr : SProp'.holds gDefs F { c with amps := ("α", α) :: c.amps } row.requires) :
    BlockAt row gDefs F { c with amps := ("α", α) :: c.amps } dim (commandAt dim off bits cb) := by
  set cc : Ctx := { c with amps := ("α", α) :: c.amps } with hcc
  have hvc : Values cc dim off bits cb := values_amps c dim off bits cb hv α
  have h := layout_of_requires F dim off bits cb cc hvc hr
  refine PreparedAt.block_of_avoids row gDefs F cc _ { ket := family input }
    { ket := family output } source_fields.1 source_fields.2 rfl rfl (fun q hq ↦ ?_)
    (fun q hq ↦ ?_) (prepared F cc dim off bits cb hvc h)
  · rw [family_mem F cc dim off bits cb hvc _ _ (fun x y v ↦ output_wires F _ dim off bits cb
      (ctxC_values cc dim off bits cb hvc x y v))] at hq
    rw [family_mem F cc dim off bits cb hvc _ _ (fun x y v ↦ input_wires F _ dim off bits cb
      (ctxC_values cc dim off bits cb hvc x y v))]
    simp only [inputList, outputList, List.mem_append] at hq ⊢
    tauto
  · rw [input_names_all F cc dim off bits cb hvc h] at hq
    exact (List.not_mem_nil hq).elim

/-- the row's body at its placement binder: `∀α . requires → BlockAt` at `base := off` -/
theorem placed (F : Nat) (c : Ctx) (dim off bits cb : Nat) (hv : Values c dim off bits cb) :
    underBinders gDefs F row.binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc row.requires → BlockAt row gDefs F cc dim (commandAt dim off bits cb))
    := by
  rw [binders_shape]
  intro α hr
  exact block_clause F c dim off bits cb hv α hr

/-- The row at every placement -/
theorem placed_row (F : Nat) (c : Ctx) (dim off0 bits cb : Nat) (hv : Values c dim off0 bits cb) :
    PlacedRow row gDefs F c dim (fun off ↦ commandAt dim off bits cb) :=
  fun off _ ↦ placed F _ dim off bits cb (values_withBase c dim off0 bits cb hv off)

/-- the discharged row is bound to the parsed call at accumulator `off` (the lowering of the
placed call `… @ shift(off)`) -/
theorem parsed_at (F G : Nat) (c : Ctx) (dim off bits cb : Nat) (env : VarEnv)
    (aenv : ArrEnv) (args : List GExpr) (he : args.map (fun e ↦ e.eval env aenv) = [bits, cb])
    (hv : Values c dim off bits cb) :
    ∃ C : BaseCom dim,
      (elabAt gGadgets aenv (G + 21) env (.call "gidneyModAddSub" args .idM)).toBaseCom
        aenv dim env off = some C ∧
      underBinders gDefs F row.binders.tail c (fun cc ↦
        SProp'.holds gDefs F cc row.requires → BlockAt row gDefs F cc dim C) ∧
      row.outcomes = Outcomes.none :=
  ⟨commandAt dim off bits cb, HoareModAddSubPlacement.call_lower dim off bits cb G env aenv args he,
    placed F c dim off bits cb hv, rfl⟩

/-! ## §6 The placed row consumed at one label — the cells triple from the row alone -/

def ampCtx (c : Ctx) (g : ℕ → ℂ) : Ctx := { c with amps := ("α", g) :: c.amps }

def delta (dim bits : Nat) (p0 : Index) : ℕ → ℂ :=
  fun n ↦ if n = encode dim bits p0 then 1 else 0

theorem delta_amplitude (c : Ctx) (dim bits : Nat) (p0 : Index) (hm : p0 ∈ indices dim bits)
    (p : Index) (hp : p ∈ indices dim bits) :
    amplitude (ampCtx c (delta dim bits p0)) dim bits p = if p = p0 then 1 else 0 := by
  have hamp : amplitude (ampCtx c (delta dim bits p0)) dim bits p =
      delta dim bits p0 (encode dim bits p) := by
    simp [amplitude, ampCtx, Ctx.lookupAmp]
  rw [hamp, delta]
  by_cases h : p = p0
  · rw [ite_eq_left (by rw [h]), ite_eq_left h]
  · rw [ite_eq_right (fun e ↦ h (encode_injective dim bits p _ hp hm e)), ite_eq_right h]

/-- the family at the one-label amplitude is that label's basis vector -/
theorem family_delta (F : Nat) (c : Ctx) (dim off bits cb : Nat) (hv : Values c dim off bits cb)
    (w : Writer) (hw : isBasisWriter w = true) (p0 : Index) (hm : p0 ∈ indices dim bits) :
    Ket.toVec gDefs F (ampCtx c (delta dim bits p0)) dim (family w) =
      f_to_vec dim (basisOf gDefs F (contextI (ampCtx c (delta dim bits p0)) p0) w
        (fun _ ↦ false)) := by
  rw [family_vector F (ampCtx c (delta dim bits p0)) dim off bits cb
    (values_amps c dim off bits cb hv _) w hw, Finset.sum_eq_single p0]
  · rw [delta_amplitude c dim bits p0 hm _ hm, ite_eq_left rfl, one_smul]
  · intro p hp hne
    rw [delta_amplitude c dim bits p0 hm p hp, ite_eq_right hne, zero_smul]
  · intro h; exact absurd hm h

/-- The cells triple from the placed row alone -/
theorem cells_of_placed (F : Nat) (c : Ctx) (dim off bits cb : Nat)
    (hv : Values c dim off bits cb) (h : LayoutAt dim off bits cb)
    (a b : Nat) (ha : a < 2 ^ (bits + 1)) (hb : b < 2 ^ (bits + 1))
    (L M : List (Nat × Bool)) (hLd : ∀ p ∈ L, p.1 < dim)
    (hL : ∀ f : Nat → Bool, (∀ p ∈ L, f p.1 = p.2) →
      ∀ q, q < dim → f q = labIn off (bits + 1) cb (bitWord f dim) a b q)
    (hMd : ∀ p ∈ M, p.1 < dim) (hMrec : ∀ p ∈ M, ¬ (cb ≤ p.1 ∧ p.1 < cb + bits))
    (hM : ∀ z, z < 2 ^ dim → ∀ p ∈ M, labOut off (bits + 1) cb z a b p.1 = p.2)
    (C : BaseCom dim)
    (hB : underBinders gDefs F row.binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc row.requires → BlockAt row gDefs F cc dim C)) :
    Triple (satCells dim L) C (satCells dim M) := by
  apply triple_of_basis_support _ _ _ hLd
  intro f hf
  set z := bitWord f dim with hz
  have hzlt : z < 2 ^ dim := bitWord_lt f dim
  have hm : (z, a, b) ∈ indices dim bits := (mem_indices dim bits _).mpr ⟨hzlt, ha, hb⟩
  set cc : Ctx := ampCtx c (delta dim bits (z, a, b)) with hcc
  have hvc : Values cc dim off bits cb := values_amps c dim off bits cb hv _
  have hBA : BlockAt row gDefs F cc dim C := by
    rw [binders_shape] at hB
    simp only [List.tail_cons, underBinders] at hB
    exact hB _ (requires_of_layout F cc dim off bits cb hvc h)
  have hin : Ket.toVec gDefs F cc dim (family input) = f_to_vec dim f := by
    rw [family_delta F c dim off bits cb hv input rfl (z, a, b) hm,
      input_basis F _ dim off bits cb (contextI_values cc dim off bits cb hvc (z, a, b)) h z a b
        (contextI_z _ _) (contextI_a _ _) (contextI_b _ _) hzlt]
    exact (f_to_vec_congr dim _ _ (hL f hf)).symm
  have hout : Ket.toVec gDefs F cc dim (family output) =
      f_to_vec dim (labOut off (bits + 1) cb z a b) := by
    rw [family_delta F c dim off bits cb hv output rfl (z, a, b) hm,
      output_basis F _ dim off bits cb (contextI_values cc dim off bits cb hvc (z, a, b)) h z a b
        (contextI_z _ _) (contextI_a _ _) (contextI_b _ _) hzlt]
  have hA : AssertionHolds gDefs F cc dim row.assumes (outerOf dim f f) := by
    rw [source_fields.1]
    show satisfiesKetStab gDefs F cc dim (family input) (outerOf dim f f)
    unfold satisfiesKetStab
    rw [input_names_all F cc dim off bits cb hvc h, hin]
    rfl
  have hE := hBA _ hA
  rw [source_fields.2] at hE
  change satisfiesKetStab gDefs F cc dim (family output) _ at hE
  unfold satisfiesKetStab at hE
  rw [hout] at hE
  have hnamed : ∀ p ∈ M, ∀ w ∈ restWires dim (Ket.wires gDefs F cc (family output)),
      p.1 ≠ w := by
    intro p hp w hw e
    exact hMrec p hp (e ▸ rest_is_record F cc dim off bits cb hvc h w hw)
  have hpsd : (c_eval C (outerOf dim f f)).PosSemidef :=
    c_eval_psd_preserving C _ (Matrix.posSemidef_self_mul_conjTranspose _)
  refine satCells_of_forgetRest _ _ hMd (restWires_lt _ _) hnamed _ hpsd ?_
  rw [hE]
  refine satCells_forgetRest _ _ hnamed _ ?_
  exact satCells_outerOf _ hMd _ _ (hM z hzlt) (hM z hzlt)

/-- a basis input pinned on the three rails and the record band is the row's input label at its
own spectator bits -/
theorem labIn_of_facts (dim off bits cb a b : Nat) (f : Nat → Bool)
    (h0 : ∀ i, i < bits + 1 → f (off + 3 * i) = a.testBit i)
    (h1 : ∀ i, i < bits + 1 → f (off + (3 * i + 1)) = b.testBit i)
    (h2 : ∀ i, i < bits + 1 → f (off + (3 * i + 2)) = false)
    (hrec : ∀ k, k < bits → f (cb + k) = false) :
    ∀ q, q < dim → f q = labIn off (bits + 1) cb (bitWord f dim) a b q := by
  intro q hq
  unfold labIn
  by_cases hr : off ≤ q ∧ q < off + 3 * (bits + 1)
  · rw [ite_eq_left hr]
    rcases (show (q - off) % 3 = 0 ∨ (q - off) % 3 = 1 ∨ (q - off) % 3 = 2 by omega) with
      h | h | h
    · rw [ite_eq_left h]
      have := h0 ((q - off) / 3) (by omega)
      rwa [show off + 3 * ((q - off) / 3) = q by omega] at this
    · rw [ite_eq_right (by omega), ite_eq_left h]
      have := h1 ((q - off) / 3) (by omega)
      rwa [show off + (3 * ((q - off) / 3) + 1) = q by omega] at this
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have := h2 ((q - off) / 3) (by omega)
      rwa [show off + (3 * ((q - off) / 3) + 2) = q by omega] at this
  · rw [ite_eq_right hr]
    by_cases hrc : cb ≤ q ∧ q < cb + (bits + 1 - 1)
    · rw [ite_eq_left hrc]
      have := hrec (q - cb) (by omega)
      rwa [show cb + (q - cb) = q by omega] at this
    · rw [ite_eq_right hrc]
      exact (testBit_bitWord f dim q hq).symm

theorem labOut_rail0 (off bits cb z a b i : Nat) (hi : i < bits + 1) :
    labOut off (bits + 1) cb z a b (off + 3 * i) = a.testBit i := by
  unfold labOut labIn
  rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left (by omega), show (off + 3 * i - off) / 3 = i by omega]

theorem labOut_rail1 (off bits cb z a b i : Nat) (hi : i < bits + 1) :
    labOut off (bits + 1) cb z a b (off + (3 * i + 1)) = ((a + b) % 2 ^ (bits + 1)).testBit i := by
  unfold labOut labIn
  rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_right (by omega), ite_eq_left (by omega),
    show (off + (3 * i + 1) - off) / 3 = i by omega]

theorem labOut_rail2 (off bits cb z a b i : Nat) (hi : i < bits + 1) :
    labOut off (bits + 1) cb z a b (off + (3 * i + 2)) = false := by
  unfold labOut labIn
  rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_right (by omega), ite_eq_right (by omega)]

#verify_clean channel_label
#verify_clean channel
#verify_clean source_channel
#verify_clean prepared
#verify_clean block_clause
#verify_clean placed
#verify_clean placed_row
#verify_clean parsed_at
#verify_clean cells_of_placed

end FormalRV.Audit.Gidney2025.HoareModAddSubCoherent
