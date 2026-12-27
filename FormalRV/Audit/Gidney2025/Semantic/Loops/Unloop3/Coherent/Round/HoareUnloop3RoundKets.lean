import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Round.HoareUnloop3RoundParse

/-!
# Round row's parsed kets as vectors

This module reads the round row's parsed kets as vectors (`rd_in_vector`, `rd_out_vector`; the `ensures`
coefficient `sgnR` is the member's amplitude times `(-1)^(l3PhaseRound + Σ_k saved bits)`, `rd_sign_value`),
and their rest wires: none for the `assumes` (`rd_in_rest`), the round's record band for the `ensures`
(`rd_out_rest`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open scoped BigOperators
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open HoareDlogTables (Tables)
open HoareUnloop3StepCells (bandWidth)
open HoareUnloop3StepLowering (flag)
open HoareLoop4LawNumeric (bind_values)
open HoareAddNoCarryCoherent (recs mem_recs)

/-- The `ensures` phase of member `p`. -/
noncomputable def sgnR (T : Tables) (w : String → Nat) (p : Nat × Nat) : ℂ :=
  (-1 : ℂ) ^ (phaseN T (w "w3") (w "W3a") (w "W3b") (w "ell") (w "i") (w "rec") p.2 (uR w) +
    (List.range (w "W3b")).foldl (fun acc k ↦ acc + bitN (w "rec") (uR w * w "W3b" + k)) 0)

section kets
variable (F : Nat) (c : Ctx) (w : String → Nat) (hv : ∀ s, c.lookupVar s = (w s : ℂ))
  (g : RdGeo w) (T : Tables) (hT : T.At c) (hp1 : 1 < T.pr (w "i"))
  (hcap : T.pr (w "i") ≤ 2 ^ (w "W3b" * w "w3"))
  (hF : 2 * w "W3a" + 2 * w "W3b" + 30 ≤ F)
include hv g hT hp1 hcap hF

theorem varR (p : Nat × Nat) (s : String) (h1 : s ≠ "z") (h2 : s ≠ "dlog") (fl : Nat) :
    SExpr.evalF l3Defs fl (ctxR c p) (.var s) = (w s : ℂ) := by
  apply valN_var
  rw [ctxR_values c w hv p s, valsR_ne w p s h1 h2]

theorem rd_sign_value (p : Nat × Nat) :
    SExpr.evalF l3Defs (F + 1) (ctxR c p) rdSignE = sgnR T w p := by
  have hh := g.hl.all
  have vs (s : String) (h1 : s ≠ "z") (h2 : s ≠ "dlog") (fl : Nat) :=
    varR F c w hv g T hT hp1 hcap hF p s h1 h2 fl
  have vd (fl : Nat) : SExpr.evalF l3Defs fl (ctxR c p) (.var "dlog") = (p.2 : ℂ) := by
    apply valN_var; simp [ctxR, Ctx.withVar, Ctx.lookupVar]
  have hu (fl : Nat) : SExpr.evalF l3Defs fl (ctxR c p) uOutE = ((uR w : Nat) : ℂ) :=
    valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vs "W3a" (by decide) (by decide) fl)
      (evalF_lit_any _ _ _ 3) (by omega)) (vs "u2" (by decide) (by decide) fl) (by omega)
  have hph := l3PhaseRound_value (F + 1) (ctxR c p) uOutE (.var "rec") (.var "w3") (.var "W3a")
    (.var "W3b") (.var "ell") (.var "i") (.var "dlog") (uR w) (w "rec") (w "w3") (w "W3a")
    (w "W3b") (w "ell") (w "i") p.2 (by unfold uR; omega) (by omega) (hu _)
    (vs "rec" (by decide) (by decide) _) (vs "w3" (by decide) (by decide) _)
    (vs "W3a" (by decide) (by decide) _) (vs "W3b" (by decide) (by decide) _)
    (vs "ell" (by decide) (by decide) _) (vs "i" (by decide) (by decide) _) (vd _) T hT hp1 hcap
  have hsum : SExpr.evalF l3Defs (F + 1) (ctxR c p) (.sum "k" (.var "W3b")
      (.app "bit" [.var "rec", (uOutE.mul (.var "W3b")).add (.var "k")])) =
      (((List.range (w "W3b")).foldl (fun acc k ↦ acc + bitN (w "rec") (uR w * w "W3b" + k)) 0 :
        Nat) : ℂ) := by
    apply valN_sum l3Defs (F + 1) _ "k" _ _ (w "W3b") _ (vs "W3b" (by decide) (by decide) _)
    intro k hk
    have ws (s : String) (h1 : s ≠ "z") (h2 : s ≠ "dlog") (h3 : s ≠ "k") (fl : Nat) :
        SExpr.evalF l3Defs fl ((ctxR c p).withVar "k" (k : ℂ)) (.var s) = (w s : ℂ) := by
      apply valN_var
      have := ctxR_values c w hv p s
      rw [valsR_ne w p s h1 h2] at this
      simpa [Ctx.withVar, Ctx.lookupVar, h3, Ne.symm h3] using! this
    have vk (fl : Nat) : SExpr.evalF l3Defs fl ((ctxR c p).withVar "k" (k : ℂ)) (.var "k") =
        (k : ℂ) := by
      apply valN_var; simp [Ctx.withVar, Ctx.lookupVar]
    have hu' (fl : Nat) : SExpr.evalF l3Defs fl ((ctxR c p).withVar "k" (k : ℂ)) uOutE =
        ((uR w : Nat) : ℂ) :=
      valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (ws "W3a" (by decide) (by decide)
        (by decide) fl) (evalF_lit_any _ _ _ 3) (by omega)) (ws "u2" (by decide) (by decide)
        (by decide) fl) (by omega)
    have := bit_value_gen l3Defs bit_l3 F _ _ _ (w "rec") (uR w * w "W3b" + k)
      (ws "rec" (by decide) (by decide) (by decide) _)
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (hu' _)
        (ws "W3b" (by decide) (by decide) (by decide) _)) (vk _))
    exact this
  have hP : SExpr.evalF l3Defs (F + 1) (ctxR c p) rdPhaseE =
      ((phaseN T (w "w3") (w "W3a") (w "W3b") (w "ell") (w "i") (w "rec") p.2 (uR w) +
        (List.range (w "W3b")).foldl (fun acc k ↦ acc + bitN (w "rec") (uR w * w "W3b" + k)) 0 :
          Nat) : ℂ) := evalF_add_nat _ _ _ _ _ _ _ hph hsum
  rw [rdSignE, evalF_pow_any, evalF_neg_any, evalF_lit_any, hP, toI_natCast, zpow_natCast]
  unfold sgnR
  norm_num

theorem rd_in_vector :
    Ket.toVec l3Defs (F + 1) c (w "dim") rdInKet = ∑ p ∈ S0R w,
      c.lookupAmp "α" (p.1 + 2 ^ w "dim" * p.2) • f_to_vec (w "dim") (inLab T w p.1 p.2) := by
  rw [rdInKet, rd_fam_vector _ c w hv _ _ rfl]
  refine Finset.sum_congr rfl (fun p _ ↦ ?_)
  rw [rd_amp _ c w hv p, rd_in_basis F c w hv g T hT hp1 hcap hF p]

theorem rd_out_vector :
    Ket.toVec l3Defs (F + 1) c (w "dim") rdOutKet = ∑ p ∈ S0R w,
      (c.lookupAmp "α" (p.1 + 2 ^ w "dim" * p.2) * sgnR T w p) •
        f_to_vec (w "dim") (outLab T w p.1 p.2) := by
  rw [rdOutKet, rd_fam_vector _ c w hv _ _ rfl]
  refine Finset.sum_congr rfl (fun p _ ↦ ?_)
  rw [evalF_mul_any, rd_amp _ c w hv p, rd_sign_value F c w hv g T hT hp1 hcap hF p,
    rd_out_basis F c w hv g T hT hp1 hcap hF p]

theorem rd_in_rest : restWires (w "dim") (Ket.wires l3Defs (F + 1) c rdInKet) = [] := by
  unfold restWires
  rw [List.filter_eq_nil_iff]
  intro q hq
  simp only [decide_eq_true_eq, not_not, List.mem_range] at hq ⊢
  rw [rdInKet, rd_fam_mem (F + 1) c w hv _ rdInW q True (fun p _ ↦ ?_)]
  · trivial
  obtain ⟨hw, ha, htop, -⟩ := vals_facts F c w hv g T hT hp1 hcap hF p
  obtain ⟨b0, -⟩ := rd_bands F (ctxR c p) (valsR w p) hw ha htop
  simp only [rdInW, Writer.wires, List.mem_append, iff_true]
  iterate 11 left
  rw [b0, mem_stride1, valsR_ne w p "dim" (by decide) (by decide)]
  omega

theorem rd_out_rest :
    restWires (w "dim") (Ket.wires l3Defs (F + 1) c rdOutKet) =
      recs (w "cb") (2 * w "W3b" * bandWidth w) := by
  have hh := g.hl.all
  have hbr := g.band_rec
  have hdo := g.dlog_ok
  have hrh := g.res_help2
  have htop := g.top_ok
  have hRc := RWn_cases w
  have hRWb : w "resBase" + 3 * RWn w ≤ w "helpBase" := by rcases hRc with h | h <;> omega
  apply HoareUnloop3StepCells.restWires_eq_recs _ _ _ _ (by unfold slotA at hh; omega)
  intro q hq
  rw [rdOutKet, rd_fam_mem (F + 1) c w hv _ rdOutW q
    (¬ (w "cb" ≤ q ∧ q < w "cb" + 2 * w "W3b" * bandWidth w)) (fun p _ ↦ ?_)]
  · tauto
  obtain ⟨hw, ha, htop', hj⟩ := vals_facts F c w hv g T hT hp1 hcap hF p
  obtain ⟨-, bl, bhi, bd, br, -, brec⟩ := rd_bands F (ctxR c p) (valsR w p) hw ha htop'
  obtain ⟨-, -, -, -, -, ba, bp, b0r, b1r, b2r, bf, -, bs⟩ :=
    ha_bands (F + 1) (ctxR c p) (valsR w p) hw hj
  have e (s : String) (h1 : s ≠ "z") (h2 : s ≠ "dlog") := valsR_ne w p s h1 h2
  have eRW : RWn (valsR w p) = RWn w := by simp [RWn, valsR, Symbolic.Env.update]
  have eBW : bandWidth (valsR w p) = bandWidth w := by simp [bandWidth, valsR, Symbolic.Env.update]
  have eRec : recWires (valsR w p) = recWires w := by
    unfold recWires; rw [recPosW_vals]; simp [recNN, valsR, Symbolic.Env.update]
  have eFl : flag (valsR w p) = flag w := by simp [flag, valsR, Symbolic.Env.update]
  have eSl : slotA (valsR w p) = slotA w := by simp [slotA, valsR, Symbolic.Env.update]
  simp only [rdOutW, Writer.wires, List.mem_append, bl, bhi, bd, br, brec, ba, bp, b0r, b1r, b2r,
    bf, bs, eRW, eBW, eRec, eFl, eSl, e "cb" (by decide) (by decide),
    e "dim" (by decide) (by decide), e "W3b" (by decide) (by decide),
    e "dlogBase" (by decide) (by decide), e "W3a" (by decide) (by decide),
    e "w3" (by decide) (by decide), e "resBase" (by decide) (by decide),
    e "addrBase" (by decide) (by decide), e "ppBase" (by decide) (by decide),
    e "helpBase" (by decide) (by decide), e "ell" (by decide) (by decide),
    mem_stride1, mem_strideWires, List.mem_singleton]
  constructor
  · rintro (((((((((((h | h) | ⟨i, hi, h⟩) | ⟨i, hi, h⟩) | h) | h) | ⟨i, hi, h⟩) |
      ⟨i, hi, h⟩) | ⟨i, hi, h⟩) | h) | h) | h)
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rw [h]; unfold slotA; omega
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
      have := rec_bound w g t (List.mem_range.mp ht)
      omega
  · intro hn
    by_cases hlo : q < w "cb"
    · iterate 11 left
      exact ⟨q, by omega, by omega⟩
    · iterate 10 left
      right
      exact ⟨q - (w "cb" + 2 * w "W3b" * bandWidth w), by omega, by omega⟩

end kets

#verify_clean rd_sign_value
#verify_clean rd_in_vector
#verify_clean rd_out_vector
#verify_clean rd_in_rest
#verify_clean rd_out_rest

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
