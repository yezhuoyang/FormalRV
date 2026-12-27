import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Round.HoareUnloop3RoundRow

/-!
# Round row on pairs of its members

This module reads the round row from a caller. On the pair of any two of its members the lowered round acts,
with its record band forgotten, as the pair of their `ensures` labels times their phases (`rdR_members`), read
from the round's parsed row alone by polarization; `rdR_family` is the row on its whole family at one
amplitude table.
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
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open HoareDlogTables (Tables)
open HoareUnloop3StepCells (bandWidth)
open HoareAddNoCarryCoherent (recs mem_recs)

def encR (w : String → Nat) (p : Nat × Nat) : Nat := p.1 + 2 ^ w "dim" * p.2

noncomputable def vInR (T : Tables) (w : String → Nat) :
    (Nat → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ w "dim")) (Fin 1) ℂ :=
  ∑ p ∈ S0R w, (LinearMap.proj (encR w p)).smulRight (f_to_vec (w "dim") (inLab T w p.1 p.2))

noncomputable def vOutR (T : Tables) (w : String → Nat) :
    (Nat → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ w "dim")) (Fin 1) ℂ :=
  ∑ p ∈ S0R w, (LinearMap.proj (encR w p)).smulRight
    (sgnR T w p • f_to_vec (w "dim") (outLab T w p.1 p.2))

theorem vInR_apply (T : Tables) (w : String → Nat) (g : Nat → ℂ) :
    vInR T w g = ∑ p ∈ S0R w, g (encR w p) • f_to_vec (w "dim") (inLab T w p.1 p.2) := by
  simp [vInR, LinearMap.sum_apply]

theorem vOutR_apply (T : Tables) (w : String → Nat) (g : Nat → ℂ) :
    vOutR T w g = ∑ p ∈ S0R w, (g (encR w p) * sgnR T w p) •
      f_to_vec (w "dim") (outLab T w p.1 p.2) := by
  simp [vOutR, LinearMap.sum_apply, smul_smul]

section fam
variable (F : Nat) (c : Ctx) (w : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
  (hv : ∀ s, c.lookupVar s = (w s : ℂ))
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (T : Tables) (hT : T.At c)
  (hS : RdGeo w → SwapRow w)
  (hr : ∀ g, SProp'.holds l3Defs (rdFuel F w) (ampCtxA c g) draftRound.requires)
include hv ht hb hT hS hr

/-- The round row on its whole family at one amplitude table. -/
theorem rdR_family (g : Nat → ℂ) :
    forgetRest (w "dim") (recs (w "cb") (2 * w "W3b" * bandWidth w))
      (c_eval (HoareUnloop3RoundLowering.command w aenv tb) (vInR T w g * (vInR T w g)ᴴ)) =
    forgetRest (w "dim") (recs (w "cb") (2 * w "W3b" * bandWidth w))
      (vOutR T w g * (vOutR T w g)ᴴ) := by
  set cc := ampCtxA c g
  have hvc := ampCtxA_values c w hv g
  have hBA := rd_blockAt F cc w aenv tb hvc ht hb T hT hS (hr g)
  have hN := round_num (F + 2 * w "W3a" + 2 * w "W3b" + 31) cc w (arrAt aenv "Tanf") tb hvc ht hb
    T hT (hr g)
  have gg := rdGeo_of _ cc w _ tb hvc (hr g) hN
  have hcap : T.pr (w "i") ≤ 2 ^ (w "W3b" * w "w3") :=
    le_trans hN.p_le (Nat.pow_le_pow_right (by norm_num) hN.ell_le)
  have hp1 : 1 < T.pr (w "i") := hN.p_two
  set G := rdFuel F w - 1 with hGdef
  have hG : rdFuel F w = G + 1 := by rw [hGdef]; unfold rdFuel roundFuel FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel; omega
  have hGF : 2 * w "W3a" + 2 * w "W3b" + 30 ≤ G := by
    rw [hGdef]; unfold rdFuel roundFuel FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel; omega
  have hin : Ket.toVec l3Defs (G + 1) cc (w "dim") rdInKet = vInR T w g := by
    rw [rd_in_vector G cc w hvc gg T hT hp1 hcap hGF, vInR_apply]
    refine Finset.sum_congr rfl (fun p _ ↦ ?_)
    rw [ampCtxA_amp]; rfl
  have hout : Ket.toVec l3Defs (G + 1) cc (w "dim") rdOutKet = vOutR T w g := by
    rw [rd_out_vector G cc w hvc gg T hT hp1 hcap hGF, vOutR_apply]
    refine Finset.sum_congr rfl (fun p _ ↦ ?_)
    rw [ampCtxA_amp]; rfl
  rw [hG] at hBA
  have hA : AssertionHolds l3Defs (G + 1) cc (w "dim") draftRound.assumes
      (vInR T w g * (vInR T w g)ᴴ) := by
    rw [rd_assumes]
    apply satisfiesKetStab_of_eq
    rw [hin]
  have hE := hBA _ hA
  rw [rd_ensures] at hE
  change forgetRest (w "dim") (restWires (w "dim") (Ket.wires l3Defs (G + 1) cc rdOutKet))
      _ = forgetRest (w "dim") (restWires (w "dim") (Ket.wires l3Defs (G + 1) cc rdOutKet))
        (Ket.toVec l3Defs (G + 1) cc (w "dim") rdOutKet *
          (Ket.toVec l3Defs (G + 1) cc (w "dim") rdOutKet)ᴴ) at hE
  rw [rd_out_rest G cc w hvc gg T hT hp1 hcap hGF, hout] at hE
  exact hE

theorem encR_injective (p q : Nat × Nat) (hp : p ∈ S0R w) (hq : q ∈ S0R w)
    (he : encR w p = encR w q) : p = q := by
  simp only [S0R, Finset.mem_product, Finset.mem_range] at hp hq
  unfold encR at he
  have e1 : p.1 = q.1 := by
    have := congrArg (· % 2 ^ w "dim") he
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1, Nat.mod_eq_of_lt hq.1] using! this
  rw [e1] at he
  have e2 := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel he)
  exact Prod.ext e1 e2

/-- The round row on the pair of any two of its members, with their phase products. -/
theorem rdR_members (p q : Nat × Nat) (hp : p ∈ S0R w) (hq : q ∈ S0R w) :
    forgetRest (w "dim") (recs (w "cb") (2 * w "W3b" * bandWidth w))
      (c_eval (HoareUnloop3RoundLowering.command w aenv tb)
        (outerOf (w "dim") (inLab T w p.1 p.2) (inLab T w q.1 q.2))) =
    forgetRest (w "dim") (recs (w "cb") (2 * w "W3b" * bandWidth w))
      ((sgnR T w p * star (sgnR T w q)) •
        outerOf (w "dim") (outLab T w p.1 p.2) (outLab T w q.1 q.2)) := by
  have hc := marginal_pair_of_pure_family (HoareUnloop3RoundLowering.command w aenv tb)
    (recs (w "cb") (2 * w "W3b" * bandWidth w)) (vInR T w) (vOutR T w)
    (fun g ↦ rdR_family F c w aenv tb hv ht hb T hT hS hr g)
    (Pi.single (encR w p) 1) (Pi.single (encR w q) 1)
  have single (x : Nat × Nat) (hx : x ∈ S0R w)
      (Gf : Nat × Nat → Matrix (Fin (2 ^ w "dim")) (Fin 1) ℂ) :
      (∑ p' ∈ S0R w, (Pi.single (encR w x) (1 : ℂ) : Nat → ℂ) (encR w p') • Gf p') = Gf x := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro q' hq' hne
      rw [Pi.single_apply, ite_eq_right (fun he ↦ hne (encR_injective F c w aenv tb hv ht hb T hT hS hr
        q' x hq' hx he)), zero_smul]
    · intro hn; exact absurd hx hn
  simp only [vInR, vOutR, LinearMap.coeFn_sum, Finset.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply] at hc
  rw [single p hp, single q hq, single p hp, single q hq] at hc
  unfold outerOf
  rw [hc, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

end fam

#verify_clean rdR_family
#verify_clean rdR_members

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
